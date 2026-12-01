import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105031__k11_aux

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

def dom_108 : Nat := 0x1111000011110000111100001111
def goal_108 : Nat := 0xff00ff00f000f000f000f00000000000ff00ff00f000f000f000f00000000000
def roots_108 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffff00ffff0000ff00000000000000ffffff00ffff0000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffc0ffc0f000f000f0c0f0c000000000ffc0ffc0f000f000f0c0f0c000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffff00ffff0000ffaa000000000000ffffff00ffff0000ffaa000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xffffff00fffff000ff00f00000000000ffffff00fffff000ff00f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffff00fffff000ffaaf00000000000ffffff00fffff000ffaaf00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffc0fffff000ffc0f0c000000000ffffffc0fffff000ffc0f0c000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffc0fffff000ffeaf0c000000000ffffffc0fffff000ffeaf0c000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_108
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (36, 44), (40, 44), (40, 104), (68, 76), (72, 76), (72, 104), (96, 104), (100, 108)]
def r1sG : List Nat := [12, 12, 36, 40, 40, 68, 72, 72, 96, 100]
def r2sG : List Nat := [44, 76, 44, 44, 104, 76, 76, 104, 104, 108]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [44033219513388]
def xsM : List Nat := roots_108.map (· &&& dom_108)
def goalM : Nat := goal_108 &&& dom_108
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4172534f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8888000000000000888800000004400000044000000440000004402020000020200000202000002021111000011110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 109 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc70db89fe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe77ff9bff2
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_108 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_108 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_108 == dom_108) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_108 goalM u ys) : RunD dom_108 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_108 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_108 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_108 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_108 roots_108 goal_108 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_108 goal_108 := by
    have h0 : isConstB dom_108 goal_108 = false := by decide +kernel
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

end S_108

theorem low_108 : Lower dom_108 roots_108 goal_108 5 := S_108.noCircuit

namespace S_120
def pairsG : List (Nat × Nat) := [(16, 80), (24, 56), (24, 88), (40, 56), (40, 104), (48, 56), (48, 112), (64, 80), (72, 88), (72, 104), (96, 104), (96, 112)]
def r1sG : List Nat := [16, 24, 24, 40, 40, 48, 48, 64, 72, 72, 96, 96]
def r2sG : List Nat := [80, 56, 88, 56, 104, 56, 112, 80, 88, 104, 104, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79268594333776]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde51cb90
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10101010000000001010101000000008000800080008000800080008000804040000040400000404000004040002000200000000000200020000000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc7831e067018f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7a73e9ef63afd5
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 38), (12, 44), (12, 76), (14, 46), (14, 78), (34, 38), (36, 38), (36, 44), (40, 44), (40, 104), (42, 46), (42, 106), (68, 76), (70, 78), (70, 102), (72, 76), (72, 104), (74, 78), (74, 106), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108)]
def r1sG : List Nat := [6, 12, 12, 14, 14, 34, 36, 36, 40, 40, 42, 42, 68, 70, 70, 72, 72, 74, 74, 96, 98, 98, 100, 100]
def r2sG : List Nat := [38, 44, 76, 46, 78, 38, 38, 44, 44, 104, 46, 106, 76, 78, 102, 76, 104, 78, 106, 104, 102, 106, 102, 108]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [46240866257964, 110012471715372, 81544488953448, 81424701466188, 108054035581990, 46240866389542]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 3 => 1
  | 4 => 2
  | 5 => 6
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x3d000aad
  | 4, 0 => 0x5b9459551b5aad96
  | 5, 0 => 0xcbfe4ab4a59fed9ba4eec93f79f1257239eefc3e05ba5ed8
  | 6, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a00000a0a00000a0a00000a0b5400000154000001540000015402aaa80002aaa80000000000000005555000000000000555500000000aa880000aa880000aa880000aa8955100000000000015510000000028280000282800002828000028285500000055000000000000000000
  | 0, 1 => 0xa0a0000000000000a0a000000000000000000000000155540001555402a8000002a8000002a8000002ac444000044440000444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x2615443104
  | 5, 0, 0 => 0x461b8560a461850461805041895504361550468755
  | 6, 0, 0 => 0x461855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 28
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f8f20078f1efff000f80fe037ef3f300f20c070df078000
  | 0, 1 => 0xc000c0000ffff870e1366c39
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2d0a00afbf9efffa14fd4febfffffffd4febd2f5ffafba14
  | 0, 1 => 0xd045eb0005eb504061766c79
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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
  | 5 => 3
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4e039d680fe88316ec57d01
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 3 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 7 := S_110.noCircuit

namespace S_121
def pairsG : List (Nat × Nat) := [(16, 80), (17, 49), (17, 81), (24, 56), (24, 88), (25, 57), (25, 89), (33, 49), (40, 56), (40, 104), (41, 57), (41, 105), (48, 49), (48, 56), (48, 112), (64, 80), (65, 81), (72, 88), (72, 104), (73, 89), (73, 105), (96, 104), (96, 112), (97, 105), (97, 113)]
def r1sG : List Nat := [16, 17, 17, 24, 24, 25, 25, 33, 40, 40, 41, 41, 48, 48, 48, 64, 65, 72, 72, 73, 73, 96, 96, 97, 97]
def r2sG : List Nat := [80, 49, 81, 56, 88, 57, 89, 49, 56, 104, 57, 105, 49, 56, 112, 80, 81, 88, 104, 89, 105, 104, 112, 105, 113]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [80372417704272, 106829530550376, 106761233649713, 52954286010680, 80440865149032, 79268611174736]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbb0ca998
  | 5, 0 => 0xf5615085e05f77b2805f60747aa9aa2177281e4345c27d023cd2cc73
  | 6, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080808080808080808080808080808000000030303030000000003030303c0c0c0c000000000c0c0c0c00000003030303030303030202020202020202c0c00000c0c00000c0c00000c0c0003020302000000000302030200000000c000c000c000c000c000c000c000c03030303030303030000000000000000
  | 0, 1 => 0x30003000000000003000300000000000000c0c00000c0c00000c0c00000c0f02030203020302030203020302030200c000c000c000c000c000c000c000c000000000000000303030303030303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x53c705517b0553a105537905853175317605531405
  | 6, 0, 0 => 0x531705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc867307e01ffc0ff01ff8ce600383fe003e003c1ef1ff8000
  | 0, 1 => 0xf00ffc7c067c3ffbc3e10e007fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc8e7302e0157e8ff55ffdef7a5faffed0fea97c5ef1ffca55
  | 0, 1 => 0xb42f285a05006fcfffa83a10e0035aa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x2557e9b1
  | 5, 0 => 0xd5ba44c86966c9c14a52d1e60e10a497
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 7 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (12, 76), (16, 80), (20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (36, 44), (40, 44), (40, 56), (40, 104), (48, 56), (48, 112), (52, 60), (52, 116), (64, 80), (68, 76), (68, 84), (72, 76), (72, 88), (72, 104), (96, 104), (96, 112), (100, 108), (100, 116)]
def r1sG : List Nat := [12, 12, 16, 20, 24, 24, 28, 28, 36, 40, 40, 40, 48, 48, 52, 52, 64, 68, 68, 72, 72, 72, 96, 96, 100, 100]
def r2sG : List Nat := [44, 76, 80, 84, 56, 88, 60, 92, 44, 44, 56, 104, 56, 112, 60, 116, 80, 76, 84, 76, 88, 104, 104, 112, 108, 116]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [44101938990124, 110175178995792, 110072297181260]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 4
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a883076ed7e6ba5aa6946ba64
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888c40044004400440044004400440044022002200000000002200220000000001111111100000000111111110000000088880000888800008888000088880004040404040404040404040404040404002200220022002200220022002200231111111111111110000000000000000
  | 0, 1 => 0x111111110000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x362805743625365205432105
  | 6, 0, 0 => 0x436205
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fffc380ef30003803c0ff00003c3f306c1cbf1fc433ff0000
  | 0, 1 => 0x3f00ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x15d457a5ff35817d47e0ff51a57d3f30ec3cba168033ffa8ae
  | 0, 1 => 0x1f00ae
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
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
  | 4 => 1
  | 5 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x25c0a85b
  | 5, 0 => 0xb2968124b01a8540965ff8fb119737c00db77178
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x1a5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_108 roots_108 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 48, 49)] (by decide +kernel) (by decide +kernel) low_124

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 38), (12, 44), (12, 76), (14, 46), (14, 78), (16, 80), (18, 82), (20, 84), (22, 54), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (34, 38), (36, 38), (36, 44), (40, 44), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (48, 56), (48, 112), (50, 54), (50, 58), (50, 114), (52, 54), (52, 60), (52, 116), (64, 80), (66, 82), (68, 76), (68, 84), (70, 78), (70, 86), (70, 102), (72, 76), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (96, 104), (96, 112), (98, 102), (98, 106), (98, 114), (100, 102), (100, 108), (100, 116)]
def r1sG : List Nat := [6, 12, 12, 14, 14, 16, 18, 20, 22, 22, 24, 24, 26, 26, 28, 28, 30, 30, 34, 36, 36, 40, 40, 40, 42, 42, 42, 48, 48, 50, 50, 50, 52, 52, 52, 64, 66, 68, 68, 70, 70, 70, 72, 72, 72, 74, 74, 74, 96, 96, 98, 98, 98, 100, 100, 100]
def r2sG : List Nat := [38, 44, 76, 46, 78, 80, 82, 84, 54, 86, 56, 88, 58, 90, 60, 92, 62, 94, 38, 38, 44, 44, 56, 104, 46, 58, 106, 56, 112, 54, 58, 114, 54, 60, 116, 80, 82, 76, 84, 78, 86, 102, 76, 88, 104, 78, 90, 106, 104, 112, 102, 106, 114, 102, 108, 116]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [55157621018680, 46309585734700, 81493420944460, 55105609803320, 46309585734694, 57355835811372, 46309514301496, 46309585735736]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 9
  | 6 => 26
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xef1957f4c89778d3bbe6b6e8977209d68def876c85d997375f28dc4c16960bd0112a494f
  | 6, 0 => 0xfdfd1678ede55015ed920626e5cf5fe0e275b629c7524398bf1ea4f5affe837bae5a0ed7abe7c3927220ee19712011f85de9309547d0e34d46c0ecab449e8a5c3ffaa2fb3fbeb21a355bd1d2321fc6b12f2285752e62305c2cc3c1982b0886a52a39445f0114de3f
  | 7, 0 => 0xfb022fcecaad8994c9dcc0d1c4b9451aafb03a38a95904f99f0900429ea5623e9629d1cc8afe4f4e77c76deb743552236b3ea2114900c2cb34e3af232cdfff6117d70c30
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa88aa8800000000aa88aa880000000154015401540154015401540154015402828282828282828282828282828282855555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa00014101410141014101410141014101410002a802a802a802a802a802a802a802ad5555555555555550000000000000000
  | 0, 1 => 0xaaaaaaaa0000000000000000000000015401540000000001540154000000000282828282800280028282828280028004444444444444444444444444444444400220022aaaaaaaa00220022aaaaaaaa1414141414141414141414141414141400000002aaaaaaa800000002aaaaaaa80000000000000005555555555555555
  | 0, 2 => 0xaa00aa00aa00aa00000000000000000155115511111111115511551111111112a802a80280028002a802a802800280000110011001100110011001100110011aa00aa00aa00aa00aa00aa00000000015511551155115511551155115511551222222222aaaaaaaa22222222aaaaaaad5555555555555555555555500000000
  | 0, 3 => 0x155555555414141415555555541414142aa82aa82aa82aa82aa82aa82aa82aa855555555555555555050505050505050aaa0aaa000000000aaa0aaa00000000155555555540154015555555554015402aa22aa22aa22aa2222222222222222255555555555555555500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x373580519ca1028cc55814673280a330920519cc202a083309503398aa4188205
  | 6, 0, 0 => 0x20cc5c8188391420619581481883c1597620ec6281883a9580620e4650188331680620ce6281883995806410656058839184061998a481804198405198b1481a033158f6
  | 6, 0, 1 => 0x410666298723152061ecc5601872398a0600ce628148331620641072315883628206d0dc5601903315896
  | 7, 0, 0 => 0x20cc56240e020ccc501904198ac0390662b00f720cce2b00e41e0c5601f44198ac03f883315807010723140c0198ac481883e98ac0390662b0177020833158d020cc5601c8331581039066e15807
  | 7, 0, 1 => 0x832b0206
  | 8, 0, 0 => 0x83315806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 39
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1c0000e7e4000000fc0007e3fc1ee003e7001bc39fff0007fffc0000000007f803ffe00003800003c31fff03fff81c03e1fffff800000000
  | 0, 1 => 0xff00000000000000000007e00000e00007001bc01e1ce390e7073359e3ffff181bffff1ffc18ffe43c6000fff80003ffff000007ffffffff
  | 0, 2 => 0xfc00000000001ce390e7e7335900000007e3c01ee3006f181800a000fc0007e000001cff90e7e7ff5f1cfff8e707fffffffffffffc0000
  | 0, 3 => 0xff03e7ffffc39fe0ffe707fbff9fffffff001bc39fe0000707f80000fffc07fffffc1e1cff90e7073359fffff807e3fc1e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d9203effd550b49fca24ff3fc1ee427e7213fc39fff9207fffd550b92495ffa43ffe06427a3213fc31fb6035db00c03e1fffffc9482aaf4
  | 0, 1 => 0xff9204948000004990024ff1540ae426a7213fc11f3ce391e70f3359826dfc1002aaf41bd818dec03c60006df80002aaf40000036b7d550b
  | 0, 2 => 0x49fca00482a8147df393efff775b49b4a24ff3d41e82004c100000a049fca24ff3fc1e7dffb3efffff5f3ceff9e70fbbfdffffffffffffff
  | 0, 3 => 0xffb7e7ffffd79fedffe76fffff9fffffffb5bfebffed92076ffd550bfffea7fffffd1f7dffb1e78fbb5dfffffedff3fefe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | 6 => 34
  | 7 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe275b629bcb2d879989420c0319e726f1d98f4c00545a8f5
  | 6, 0 => 0xf0d81135e31251d4df64ab5bd5a02b4fd53f521ed2f2f7e6cf097fc5b9965a73b82a80b4a419e32197485f958870eb7687a198528329b9df78a8109f6806fd8b672c3e16653b719e60d035ed567c29555204903b45a37942365b989034efbed12c0bc92f29bc4947233de51b1f376cbd14e06d240bd32a630ab64e8b0794ed70062913b10466d66f
  | 7, 0 => 0xffa47019ef1d8f74dd5a9d66d37497c9d208be0ace630649ce5d6c26be7047f6a6db6515a17fd5a89eb586be91edaff88ed503768a8e20287d93125063fab46e635d6ed160b05f565f44859745cf79b544996c48407e18383b20f4e12faee1db2ebb9d3527880699183a16db14e06d24112cbf77
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1420200018404000308100081101000042040003840400090808000000100000004000484080007081000c41026a10240200200400000000051081201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x432210
  | 6, 0 => 0x16f81dde7bd1717c1ba1557791787665
  | 6, 1 => 0xd4
  | 7, 0 => 0x18877877878871188778787771777
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 1 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 26 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 26 → Z 6 i = true := (range_split z6_0 z6_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 17 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 17 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(6, 38), (7, 39), (12, 44), (12, 76), (13, 45), (13, 77), (14, 46), (14, 78), (15, 47), (15, 79), (16, 80), (17, 49), (17, 81), (18, 82), (19, 51), (19, 83), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 49), (34, 38), (35, 39), (35, 51), (36, 38), (36, 44), (37, 39), (37, 45), (37, 53), (40, 44), (40, 56), (40, 104), (41, 45), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (48, 49), (48, 56), (48, 112), (50, 51), (50, 54), (50, 58), (50, 114), (52, 53), (52, 54), (52, 60), (52, 116), (64, 80), (65, 81), (66, 82), (67, 83), (68, 76), (68, 84), (69, 77), (69, 85), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (72, 76), (72, 88), (72, 104), (73, 77), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (96, 104), (96, 112), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117)]
def r1sG : List Nat := [6, 7, 12, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 19, 19, 20, 21, 21, 22, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 35, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 48, 48, 48, 50, 50, 50, 50, 52, 52, 52, 52, 64, 65, 66, 67, 68, 68, 69, 69, 70, 70, 70, 71, 71, 71, 72, 72, 72, 73, 73, 73, 74, 74, 74, 75, 75, 75, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 100, 100, 100, 101, 101, 101]
def r2sG : List Nat := [38, 39, 44, 76, 45, 77, 46, 78, 47, 79, 80, 49, 81, 82, 51, 83, 84, 53, 85, 54, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 49, 38, 39, 51, 38, 44, 39, 45, 53, 44, 56, 104, 45, 57, 105, 46, 58, 106, 47, 59, 107, 49, 56, 112, 51, 54, 58, 114, 53, 54, 60, 116, 80, 81, 82, 83, 76, 84, 77, 85, 78, 86, 102, 79, 87, 103, 76, 88, 104, 77, 89, 105, 78, 90, 106, 79, 91, 107, 104, 112, 105, 113, 102, 106, 114, 103, 107, 115, 102, 108, 116, 103, 109, 117]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [82597244316748, 111185012084785, 55161932763192, 82769982531148, 47413409108017, 57360130778668, 57609124721488, 78199312109644, 47413409238566, 82648579002472, 47413337739569, 111176424760876, 46309602577702, 109174969869928, 82580064448848, 47413409106988, 57304649901868, 82597357441100, 77181290623312, 82769157301836, 55161961992248, 78164838070352, 111175956837200, 57356661106476]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 4
  | 6 => 77
  | 7 => 625
  | 8 => 420
  | 9 => 31
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf5b4d8d0e4f48045c97053379cbb3bf3
  | 6, 0 => 0xd844db15d492859fd31ba513cc6d90d2cb594688c98b56cbc5cdff1ac4badccdb9e6f527b96108cfae1dbc76aafd4be3a4604217a4215a0da3cf354ca2c654b69ff460369d3813939bc0f4a59b35a13096dd2d728e9aa6fd87dd052886ea17828570061684730e9281430c3f7e59e26a7c2a74dc7acf62367a31abfd717962a96b65ea746aeb65515e4406b459c92005594311d45868643e584a430b54ba8dba4d5bb0c34a722e714693c41042c757c842a2c92440a056c13f45516a3c735cea3b96e01c37b2870c337cb7152ff376c4297fb65026adc1d01e3c321d1b3647d717f6bf5a13fe6f70104462a10e1b980e07e1456306d32fd20196013d0190ece2
  | 6, 1 => 0xfeb6a47cfa728eb4f7fd732ef6186af5f490ecd5e92ff16ce7ac0757e69cd41ee4512f23e30ddd71df4548b4de13fa87d9213567
  | 7, 0 => 0x173fb09716a5f85a165248d9163d2d1715e1007b15bd1ec4152a4a5f14e9bf22143cdd42124f981e11ded80711bc74d311212c48111cee1b10f7812610c2f50510b1f34d10820ec210048b0e0f819e870f69e99c0ebad8e80e150fb00dffa8a60df55ab60cd464e30bc1d4e20bb50b650b37ca880af6d4f80ab2907d0a8a9ccb09e8b8d709e815d90990f8f6098f4acd0929abb7090bc326089a90f10891d3ec085d631f07e6dd0107b3f6a507689f9506e6829306da9beb06a7373d05856809056cba4304dec94f04cf7e76047e33be046c56c70307533202f3ef2a02d6b59702b988bc02b5072001d9bbc60187ef9601574ffd00cb95c900bd3370008cadbf
  | 7, 1 => 0x2f8cd8d72f86f8c52f6347442f1dd3912f1cdf502ea2529b2e5b0b2a2e5488252de920fd2de1a7bd2d054bb12ce16d0d2cc663a72c8ff57a2b7c21eb2b0f830c2a45dbab29ecf39b29e34875293bf0c2289969d0282aaa3b27c49a3a27a47321274f2814274327e3267858ab2604191425c1039625b64e9e250ef69724974fb823daaaca23a7c492233d998e226f8be6223690b121aef5ac219409bf2169b05720ae5540203dc7d22039438d1ed15e401e22fe391df8bd821dc56f2a1cfaceec1ce8747d1c71e4881baa94c31abfa9ea1a8af6b41a82b8fc1a4bcd2f1a3cd7d119edad7f19dc943419574436191b9f8b187aa23a17e67a6017b304a0179f56e0
  | 7, 2 => 0x4a2d75e249db51214991c11b496638ed491384b748471d1647c39e7f47554273472c79c246dbfe324634331746007c0b45b5c21a459b451e43ed5e4243ea1d8f43a1208842eea78f42e4dc36428bfec1428814b9427afdc541dd50564141bd0540bc82d5407c88213f1870c53d0b30453ca7a79a3c2e3a943bac22e33b869eb03b03bcd13af99c2c3a7f4e393a67699539a54431395d73d2390ca17338d2c4af38b37c9b380140bd37ccf38236c2c61036269e4a359605a0359441ce34a6c2d233a2557d33754981332632b232c06a06328181fc31e86e6d31db9e1631d91bea31cf58a031af522631554b2230fdd95130c18748306f885a303fa68f2fd2803f
  | 7, 3 => 0x67f866216747949566b904216674f276644c99156403b65763a10d956368653462f2ad8e62e40f5e629c57616285beb26227006461dcb67b5ff310fc5f8e52905f7348d25de5ef405d8ee80a5d4a518f5d378f395d0e2af05bf9ce315bc0aead5b2f385c5b21f82e5b0e71645a7aa17659b96e7757e3f66c56e1778d56cf2e8f56996fef568e2acf55ae46e1556ef3b354f1538154e7a8d654d16d1a54ac18085476faa35429d84b53fe5022535bbafb52bede435283bea751f3d5ae5196b0f75171bdfd510967b850baaeff508a6fe14e91e46c4deb8f024c83a5fa4c30b8a94be803844b7f74904b4d97c54b1f58a54b032b994afd6da54a6c5dec4a5ed890
  | 7, 4 => 0x8317595481a40185813bbc6e80564e0580381aba802d20f97f480f877f43c67b7ebd748f7e9994d17de514707d4fed507d172f8c7d0d2faf7c5e952b7b205a2c7b16cca47ae4ab257a9ea1747a5ea1907a3a725279fe75a079945916798cf91f7927c0e87909d34878ed9a9878c7fc71786ac26e767f722f7522dad3746f70fc73ec8ea573e68f5272b1571272921c8371d4fb0671b5c2317165625d713c407e70d40c7e708c04e070833a4e7069c32270652fe07058a8d5703e3a6a6fdf32616f6568216f61bd9c6e93a4626e3e6d736e3170506cf638bd6cf2899a6ccbae7c6cc13a4b6c7422766c5f0b096b828e3b6b34f9f16aad43f06aa66de96884795d
  | 7, 5 => 0x9e4b06549dbfc3e49d0baa739ca3790a9c2486ca9bc1b33b9bb322ea9b875ffd9b0709fd9a8db0ae9a2aafab9a2a8d2f98deb09c98dce247980233ce96c5f82596c385039650510e96416d52960ed4269509619594a1bc9893cbe0d292f47ab5929de29c923af0979210642891d10b019162ab09910866ae90864efd90243caa901b65d28fe80ac78fd751e68f3c0d418f156fc48ec594d28e9086588da333cb8d93fd858d1a424e8c97af848b25766d8a5d4af889b4ce248980eeec88de689b88856b3a875bae1686c4cffe8698f625861c2e0f85416ee3852758b684a63bd9847892e484677fe9846514918420165c840328a083fff404834dc40283191582
  | 7, 6 => 0xb9bf602db9a4f6d3b8bbdcffb8a7942cb85ccd18b805080eb7c8b347b78e6097b710088cb6a0808bb68be1d9b67ec999b63473b7b61ca8deb5a4d64fb5a3bbd3b574d8fab55bb435b54488cab50de9bfb4ccb289b34e3acdb2d23b4ab25ee802b1efaf07b1ea7882b12eba5eb125e16cb061f5bdb0108e69aff5525cafbdde2caf7cf345af52cb6aae44f2e5aded6138ad5428b2ad49e388ac65e7a8ac1622fbab8d39dcaa8b77f5aa34e810aa1d5a1ca9cf8fa6a8c8c70fa6f2a527a641fffca5ecd2b1a5b7b460a53a7ac2a5277123a4c2c051a359989fa2ff17c2a2c5ab50a1bba7cca08012299fee25ea9fe3b1b99f3403d49f07a1fc9ef1b5419e86ebbb
  | 7, 7 => 0xd43ee6d4d411b917d40d082cd3e51f19d3dcf19fd3bf3db6d316d7a4d25bedbfd240b5b8d16d7dc2d02cc86acfe00e55cfcce651cf6442f3cf38cdaacf007eb0cee74e3aced644e2ce2e473ccd955fcccd2dcdf1ccb9dda5cc517cf3cc057ca9cbe243f8cbc5e90bcb735301cb214f4fcad384d9ca652e08ca4fc4a6c9f7080bc96865f5c945605bc8c84686c87f4718c813aa97c5c05a0ac537b917c5186684c465a25dc43be9b6c42598aac393c34cc24e5a2fc1dcdf04c14263acc13f4979c10feb56c0c99b53bf7ad17dbece5cbabe86551cbe0edd4dbd7c0a4ebcb84041bc464da1bc21c0afbba7e2a8bb45ae94bae4bf4cbace1b3bbaa00935ba0a8b45
  | 7, 8 => 0xeb477ce2eb05faafead28c38eab89a10ea72a264e9d2a346e984d8d0e8a85c02e8975068e82947f4e824ffe7e7f61a17e7ab29c5e7911db5e6ac7296e670b23be603d098e592816be485ba91e44858dae403b329e3e02e5be35afae6e31ab5a9e303b1d1e2bad37ce27f78bfe26e299fe200074ae1fd57a2e1e899f6e1db59c8e1a2fbf1e08e32fbdfd6b952defa5f00de50faa1ddbea2e1ddae5ff1dd5f9754dd0fc000dc198727dc16dd87db6cb036db57c61adb2135bedae8fa02dabe21efda9b2f8cda7d8061d988d2ead8c55910d89f5d74d895c88ed82b1f97d7b6f9d4d77898e0d743d17bd6cee20ad69cffafd5fe0f03d4f3ebffd4550fcad44bf036
  | 7, 9 => 0xffd53bdaff2f85a7fe880d49fdabb2f7fcead502fc792c06fc6a6169fc5fb3e8fbccd141fb44f4a7fb36ffa2faffe4f4faf72a31fac6a98ff9c94e43f9573119f88a64e1f85763bff8452433f7ae3510f7a0f4e2f76c416df7481018f5ef30d3f5d119b6f5ae10bff54e4889f5195d9ef4dc82a0f48dc47df3e65ab9f3a53ff6f367cc98f2967310f1ee5b8bf19ff405ef0bdef8ee9f484bee587d50edc280a3edc161b4edb1d2a7ed565736ed2e5410ed10be9eed096c95ecc76e41ec9fdfe5eb9112ff
  | 8, 0 => 0x316461b031604e143157935130ce2a652fb4642a2f822b562ecb0af82de250752d3767d92cfa0dc62bacdc4f2b61d0852b1fd48528e43b1e28e371b926c7b76426bb18582603f20d25b8ea7e25050bbd24b7414724582c8423c8f7f120d53b2f20d44a152073dbac1f233dd11d6cc1251d29cf891cf51ab41ca7503e1bcad3701a69146e194af0fa19056fde179e92531634e8be15c9f8f414e4c63814d8760713e03d4013b0aa691363b45d12034bf41134d98b10fb98ac10cf47f7100673930ea43b7c0c7be21b0a1fa6d609362f25090539cd07e8d25007778738072f7f9a06e1b52404e2615e039fa6b5031a46c5030285c3020738450150beaa01203cb5
  | 8, 1 => 0x5bbbe13e5b5f44915b104e755ab1743c5a659f515a3189ca59e3bf5458d9d41758afec95582b812f56bc14ea5628883b561caa3e54faa4b654acda4053ad0ab1535bbafb52f4ce4052d9dbb35259d3f651b693ab5184b1504fd860234ef8d9b44d625a1e4b9d19a84b7de2204974c04748c49ed0485d335647e83f48479eb2bf479b573f477d573b4750e8494747e7a84729fcca462a81b7454ab35b451c491b4210a9cf41cdcf1041bf3ebf4129e34b411db98440c24e1740bb73743ee651823ea9d6383e8e344a3e70b6583b6409d339fd1359392c4c5d38bf936638b59803379bce513758d8c135d77e8e34ee810e33af252d333debc032a3cb5931aa84b7
  | 8, 2 => 0x7dbe67387d4fed507cc55b347c9d6db97bf5a68f7b6994847b4f81ea7adff66a7a915ed17a4a86af7a0189a879fe75a079fcbc397922f37978bbf1df781bbe887761408c775fe21d7656ba3b7646b1b375ae762f741e585273d65445739aba4d705be07b6ffb47d66ece9a516e9f6f316ddf391b6d7021b16ce1db266ccba2d86aef6af069f477736990f250694327da6810f87c6722695266a00faf6633c4bb65a9e55465a3f96a6589e6d0657e3cb162f4f7ad6285beb26256236e61da8d7c61c4ca09619d587e6176ff93615cecf961437d3a60de9ed75ffebdc45fe8db155fcb7c025e2929975e10b92b5dfdfb1f5d220a4f5cf92bd15ccd19515c5e6830
  | 8, 3 => 0x9d74f3089cf57c319b2729919b2579739a6fb1559a1ae87b99f35381999769e499563c299953801d9856c76d9838f144976f1083973ed5bb971b78fa96bfd52d961097e395f617029579d74f95244d06943c37c093ef512a936e5d7d9315886a9292db56924c0e4492251e76913ca0a8906cc8fd9016997d8f76f72b8e446f9c8cf9d90f8cac0e998ca426748ca08ee28b46ae338b313f378a59084f8a31c0758a2c30a988d988be887fc317873a781286b12f5d869920c38679d8ee862c0e7885618e778494356b84554d6183ace74f83a2a3aa8379858d8335bccb82912c5381825f16817a4a49813494a080761e008028538a7f4e6f717e64327c7e29b610
  | 8, 4 => 0xc57e8c6bc50d2899c4c3a943c4852277c3a8c66bc397ce49c24a4dcbc2054b3fc1d0a481c1b2fdc6c01f313fbe9151c1be47eddbbdbf2075bceb6dddbca76cc7bc99bf6dbba1d803bac7e909ba7e2584b9797ea2b91526ddb7f3667ab78bf1b0b6e81122b574d8fab521d7e2b4c678f3b3a73663b38bd90ab36f1e86b359fd8cb34f9867b2f97e81b2eae545b270e6dfb1b9b89cb1835a13b02a5e0aaf3dcd76af1e1cf4ae0204a9adeac070adb40031acf5c393ac857047aba938e9ab8d39dcab8343f3aaab0016a90a9eb1a8f285a3a7451c10a6ca2c42a69ea38aa6132c8fa3a5a005a2dc573ea22ad984a1227608a0580e3aa01ea3699fdffdca9e7fde83
  | 8, 5 => 0xe6b6c017e65117a9e5b3348ae548998ee5439b84e4fa4eb6e4ee52bee3e7eb29e3db6be9e231d891e1e9a166e1b418c1e19a597ce10fd8a6e02ff8c6dffc3c88dff6d8e6dfdc66f4dfb16006dfae7212df333469df3041e7deea97d0ded08536dd2676c2dba22175db9cc1d4da67937eda3bba91d92f797bd7e537bfd7db7475d7cb2525d7575791d64c5e49d4f48d21d49761c3d303e22ad2353266d22a196ad220727dd2093797d134612bd1300d07d051f780cf7e006acee4c0d7ce88a557cdfdc547cb9ed109cb510693cb4a5d35cb1b126ccb10881bcaa8a944c9a9074bc963e4c0c954b4f9c949d226c93813c2c8056c20c74fc98cc6160ec4c5c05a0a
  | 8, 6 => 0xff42f187fea82cddfe1aa226fd6648a9fcfd74c7fc9a46a4fc1715cdfbd7cab9fb615ed6fa7fc083fa46cffdfa3b72c5f9eda84ff81e769cf7a2ccccf7705476f6ba45b7f6968bb6f5d284e5f4e5aef1f4d26aa8f498f3c6f43262c4f2d80fa1f2301733f1551f9cf0af7675f06af465ee18f3a5eb6e52dfe9b49d18e98d012ee92179cde8975068e81538b7e6c9add1
  | 9, 0 => 0xf7e6f7f4f1b3c92fe2409462e0183b01ddcd7784d54d50f2cd3d5fe9c56e85b2b777c4cfb398956eb34acaf8aa83b7fa904481bd7be7163e4d8b8bdc4328eb013d421e4436c21e2331caa44b30be63352efa42272a92cbe429b903241b37b02519d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffc0f0c0ffc0f0c0ffc0f0c0ffc0f0c0aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000ffaaffaaffaaffaaffaaffaaffaaffaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffffff00ffffff000000000000000000
  | 0, 1 => 0xffaaffaa00000000ffaaffaa00000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccc00cc00cccccccccc00cc00ffff0000ffff0000ffaa0000ffaa0000ff00ff00ff00ff00ff00ff00ff00ff00ffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffff00ffffff00ffffff00ffffff00
  | 0, 2 => 0xff00ff0000ff00ffff00ff0000ff00ffffccffccff00ff00ffccffccff00ff00f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffffaaaaaaaaaaaaaaaa00000000ffffffff00000000ffffffffccccccccccccccccccccccccccccccccffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ff00f000ff00f000ff00f000ff00f000
  | 0, 3 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffffcc00000000ffffffcc00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaacccccccc00000000cccccccc0000000000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ff00ff0000000000f0c0f0c0f0c0f0c0f0c0f0c0c0c0c0c0ff00ff00ff00ff000000000000000000
  | 0, 4 => 0xffffffffff00ff00ffffffffff00ff00ffc0ffc000000000ffc0ffc000000000aaaaaaaaffffffffaaaaaaaaffffffffff00ff00ff00ff00ff000000ff00000000ff00ff00ff00ffff00ff00ff00ff00ffffffff00000000aaaaaaaa00000000ffccffccffccffccffccffccffccffcc0000000000000000ffffffffffffffff
  | 0, 5 => 0xffff0000ffff0000ffff0000ffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000005555555555555555f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0ffffffffffffffffff00ff00ff00ff00ffeeffeeffeeffeeaaaaaaaaaaaaaaaaffccffcc00000000ffccffcc0000000000000000ffffffffffffffff00000000
  | 0, 6 => 0xffaaffaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaffaaffaa0000000000000000cccccccccc88cc88cccccccccc88cc88ff00ff00ff00ff0000ff00ff00ff00ffffff0000ffff0000ffff000000000000ff00ff0000000000ff00ff0000000000ffffffccffffffcc0000000000000000ffffffff00000000ffaaffaa00000000
  | 0, 7 => 0xffffffff00000000000000000000000000ff00ffff00ff0000ff00ffff00ff00ffeaffea00000000ffeaffea0000000000550055005500550055005500550055f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0ffffffff0000000000000000ffffffffffffffffffffffffffaaffaaffaaffaafffff0f0fffff0f0fffff0f0fffff0f0
  | 0, 8 => 0xffccffccffccffcc000000000000000033333333333333333333333333333333cccccccccccccccccccccccc00000000003300330033003300330033003300330000000000000000005500550055005500550055ffffffff00550055ffffffffffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 9 => 0xaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafaaaaaaaaaaaaaaaaaccccccccffffffffccccccccffffffffffffffffffffffffcccccccccccccccc
  | 0, 10 => 0xffffffaaffffffaaaaaaaaaaaaaaaaaaf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3ffccffccffffffffffccffccffffffffff00ff00ff00ff00aa00aa00aa00aa00ffccfcccffccfcccffccfcccffccfcccc0c0c0c0ffffffffc0c0c0c0ffffffffffffffccffffffccccccccccccccccccccccccccccccccccccccccccffffffff
  | 0, 11 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccffffffffaaaaaaaaffaaffaaaaaaaaaa0f0f0f0f0f0f0f0f0f0f0f0f0000000000000f0f00000f0f00000f0f00000f0fffccffccccccccccffccffcccccccccc00cc00cc00cc00cc00cc00cc00cc00cc
  | 0, 12 => 0xffffffffffffffffffff0000ffff0000ffffffffffffffffffaaffaa00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffccffccffccffccccccccccccccccccffaaffaaffffffffffaaffaaffffffffffccffccff00ff00cccccccc00000000ff00ff00ff00ff00ff55ff55ff55ff5500000000ffffffffffffffffffffffff
  | 0, 13 => 0xff00ff00ff00ff000000ff000000ff000000ff000000ffccccccccffccffccccccccccffccffccffff00ffffff00ffffff00ffffff00ffffaaffaaeeaaeeaaffaaffaaeeaaeeaafffffffffffffffff0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000000000ff000000ffffffffffffffffff
  | 0, 14 => 0xffaaffaaffaaffaaffaaffaaaaaaaaaa00550055005500555555555555555555ffaafaaaffaafaaaffaafaaaffaafaaaffffffffeeeeeeeeaaaaaaaaaaaaaaaa00ff00ff00ff00ff00aa00aa00aa00aafffffffffafafafaaaaaaaaaaaaaaaaaffffff00ffff0000ffff0000ffff0000ffffffccffffffccffffffccffffffcc
  | 0, 15 => 0xf0fff0fff0fff0fff0fff0fff0fff0ff00000000ffffffff55555555ffffffffccccccccccffccffccccccccccffccffcccccccccccc0000cccccccccccc0000cccccfcfcccccfcfcccccfcfcccccfcfccccccccccccccccffccffccffccffccffccffcccccccccccccccccccccccccc00ff00ff0fff0fff00ff00ff0fff0fff
  | 1, 0 => 0xaaaaafafaaaaafafaaaaafafaaaaafafffffffaaffffffaa000000000000000000ff00ffffffffff00ff00ffffffffffff00ff00ff00f000ff00ff00ff00f000fffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaa0033003300ff00ff0033003300ff00ff00000000555555555555555555555555
  | 1, 1 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cffaaffaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffccffccffffffffffccffccffccffccffccffccffccffcc00000000ffffffffffff0000aaaaaaaaaaaa0000ffaaffaa00000000aaaaaaaa0000000033333333000000003333333300000000aaaaaaaabbbbbbbbaaaaaaaabbbbbbbb
  | 1, 2 => 0x330033ffffffff00330033ffffffffffccffccffccffccffccffccccccccccffffffffffffffffffccffccffccffccaaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffffffffffffffffaaaaaaaaffffffffffaaffaaffaa0000ffaaffaaffaa0000ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xffaaffaaffaaffaaffffff0000000000ffffff0000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff00330033333333330033003333333333ff00ff00f000f000ff00ff00f000f00000ff00ff00ff00ff00ff00ffffffffffffccffccffccffccffccccccffccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff
  | 1, 4 => 0xffffffffffaaffaaffffffffffaaffaa00ff00ff00ff00ffffffffffffffffffff00ff00ff00ff00f000f000f000f00000330033003300333333333333333333ffffffffffffffffffffffffaaaaaaaaffccffccfcccfcccffccffccfcccfcccffaaffaaffaaffaafaaafaaafaaafaaaffffffffffffffff000000ff000000ff
  | 1, 5 => 0xffffffffffaaffaaffaaffaaffaaffaaffaaffaaffaaffaaeeaaeeaaeeaaeeaaffccf0c0ffccf0c0ffccf0c0ffccf0c0ffff0000ffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00aa00aa00ffffffffff00ff00aaaaaaaaaa00aa00ffffffffccccccccaaaaaaaa888888880f0f0f0f0f000f000f0f0f0f0f000f00
  | 1, 6 => 0xffffffffffff0000ffffffffffff0000ffccffcc00000000cccccccc000000003333333333003300333333333300330000000000000000005555555500000000fffffffff0f0f0f0aaaaaaaaa0a0a0a0ffccffccffccccccffccffccffcccccccccccccc00000000ccccccccccccccccffccffccf0c0f0c0ffccffccf0c0f0c0
  | 1, 7 => 0xffeeffee00000000ffeeffee00000000cccccccccfcfcfcfcccccccccfcfcfcfff00ff00ff00ff00cc00cc00cc00cc00ffc0ffc0c0c0c0c0ffc0ffc0c0c0c0c0ffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f000330033000000000033003300000000ff00ff00ff00ff00ff00ff00cc00cc00
  | 1, 8 => 0xff00ff00ff00ff0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffffffaaffaaaaaaaaaaffaaffaaffaaffaaffaaaaaaffaaaaaaffccffccffccffcceecceecceecceeccffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffccffccffccffccf0c0f0c0f0c0f0c0
  | 1, 9 => 0x550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff
  | 1, 10 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffffaaaaaaaaaaaaaaaaffccffccffccffccfcccfcccfcccfcccffffffffff00ff00ffffffff00000000ff00ff00ff00ff00ff00ff00ffffffffcccccccccccccccc00cc00cc00cc00ccfffafffa00000000fffafffa00000000
  | 1, 11 => 0xffffffffff00ff00ffaaffaaff00ff00ccccccccccccffffccccccccccccfffffff0fff0f0f0f0f0f0f0f0f0f0f0f0f0ffffff00ffffff00aaaaaa00aaaaaa00f0f0f0f0f0f0f0f0f0f0f0f0ffffffff00550055555555550055005555555555ffffffffffffffff0055005500550055ffeaffeaffeaffeaffeaffeaffeaffea
  | 1, 12 => 0xffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffffffffaaaaaaaaaaaaaaaaaaaaff00ff00cc00cc00ff00ff00cc00cc00ff33ff33ff00ff00ff33ff33ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffff000000000000000000ffffffffffff00000000000000000000
  | 1, 13 => 0xff00ff00ff00ff00ff00ff00000000cccccccc00cc00cccccccccc00cc00ccffaaffaaffaaffaaffaa0000ffaa00000000000000ff00ff0000000000ff00fffffff0f0fffff0f0aaaaa0a0aaaaa0a0fff0fff0fff0fff0fff0fff0fff0fff0aaaaaaaaaaaaaaaaaaaaaaaaffffffff33333333333333333333333300000000
  | 1, 14 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a0cccfcccfcccfcccfcccfcccfcccfcccfff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000ffaaffaaffaaaaaaffaaffaaffaaaaaa0000ffff0000ffff0000ffff00000000ffc0ffc0ffc0ffc0c0c0c0c0c0c0c0c0
  | 1, 15 => 0xffffffff00000000003f003f003f003f003f003f003f003faaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff00000000ff00ff0000000000ff00ff00ffaaffaacc88cc88ffaaffaacc88cc88ffccffccffcc0000ffccffccffcc0000ff00ff00ff0fff0fff00ff00ff0fff0f
  | 2, 0 => 0xffffffffcccccccccccccccccccccccc000f000f000f000f000f000f000f000f000000000f0f0f0f000000000f0f0f0fccccccccccccccccffffffffffffffff00000000000000000000ffff0000ffffffffffff00000000ff00ff0000000000ffffffffccccccccffffffffccccccccffffffff00000000ffffffffffffffff
  | 2, 1 => 0xffffff00ffff0000ffffff00ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0fffafffafffafffafffafffafffafffa00000000000000000f0f0f0f0f0f0f0fffffccccffffccccffffccccffffccccffff0000ffff0000ffffffffffffffff00000000333333330000000033333333f0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 2 => 0x3333333333333333ffffffffff00ff000000000000000000ccffccffccffccffccffccffccffccfffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00000000000000ffff000000000000fffffffffffff0f0f0f0fffffffff0f0f0f0fffffffffff0fff0fffffffffff0fff0
  | 2, 3 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffccccffffffaaffffffaaffffffaaffffffaaffffffff00000000cccccccc00000000fff0fff000000000fff0fff000000000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffcccc
  | 2, 4 => 0xffffffff00000000ffff000000000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0fffffffff0f0f0f0fffffffffffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ffffffffffffff00ffffffffffffff00ffffff00ffffff00ffff0000ffff0000fffff0f000000000fffff0f000000000
  | 2, 5 => 0xff00ff00000000000000000000000000fffcfffcfffcfffcfffcfffcfffcfffcffffffffffff0000ffff0000ffff0000fffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0ffff0000ffffffffffff0000ffffffff
  | 2, 6 => 0xfffffffffffffffffafafafafafafafaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffffffffcccccccc0000000000000000ffffffffffffffffffffaaaaffffaaaaff00ff00ff000000ff00ff00ff000000ffffffffffffffffeeeeeeeeeeeeeeee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x2030160102a810100a0481540808038180aa040180802005
  | 6, 0, 0 => 0x200c16010f81583c03058040c0560200c16010e815810030783838056020301c120d8158080301004360560200c34190301580803010040a1860185c1c1203015808080180802056018581e0b070158060f05854240560182c0214098158080805038240560200c2210030158060f058381a056
  | 6, 0, 1 => 0x200c0e0b03015808030580454056018a4160e11015808030782c020561400c160e09019840030782c1c1c61380c4c0e030158060b00894260560200c4801030158080311838240660200c16011101580803108081c0060183c1c1c0d81584004018040c1b610010180b07049840040180816016
  | 6, 0, 2 => 0x180816010981581e0b070705e05602084180b0701584004058040c2f6020202009030158080300850360560200c160112815808030502c12056020040c1b17815806300583838056020081601178158080c058485c0560200c1601168158060f058b0240560200c560103061806290782c1c056
  | 6, 0, 3 => 0x2020701103015808031b82c020560200c1601030018080c15838241860200c3401030158080c0583824366198a4160e030158060f058386a0561000c16010304d80803070480c346020cc16010301584e03190040c05610010060b00851806010306c260560200c1601030c58180b0704826056
  | 6, 0, 4 => 0x1601030bc260560200c220e030018060b07070840562080c1601030fd8660b200480c3f60202c0214178158060e090187c056018f4220b070158080305804780560182c7606098158060b070480c3a60200c720b00815808081c00812056
  | 7, 0, 0 => 0x10100307048780570000c040b071242605700010060b090b45c057000100637058388c05700010060b071200c47700010060b070188c007000800803058381214700010062b090185c18700010060205838240070000c1c090306c2605700010060e228183605700010160e031105e05700010060b0704886057000800803058383814700104660b070480c3f70000c1c1c0306c26057
  | 7, 0, 1 => 0xc160e0913c2605700010040b090b85e0570009c0632070240c05700010060b070189c05700010060b070489a0570000c1c490306c2605700010060b070489805700010560e090185e18700010063707048360570200c1e0b070480a18800080080305900240670009c0632070700c05700010060e09018360070000c1e0b070482605700010064b058382405700010060b0704894057
  | 7, 0, 2 => 0x10520b070185e05700010060b090945c05700010060b07048ae057000101038058240c057000100621059580c0570000caa0b07018260570001024061706c5e057000100639058388c05700010063907048a8057000100653058380c05700010060b071480c05700010060b071440c00700010060b071400c057000100629058185c05700010060b070508805700010160e090b45e057
  | 7, 0, 3 => 0x1006120a0b8360570001006591b82c1c05700080060b070700c13700010160e090945e05700010060b09018b605700010060b04818b40570001006590102c1c0570008008030d0382406700010060b071187805700010062b070483e187000100639070483605700010062b070482818700010420b008185e0570001006020706cb0057000100621058385405700104060b200480c3f7
  | 7, 0, 4 => 0x100616190380c057001808203058382406700010060e0917c360570001006320a8480c05700010060b070480c5e700010060e2e81836057000100621058042805700010065c05838240570009c0632070340c0570001006290583828057000100659070183605700010160e0a1185e05700080060b070240c13700078060b070480c05700010060b0081826057000800803058388a067
  | 7, 0, 5 => 0x80080b090185c2f7020e0060f058382405800010060b328240c05700010060b320185c057000100621058385a0570000cc60b07048260570001006210102c5c05700010060b071880c05700104060b071140c3f7000100621158380c1870000c160e031102605700080060b071240c1370008008031b82c1c12700104061a070480c3f70001006610583824057000101c120a06c5e057
  | 7, 0, 6 => 0x10ce03058040c05700010061a070240c05700104060e09018363f70000c160e090b4260570000c040b090b82605700010160e320185e05700010061a070700c0570008008031c82c1c127000104202058385e0570000c560e09018261870009c06320a8480c05700104060b070188c3f7000100621030b83605700104060205838243f700010060b190040c0570001006660583824057
  | 7, 0, 7 => 0x10060b071b40c05700010060b070700c0070000c520b070182605700010d80301038240570008008032c82c1c0670002c1c06230bc2605700010066b058382405700008160e090bc26057000100621058384a05700080080305838243c700080080305848282e700010060b350480c6970000c24061706c26057001a00803058382406700010420e0306c5e0570008008030701836587
  | 7, 0, 8 => 0x9c0632090185c05700010060b07048e4057000100637058381205700080080b07048282f70003824060d8bc2605700010060b071903e05700010e20b070480c05700000080b008185e05600010e003058040c05700010060b070240c00700010060b0719028057000100637058383805700010060e09018de1870200c520b070180a18800010060207048dc0570000c420b0081826057
  | 7, 0, 9 => 0x80305804280560000c160e0316026057000100639058383805700010060b07048ec05700010060b008180a3f70009c640e090185e05700010060b2b0188805700010060b080240c057000100675058382405700010060205838920570000c160e0a1182605700010660b090185c05700010060b07048e805700010060b008180a47700010060e0906ce60570001006210705036057
  | 7, 0, 10 => 0x101003010382400700010060b070488405700010060b070247805700080060b090185c1370009c0632070482805700010060b071e40c057000100655058380c057000800821058380c2f700010060b070707805700010060e09018f0057000100677058382405700010060b070489e057000100639058381205700010060e24818360570000c1c120a06c260570008008031082c0c2e7
  | 7, 0, 11 => 0xc420e0306c26057000100621058380c31700010060b2b0480c05700010060b071f40c0570000c160e3e0182605700080160e090185e13700010160e048505e05700010182b058382405700010060b071ec0c0570000c160e320182605700010060e06818360570000c420205838260570009c060f058382405700010160e0e0505e05700010067a058380c057000101003010388c057
  | 7, 0, 12 => 0x80060b07048281370009c0621190380c0570001006160102c1c05700000060b00818260560001006020585424057000100684070480c057000101640090185e0570020c060b070480c057000100682058382405700010060b070190205700010060b070490005700010060b070485405700010067f048183605700010060b07048fc0570008008031082c1c147000101003058040c057
  | 7, 0, 13 => 0x10060207118360570009c0803058040c05700010060b200482805700010060b070490e05700010060205838248670001006160701836057000100663058382405700104060b070240c3f70009c060e090190a057000106621058380c05700010061a090185c05700010060b0701888057000100615090183605700104060b070700c3f7000800803058389206700010060b008180a187
  | 7, 0, 14 => 0x10060b07048ae0070000c1649030b826057000800808018081c1270002c1c09030bc26057000100637058485c05700010060b0081836057000800803058381a06700010060b090185c007000cc160e09018260570002c1c1c030bc2605700010060e032243605700010060b070491605700010340e090185e05700010060b0704914057000100602058391205700010060b0704910057
  | 7, 0, 15 => 0x100691058382405700010060e0907436057000100639058485c0570000c160e04850260570000c160e0e0502605700010060b07049200570002c1c49030bc2605700010060b070748c057000106e0b070485e05700010061a0704828057000100621058191e057000100629058380c05700010060b070491c057002340803058040c057000800621058380c13700010068c058380c057
  | 7, 1, 0 => 0x100695058380c47700010060e0907c3605700010060b07049280570009c0629058380c057000100659058185c05700010060b090b8780570000c160e09019263f70000c160e24850260570000c160e092482605700010720b070485e0570008008030102c1c46700010060b0707c8c0570000c164009018260570008008030b02c1c06700010060b07048280070008008030585424067
  | 7, 1, 1 => 0x10b20b070185e057000100699058380c05700010160e090f05e05700010100301038120570001016120a0b85e057000101003088380c0570001006210d0380c05700010060b0704930057000800803058380c897000800803070188c1b700010062b071900c187000101003010383805700010060b070192e057000100696058380c05700080080301038241b7000101c060d9605e057
  | 7, 1, 2 => 0x1070030102c1205700010100307838240570001006211b82c1c05700010060e09088360570001070030882c0c05700010060b071900c05700010060b4e8480c057002340629058380c057000100621058380c00700010060e0a06cb0057000100611070180a18700010060b07019380570000c340e090182605700010060b070888c0570001006024d8382405700010060e0901934057
  | 7, 1, 3 => 0x1006a24d8380c0570000c6e0b070482605700010060b508382405700010420b030b85e0570001006110102c1c0570000c160e090182600700010060b070480ca07000107003048183605700104060b090185c3f700010069f05838240570009c0803088380c0570001006210701836057000100659058382805700080080305838241d700278060b070700c0570000c160e2281826057
  | 7, 1, 4 => 0xc1c121286c260570002c2406170bc260570001006770d03824057002980803158382406700104060b070483a3f7000100602070243605700080080305838241f70000c160e129182605700104160e090185e3f7000100602072942405700010061107018360570001006211c82c1c05700010060b070480c31700010060b07019480570028c060b07048440570001006020707036057
  | 7, 1, 5 => 0x1006ab070482805700010060b070703a05700010060b070495405700010420b070505e0570008008034d8382406700010060b07049520570000c1c060d9602605700104060b07048283f700010060f070483605700010060b090195005700010060b00818880570000c720b0704826057000100621058387805700010060f058388c057000100621058505c0570029c060f0583824057
  | 7, 1, 6 => 0x10160e248185e0570001006b2058380c0570002c1c120a0bc2605700080080305839620670008008380182c120670001006b0058380c0570001006af058382405700010060b072b8240570000cb20b07018260570001006ad058380c05700010060b070243a05700011580b070480c0570000c160e090f02605700010060b248185c0570000c16120a0b8260570008008030583824227
  | 7, 1, 7 => 0x80060b070484a1370001006b8070480c057000800803070700c1b7000101003010485c057001040621058380c3f7000100629058040c057002dc0803058040c05700010060b072d80c0570008008030102c1c09700010060b070196a0570008008030882c1c06700010060b070243e0570008008030102c1c1c700010060b070496805700010060b070703e05700010060b0704966057
  | 7, 1, 8 => 0x10060b072f80c057000100621072f40c0570001006bc058380c05700010060b070244405700084160e030bc260570008008030782c1c12700010060b07070440570001006020583888057002ec060b070480c05700010060e090197405700010060b071242805700010060b0704924057000800803070240c1b70000c420b030b82605700010062b070480c00700010060b0701972057
  | 7, 1, 9 => 0x102c0b070185e057000100602090b83605700010060b0730c280570000c420b0705026057000101615090185e0570008008033d02c1c0670000c160e0901984c1700010060b070b48c05700010061a070480c05700010060b073000c0570000d7e02058382405700010062b070188c187000100602158382418700010060a058382405700010060e0306c8805700104060b0704844057
  | 7, 1, 10 => 0xc160e2481826057000101c062306c5e0570008008034102c1c12700010040e0906c5e05700010063915838241870000c160e048942605700010060b63048280570001006210102c020570001006290102c1c057000100639058382436700010040b071185e0570000c160e0e094260570001006c50583824057000800803058040c05700010060e090b4360570001006c40583824057
  | 7, 1, 11 => 0x100695058040c0570000c160e2489426057000101010070480c057000100616058382805700010060f05838120570001006960d0380c05700010060b070948c0570001006cb070480c05700010060b070480cca700010060b073240c057000100621008183605700010060b0a8482805700010060f0583838057000100629070183605700010060e0901990c7700010160e032245e057
  | 7, 1, 12 => 0x20060207048260570001006d2070480c0570000c160e068182605700010060b070511205700010060e0a1183605700010060e0306da20570000da0020583824057000800803058380c44700010060b071440c05700010060b090745c05700010060e0909436057000100602058b02405700010060b070499e05700338080366838240670000c160e6601826057000101003108081c057
  | 7, 1, 13 => 0x10060205838c8057000800803090185c1b700010660b200480c05700010064b4d8382405700010060b07048be057000100659058380c05700010060b07049ae0570008008030102c242e70001006d6058382405700010060b0907c5c0570000c160e093542605700010060b6a0380c0570034c0632070480c05700010160e090745e057000100621010380a1870001006a2058380c057
  | 7, 1, 14 => 0x100632070480c00700010060b07049b80570000c2c0b070182605700010060e320183605700010060b6d8480c05700010062101038360570008008031082c020670000c161509018260570008008031482c1c06700010060b07049b405700010060b07049b205700080080b070188c2f700080080205838242f70001006d80882c1c057001040803058040c05700010160e0907c5e057
  | 7, 1, 15 => 0x10060b070480ce1700104060b070480ce070000c1c062306c2605700011360e090185e0570001006df05838240570000c040e0906c260570000008030102c02056000100626058380c05700010060b073780c057000800803058382425700010060b6e8480c0570000c040b071182605700010060e3e01836057000100630058382405700010060b090885c05700080080e09018362f7
  | 7, 2, 0 => 0x9c06021903824057000100621720380c057000100621058383a05700010062b070240c1870000c160e290182605700010060b070705a05700080080307048281b70001006e3058380c057000800803058380c58700000080300818360560001006e2070480c18700010062b070700c18700010661a070480c05700010160e090885e0570000c160e03224260570008008030583828467
  | 7, 2, 1 => 0x100621058383e0570000c160e090742605700010040b070245e05700010220b070185e05700010060b07049d2057000780621058380c05700010040b070705e0570000c1612128b82605700010069b070482805700010060b07019d00570009c0637190382405700011ce0305838240670001006e6070480c05700010060b07049ca0570009c0632070188c05700010060b070245a057
  | 7, 2, 2 => 0x10061a200480c05700080080305838f80670000c640e09019d805700010060b070704a057000101c090306c5e05700010060b07049d605700080080305838c80670002c1c12128bc2605700010700305824280570001006ea080480c05700080080310808160e700010060f058485c057001040629058380c05700010060b07048e605700010660e0901836057000101c1c0306c5e057
  | 7, 2, 3 => 0x10160e09019e205700010060e0e0503605700010060b073c00c05700010060e09019de05700010060e770183605700080060b070188c13700080060205838241370000c160e0907c2605700010060b071240c057000101e0b070485e05700010061105838280570008008034f82c1c12700010720c05838240570001006ed0583824057000800803108380c1b700010060b070244a057
  | 7, 2, 4 => 0xd360e0901826057000100640090183605700010060b073d80c05700000060f05838380560001006f5070480c057003d0060e09019e605700010060b073300c057000100602059002405700080060e09018361370001006f2058382405700010060e04850360570009c0659190380c0570000040040182c0206600010060b071244a05700010062105838440570001006214d8380c057
  | 7, 2, 5 => 0xdf80e09019f60570001006fa0583824057000800833058382406700080080b070700c2f700010060b3f8240c05700010060b07049aa05700010061a071140c0570000c040f05838380570001010031b838240570001006f9058380c05700010062b058040c0570001006f8070480c057000804e0319038240670001006f705838240570000c160e0908826057000100621120380c057
  | 7, 2, 6 => 0x1010031c838240570000c040b07024260570000c220b0701826057004040629058380c05700401fe0305838240670000c160e36818260570000c040b070702605700010060b030b88805700010061a070188c05700010060b07019fc05700010103801038240570001006020d038240570000c420b070942605700080080b070240c2f700010060b07049fa057000e0060b0481826057
  | 7, 2, 7 => 0x1006210782c1c057
  | 8, 0, 0 => 0x10010060b070240c05810010060b070700c0580182c1c120306c260580200c160e09019e60580200c1702070480c058468100621058380c05800010060b070191205700010060e03118360570001006020704836057020e0060b07048280581380c160e09018260580200c420b0701836058000100602058388c0570200c160e248480c058000100616058380c0570200c160e0901984058
  | 8, 0, 1 => 0x1c00c160e09018260580200c167f070480c05880810060e09018360580200c160e090180ae0802020062b070480c0580200c160e090180a4780200c160e0901a0a0588081006020583824058101040803058382406800010060b070483a057020e00621058380c058021c0060b070480c05882010060b070480c0581380c1632070480c0580200c160e0901a0605801884160e0901826058
  | 8, 0, 2 => 0x20810060b070700c05810011fe03058382406800010069b070480c0570200c560b070188c0580200c042b05838240585b810060b090185c0580200c160e090199005884010060b070480c058000800803070480c1b70200c160e838480c0580200c16cd070480c0580200c560e090180a1880200c160e0901a0c058000800803058380c4670008008030102c1c12700010060b070483e057
  | 8, 0, 3 => 0x242c060e090183605802020700b070480c0580200c161a070480c058000100611058380c0570200c722b05838240580001006020583838057104040803058382406880010060b070480c0580242c060205838240580200c720b0704828058000107003058240c05785080080305838240680200c160e0901a120580200c560e090183605820810060b070240c05800010060b0704844057
  | 8, 0, 4 => 0x10010062b05838240680200c160e090180ac7810010160e090185e0580243c060b070480c05800010060f05838240570200e1c0b070480c0580200e1a02058382405810010060b090185c0580200c160e09018b40580200c160e0901a1805800010060e04818360570000c160e090942605700010060e0e018360575b810060b07048280580200c420b07018880580001006020583812057
  | 8, 0, 5 => 0x10010060b07048280580200c160e0306cb00580200c040b07048260580200c160e0901a240581001216030583824068020200632070480c05888810060e09018360580200c1665070480c05846810060b070480c0580200c4229058380c0585b8100621058380c0580200c160e090192605888810060205838240580200c040f058382405888010060b070480c05851810060b0704828058
  | 8, 0, 6 => 0x10060b070188805720810060b090185c0580200c1d150901836058138100632070480c0580200c16e2070480c0580200c560b070700c0588a010060b070480c05889810060b070480c0580200c640e090180a18800080080305838120670200c1c120306c2605800080080305838380675b80c160e090182605867010060b070480c0580200c160e320180a1880200c160e0311826058
  | 8, 0, 7 => 0x100602058485c057020e006ea058480c05810444080305838240680200c1610070480c05800010062b070480c1870219c060b070188c0580219c060205838240580200c640e090183605820810160e090185e058020e0060b350480c0580200c160e090180b1680200c6e0b1903824058100100621058380c0580200c1632070188c0580200c040b19038240580200c560b070240c058
  | 8, 0, 8 => 0x10160e031185e0570200c160e8c8480c05800010040b070485e0570200dd402058382405810010060b070480c1388c010060b070480c05830010060b070480c058000100612030b8360570200d2a21058380c0580200c040b35038240580219c060e090183605853010060b070480c0581000c160e09018260580200c160e0901a2e0580200c1c120306de605800010060b070485a057
  | 8, 0, 9 => 0x10060b070508c0570200c040b070480a3680200c160e031180a3f80200c040b070480a3f800010060b070484a0570200cb20b190380c0580200c160e09018dc0580182c1c120304c0ac180200c160e092f40c058000101c120306c5e0570200dd40e0901836058021b0060b070480c058000100621058040c057000100629058380c0570200cd40e090183605820810060b0704828058
  | 8, 0, 10 => 0x2080c160e09018260580200c1c1203320360580200c160e090180a0080200c160e0481826058000800803058480c2e70200c160e0e0182605810010ce03058382406880810160e090185e058208100621058380c0580200e340b070480c05800010060e090503605710010060b190382406869810060b070480c0580200c1c120306c0a3f80200cfe0e09018360580200c160e0901888058
  | 8, 0, 11 => 0x200c560b090185c058000100621070183605780810060b07048280580200c160e24818260580200c520b070480c05800080080b070480c2f71001006ea05838240680247006020583824058820800803058382406802020060b070188c05802020060b070480c00800010060b071900c05702020060205838240580001006210102c1c0570200c160e0946c0c05810010060b3503824068
  | 8, 0, 12 => 0x200c1c120306c0a18800080080305838241470000c1c120306c26057000000803058040c0560200c1632070240c058020ac160e090185e05810010060b070480c3f80200c1c4809018360580200c160e031180a1880200c1632070700c0580200c040b070480a1880000c160e03118260570000c040b070482605701bf0160e09018260580200c040b071202405802020060e0901836058
  | 8, 0, 13 => 0x200c160e03118360580200c040b07048360580200c560b070482805802480060b070480c058808100621058380c0580009c0632070480c05713810060e090183605884080080305838240680200e3e0205838240580219c060b070240c05810010060b66838240680200e3c0b070480c0580219c060b070700c05802474060b070480c05813810060b070188c0581381006020583824058
  | 8, 0, 14 => 0x200c160e0e0180a3f87a010060b070480c0580200c160e09050440580242c060b07048280585b810060b071f00c05810010100305838240680200c160e320480c0580008008031082c1c0670200c420205838240588080c160e09018260580200c1c120306c0ac7802484060b070480c05800010160e048185e0570200c160e09019d80580242c060b071200c05800010160e0e0185e057
  | 8, 0, 15 => 0x20810060b070480c3f8020e00602058382405810010060b070480c1880200c422b058380c0580200c16e4070480c05800080060b070480c1370200d2a0b070480c05800010060b07024280570200c160e090180ac182080c160e090180a3f810010060b07120240680200c160e048180a3f800010060b0707028057800800803058382406891010060b070480c0580200c420e0901836058
  | 8, 1, 0 => 0x200c169b070480c0588580c160e090182605888810060b070482805802020060b070240c0580182e4a0e090182605802020060b070700c05810010060b070480c1b80202c1c12030bc260580242c0621058380c05802490060b070480c058018ac160e0901826058020e0060e09018360580200c1612030b8260581009c0803058382406888810160e090185e0580200c160e090180b238
  | 8, 1, 1 => 0x10060b070480c00713810060b070700c0580219c060b090185c0580200df80b070480c05867080080305838240680200e4e0b070480c0580200c160e048180a1880200c160e09050260580000c160e04818260570200c160e0e0180a1880200c1726070480c0580200c1632090185c0580000c160e0e0182605710010062105838240680200c160e09018de05800010061a070480c057
  | 8, 1, 2 => 0x200c163207048280580200c160e04818360580200c160e528480c058000101612030b85e0570200c160e0e01836058021b0060e0901836058024a4060b070480c058888100621058380c05810010700305838240680000c160e248182605713810060b070240c05800010063705838240579400c160e090182605888810069b070480c0580202c640e090185e0580200c1624070480c058
  | 8, 1, 3 => 0x13810060b070340c0580200c7202058382405895010060b070480c05800010060b070487805700010060b090505c0570182c1c120304df60580200c1612030b80a3f885010060b070480c0580219c060b070482805800010060e0306cb0057023a8160e090185e0588880c160e090182605800010063905838240570200c420b07018260580202cd40e090185e058023fc060b070480c058
  | 8, 1, 4 => 0x182c1c1203308260585b810060b070188c0585b810060205838240580200c040b07048780580200c420b190380c0580200c160e090505a0580200e580b070480c0580200c160e090740a3f800010160e090505e05753810060205838240580200dd40b07048280580200c160e090180b2b80202c1c12030bc0a3f802278060b070480c0580200c166a0704828058000100659058380c057
  | 8, 1, 5 => 0x200dd421058380c0583380c160e090182605800104060b070480c3f720810660b070480c0580200c420b350380c05802020060b090185c0580200e5c21058380c058000100621058185c0570182c640e090182605813810060b0a8480c058024b4060b070480c0580200c160e090500a3f80219c0621058380c0585b810060e09018360580182c1c4909018260580200c160e090190a058
  | 8, 1, 6 => 0x202c1c12030bc0a1880200c160e090180b2f80200c420b070180a3f8100100602058382405813810060b090185c0580200cb20b070480c0580002c1c12030bc2605701ba8160e09018260580202c1c48090185e0580200c420b070180a4780182cd40e09018260580200c1725070480c0580200c1612030b80a1880000c1612030b82605700010420b070185e057021c00621058380c058
  | 8, 1, 7 => 0x182c1c120304c0a3f80200c160e24048280580200c1612030b8360580200c160e090180a698102dc0803058382406820810060b200480c05813810160e090185e0580200c160e090180b33810010060e0901836058024c8060b070482805802020060b07048280580200c1731070480c0580200c160e980482805800010062105838280570200c560b070480c18810010060b070188c058
  | 8, 1, 8 => 0x200c420b071200c0580200c160e090503605800010100301038240579a010060b070480c05820810061a070480c05802084160e090185e0580200c160e09050a8058020200621058380c05813810060b07048280580202c1c120306c5e0580200c160e0907c0a1887a010060e09018360580200c160e090500a18800010060b071240c0570000c160e0905026057024a0060b070480c058
  | 8, 1, 9 => 0x9b010060b070480c058138100621058380c0580200c160e09094260580182c1c4809018260585b904060b070480c0580200c420b07048280585b810060b070240c05820810060b070188c05820810060205838240585b810060b070700c0580200c420b070180a1880400c160e09018260580200c160e09019f60580000c420b0701826057024d4060b070480c05820810060b071140c058
  | 8, 1, 10 => 0x200c160e8a8480c0580182c1c120304c0a18820810060e09018360580200c17370704828058
  | 9, 0, 0 => 0x200c420b070480c0580200c160e090183605813810060b070480c0580200c160e090180a1880000c160e09018260570200c160e240480c05802020060b070480c058000100621058380c05700010060b07048280570200c160e090180a3f800010160e090185e0570200dd40b070480c0580200c166a070480c05800010060b090185c0570219c060b070480c0580200c1632070480c058
  | 9, 0, 1 => 0x200c160e090182605888810060b070480c05800010060b070240c05700010060b070700c0570242c060b070480c0580200c560b070480c058000800803058382406780810060b070480c05800010060e090183605700010060b070188c057000100602058382405720810060b070480c05810010060b070480c0585b810060b070480c058020e0060b070480c058
  | 10, 0, 0 => 0x10060b070480c057
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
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
  | 0, 0 => 0xfc0000000003ffffc01fff1c671c71940038e39b99999b6ccbffffffffff000000000000000001fffe0000007fffffff800000000000000000003ff800003ffffffe0071c67fff194003fff9bffff9b6ff80000003f0000000000ff00f007fe0001ffe000000000000000000000
  | 0, 1 => 0xe38c0000000007fff340000000007e000007fe1e00003e1fe01fc0ffc0fc3f000000f1f800ef0f00007800000000000000000007fffe6d8000000fff0000007ff803fffc001fe7000000718000000381ffff9b6ff80000003f0000000000f000f007860001ffe0007fffff007ffffffffc
  | 0, 2 => 0xfffc007ff8000003ffe0181f87ff80001e3ffc1dfffe000ff3f000000000f00001f0ff000007f9ffffffffff800e38e6e66666db320000ffffffc00000003fffffffff81f87e07e181e3f001de1e1e38f0c0003ffff00001ffe00fffff007fe0000000000000000007fff8003fc
  | 0, 3 => 0xe38cfffe3280071c737333336d9901f80000001fffffc1c0000000003ffff8e38ca001c71cdcccccdb66407e0000000078fc0070000000000ffff000ffffff8007fc0003ffe0180007ff8000003ffc0000000000000000003f0000000000f000f007860001ffe000000000000000000000
  | 0, 4 => 0xfffffff0003fffffffffffc001fe00000000000003ffc0000000000038e33ffffff001c71cdfffffffffe0001ffe000000000007fff800000ffff000fffc007ff803fffc001fe7fff80000000038e39a00000000000fc3ffff0c0f1ffe0efffff1c7fe00000000007fffffffffffffffff
  | 0, 5 => 0xffffffffffc007ffffc0000001ff81fffff801e1ffffc1e01fe03f0000000000000ffe38e32333332499bf800001c60780000f87f806603feffffffffffc007ff803fffc001fe71fe7ffff9c0038e39b99999b6cc80fc00000000f1ffe0e00000000000001ffffffffffffff8000000000
  | 0, 6 => 0xe38ce38e328007fff37333336d9971c67fff1940000000000000000000fc3f038080f1f800ef0f0c187840001ffe0007ff000ff80007ffc0300000000003ff80000000000000000000000000003ffc0000000000000fc3ffff0c000000000000000001fffe000000000fffe68000000000
  | 0, 7 => 0xffff0000000000000000000000007ffffff8001ffc003fffffe000ff38e30000000001fffcd000000000038e600039afff0001900001924010000000ffc000000003fc03f81ffffff800000000000001ffffffffffffffffffff001fffcdffffcdb7fdf800001ff87ff000f87fffffffff
  | 0, 8 => 0x3f0ffffc30000000000000000007e0781f81e7e1c0ffe21e1e1c70f00fc3f03f0c0f1f800e0000000001f81e000079f87000f88000071c0000000000003ff8000c80000c92008e39fffffffffc00065ffffffffffffffffffffffffffff0000000001f800001ff8780000f80000000000
  | 0, 9 => 0xe38cfffe3280071c737ffff36dff7e078000001e1c0ffe21e1e1c7003fe33fffffa001c71cdcccccdb665c719fffc67800e38e6e67fe6ff32e38ce38e328007fff37ff3336dff7fc671c7ff40038e39b99999b6cc80fc3ffffff0f1f800effffffffffffffffffff878fc007787878e3c3
  | 0, 10 => 0xe38cfffe3280071c737333336d997e078007fe7e1c003e3fe01fc7ffc0fc3ffffff0f1ffe0efffffffffe0001ffe000000e3800666600033003f0fc0fc303c7e003bffffc71ff80007fffffe00000001fffffffffc0fc3ffff0c0f1f800ef0f0f1c78607e1f81f86078fc0077fffffffff
  | 0, 11 => 0xffffe38fffc0071c737333336d997fff8007fe00000000000000000000fc0003f0c0f00000ef0f0f1c007ffffc71c65000fffe6e66666db3203fffff003c3ffff83c00000000001fffff801e003ffc1e00000000000fc3f03f0c0f1ffe0ef0f0f1c78607e0001f8607800007000078e003
  | 0, 12 => 0xfffffffffffff800003ffffffe007fffffffffe003fff9a0000000003fffc003ff0f00001f0ff00fe07fe07e1ffff86078fc007787878e3c3e38cffffffc007fff37fffffffff81f87ff80001e3f001c00000000000003ffc000fffffe32ffff324ffa0001ffffffffffffffffffffffff
  | 0, 13 => 0x3ff8007fc0003ffe01ffff8007ffe000003fe000000000c0fc3ffff0c0f1f800efffff1c7fffffe001ffffff000fffffffffc03e38cff8e328007fff37f3f336df97ffffffffffe00003e1fe01fc0ffff000003ff0000000000000000001fffe001fffffffffffffffffffff
  | 0, 14 => 0xe38cfffe328007fff37333336d990e398000e6bffc71c6466666493378e338e38ca001c71cdffffcdb7fdffffff1fe7000e38e6e66666db32ffff000fffc00000734000336c017ffff1c7ff40038e39b99999b6cc80000000000ffe00000fffffff80007e1ffff867fffff077fffffffff
  | 0, 15 => 0xffff000ffffff8007fffc03fffff80007ffffffffc71c65fffffffffc0fc3f03fff0f1f800ef0f0ffff8607e0000000078fc007787878e00003ffffffc3c3c7ff83fc3c3c71e181f87e07e181e3ffc1dffffe38ffc0fc3f03f0c0f1f800ef0f0f1c787fffffffffffff000ff807ffffc03
  | 1, 0 => 0xe3fffffe33c007fff3f333336d9971c67fff194000000000000000003ffffffffffffe001fffffffffffe0000000000000fff007fff8003fcfc000000003ffffffc000000000071c671c7194003fff9bffff9b6ffbf03c003ffff0e001f10000fff806000038e39afff1c71919999924cd
  | 1, 1 => 0x3f0fff00303c7ff83803fc0700071c671c71940038e39b99999b6ccbffffffff0cfffffffffffff1c7fe07e1ffff86078fff070000000000ffff00000000071c737333336c0071c600000000038e39a0000000003f03c000000f0e07ff10000000001c719c7fc7d800e38e6e7e7e7df3e
  | 1, 2 => 0xfc0ffffffffc38007c7fffffffff81f87fffe181e3ffc1de1e1e38f0fffffffffff0f1ffe0efffff1c7ffc719c71c65000fffffe66666dbff0000000000000000003fffffffffffffffffffe0038e39bffffffffff8e30000000001fffcdffffcdb001fffffffc65000e38e6e66666db32
  | 1, 3 => 0x7fff37ffff36dff00000000001fffffc000000000003f000003ffff00001f0ff00fffffff81e07e079f87000f88787871c3c00000000000007ff803fc00001fe7fff8007fffffc003fffffffffffc0fc3ffff0c0f1f800efffff1c787ffffc71fff800e38ffe66666db33
  | 1, 4 => 0xfffffffe32bffffffffffff36dff7fff8007ffffffffffffffffffffc0003ffc00000000000ff000007f9f81e000079f8703ff88787871c3cfffffffffffffffffff333336d9901f87e07e181e3ffc1dffe1e38fff8e33fff8ca001c71cdffcccdb7fdffffffffff800000ff8000000003
  | 1, 5 => 0xfffffffe328007fff37ffff36dff71c67fff194003fe39bf9f99b6fc80000003f000f000000fffff1c7fe00000000007ff000007fffffffff0000fff0000007ff8033330001987ffffff80000038e39b9998000cc3fffff03f0c001c71cdc0c0c1860407ffffe00007ffff07807f800000
  | 1, 6 => 0xffff0000003ffffffffffffffe0001f800000001e3f001c0000000003f03c0fc000f0e07ff10f0f00007800000000007ff1c7190000000000ffff000ffc00071c73730033019901f87e07e181e3ffc1dffffe38f0c0fc00000000f1f800ef0f0f1c78607e0001f80078fff077f807803ff
  | 1, 7 => 0xe3fc00000003c7fff3c00000000001f87fffe1e1e3f001de1ffe3ff0c0003ffc000001f8000f0f00007800000001f80000fff0078007803c3ffff0000003ff8007c00000000007fff8007fe1ffc003fe0001fc000ff03c000000f0e001f100000000000001ffe000000fff0078780003c0
  | 1, 8 => 0xffff000fffc000000000000000007e000007fe1e00003e19801980ccbffffffffff001fffcdcccccdb665c719fffc65000e38e6ffffe6db3203f0ffffc303c7fc03bf3f3c71f9ffffffffffe00000001fffffffffc0003ffffff00000000000000000007e1ffff86000000007f807803ff
  | 1, 9 => 0x1c730000003ff8000c800000000000007ff8001fffffffffffffffffc0000000000001ffe00ffff0007f807e1ffffff878fc007787878e3c30000fff000000000003fffc001fe7e007ffffe00000000000000000000fc3f03f0c0ffffe0ff0fff1ff87fffffffffffff000ff80007ffc03
  | 1, 10 => 0xe38cffffffc0071c737333336dfff1c67fff194003fff9a00000000038e33ffffff001c71cdcccccdb66407e1ffff86078fc0077ff878e3fffffffff0003fffffffc00000000000007ff8000003ffc01fffffffffc0fc3f03f0c0f00000e0000f1c007ff18000000780ffffe8000000000
  | 1, 11 => 0xfffffff0000007fff37fffc001fe01f87fffffe1e3f001de1e1e38ffff000003ff0f00001f0ff00fe07fe0001ffe000000e3800666666db30fc00000ffc3c00007c3fffffffff8e398e38e6bffc000646666649337ffffffffffffe000320000324803c719ffffe5000fffe6fffffedbff
  | 1, 12 => 0x3fffff803ffffffffe00007ff8000003ffc01fffe000003ffff8e38ca001c71cdcccccdb6640001f80000000fff0078780003c0fc0ffff0003c3ffffc7fffc001fe7fffffffffe003ffc000000000003ffffffc000000000000000000001fffe000000000000000000000000
  | 1, 13 => 0xffff000ffffff8007fc00000000001f80007e181e3f001c0001e3800f8e33fff8ca00000000ffffcdb0000000001fff8000000000007ffc03fc00000ffc000000703333336d997e007ffffe1e03fffe1fffffc0fff8e338e38ca001c71cdfffffffffff81e07e079f8703ff88000000000
  | 1, 14 => 0xe38c000e300007fff37fc03301ff01fffe07e1e1fff001fe1e1e3ff0c0003ffc000001ffe00ff000007f9fffe001fffffffffff80007ffc03ffff0000003ff8007fc00000000071c671c7194003fff9bffff9b6ccbffffffffff001fffff00000000000001ffff800000000078007803c3
  | 1, 15 => 0x3fffffffc0000000007fff80001ffffc003fe00001ff0038e338e3fff001c71cdccccfffe660001ffffff800fff007fffffffff0000fff000000000003fffc001fe71c67e07010003fff9be1e1830f080fc00000000f1ffe0efffff1c0000001ffe007800fff007fff80fffc
  | 2, 0 => 0xfffffc0fc303c7e003bc3c3c71e181ff800001e1fc0001e000003f0000003ffc00f0000000000ff01f80007e1f81f867fffffffffffffffff00000000000007ffffc0000001ffffff8000000003ffc000000000003fffff03f0cfffffffff0f0f1c787fffe0000007fffffffffffffffff
  | 2, 1 => 0x3fffff803ffffffe007e000007fe1e03fffe1fe01fc0ffffe33fffffaf01ffffdffffffb7fe000000000007ffff07807f80fc0003f0fc0fc33fffe003bfffffffe180000000001fffffffffffffffffc00000fc0f3000000000f0f0e3879f800001ff87fffffffffffffffff
  | 2, 2 => 0x3c381ffc43c3c38e1e7ffffff8000000000000000000003fffff03fffffff81fff0f0ffff87ffffffffffffffffffff807f03ffffffffffffffffffffffffc001fe00007fffffe000000000000000ffffffc003ff0ffffffffff00fe07fffffffffff87fffffffffffff03ff
  | 2, 3 => 0xe3fcfffff383c7fff3ffffff7dfffffffff8000003ffc01fffe000ff3ffffffffffffff800effffffff87c719fffc657fffffe6fffffffffeffff00000003c7e00380000000007e000000001e03fffe00000000003fffc000000f00001f00000000001fffff81f867fffffffffffffffc3
  | 2, 4 => 0xffff0000003ff8000000000000007e007ffffe1e00003e1fe01fc0ffff003fffffff00001f0fffffffffff801fffff87ffffff87ffffffffffc00fffffc0000000000000000007ffffff8001fffffffffffffffff00003ffc000ffe00000fffffff801f8000000007ff000f80000000000
  | 2, 5 => 0x7ff87fffff9fe3ffffdffffff8ffffffc000000ffe00000fffffff801fffffffffff80ffff87fffff03ffffff000ffc0000000000000000007fffffffffffffffffffffffff003ffffffffffffe001f0fffffffffe0001fffffffff000007fffffffff
  | 2, 6 => 0xfffffffffffc071c7f7ff33fedfffffffffffffffffffffe1e1e38f0ffffffffffffffffe00fffffffff9fffe001ff87ffffffffffffffffffffffc0fc30000000000000000007fffffffffffff8e39bfffffffcc80000000000001ffe00ffff000001ffffffffff878ff8e7fe7e7efbf3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6c906dbfd419936dbdbffffc01fff1c671c71942278e39b99999b6ccbffffffffff88924800aaaaab6d51ffff2492007fffffffaaaaaa4957924a4924abfffa49427ffffffe0075d6ffff3b4aaffffdbffff9b6ff9b240927f50620492f6ff00f007ffb6dfffedffc4492400555555b6a8
  | 0, 1 => 0xebad924800155ffffb55555124ab7e48124ffe1e40927edfe01fc0ffc9fc3f02d002f1f805ef0f05087872494924957eef49284fffff7fc004925fff2541117ffa83fffc001fe754436df3b4aadb6fdbffff9b6ff89240903f0022048056f000f00787b6dfffedffffffffd4fffffffffc
  | 0, 2 => 0x49259244abd117ffa815556adaaa37fafffdaa0debffdfdfffea10ffff240926d50f20493f6ff005407ffffffffffffccdf3ce6f77777ffba00006db6ffc00000002aaaaadb5413f87e07e185e3f00bde1e1e38f0db6d7ffff50665ffef6fffff007fe9000db64a82226db507fff8003fc
  | 0, 3 => 0xebadfffe76844f9e737bbbb36ddd7fffc924801fffffffeaaaaa9255fffffcf3cca99be79cdcccccdb6644fe1201200178fc02f2828284143b6da000dabeee80057c0003ffe01a492fff92a088bffd41fffe000ff1b240927f50620492f6ff00f007fe924bffe4a80009240055550002a8
  | 0, 4 => 0xfffffffb543fffffffffffd525ffb6dac924800ccbffdecaaaaa0055f8e33befbff113c71cdeeeeefff74924bffe4a8222db6007fff8002a8b6da000dabf3336da815556adaaa7fffc924801337cf39a8888892449bfd7ffff5c6f5ffefefffff1c7fe00000000003bb6dbffaaaaaa4957
  | 0, 5 => 0x6db5b6db540005b6bd80000001ff81b7edb001e1bf6d81201fe03f000000000000066418632111110008bf920493ee8790249fb7f806e03fffffffffffff337ffa83fffeadbfe77fefffffbc327cf39bdddddbeee9bfd64924006f5ffefe55555082ae0000db6dffbbb6dbffffffffffff
  | 0, 6 => 0xebadf3ce32955ffffb7777736dbb75d6ffff3b4002490015555124aa09fc3f03d082f1f805ef0f0d18786924bffe4a8199924afd5552a4aab924a4924abfffa49427ffffffe002492c92000088bffd40aaaa000553ffffffffff88924800aaaaab6d51ffff2492006efffff6aaaaa24956
  | 0, 7 => 0xffff9249002224920000000000005b6d36ddaa1774002bf5554a92aafbef6492400777fffff55555492ae28a4000312d540000900001924016c90249ffc188124bdbfc03e81ffffffc924801112490000000000003ffffffffffddffffedffffeffffdfdb4db7ffffff6dbffffffffffff
  | 0, 8 => 0x6ff5ffffd7020492002aaaa851546c0781f81e7a1c0ff421e1e1c70f09fc3f03f0c2f1f805ef0f0f1c7872014000051c85000808000071c0000000000000880000480000400008a2936dbfff55000025555576daa7fffffffffffffffffffffffffffff920493ff8790249fb7f807f03ff
  | 0, 9 => 0xe38cefbe76844f1c737bbbb36ddd6c0781b0147a1c0ff421e1e1c7053fef7fffffa913e79cdeeeeefb775c719d75c67889e38e6e67766ff32ebadf7de76955ffffb7ff7736dff7fef77dffff3378e39bdddddffee89fc3f6ffff2f1f805efafafbefd7ffffffffffd7cfe42f7d7d7df7eb
  | 0, 10 => 0xfbeffffeffe66f9e737bbbbbffdd7e4d124ffe7e54927effe01fc7ffdbfd7ffffff6f5ffefefffffbeffe924bffe4a8000f3c4077770003b86ff0fdbfd71bd7edbfbffffc71ff924836dfffe440900adf555f6dfafffffffffffaf9fc85efafafbefd64fe1f81f86178fc02f787878e3c3
  | 0, 11 => 0xf7dee38fbbe66f1c7373333bff997ffffffffff11249001555556daa09b4120360c2f09005ef0f0f1c007ffffe79e656efffff6eeeee6db76036fdb6003c37edb02403fc07e000092c920000002490000000000001bfd7f93f0c6f5ffefef5f5f1c7ae4da0001b061580002f000078e003
  | 0, 12 => 0xfffffffffffffedb427fffffff547ffffffffffbbffffdbffffdffffbfffedb7ff0fa96dbf6ff00fe07fedfebffffae178fe42f7d7d78e3ebebadfffeffd55ffffb7ffffbffff37fafffdaa05e3f90bdf5f4a10fad2497ffc950665ffeb2ffff1007fa0000db6dffbbb6dbffffffffffff
  | 0, 13 => 0xcc80057c00015240192480004800000000ac000000000c9fc3f6ff5c2f1f805efafaf1c7d76db4925b57fff492affffffffc03ebadffce72955ffffb7f7f736dfb7fffffffffff52db7edff55fedffffb69b6ffff88800000aaaaab6d5049200012003bb6dbffaaaaaa4957
  | 0, 14 => 0xebadfffe76955ffffb7ffff36dff0a290000c4bdd830c642222649117ae33bef9da557df7edffffcdb7fdffffff9fe74cdf3ce6f67676fbb2b6da000dabe668005340003bfe017ffffbefff5337cf39bdd99df6eeb6dbf6d92affffb6d09fffffff801ffffffffffffffffffffffffffff
  | 0, 15 => 0xfeda249ffffee924ffffc03fffff800036db7fecc830c65777776dbb49fc3f03faf2f1f805ef0f0fbef864fe1b01b06178fc02f787878e14327f5fe4fc30bc7f217bc3c3c71e193f87e07e18debf6dfdebebe38f5dbfd7f93f0c2f1fc85ef0f0f1c7876db4925b57ddd000af80557ffc03
  | 1, 0 => 0xe3adf3ce32844f9e737333336d997df7ffff7ff11249001555556daa2db69b6ffffbba0015faaaafffd56924bffe4a8222fff507fff8003fcffff9249003fffffffd5555524abf1c671c7194aafbefdbbbbb9b6dda40280012af90a001010000af7800000018619ab320c31919999924cd
  | 1, 1 => 0x365db60030356db02003fc0700075d6f9e7194227cf39b99999b6ccbffffffff5cfffffffffffff5d7fedfebffffae37afff7f7ffff8e3ffffffdb6dabe66f9e737bbbbbfe8975d6c924000227cf39a888889244b603c090000d0e07fa10505041029c719c77c7d889e38e6e76767df3a
  | 1, 2 => 0x900a6db6ffe42800406aaaabdf5437faffffeb8debffdfdffffe38fffffffffffffefdffefefffffbefffc719c71c65089e79ffe66666db7700000000000000000000000000007ffffffffff337cf39bdddddffeebaeb76db08a557fffedffffcdb2adfffffffeed4cdf3ce6f77766dbba
  | 1, 3 => 0x155b6dfb55555124ab6db7c920001ffffff52aaaaa92553f240927ffff20493f6ff00ff6fff2014036079c85000808505071c284925b6d2541117ffa83fd54001fe5b6d0006d5f774002be0001fff00dbfd7ffff5c6f5fec5efffff1c7d7cf39c71e65089e38efe66666db33
  | 1, 4 => 0xffffffff76bffffffffffff76dffdb6d0006d5fffdb6ffeaaabfff55d2497ffc9504016daa0ffaa0007f92014000051e8701bd08282871c14ffffffffffffffffffffffffffffb7faff6feb8debffdfdffebe38fffaeb7fff9da513efbedffeecdb7fdffffffffffc449242b555555b6ab
  | 1, 5 => 0xffffffff76b77ffffb7ffff36dff75d6ffff3b42a7ff39bfdfd9b6fe9bb41b6ff5c6f4db6fefffff1c7ff2494924957fff49284fffffffc004925fff2541117ffa83fffc001fe7ffffffdaa1337cf39bdddc892eebfffff93f0c99be79cde4e4e5d72406dfb6c00006fdb604807f804800
  | 1, 6 => 0xffffdb6dabfffffffffffffffeabb7fac9248005e3f90bca0a0a1050f603c0fc050d0e07fa10f0f04107800000000003320c3190888880045ffffb6dffc266f9e737b913ba5dd37faffb7e18debffdfdffffe38f5c9fc24024002f1f805e5050508286dfeb6dbfa837afff7f7faaf843ff
  | 1, 7 => 0xeffd9249001fdfffffd5555524ab93f87e97e1e5e3f00bde1f5e3df0d2497ffc950041fc800fafa0007d0db6b6c9f80332fff7b7aaaf803d7ffff9249003fffffffd5555524abdb6d0006d41774002be0001fd200e402800000090a001010000041000924bffe4a8222fff507fff8003fc
  | 1, 8 => 0xb6da000dabe220000000002ada007e48124ffe1e40927edfe01fc0fffffffffffffddffffedffffeffffdd75bfffced2abfbee6ffffe6dbba6ff5ffffd70bc7fe37bfbfbc71fdfffffffffff11249001555556daa00001b6dbff00000000aaaaab6d50dfebffffae350b6d7b7fd578a3ff
  | 1, 9 => 0x14520001002aa000048000040000a492fff92a0eefffffffffea92ffc0000000000444db6a055550002a84fe1fb7fff978fc02f7d7d7df7eb4925fff2541117ffa83fffc001fe7ffffffffff11249001555556daa09fc3f03f0c2f7fa45ff0f5f1d787ffffffffffddd924afd5557ffeab
  | 1, 10 => 0xe38ce79e76844f1c737333336ddd75d6ffff3b4aaffffdbffff9b6ffb8e33befbff113c71cdeeeeefff74dfebffffae378fed7f7ffd78e3fffffffffb543fffffffffffd525ffa492fff92a088bffd41fffe000ff09fc3f03f0c2b12005ea0a0f1c507ff7b2492007bbfffffaaaaaa4957
  | 1, 11 => 0xfffffffb54377ffffb7fffd125ff13f87e4feb85e3f00bde1e1e38faff6d6db7ff0f216dbf6ff00fe07ffb6dfffedffccdf3cc4f77777ffb8fc90249ffc3c8124fdbfc03f81ff8a290618e6b550000244444649227ffffffffffaa924812aaaabb6d53df7bffffed3bbffffffffffedbff
  | 1, 12 => 0x1ddb6dea55555524aa2492fff92a088bffd41fffe000ff3ffffefbeef99be79cdeeeeeffe64924bfc8480222fff507afa8003d4d92ffff254353fffe87fffc105fe7ffffffffff99bffd41ffff56dff3ffffffffff88924800aaaaab6d51ffffb6db57c4492400555555b400
  | 1, 13 => 0xb6da000dabeee80057c0003ffe0193f84806c185e3f00bca0a1e3850faeb7fff9da557b6d09ffffcdb550000000095780000000000055b400feda6dbfffe66b0c737bbbbbffdd7edafffffe1ecbfffedfffffc0fff8e338e38ca113c71cdcccccdb665b01e07e079e8703fd08787871c3c
  | 1, 14 => 0xebadb6de74155ffffb7fd57325ff13fd7e07e1e5f7f00bfe1e1e3ff0d2497ffc950445ffea0ffff0007f9ffff249b57ffffffffaaaafffd57b6da0009002ee80057c000152401f5d6fdf7194aaffffdbffff9b6dd9b6d6db6d500016daf600000007fedb6bffffa8110b642b7d557803eb
  | 1, 15 => 0x1ddb6dffd5555524abc925000015f3340021200001ff0038e338e3aef113c71cdcccceffe64924bffedffa22fff507fffd5b7fc00006db254000000002aaa80015475d6ff27210aaffffdbebeb8b2f59bfd76db60c6f5ffefefffff1c2ae924bffe4afa22fff507fff80b7fc
  | 2, 0 => 0xfffffe4fc32be7f217bc3c3c71e18125000001e13400012000003f000000124800f0000000000aa0168004fe1f81f863fbfdbfffafafaebd70000000000000124bd80000000abffffc92480199bffd40aaaa000553fffff93f0cfffffffff5f5f5d7afffff2492007fffffffaaaaaa4957
  | 2, 1 => 0xdb6fdb64abffffffea7ffffffeaa7edadb6ffe1ecbfffedfeabfc0ffffef7fffffaf77fffffffffffb7fe000000000002b49204802a804800b7fafd2febffffe957ffffffffe1c925249255fffdb6ffffffffff55c000006c0f3000000000a0a0a2851f920493ff87bb6dbffffaaff4bff
  | 2, 2 => 0x14180de8414141040a7ffffffdaa1112490015554000aa2dfebf03fafbfbf815ff0f0ffff87ffffffffffffffffffffffffffffffffffffffffffffffffffffffff800012492a0000000000000000aa3fffedb7ff0ffffffffff55fe97fffffffffff87fffffffffffff4bff
  | 2, 3 => 0xeffdfffff79fdfffffffffff7dfffffffffdaa199bffd41fffe000ff3ffffffffffffffed5fffffffffd7f7dffffdfffffffff6fffffffffeffff9249002be7f21794141420a1fedac924801ecbfffecaaaaa8055ffffe492400fa96dbf655005402affffffedfd7ffffffffffffffffd7
  | 2, 4 => 0xffff9249003ffedb4255555524007edafffffe1e42db7edff55fc0ffff241b6fffff20493f6ffaaff6ffffffffffffffffffffffffffffffffdb5fffffc200492002aaaaa81547ffffffffffffffffffffffffffff6dbfffdbfffffb6d09fffffffd51fdb40012007ff6dbffaaaaaa4957
  | 2, 5 => 0x49259240000004920000000000007ffaffffff9febffffdffffff8fffffff6db6affffb6d09fffffff801ffffffffffff6ffffb7fffffb7ffffffb6dffc222492002a802a81547ffffffffffffffffffffffffffffffffffffffffffffffffffffffff2494db6dfffff49284fffffffea8
  | 2, 6 => 0xfffffffffffeefbefffffbbffffffffffffffffffffffffffffffffffffffffffffffffffa9fffffffff9fffffffffffffffffffffffffffffffffe4fc32224920028282851407fffffffffffffefb9bfffffffee924976d8000445ffea0ffff0002a9ffffffffffdfdffcefff7f7ffffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 312 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 312 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 312 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 312 then wireAt i else 0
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
  | 4 => 1
  | 5 => 7
  | 6 => 125
  | 7 => 791
  | 8 => 648
  | 9 => 33
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x811cb977
  | 5, 0 => 0xf85fecf4f7c8da98ea4377ecbdc5871d8b6248fa397b91082728d54c
  | 6, 0 => 0x6b8c45e96ad703036a4c914b6a38edc4695410346851f2fa65129c226468b82b6424f92363d1a2f25f2266af5d45fd6a5981952f5861a1a056f39a0754cb40a6544885e35231bbe752202c8250c4b414508a6fe14f4d01084d62597e49ffef9e466a90b7464aea644584f72a41f0658e40b15efc3ef024873c6c20cd3b03bcd13952d105383f26f6379cbe6434f20b653471648c32a34f5331d91bea2b5b12692a3a23e6296bc30b284b9b1328029e0c25a086ef24fd8f9621803b5e1f7f32201dbfa4351d43eaf21c5934301a30dacf16d063f0163054df14bb08ce14a12413147488cc10c54ab00ca9be720995880a0755ffb70549c76d04726149046cec74
  | 6, 1 => 0xff4a56e1fbb616dcef0bdef8edb1353ced683835ed096c95ecc21ea5ec3613bce8d536a1e71b0640e2e26a2ce1989160d8690515d743d17bd68fd2e4d316d7a4cc11de50c7da0f1dc2e73d69bceafa60bc9598ebb80c51e9b618cca7b5b2bf33b3f00214b2147403b0e35ccaad53efd2ad2da2bfab8e85e3a9e24b77a768c56aa57168daa50cc0e9a4272d22a27127d3a02c0c239ffc747e9e6c08c99de64e7d9a558431977cf53e97016b3c96566d4b923208d3905c145f8dbb27328cea74c383bfd3dc83ace74f8104f68e7e178e147721629b74e801c97371b8ca719bc2c27131d7d36ffc3df36f2aa2e46f09d33b6c8ff7f2
  | 7, 0 => 0x14bb08ce14b64af314a27132146ac20b13b0044513a88550137d159a13608136130fd46b12f79db5129c1f4f1297dbf81275333812344f22120d0f3e11b81fcf117fd5db1058ad200f7709dd0f6354fd0f602c090f5ad0bb0d4eb07c0cbe7aec0cb169890c51f0e90c33e2950be626c50bc14fd20b8b7c830a8910280a74d4000a5779500a35e04f0998f671097cf25e0975d7d209717e68092ba0000909518d087bc6d50868d31f0854b33407778738076ca8b506931115067b72fa06795472062261d505fc727d0531292b052e828404c274a204c119b904bc783903d4191c0352193f02f1115b02af43b601dd0ad401c0a2e70150beaa00ddacaa00957acb
  | 7, 1 => 0x2ab8bc422a97ccdf29b9032429988736295b615628fb3b4428e7344628a985ec2891e9e2287f38ec287c78b0286818862822d25f27e6dd3527658a0526c7b764268b5817265d7657261946f325c807b925b8ea7e2572e91c252081eb24a7126b23eb509b23c3d3e62378220f2372d72e22fa8dcb22776461222cbc99220beaaf21f97daf20e55250208cfc252014f6c61cb72b1e1cadccc41c4848351c1b4f211bf5e1041bbca6341b7ea7731b37b0251af41d9e1ad7126d1aaaa2731a8ed1bd19564e121931313f19011df918780cfb1874ded0181c0ca3175e0d31175808f0168d29e016658c1a166030cc15d8d44015cdc5e31525feb91515ef1014c0bcb2
  | 7, 2 => 0x3fe026c93fc90f903f61959f3f4384b93f0028873e87bd2c3e8175fb3e5784fc3dc59a353d6d90453d536e2e3b2e2d9b3b0f6b8c3ad32eb03a6dfa2b3a2def253a14a5ed39fd1359399a680e39886664393e297538dddf43383e24a836fcb22836e9b4de36b585e236a54b32366830343652973f35d2ac5935c8ed5935a19fcd35179ab534ee810e34d458c733c7430733aec01133a1d4ea338cd1a7336bcf1033689a1a3347b6d533414a79333fb7c9331534613283065332607e9c3251ab9c31d426d331bf095030ea050630ce2a6530be633530166e86300dcf042fab20bf2fa1bc442f3605002ee83a8a2e8b45ee2d3c4e342cb24ee02c2916912ba20548
  | 7, 3 => 0x5517ad0b54c5c3a1547a41505473a4ae545d04a753c3432c53c33c7f5339be9451bceae6518a81b5517586c7512a4ed850ba21e54f9b58fd4ee0995c4edfaee24ec64ed34e7b1eec4e04f6154dab52544d9eef3e4d8ff10f4d74e13f4d4045134d3882744c87408b4bfae40b4b55cbb84b4b224f4b4903c74af7ca634ad4bf8d4a1cc89e49f3b1cf499192fa49880388494dc8ea492d725748f03d51476700174763d51245c6b7f845a8854c459003fa45553f88452fd3f844a83e89449cab7f449aec0f44902830446036eb4458916443f26a5243c02be1435eeaeb42d043244208802a42073940414c2a24412b806d4128b85840b0f8cf4061a006405f465d
  | 7, 4 => 0x67d0742167bc2ba967886c83678286006770f19467506bad67501ccf6730136c66dbb40166411bde65cee4de6599a71c64e4a61b64ab6bb2642f99e063e0daa362fb681962f7163562e9a1cf62ccf2c4626fbeda61a9ab936181971b617bcd02610e0eaf6105ed17606f837460674cdf5fb94ce95f57bf115f4173ee5e7d89d75e5e39bd5e2af37d5e0501665dde03f45da1de6d5d448e255d2738d75c6f06355c3a53085bf87bce5bd1ca755bc1c96e5bb5aa935b5df8b65b4549cd5ae63bb05a8e4d005a3f1ea55a25d2055a1e2c7e5a08ae9e5929a9da578f333a5744e28d56ef789f56b5173b56b3e7e05663235b56515fdf55e5f96d55cf12405566d9d9
  | 7, 5 => 0x7f0181c57e7520ea7e36f1407e0913087d87add67d4e079d7d2cd0197c909a017c5351487bf5e21c7bd798057b5f54757b4e07a07b3c6fc47b22aca07b2246947a2af7e77838e90977823ac777210dc97713c9a17703b2f776f5b2c9763e52c0762ce7f9761b003275f6368475d2088d7570a5497567283f74f0820b746689eb735540f07318b350730835df72e6cfca70f0696570dfdc7e70abd6ca7075e59c6f58f7c36e872d706e1c139a6e0f47026dfee1b66d5798886d309e626ce927626ce81dd76c0ef7276be9d66b6b7f01cc6a9dabb86a77f3216a24140c6a0a1eee69fc764669fa57be69968a586944775e68f7627768dd93a068825ff86810f87c
  | 7, 6 => 0x9abc16a09a552cae9a383f6a99d39a8b996a544a993fbe53979656a2971c66b796dbb83896d51fb796306b77957ad50394e314509408121692ce3a7a9127174e9126458f9117501e9113a2ba9110daea90faa97290e847ba90c20f4b908c724c8faa386b8f561c6c8f0e14ce8eec82708e1b7a948deb1aab8de4625f8d4c72af8d47d5e18d31ab898cd964bb8c4c21488c05c9388a72220d8a6c67b389a815928972a068896d434e896c9c9e892f53de89139fed88cdd0f9881bae0987ef607b879cb8be86a577988611d767848f919483b3d10983af0ef983ace74f8395fa1283420aeb82649a208159c9f0812d36fe80b06233806297bd7f631a387f16c98d
  | 7, 7 => 0xb2e488ceb2df2d80afe89d7eafa095e0af586127aedc33f9adb39d25ad977fb2ad3007c6acf5c393ac9d4b7eac5bd2c7ac523555abf60691abe09f9fab739c09aad8b033aaaf3a22a9f41e6da9cdad30a9c1d4f0a8ba78a9a8b2df49a84df81ca84c7657a75a26aba6d67604a664adcfa5efcd55a55672b6a4d3afe8a4beb52fa488fc3ea44971a1a418a43da3120dc9a2d4b0bba2c013dda294f7bea25e975fa22fb625a209c314a1f04adca1d88848a0c97d86a025aefe9fb676039fb502859f6208409f25729f9f0c4dd99ef5815a9eeddbd39ee8402f9e176ecb9df97a719dede79d9db3b2ca9d1eedb49d1992669b86401d9b611ea19b0e5f319ad32837
  | 7, 8 => 0xc2e6c6ecc2deab9bc21e179cc21db6f2c1ef4465c1b2fdc6c1af5cdcc19019f2c18604b2c1816788c1609695c1275bc5c11c134cc0dd9ea0c047c27ec041c7fec03691f8bffec577bffe1095bff9f808bf9eb5febe47eddbbdd6c696bdb613c2bda6d551bd9f2fcabd8603efbd339cbebd2d7484bc59c526bbd9aa7dbb8dba61bb710f51bafc974ebac6fd98babe8c3aba80a4a1ba1b9cc9b9b1511cb99d2edcb908a40ab8c5fb2db8acbf99b89f86c5b89c9b0fb89a4bd5b846c6edb8154242b777c4cfb72f2cf1b71603e4b6d16685b69c38cdb5ece8e1b5a40fa5b57cd63cb3e83fc9b3dd09e5b3b4a7e4b398956eb38b7183b34f9867b34acaf8b3116145
  | 7, 9 => 0xd8726130d7f3419cd7547389d74b9fccd72631afd6ecf6dfd654ba97d6076318d5e8cc24d5b7f70fd5939f41d52c3a82d4fca1f7d42cda16d37baedcd227c0c0d2178536d1b12bfdd1a91410d153557bd0463fbbcf8fac33cf1b5330ce2a00c4ce2061b1ce143b7dcdd1fc9ccd9d804ecd88ff95cd3d5fe9cd277a05cc493475cc2a1858cbc0b069cb9fec7acb7526edcb03894ccad1201bcabd3711ca82e4d1ca413250c9e741a6c8e03e5ec8c49cb4c871f6cbc861f688c7e7bd47c799ca83c6ebced0c6db6c58c6b7e4fdc61e73d1c5fce653c5bf63e6c5baed76c56630fac5001c98c4a1cf13c439c78cc4273835c3cbc00ac3b5201bc34de496c33a5035
  | 7, 10 => 0xe7e1bd1ee7c77049e776c717e6bd7ad1e6422b07e5fce83be5eb0704e5d3c32de53a925ee519b546e4ae3a4ae41a55bfe40dfedee405d438e3e5fccbe3d9d697e391f66be2e25028e2c43c41e2443485e2409462e2269ec9e21090ece0f8803fe0cf0ae9e02ea024e01c9ac7e0183b01dfc005fcdf591b06df2f56a6df0df2f6dee297f6de4894d4de096a95ddf1c139ddbba01fdda8da39dda7b50cdd1950dedcae06e2dc9f5b07dc2f9540dc203b73dc1e7956dbef145fdbc2816ddb42261ddb3a502fdb33a2eadb126aabdafe273adad3b4f7da576289da1b9afdd9ec8cf9d9d910ead9c529f5d9adeb45d969bdaed93f40abd90dbaecd8b3a6c1d893e048
  | 7, 11 => 0xf9fde3c6f906bdb1f8e93144f89ec72ff88a04c2f8829e47f84907b6f7b43823f7aedcd5f766e720f6d0cfe9f6c0d7e3f6be1b59f6819ca5f55daa45f55cc17ef494a606f4694b06f40e2feef403192cf36e7553f2f19ae5f2a5904bf2a33805f284f5dff264f621f25f073af1f919cef1e5d68df10f8f43f0f93e04f0c8d92df0c5b5e6f0b3b958f0804fb8f05a6807eefdf988eeefc172ee9d5c85ee763e2eee5db8d9ee3566a3ee0f2c2aed970bf3ecdf4bdaecd6a87fecc76811ec8f77e9ec86bf81ec4ed445ec1a55b1eb8eb04deb8a2c20eb5b6847ead38ce1eab87239ea6453e6ea267ae4e9f30323e8d536a1e8bdf12de8b96856e84f7ceae83af8b5
  | 7, 12 => 0xffb18372ff8db104ff6babe3fee3b517fe95b362fe0093cffdde9c9bfdacc1effd998430fd9364acfd8d0b63fcaf981efca4eae2fc79fb90fc5978d2fbb616dcfb28c0b0faa06856fa82cad5fa747ee5fa73d564fa72cb88fa51a22f
  | 8, 0 => 0x182316f117d0b1b817beeb921795e897168f19c115ecdf7b1526407d143b447a13f1825713d5d6711398ef5013741cbf13172ba712afea60127e084312621fea1207000811f56dd811aa665d1148f4dd1133706110bf01891082a12f0fd78a7a0f3fa5900f0eb80d0e6e27760e5a47ce0e0815b50d35e4690cd062b30c96cc030c773f860c5d09e50c0d30c80bfe0a830b0609310adca4e30ab35a530a944c7d0a7c280e0a7b81a90a6e173a089092cb0833f08107db97c8074f5184069910f8068a022605dedabf053879fc04f8aa7204d9263803c5ab7203adfa42033360f902c61e3b029f3d0301dbcf08011ae94c00e34df100ddf2a3009a68d500274461
  | 8, 1 => 0x340a2dc333fa8a6f3380ffa732624d2e326090e230f8a768307e3de22f6adf782ee480802e8161812e33970b2dc2dfc42d9c2f0a2d964cd22d85324f2c54b4db2b7606152b6edaf12af013f42adb030f2a709c152a4383fa2a134ad929c14690299e18fb298a64c92946da27292cd5a028c7ba9327b71d74278bc2742788a41f277001772629e4ba25c7729b254a64ef24ebbc022406283b23eb509b237cdf752337f35b22e9472922a83ace224ab5592227758f217a73ff20e98c79209f67771f714bb31f6c42e51f598dcd1f521a9e1e9031351e4504de1dedaf2f1d48f2521c726da01c4f9d401b7a5e6c1b23c1681afe2ed51aea0a4d19cec22118d249fc
  | 8, 2 => 0x48729a8748262bfc47fa03ff47aa86504732c7a14719203d460f7327455186bb451cc42c44cc331244bce07c44a1f91244542e9c43ce3f7143007ac44299814b4273a13c41bedf3841a5e610416d3a76416b83fa4157e95441579f7d4127055140fbaa5140e84f8e407127ea404f1c0b404bf1993ff68f7c3f565a033f3c68383f2f8ff33ef803273ebff62d3e95daab3e26646d3d79f0be3d5b38783d4653de3d421e443d4090303cecc7523ceb48163c82caf53bef7fd43b772aa23ac240543ab903833a5d6d8d39b58883394fb8b437839df3375cae673739210536703f8936650291360b263135a63ddb35758c3a351f28e73517af4534f241283415ef49
  | 8, 3 => 0x63e72fb763e0daa3632cf89862e4a824623d59bb61ef8f4561aab76f616e6cfb611f4c955f0070025ec4e5225e76f40d5e46c38d5d9313835d2be6265d2960755c2d31435c09abb45b642e405b4549cd5b0107145abc8ed05a04d7e25985c237583fe4dd57fb0ff15709eed657071c3856f6dacc56cab36256be7b5a55802c59551bf51d547a381d536d36bc52c743405288adbf520cb61851e8ca485169f3c250f2b44d50a4bc874f8c4ec84f47666b4f3dc68f4f23b3f54ee79c974eca5aec4d654bd94d4d1ae64d1f0d0a4c976bcf4beff0934bc1e32f4b8bd0864b1a6c944a80849f4a558d764a46c8134a225d60498803884982a83a48f2133348812873
  | 8, 4 => 0x7703944876f5200b769239d87610422375a338447583527675799391744b2fc67433b9e77432ac4a73f2d57473c806ee7349f806726882b67265fc27724be98d723112c271e3484c712eded371219ea5709f29e0709007b3701382ee6ff842d26fefbffa6fe334a96f18262b6efb5b9c6e1c139a6def1a866def14606deb298d6ddf9bf86dc9ac696d9071996caaddd26ca5b7746c7230226c3fb0cc6c2af9786c21c35c6be59fe46b6945db6ad2bbe86aad1ab56a1f299669a020e9698745fb696c7d4d68f2e2c168cac957687be4eb686b79bd67f6d03567c38335670c27f966e9ba75668492776673a3f3661c891c65ac0cb8659bd6d4658d4dec650d0185
  | 8, 5 => 0x8d217f1f8d1ef3018c564a1f8bf9ac1f8bf8ef468bd5dd3d8af699a08af104c38aebb8cd8abc432d8ab1aaa88a80765f8a11f00d89e55ab8891d8b73890870db88d058168889514787d44ae6879cb8be878f7c00878bfb77873abcfc866a8faf863e8dca85096e75847d64f5845f52cd84515c6283eba4b283a7510f834f786382bdd06b8245fc6c814eb24380f8674380bf2f29805cdfa18059a2527fd0a08c7fc58d287f3218677eb1fcf27e6dab6a7e66cd0b7e439ce07e1a41d17e1902957cd1c3137c64df8a7c35fc257be224367b34b1e67b0410d47a8977857a7d51517a72d5957a4f05177a32246e79eac4a479925e63796de2c778cb407b789c2ad6
  | 8, 6 => 0xa2856c09a1f93924a1b7ccb9a0d911b69f7083209f665d639f0c4dd99eb0b8559e57715f9d9b0b2d9d99e6009d7dd3be9d5b548d9d4346a79d1eedb49d1ccf2c9c702a6a9c2db8489af4a6149a24df7599e605dd99d191d898a02c33986b230f980b9786971b0b0c971576b396f806e596c7ac3d969dce7696207c3895dafd7595a5e4029575775e94a40e8994354ce09430861d93ed392e92e0a5cc92b76c1d9258643392239134920cf37f91d4f78c919acc22916cbbed9117501e90e558af90ca03d590bdf7529052b663904481bd8fd5b8278fac9e2b8f532f108ebcff4e8e8a72468e51afca8e2c693f8e2a5d028dbb17a38d8d8c8c8d6ad0bf8d619613
  | 8, 7 => 0xc188a4c0bf932072bf604b5fbeaa9bedbea0b357be46a967be3cff8dbd29a123bc61b383bc493651bc358b80bbe65413baf6b536bac266c8ba6412eaba5dd02cba0d321fb9a9397fb94a71c2b917cd8fb8fca74cb8a6039ab89cf869b7304f88b6d8d75bb6b87180b5f3d32ab4005fd8b30751c1b2716118b1979858b12b8a76b0def860b0ba412eafe6373aaf890e33af18598aae42d19aade478c5ad59fbe6ad0ecbffac905a35ac4113c9ac0707d9ac03c689aba72f48ab8dad2dab31a285aae6729eaa8f5ebaa9dcb0daa918adf2a9167427a87d0737a854886da8249728a81cf1a1a7b45779a787170ba7325707a5bb94fba4a1cf37a477a994a381d7ea
  | 8, 8 => 0xdf632782dd4e61d9dcdb46dbdcae7700dc400327dbadbba2db22e5a3daaf06cdda3e4308d9d02d79d980a4dad94d664ed8bf007fd8a058a1d886ad6cd85dc771d76b586dd744e4e4d6cc961cd56e1b5dd56a2110d553ab03d513ef94d4faffb6d4a43cbbd4029aa7d3261dd9d2ef3c3dd18f0176d170931fd0a04b2ccf2bfc21cf1e1ca8cd75390ecd087d4bccf611f9ccaea0ebcbeb459bcb4cccc0cb0bf4d2cb078035caada87dca247a61c9dc7472c9c2ec3ac89dcc01c88e04d1c7b2b977c78ef939c749d4ecc6961c3bc665ab70c5bd75a7c5abd254c520b378c4fea445c401c7bcc3c94e1ec3951c46c35c2706c25b793ec1c961a3c1c7c6d9c1a17268
  | 8, 9 => 0xfbfa4a8afbb7c077fb8c9ad2fb7f6cb6fa8ae9a3fa15893bf9f4cbb4f98187cef9305a69f8213c27f7e6f7f4f7cc7253f6b1a46cf6775773f65cc7a3f65a6128f5fca222f589f083f50052a3f4ea3e47f4d53b27f4a87c20f4873ac1f3481209f2d2750bf29d48ebf110d2ecf0fa02bdf0f93e04f0ec9208f0ca0198f0c94cbff0c1a738f09d6ea6ef56e089ef463ff4ed4cb68ced407379ec49cb77ec02065ceb9a0147eb94363ceb693e5be9b0e5b2e9ac4e8ae955a311e90c618ae905cf20e8518078e7f270b6e7b46f4be7919837e6dd75bfe646e807e605e7c2e5ca1755e5b9d19ce4f1973be48b24f7e2b31bb3e2699555e1daa23be052c65fdf7e4a35
  | 8, 10 => 0xff27f417feb4916afe2600bafdf39789fdcbb131fdae81a5fc519ce6fc481500
  | 9, 0 => 0xfbb07c3ff98822def4ea3e47ebbf6fd7dec9a6b6d292fa8ecd087d4bcbc2a3a1c439c78cc2f82f95be137c31b2f317faac905a35aa179779a31aba40a11191f49222e77085e9baae7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d475dbbe83f2081f13dd5d1c1343d60ba2eaf1240227957f715d5932113753dcd12859ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6008047081028c08006480c40400000121008cb084098100000048404000000c20318610813020000007080c2184424c08000000420000000901000000000002000000444040000082202003244020200192801010000002840388408146041661081302000000508087918204c08000b19240400000000008aa30409810000031040400a2102400000000000164b0840981000d410480400409204018420490300
  | 1 => 0x20a05101000192508080000000005d9421003020021080101000c900880800ca1924051561081302000008408026508400c0b8884a10604d5610813028e1020718100000038402028c1026051c20406302000004088071081048c08000000c200000000000384a304098171081038c0a384c8806040032412202002304090185918204c09b2c210260400204c920286b084098142584204c0a328c1026040000040100
  | 2 => 0x3008a90100019048808008c102404002040e2020022a8a10100109420808000002a206000381220200080091010008101880800800244040001812202000140910100188454808006a8804040061081202001b2409010010d048808006aa00404000000e10300230429010000005840c00010244040061115202002120910100016028808000b08040400000000050010205101000164008080040a1a4040060508202
  | 3 => 0xc051010011800880800010144040005802202001328010100016304808008082440400000c5103000008408100016454808006a80c404000580e202000000908100101204808000b00c4040020412202003120b101000c102880800000242060000114102000000508180018028808000b024404004540a2020022a0110100101038808002001440400058812020000c0710100100028808000b20a404000000a102
  | 4 => 0x1028a9010010d02880800c282c404000688120200212051010010d0088080084804404004640a2020020a0910100115038808000002c20400604162020022a0310100081414808000b18a40400264402020032a05101000c5100808000019220400621052020020a07101000c5028808006a824404006010d202001026a90100118028808006c81440400204162020022a201010000a038808008aa004040000081103
  | 5 => 0x3188a90100016354808008481c40400464812020021a0310100109018808006a81440400354022020002c80901001844248080062824404003240a202000800710100081314808008001c4040060109202001b20910100101028808000012a20400434402020021a80101001091008080084a00404000590d2020002c84901000c1048808000101c404001640a202001824090100115048808004a928404000640a202
  | 6 => 0x6288100000250408000010a2040000006103000002a8810000041440800001aa204000001510200000608810000000840800000802040000100102000008488100000454408000021a204000010110200000070810000001840800001022040020509202003200b101000d420480000c882c4040063416202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x5020403020201
  | 6, 0 => 0x14110d1806080b170c161514131104120511100f0804040e0d0c0b0a09080706
  | 6, 1 => 0x292805270d19262511240d232221201f131a1305171e0c061d04061c1b1a1912
  | 6, 2 => 0x4330c3231301712192f0305020b082a052e120b2e2d1a060c2c022b02112a27
  | 6, 3 => 0x53c3b3a391a3804041420172e190411121a0b0d3727361735192e2734
  | 7, 0 => 0x4e0b4d05044c4b44274a492c4847461a1145444319083d4241403f3e0e2c3d11
  | 7, 1 => 0x40552193d395b125a3d59084a3d5804042f57084356553d135453525150134f
  | 7, 2 => 0x693d681a046713580b66653d64633b0462042d3d6160325f045354505e5d5c06
  | 7, 3 => 0xb2c7004136f174c6e2c14066d083d6c1d1a405e06441204043d1a042d4c6b6a
  | 7, 4 => 0x3d73557004044452723d50080e562c0559040b2c582c713d061508042c2c0459
  | 7, 5 => 0x12785b58192c7b7a04325e395944797844773d54130b5c573d0b5b2f76757450
  | 7, 6 => 0x3d6b6a3d1f815e320880087f32047e3d08467d6b242c040b12443d3d6d7c2f12
  | 7, 7 => 0x441a69122c046a87190e86852c17040404040815404484084c801283820b2860
  | 7, 8 => 0x85b4620508b3d13112c044a1f042c8a50897c4a5617174c7008045902178817
  | 7, 9 => 0x7e3d7d1a2c081c2c2c143d440b8d043d08438c3d2c7b1714545a59194a0b0804
  | 7, 10 => 0x110b65448c62915e452c6a1290044204048f6d083d2c190453172c04068e1273
  | 7, 11 => 0x2c700417047c8004209780046b3d19961f501980190411951a946d0406939250
  | 7, 12 => 0x1a9a1a048e503d3d13993d7b0445082d3d428c0e6b080417981c6b461508042c
  | 7, 13 => 0x81c15a2717da1042c086508a0629f903d734a9e171a9d9c3d7e7d3d2c04049b
  | 7, 14 => 0x4c5006a782442c082c3206a613505d0408742ca54c3d0e3d6ba4607f2f5004a3
  | 7, 15 => 0x46710419206b598c1f6d0e320b4504113d804442040446082c6aa82d082f7c3d
  | 7, 16 => 0x80b6ba1432cab3d0808903d737417aa533e6d6404a92c44111c9c498e143d5d
  | 7, 17 => 0x505d19a5196b0859533d19ae2c50157f3d1406083dad6965496d44116b04ac62
  | 7, 18 => 0x43d44b11732043d15802008b05a652c2caf1f6d8262951a044a3d122f80506d
  | 7, 19 => 0x11117c691ab71971080b0408b6b545440bb40b4264128e060e6b3ab33969b273
  | 7, 20 => 0x1219130608434ab808192c193d4c74129c463d5d443e111c201a172d04081308
  | 7, 21 => 0xbd7f09bc1304bb1c0459530411501c4a2c0405a157ba08b9496d4a5517080859
  | 7, 22 => 0xb31939170420b1803d040408117d1f1111571a505a3d502c5d55080452040819
  | 7, 23 => 0x3dc120082c80c08263bf2f1fbe0444176d171a04642d5e6b781a507f1a089517
  | 7, 24 => 0x8c43d6a051a3d44043d716b0410325d3d6dc3c269040f
  | 8, 0 => 0x95042c6d08ca732c08c7952c2c043dc760043d2c2cc9c50413c8c76d3dc6c519
  | 8, 1 => 0x95600b2c0e1a2c17ce08ca4ac615ad08cc2c60cd2c2ccdc82cc711cc040404cb
  | 8, 2 => 0x9560c8733dc6042c2c6004cec5cd126bcd7360cccfc504cc8095ce04cf3d08c7
  | 8, 3 => 0x95d11cca0e08c504d215082c04952c1c8d0804d173d008c7083d0473042c042c
  | 8, 4 => 0x1f3d2c04cf3d042c60122cd20495cec513043d32733d2c174a1aad3d9573040b
  | 8, 5 => 0x731cccd12cd4d304788d3d15082c04cd77082cc50420082c042cccc72c046008
  | 8, 6 => 0x95600817d4d20804cd2c2c6bc7d5cfcc08c86b0bd304c68008c506cd3dc6800e
  | 8, 7 => 0x123dce4a15080459c773c9041c3dad202c04c62c1f0b2c2c73c56cce04082cc9
  | 8, 8 => 0x4043dc60808c7d077042dd104cd080460c5083d04cc8d60c5c63d0ecf77ce4a
  | 8, 9 => 0xd26d2c19ad3dd42cc604cb042004c7d50411081f2c0804732c04d3d62c732c04
  | 8, 10 => 0x2c19084cc713c57373952c2c04043d1195042c1c4cc6082c60086ccbd217c54a
  | 8, 11 => 0x77043d08041a04738dd70408c52cd7042f046b3dca2c2dcc04043d593dc58059
  | 8, 12 => 0x2c6004cdc62c2c6bd1d6cccdc560732004ce049532ccd01f80082c042cce2c3d
  | 8, 13 => 0x8d46c0473042c0404604a172d046004082c19046dd573c51acb042c11d30880
  | 8, 14 => 0x591a602f3d2cd72c04c608ce60328d2c04084c2c084a95cecd4c0495d72f2cc5
  | 8, 15 => 0x2c2c2c3dcbc660190e04cdc62d2f04ceccd604c911087304d004c695598dc504
  | 8, 16 => 0xc895ce3d0404ce6cc5950808042c6d2c04083d6d0495602cc70404cf089532c7
  | 8, 17 => 0x322c0bd4c9c56bcdc61219c50819cc2f0404cd6dd711043dcc95d61a04080460
  | 8, 18 => 0x2c95171a4c2c73c704592c0814d560cd0404cad4ccc61204609504734cce7308
  | 8, 19 => 0x110817952c2ccd80130873cc60592c08040b2cc73d60042cce2c3dd7952c2cce
  | 8, 20 => 0x4122c082c6b1204
  | 9, 0 => 0x2c083d083d2c3d3d083d3d042c3d3d3d043d3d043d3d3d042c3d2c04043d3d08
  | 9, 1 => 0x2c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 7 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 7 s ws hint
  | 2 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 4 => checkCutEntry dom_108 roots_108 5 s ws hint
  | 5 => checkCutEntry dom_124 roots_124 7 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_108 _ hc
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 77 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 77 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_624 : ∀ i, 624 ≤ i → i < 625 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 1 624 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 625 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 z7_576) (range_split z7_592 (range_split z7_608 z7_624))))))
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
private theorem z8_416 : ∀ i, 416 ≤ i → i < 420 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 416 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 420 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 31 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 31 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (340282361929564149525298429455822225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [3, 13]⟩, ⟨.or, [4, 14]⟩, ⟨.and, [6, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105031__k11_aux

theorem PEqualNP.Outside.V_meta_105031__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361929564149525298429455822225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282361929564149525298429455822225408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105031__k11_aux.upper, PEqualNP.Outside.V_meta_105031__k11_aux.lower⟩
