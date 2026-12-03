import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132792__k11_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xb5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0x55f555f555f555f555f555f555f555f555f555f555f555f555f555f555f555f5
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0xf0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3ff0f03f3f
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff00f0ffff
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_37 : Nat := 0x3300000033
def goal_37 : Nat := 0x55555555f5f5f5f555555555f5f5f5f555555555f5f5f5f555555555f5f5f5f5
def roots_37 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff0000fffff0f0ffff
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x9db59db59db59db59db59db59db59db59db59db59db59db59db59db59db59db5
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0xf0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5f0f0b5b5
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf055f500f055f500f055f500f055f500f055f500f055f500f055f500f055f5
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x5555555555f555f55555555555f555f55555555555f555f55555555555f555f5
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xccf03f3fccf03f3fccf03f3fccf03f3fccf03f3fccf03f3fccf03f3fccf03f3f
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x9d9d9d9db5b5b5b59d9d9d9db5b5b5b59d9d9d9db5b5b5b59d9d9d9db5b5b5b5
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5555f0f0f5f500005555f0f0f5f500005555f0f0f5f500005555f0f0f5f5
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff00f0ffff0000ffff00f0ffff0000ffff00f0ffff0000ffff00f0ffff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xccf09db5ccf09db5ccf09db5ccf09db5ccf09db5ccf09db5ccf09db5ccf09db5
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x9d9d9d9d9db59db59d9d9d9d9db59db59d9d9d9d9db59db59d9d9d9d9db59db5
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x555500f055f50000555500f055f50000555500f055f50000555500f055f5
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xcccc9d9df0f0b5b5cccc9d9df0f0b5b5cccc9d9df0f0b5b5cccc9d9df0f0b5b5
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xcccc3f3fccf03f3fcccc3f3fccf03f3fcccc3f3fccf03f3fcccc3f3fccf03f3f
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcccc9d9dccf09db5cccc9d9dccf09db5cccc9d9dccf09db5cccc9d9dccf09db5
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (3, 7), (6, 4), (6, 7)]
def r1sG : List Nat := [1, 1, 3, 6, 3, 6, 6]
def r2sG : List Nat := [0, 5, 2, 2, 7, 4, 7]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x53cc587c
  | 3, 0 => 0xd4bda944c4420860b9c4280c842da32b2598fd711283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5533f0c0cc0fe0aa
  | 0, 1 => 0xee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x530358035373506354033023
  | 4, 0, 0 => 0x5303
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd00f468f85f417
  | 0, 1 => 0x7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5a8f950b836952
  | 0, 1 => 0x5e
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 5 := S_7.noCircuit

namespace S_13
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (13, 5), (9, 8), (13, 12)]
def r1sG : List Nat := [1, 1, 13, 9, 13]
def r2sG : List Nat := [0, 5, 5, 8, 12]
def mpG : Nat := 0x1f
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3300c0c2222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x729f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x62c6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_13 goal_13 := by
    have h0 : isConstB dom_13 goal_13 = false := by decide +kernel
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

end S_13

theorem low_13 : Lower dom_13 roots_13 goal_13 4 := S_13.noCircuit

def isoMv_22 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_22 : Lower dom_22 roots_22 goal_22 5 :=
  lower_iso isoMv_22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_28 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_28 : Lower dom_28 roots_28 goal_28 4 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_37 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_37 : Lower dom_37 roots_37 goal_37 4 :=
  lower_iso isoMv_37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

def isoMv_52 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13

namespace S_15
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (3, 7), (3, 11), (6, 4), (13, 5), (6, 7), (9, 8), (9, 11), (14, 10), (13, 12), (14, 12), (13, 15), (14, 15)]
def r1sG : List Nat := [1, 1, 3, 6, 3, 3, 6, 13, 6, 9, 9, 14, 13, 14, 13, 14]
def r2sG : List Nat := [0, 5, 2, 2, 7, 11, 4, 5, 7, 8, 11, 10, 12, 12, 15, 15]
def mpG : Nat := 0xffff
def pool6G : List Nat := [14349703839744]
def xsM : List Nat := roots_15.map (· &&& dom_15)
def goalM : Nat := goal_15 &&& dom_15
def NN : Nat → Nat
  | 4 => 7
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef610454ebcf1a94b387430880d7527a7b9564e86d68f1ca59359c2e
  | 5, 0 => 0xfd8d7772db2daeb8d5ebc1269a7ddb10402082922515589322bb94080fdaabe907006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa3333ff55f0f0ff00cccc55550f0f
  | 0, 1 => 0xeeeefcfce0e0fafaa0a0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x542743a2743928437604341645421432104
  | 5, 0, 0 => 0x3476403270403421434270534271539427534c2753427853b4275
  | 6, 0, 0 => 0x34274
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 16 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x56b75683ffc8f9c8fe80a97ca9480637
  | 0, 1 => 0xfffff9fcf9c8ffff5080
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc5b232c3fe6df1d2fe20cd3c3a4d0e2d
  | 0, 1 => 0xcdbefdfec192f5f2c192
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 5 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 13
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf9c4dd13f320d3cad43eee95c7d0175bbc66d40b9a070b5194c51dbf7467eb3b5f3226f057e3d3b0520822814cc634ef29bc8302
  | 5, 0 => 0xef2c2d88cebe4779cb5d2961c43dd8e272cf6ba861952de657e3d3b0366ccbf5365e6ce42c89b5bf16bd3049129291b90c3cc1b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61000000a10021000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30c4463688
  | 5, 0 => 0x36186c36db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_15 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_15 goalM u ys) : RunD dom_15 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_15 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
  scr dom_15 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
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

end S_15

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S_15.noCircuit

theorem low_23 : Lower dom_23 roots_23 goal_23 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaa00aa, 0, 1)] (by decide +kernel) (by decide +kernel) low_22

theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_28

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x330000003300, 5, 13)] (by decide +kernel) (by decide +kernel) low_37

def isoMv_30 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_30 : Lower dom_30 roots_30 goal_30 7 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_39 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_39 : Lower dom_39 roots_39 goal_39 7 :=
  lower_iso isoMv_39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_53 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29

def isoMv_60 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_60 : Lower dom_60 roots_60 goal_60 5 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45

namespace S_31
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (1, 5), (3, 2), (6, 2), (18, 2), (3, 7), (3, 11), (6, 4), (13, 5), (6, 7), (6, 22), (9, 8), (24, 8), (9, 11), (14, 10), (13, 12), (14, 12), (28, 12), (13, 15), (14, 15), (14, 30), (16, 20), (17, 21), (18, 22), (18, 26), (19, 23), (19, 27), (28, 20), (29, 21), (24, 26), (25, 27), (28, 30), (29, 31)]
def r1sG : List Nat := [1, 16, 1, 3, 6, 18, 3, 3, 6, 13, 6, 6, 9, 24, 9, 14, 13, 14, 28, 13, 14, 14, 16, 17, 18, 18, 19, 19, 28, 29, 24, 25, 28, 29]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 7, 11, 4, 5, 7, 22, 8, 8, 11, 10, 12, 12, 12, 15, 15, 30, 20, 21, 22, 26, 23, 27, 20, 21, 26, 27, 30, 31]
def mpG : Nat := 0x3ffffffff
def pool6G : List Nat := [32010877796352]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 3 => 4
  | 4 => 97
  | 5 => 144
  | 6 => 54
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xde2d4ee27fc3c66e2329a18a03b15a76
  | 4, 0 => 0x9eec6ea29db46ecf9c68cbdc9c0b65639ada912595530b969511b8409008dda98f4f02aa8c1c661e8b1355428ab095c9892668c288d9593087bc940c83503da38162e3b4814198107d084b697b647a6d79cd614971bddd616ca9484a6a2f63d4674f87eb64d71bf46419c6fb63a9b5a561e31a37601bdb6c5f2295c75c241b2f5b9469475adbac8159c4025357881a5656f0af104ea465734adcb12c45899cb24131f508372a8ce031aea0812bc03aa92b72f21f2475586a1e6febbd1cedc4c518f1925418343d5b178dfd6f1712b58b16908bfc15e54f3c141eb3ce1254f2a612152b960f24b5ce0ef3340d05f02743031f209d019a917601039c6800779b55
  | 4, 1 => 0xfed676d2fbe3360cf74784cbf50e0b3bf31965cdf25ac386efa6fe1bee98b67eee5bdcb2ed039172e999f86fe31771ffe28cab70e1cf5677e0363bf3da9f6eced580fa75d16e0af6cd2721b0c653f263c53494b7be2f5632bcb47ee9bbf5dca2ba1e32abb9e86cecb748a027b0062d14abfa8beaa6c668dba45fc561a01b6fe09f5b1ae2
  | 5, 0 => 0x7440203372dec83172d7759b70da52d26e3176396ae21fdd6904d6c3684f55aa61e31a37611434a25f03700f5c1d7bc85bc485195ac147d1568bb7a5557349f85402f09d52efcec1524d5a5a518627bf514a9f844bb646a149fb68f747b261b547ae9ef64782930d46420f5b4598049e44f3df8943aabfe9425903ee41f7bea041229c28408bca6c405b698d3fbdc28e3e4772fb3851c3f638474d12328c97243248e3cb2e2976c8299415561f3997341e33f1491c6afd6b1be873761af2adee1aeac2041712b58b16556092163dfcc41455c80c141eb3ce14062ce613c35f2f13060a36107340030f331dba0edbbe310e6c83b40abdb54405a09e1f02ff4800
  | 5, 1 => 0xde230862ddae8bb6db59c1c8d876d74dd75b116ad554551bd4b214e0d3d22e23cf3bb73bce7266cdca7d7bd8ca587324c7dfbbfcc5d79d6bc5c6e594c450c52dc40c5dcfc22b62bdc0e882aebc6c4519ba462407b7d511e1b5bae030b3d62b0db2e19f9dabdf0644abd287d2ab600477a988eb82a92d9055a8afba51a749a4d2a5ebf826a57d1fdca5404610a4965d1da14706c1a0b7e7cea04d3d609fed6bbf9f0f05ed9eb43c8e9dcd61b49bd592069b0f08d998b3bfd598863baa93f38c40930ed302917d8e3e8d0825c88caeb6fb8bb2d17d8af42f3687d0541586bc69f1863a458f81702afd7f62bb477e3ed97a7b117c1179c97104775fa194756660bf
  | 5, 2 => 0xfcf4a01afc9c9bdefc5b62b0fa436e6bf87da8f2f71135caf13a8904f1084e59f07be6bded2c9061ea99c62ee75e2874e6583977e4c830bbe245beeee243ed28
  | 6, 0 => 0xfe96cb13fe66fc6bf93d6d4cef362d54e065105fdbcfaeedd1cf2b62cd39c9f0cb3a316acaea9644c9ea7394c879965bb9e3b15eb5f63518b127d7c9a2b780549f6829f89cd55fc5992a284c8f5b40ab7cab4ef27b352e8b712a8d656ea7deb06aba946b6a10ab7862c36fa262446dd56011f9b35f9423af5e2e0e30579c512c54b1cb1252b9fb6452290556506e7d914f6aa5084d4aa2704ad7f59e43b927d5439320593f43bf5f33abc4942b24899129bbdef927bebc302515df9721c6893b1fe940211301e5260cfce1680ae759fb03c1c15600dfd255
  | 7, 0 => 0xea902df2c3e14ac6974979bd92b4184b7f5dffb96831ceaf599be9b2564c9356258c480e090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaac3c3c3c3f0f0f0f0cccc99990f0f5a5aff00ff00f0f0a5a5cccccccc
  | 0, 1 => 0xfcfca8a8c0c0c0c0ccc0ccc000005555fffffafafff0aaa0ff00ee00f0f0e0e0
  | 0, 2 => 0xff00ff50ff00ff55f0f0f0e0ffc0ffc0f0f0a0a000ff00ff003f003fcccc8888
  | 0, 3 => 0xfff0fff0f0c0f0c0ff00aa00333333330f0f0f0ffcfcfcfcfc00fc0000001111
  | 0, 4 => 0xcccccdcd00ff00aaccccc8c8f0f0f5f500005050cc00cc44ffffeeee03030303
  | 0, 5 => 0xff03ff0333333232cccfcccf0f0f5f5fffc0eac00f0f0e0eff00fa00ff00af00
  | 0, 6 => 0xffffeaeaffff0000aaaaaaaaf0f0f1f133303330ff00ff1100fc00fcfcfcecec
  | 0, 7 => 0x50500ff00eeccccdddd00004444ccffcceeff00ff440f0f1f1fffc0aa80
  | 0, 8 => 0xf0f0f0a030303030ff00ff0500ff00facfcfcfcf0c0c0c0cffffafaf0f0f0a0a
  | 0, 9 => 0xffccffccffccaa88ff0fff0f33332222fff0ffa0fffffefe00330033000f000f
  | 0, 10 => 0xfcfcf8f8ffffffeeffccff88fffcfffc00000055ffffffaafffffffa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xe0831820a10c100066080803
  | 4, 0, 0 => 0xe7440040e74e1b40e68c8e40e084004041481840e5c28040e5828040e08a804281400c4164c01240e1401140e0841040e0878e4041468c4162810040e244004
  | 4, 0, 1 => 0xe082a7416089a540e089a540e6429c40e00da640e5801b40e1529241674980404900234041510c4321400c4420881b43a14e0c40e0872040e6401b40e7cf004
  | 4, 0, 2 => 0xebc28040e742a540e082ae40e082ad4160802c40eac28040e7c12540a0130c40e687124042000c40470d8c42e1400c42c1400c40e0802a416a498040ea001b4
  | 4, 0, 3 => 0x6e0898040e74d0e42c00d8c40e6428e40ea42a540e582a246c0833540e14e2640e09a0040e2401b40e082b340e0841c40ec828040e1403140e5829c40e0980e4
  | 4, 0, 4 => 0x521400c4041528c40e1403e40e2429c40ea401b442148124006c90c40415ebc40e0929b4160899c40e15da64741400c40e0803940ee0280442084104121400c4
  | 4, 0, 5 => 0xf1428040ea429c40a7090c4427429043a00d8c40e1404440e0a1c240e0869b482080404046870c42c1510c40e2001240e70d924044c03f4422429042c14e0c4
  | 4, 0, 6 => 0xe5001b4
  | 5, 0, 0 => 0xe08d0036a00382100100070470da020a00e0c50e0829c8ca003960a0103820a780287041440050e0829c36a843820a714385004092873a1400e56c642b538a1c293004945873a1402870400e1b5
  | 5, 0, 1 => 0xe7429300b043820a0145820a4c02b60a01ab15161c10036a1c10586015b2f0a01aa82481400c56c082ad6aa08d05003140020a70620b0ea428056c6873524a00385009903850048628b0e082a55
  | 5, 0, 2 => 0xe08d0538ad8c851cd5439d0a00628b041400c50e082bd00a84382100143820a024a87041404850e0878500a1c1001c6d4b020a0062873a1401050e082c700a0058226010382006e12b60415ab35
  | 5, 0, 3 => 0xe7e78500a1e7020a0143828600da879a082805001c01b2481c280364943820a0102a10e14012500582801881c10501315b8704140287346428050e0828046a082801c3143cb041402ca0e082805
  | 5, 0, 4 => 0xe08280a4a0828020314105260062873e0801b5421c10520a1c100363168870400dad00e082805421c48500a002802431000704152a07040081b5821c10036a1c113006d45870414e287041402c5
  | 5, 0, 5 => 0x41400c78ad81436b095b021ad4da800e7401b40e7428036a1c105011943820a01fa9f041400c50415e8018a8439d0a01439f04146a800e08d0e4a20828018ad9a9c36494382341472870a00e125
  | 5, 0, 6 => 0xe0829c18a1c105006168870414e2cf041400c50f4c10500a00e8500311b1400d4da800e0828d40e0829338a1cd05004943820a0202879a0801b5041400c46a1e782006d4394041402800e14e124
  | 5, 0, 7 => 0x161c11300a0039d0a711b021cd502870a007125421c10036ad8c806a6d43820a7262b63e780355161c28024ad8d191cd543d4041402873a1401c50e0980500ad82806a45439f0414e2800e502804
  | 5, 0, 8 => 0xe0ab0500a1c5020a0143960a0062873e0800e50e5810500b543820a0140210414820b0e7c1005000801b18808280363150820a006287044c00e50e0801b80a1c1240a0143cf0414e2873a682805
  | 6, 0, 0 => 0x6c1403538498007041401056c7c1006a6d800704149805000038500491b1f9e1403566c0a1806a6d9b4d0414035600d803536495b0500d4d9266c082806a819b1a32140356001c10500395b023415a9c6002c3820a015b020a01ac96
  | 6, 0, 1 => 0x6d4c10500d580079e08280500d81051ad540000e7428046c682806a499b4d0401a9b66d3c1006a6d9b140414035600d82b538495b020a01ac666c7c1051ad5803604687355001cf820a014007041400c56c08d051cd580510e082805
  | 6, 0, 2 => 0x6c08d006a6d803604d4e1b56c082b539199b020a7803566c082b5386d8007041401c56c08035386d8000041400c46c7c1001cd580000e0801b4001c105006d40210e0828056d3c1056a719b050039a9266c7c1056a71803628140355
  | 6, 0, 3 => 0x6c082806b219b020039a9b66c0803537099b020b0c0356001c11a0a0140000e0829c4
  | 7, 0, 0 => 0xd82806a495b020a0073566c08d0500d580360415a9c56c082806a7180000e08280400d81006a6d5b020a01a9b66d3c10500d59b1f04140356
  | 8, 0, 0 => 0x3604140355
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff35cbbcc0f2fd17cc0fe3c400f0000e833fcbf7fff03ff200cc03408000f328df8
  | 0, 1 => 0xcfc340ba000328d10000ca344000328d10ffffffffff00d7200fc0ffc803303f8f10
  | 0, 2 => 0xfc0fffc43f03fff10cc0fe3c43f03fff10cc03408000fc00dff03f0003bc0f0000e8
  | 0, 3 => 0xfc0fffc43303f8f10fc035c803f0cd720733f01c3bf3f3f8ff8cc0fe080000000000
  | 0, 4 => 0x3cca37e00fc000ef03cca37e3303f8f10000ca344000328d10ffffffffcc0c07007
  | 0, 5 => 0xfc3ffc81ff0cd720703fca37fccff2fdfffc0fffc40cfc070effc0ffc803f00d7200
  | 0, 6 => 0xfffffffffffc42022ab2254b37303f8f10fc035c803f03ff20003c0037e33f3f8ff8
  | 0, 7 => 0xfc00dff03cca37e000328d1003fca37fff03fff1033f01c3bff00d7200
  | 0, 8 => 0xcc0fe0803300d0200fc0ffc8000fc00dff33fcbf7fc0f0000e8fff35cbbccfc070ef
  | 0, 9 => 0xffcffffe3ff0d72e8fffffcbbff0cd7207fc0ffc803ffffffff00300001c0fc000ef
  | 0, 10 => 0x33f3f8ff8fffffffffff3ff2e8ffcffffe000000d10fffffcbbfffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffe13b1305383c43cd7fc3d13cf3f7dc33281d0603ca3ff080cd7e2f9ffcf38ccf8
  | 0, 1 => 0xfffe13b1305380c40f3ce333000007b13bffffd3f13fff84ec4f28e3020335f80e44
  | 0, 2 => 0xf28ffc603ca3ff1bbcd7fc3913cf3ffcc0cd7e0391035c00f7f0c3000cffcf384cc0
  | 0, 3 => 0xfffffff13053f0c40f28e1020030c7330732803c2efffffcffcf28ff020000073103
  | 0, 4 => 0xf3ce3f3ec35c00e44f3ce1330335ffbf7f0001c0403ca38c0b8fffe33bf000003003
  | 0, 5 => 0xf28ffc20c30c70304f3ce333ecca07f1bbf3ce13300ca00c0b8f28fd0203ca38f080
  | 0, 6 => 0xfffe13b13ffe00800ab2611b1335ff3f470c31ccc13ca3ff1830d7003df3fff8cefc
  | 0, 7 => 0x2c0ec35c00e7cf3cfff7ec00008038fffe33bf3ca3ff0b83281fc6efcf384cc0
  | 0, 8 => 0xcd7fc391030c70304f28ffc2ec35c00f44f3ce3f3ecca00c0b8fffe3fbfcca004080
  | 0, 9 => 0xf3cfff3e3cf384cc0f28ffc2ec30c00204ffffffb13ffffcffc0c3000c1c0000003b
  | 0, 10 => 0x3ffff4fc4ffffffbf3cf3ffcc0ffffffff00000013bffffffb13ffffffc4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 34 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 34 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 87 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 87 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 87 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 87 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 59
  | 5 => 117
  | 6 => 106
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa756752f7f48884f7a9ed1ef664207af444166fefa84d8fef36e865edc9b5c0e9662677e9031e63dbcfaeedd5ed45eac450c52dc1b4b10dc179dd7ab86521c1b7d511e1b5f63518b5b507d6b3d62b0db38df70cb368994eb344041bb190cdc4a9202ed6a8d9ccc5a2b78054a21307539e29167089a2f3a8830052f07f62bb477f5020f27a81d00a726ce0f1714db7eb70f031906a1ac9406a10ab7864f894415fe43d4256dc147c565e3e783cbb067237eea56b33abc494335d0fbe284f16fe26e1e459219e698a1fd61d7d1d43d5911c6afd6b1c3d9a4f1a8aa58d18c690600ff5218b06fd896c01086a84
  | 5, 0 => 0x78991a6b7086bb796c0ca2b56aba946b691bd7e6687537226831ceaf680899b16757430966d2367165cf2021626545b7623f71866085dbc95df34bbc5a870fa6599be9b2598c3bee58f770b1582791bd56579c51550d7fce5407e21f53f9558e52906b5d5196b479506e7d914f297f394ab8c58849cb1616488542c2429d20cf3e57034a3b81bd343a21d49536348a5035f5a99d353bec8734ad95d131ec962b2f7a4f5f2ee2d91029514a4f27338acc216ee10d1f16380d1da2fb3b1c5662d71b95d5b91ae126f519b6f8f018c49855180ab9b81356027010b2e77d103ad6210dc07dda0d42a7d60aac0ce009004a4508c199fe08b77ad807d3524900b557fb
  | 5, 1 => 0xfbda5320f3b962cbefddc0cfeed30ec9ed7c889bea902df2e64ab340e46bd677e3ea3a18dde47072da3dd3d7d6ba86dbd60325f5d32203adcfaaf9becd2a1c2ccc43e874c879965bc8492f3cc6d98ae9c20d80dabde1f2cab8d6d1d6b7570813b4ffd39db4b136c0b3f4e517b344041baed8f1e2ae8e567cab287fcda89fba11a55063b5a2195a66a080127b9f6829f89f0a5ab39c3407059981d60899102be492b4184b90fd6cdf8cfeaf358cd1af488ba899f688f55241887f797483a9a48d809ac1a67da225297c5f7a3c7b352e8b7a7a21f8
  | 6, 0 => 0x6ad94e7566bb133665d903666432baff5f84236f5c34cd135b4f406c58e6f25c58af978457647bd9573d8064564c93565606e48855eec411522a38b64f6731104e6fa09c4c17dab44975830c47e1d63d47bdfd5c46261df44538f19844686d6243e31893428d035441e99b3c3f63e2d23f4a3df7377f2b0434868e87315e8b5630b117c62eb518e42e71161b2d2c60c42c56ab272c4f21532b00d0ed27b9bfe125bdec56200041441f16380d1e69702e1e3bac671e2551cb1ceeb5ef1b578f6c1b2ce852197bee941949af15180ab9b8151f25271463a74f117fcf9b116b790411294ff41070a54c105d54730974d4bb0728aace03732ac5019d2ee6010445e9
  | 6, 1 => 0xf9818a2df414322bf1063df3e9a3dbc4e6e92f68e20eb7c4de17f42ad8534a6bd62d35d8d4876499d33acc35ceef2316ca5afc2cca3a6bcebfe4b3a3beb7bba7b799c159af7e52acaf19960bade2fa2faa9dcc29a252f9229fb822329eb86ca49e13164a9d7cd1db9acea37691c7c61d91223d358ce78f538508766b840e858a82e681a380abcf997f95d5887f5dffb97f2d989a7e5120317308fdf96f92c96d6be43cfb6afb079f
  | 7, 0 => 0xceef2316b98e80869dcd98c68fd54a8762f72036569c8b9034b0cb8f2c35619121a8620b1f16380d1e29e5df14e17f6b0d59fc0a0ab33ff309e2bbbd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x240800000000000c0048880408000180a205002004290200000038410000101440800104402040020a60900000000000000000000008000000a1040000c05102000d121081400000142000000084100000006088000002038810006089040148414c13000000c0710200109304800006401c408003040a20000014071020010830480000001822060030406200000000000080000000008006090840000048c1200
  | 1 => 0x822080000084105000006288280000214414000010a208000000e1050000003082800001004100000102208000000a10500000000028000032441400821824000000002104001824290000002018810000000c2000000006104
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2080801411410ca0090c02012051c61040c50c3103082040
  | 4, 1 => 0x1440010c820214e0823421401c104014014c10b
  | 5, 0 => 0x6053d05cf00f09758f2153cf3d318f5044d24503cf14f08f
  | 5, 1 => 0x7cf09015e54a11d00571b1444c54426d13d920368f3d960f
  | 5, 2 => 0x4221483cf3de8503cf00280100f3d914f7842050c5045788
  | 5, 3 => 0x51007804cf94314878585e14f923784
  | 6, 0 => 0xbe4b249ee92b99e56b868a29aed78fb2baa1a5ea119e45a6
  | 6, 1 => 0x5a09d5596530a1eae0ad05203e0ade9208205a181e9de596
  | 6, 2 => 0x59482159e5aab2c5a43e09a85ab45e51ec60b245a4b31464
  | 6, 3 => 0x5a05ac3e7591516
  | 7, 0 => 0x16556567595555567555555
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 2 => checkCutEntry dom_28 roots_28 4 s ws hint
  | 3 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 4 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 5 => checkCutEntry dom_15 roots_15 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 97 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 97 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5 : ∀ i, 0 ≤ i → i < 144 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z7 : ∀ i, 0 ≤ i → i < 10 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 9 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 9 := S_31.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(1, 0), (1, 5), (3, 2), (6, 2), (3, 7), (3, 11), (3, 35), (6, 4), (13, 5), (37, 5), (6, 7), (9, 8), (9, 11), (14, 10), (13, 12), (14, 12), (13, 15), (14, 15), (33, 32), (33, 35), (38, 34), (37, 36), (38, 36), (37, 39), (38, 39), (41, 40), (41, 43), (46, 42), (45, 44), (46, 44), (45, 47), (46, 47)]
def r1sG : List Nat := [1, 1, 3, 6, 3, 3, 3, 6, 13, 37, 6, 9, 9, 14, 13, 14, 13, 14, 33, 33, 38, 37, 38, 37, 38, 41, 41, 46, 45, 46, 45, 46]
def r2sG : List Nat := [0, 5, 2, 2, 7, 11, 35, 4, 5, 5, 7, 8, 11, 10, 12, 12, 15, 15, 32, 35, 34, 36, 36, 39, 39, 40, 43, 42, 44, 44, 47, 47]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [49672051752960]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 4
  | 4 => 100
  | 5 => 173
  | 6 => 86
  | 7 => 13
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf2aca906eabe655a4eb641a00ab64cc7
  | 4, 0 => 0xa514d2aba506743ba4fdc9fea4afc95da391d068a3150acaa1f82629a05058049f7d31929e0a3f999b8d252c9ae3213c957296709543d87b8edada4d8cf36b798aec6ceb8a687dec875d5edd842b9dc1824c119e7b9e7c9778d0a4d0775d53ab76796cda74c0d91e7474ceca6f0461f46ed97e4f6e9a9edc6872207d63dca7ff629fe1f45a41999c5a27d97259135039545d3a23541e6a5b54112fcf537d59f152318e884f97cae045d6f2834215e40b3e4448133ba064f2389050dc38365f642a019eb729f9a3e2247a0f88239628b72359d6e2233e57bb20cb662b1fb6dcf21e2cd9e719ba6a6317ede2191108ca6b1049e681095539cd033db2e601c24e4c
  | 4, 1 => 0xf3339c27f3148c5ff0c49899e8bd20cfe5f8ad4ee4e6e708e3f2e04fdf1364acddcfb10edc7cb563dbe2d53bdab0aad9da5fd2f8d2af18a8d2918d02d24582aed102517dd07692bfd06d28c7cf620986cdd9391dcc49f1a8c08b070cc05c2603bd0bf766b993fde5b4404de7b1ef1e3fae92ffd5ad476f6aad24ddbfac520a3baafb1696a94bda98a8a22d69a67fb19e
  | 5, 0 => 0x5f9de47a5e070a565a44ded55a23c6f759b3c65157063b515328c33950c592bb506e7f2e50301e9b4fc4e20e4e53138a4db56c2d4bfc22cd4bc014ee4a653db24a4a7f5e484c45ec4829bb4047e77d9745bf42a242fb9d4941be5d693cd9cc8d3adc7f72398be1c3394d43ed387d94c1321a0774312099a330ef05e92c702c982a05c55e285adb67243386d523f801ef227f40f822612056222afaa9200595ec1e84aae31d833e0f1ca0e68e1aa6f51a1a68948719bdaf9c19ba6a63181b0db51729fc9915a6b1031510fed214950a7913973b22125612f011aa5f4f11197b07102c4e5310275d0c0a9fcc3d0712427906f6f7920483a5bf0215b14e00457f16
  | 5, 1 => 0xb6b56476af3453a0ae96469fad070b1aab3a2835a835f196a78c522fa680d46fa5c0864ca4cbec08a4a0cdeba432bc8fa31362bea2a82631a0db434c9eaf94189e105a449debe7fd9d2dc38199960e2096ded7a49442bd8993ce946a9295f65e91e2d023919b390390f5ae678f6cddfe8edada4d8ebfb9cd8d307e488d26087a8b60d8e48ae3c3c689f6c5c9890064c084836ebd841805d9828e177e7e9f9c477dd649d07bda87767b27a2c6796a003f7610912e75bf2429737764e7730e800b718d9f247167ef067026a4b66f536bd76e6b327b6e57daf06e0bd09c6dfd02376d4bd8aa6a35d24a6a0d40bc6813567f66916edf63d22053638bcb0a638b5636
  | 5, 2 => 0xffd7ecf4ffc1d7e1fb289202fa23f5bdf87255b9f7217f6ef6a8a284f64fd9eef4be7da7f2ff7ab0ed836706eb8d48c3e6b53b7fe5ac871ce3f2e04fe3d50daae254b0cde25383a1e1e8b9bde14a81d3de232bc8dd0bcb8edc7a4127d98186fad766b2e0d5e9e9cbd5e13f8ed4d56092d3fbc611d1b8329ecc0931e6cb36deb8c8f3d551c7aa5a37c6274e0bc4d157c7c355f32dc22edb74c0b3f6ffbe174ce0bdf07b17bca82c93bc61b6afb9f327d5b7847a35
  | 6, 0 => 0xb8b5244fb855a192b83c4765b7e37ecfb6522288b4931f91a848e060a568b28ba522d89fa3e855ae9fb6d0a998fa57c19774e46f96690573958f6af28d9cd6c78cca8399802cc7c67f841ff87df55b907daf07ab7b86ccb66e9aaffb6ccdcd16643bcb12626ee82d604338f95ec16862534ac823532edde4506e7f2e4ec423294c7768a74b8a6aaa4a5c948d4617139e43fc3f843d6e2c573afda5203752c90a358961f53321440530e710b82feb7fd12f9f757d2ba0e59d2a8607bb234af11a1bd883b61bb76bd8199c97be14bc681a115886ef0fa8ef620f49110e0f3db2d50e0202b80d2e3cf40bde243f09dfeacd09c3502509bd6021097b22780352024a
  | 6, 1 => 0xfe6d716efb1f86a4fae0e8cef7f66588f3adac55ee03d179e412e5d9e3be9f8adf16e2f0ddfd7baadb51547dd8bda17ad6a2cd60d628af5ad2ad1fe8cc33711ec8a5e75ac6174aa0c1d923f7bfbe4fddba4af8d1ba05fa9a
  | 7, 0 => 0xec19ac9cdb303c9fd0d157b6cec1e1d5cb56f506983672418151f4be7bde9db279c3c9983f42ac8c14de6d040bf0396e058fe465
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc3c30000c3c3aaaa0000aaaa5a5a00005a5af0f00000f0f0999900009999ffff0000ff00cccc0000cccca5a50000a5a5
  | 0, 1 => 0xffffff00000000ff000000ff00cccc0000cc44555500005555323200003232c8c80000c8c80f0f00000f0f
  | 0, 2 => 0xe0e00000e0e0fcfc0000fcfcc0c00000c0c0aaaa0000aa00ffff0000ff55333300003333eeee0000eeee888800008888
  | 0, 3 => 0xafaf0000afaf0a0a00000a0acccc0000ccc0fafa0000fa00f5f50000f5f5505000005050fcfc0000fc00eeee0000ee00
  | 0, 4 => 0xeea0a00000a0a00e0e00000e0e0000000000aafafa0000fafaaaaa0000aaa0ffff0000ff50ffff0000ff03
  | 0, 5 => 0xc0c00000c0cffff0000ff44050500000505ffff0000ff11afaf0000af00eaea0000eac0333300003330f1f10000f1f1
  | 0, 6 => 0xfcdddd0000dddd4444000044440000000000faaaaa0000aa80ffff0000fff0f0f00000f0c0cfcf0000cfcf
  | 0, 7 => 0x3f1f1f00001f1feaea0000eaeaffff0000ff05ecec0000ecec030300000303cccc0000cccfffff0000ffc0
  | 0, 8 => 0xff050000ff05ff110000ff11cccc0000cceecdcd0000cdcdf0f00000f0e0111100001111a8a80000a8a85f5f00005f5f
  | 0, 9 => 0xffff0000ffccffff0000ffa0ffff0000fffaaaaa0000aa88303000003030ffff00005555ff550000ff55ffff0000ff0f
  | 0, 10 => 0xffff0000fffc222200002222ff500000ff50ff030000ff03ffc00000ffc0f8f80000f8f8fefe0000fefeffff0000ffaa
  | 0, 11 => 0xf0f00000f0a0000000000033ffff0000ffee00000000005500000000000fffff0000ff88ffff00004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x41c31820214c104066080803
  | 4, 0, 0 => 0x381008b4046c09a42610592432103124300430842c64a8640844c1040444b9042c54314426100864042c9084084480f41c342034041060b4041030a404243084
  | 4, 0, 1 => 0x48c4a6426103124086008b4045c08b4381048640c4840f446700a640404325408189244048c0a24421008b4401008640404f9e402505884041048b404743084
  | 4, 0, 2 => 0x82c90f4040532d4581008640458a8b402ac30844210086408a808642604588432043084082430f4460530f40410e8b40844a1040410329404a0086408043274
  | 4, 0, 3 => 0x2184244305c0864045c31040411c86470043084080433740411b3543810312408043344044480840804333464c4086404c032f42e0430f4045c08645c1008b4
  | 4, 0, 4 => 0x48c0c041c340804080433f42c5430f4040433e404f40a641c3438640c509084048d3124321008b4260430841c34085478100864261060b404eca864045433a4
  | 4, 0, 5 => 0x4122064050c0864261008b426106064022c40f40410842408045a4464084864701008b404543414082431444604a26404243264086031243210a864045c3124
  | 4, 0, 6 => 0x380430842e0431440914324408505924
  | 5, 0, 0 => 0x48c20624a10086163d470d02192a820804588500043081e9201040219400402192202021890852c100861ea01c040219000208448202080459a51d1c2010ca0808610bd47460804328208443125
  | 5, 0, 1 => 0x1c354010cb381040219470d4625328422043145041008682b34104021941047a043284021930f5001031424808201202d4104021a628e1a5c08b5943420b24a082010d2d40130804324a92100865
  | 5, 0, 2 => 0x45820624a0a90402194104022daa82080459251c34b1516ac81230219415108043282080431a5461008628a08d84022d4123021932d00410312504c008610aca784021942012a187a8208d80865
  | 5, 0, 3 => 0x1c3489010a4e504022d41040c4a5a820819312508043101ea386b00cbd411102184284021840f51c34b810cb286840c4941040c2c92b20410e8650008312108386814cb5475302184280080458f4
  | 5, 0, 4 => 0x4043083ca000862821070d46989282361008651d5420116a00104121900024605321608043145943408b10a386bb2a1941230218428e1a5433a51c34b8620ac81040c49470d08d9aa8ea8100865
  | 5, 0, 5 => 0xa00808610a082062421410422045ad704100865000820b24810086243d475308045a8e1a0433e508043144ca082010d59470d7a053282080434059e0820624a0809f0c2142010c505a9632100865
  | 5, 0, 6 => 0x1c3421084a082010d694116021842d90410086564080950ca386950d0549ca0804328e1a243265260820116a082010d09470d2e18928e1a8c0c050008b810c8100950c5141012a1932d81a1008b5
  | 5, 0, 7 => 0x640808610a4c2010c2d42010c50428202193085048c2014ca00201282d070d091032dc04100865900808610a001043a190104021ada8eaa100865943408610a080861621412308045a8208c00865
  | 5, 0, 8 => 0x410086baa0821702194123082432cf0404308526082010ca108810c3d470d0818528e1a243085a00820116a00206243d1c02080432820254308546702010ca08206255940022c5432040218a105
  | 5, 0, 9 => 0x412f010ca00984022d010402985a820804f865952420116a100862849470d225c8282080431e546100861ea082310219470d16484280040458840844c010ca082110c4141112e0432822c1008b5
  | 5, 0, 10 => 0xe1a04f9e59e0820116a082010c89470d08245a8208ec086504582150ca08236022d41040219d2820804a8b504100865aac8104022d470d3604d28202188085
  | 6, 0, 0 => 0x1c34206252d870d0819312600082010c99470d220430861c342061649804a1a100865003868624214002080430b5003a484022d4000040430841c34b040c49870da41008660008b040219470d08045b561c342011649870da2100866
  | 6, 0, 1 => 0x1c342062421870d084408b600082010c21400e1a1059250000104022d070d080435661c342010d01870d027c3086013c1040219470d021841e61c34d840219800e1a10486500386a30299470d4604308600082012a19403204100865
  | 6, 0, 2 => 0x1c3518412198000080430f41c340950c21870d0818956600082010c49400e1a58a8651c340864c21870d46100a661c340861621870d461008b61c342300219870d2c04308600082010c41470d0804342600386970219470d02543266
  | 6, 0, 3 => 0x1c34b042a19800ea61008651c34236022d870d080433a61c342012a2d870d080432d61c340862021870d080530b694342010c2d870d0804f8661c342010c79800e1a0458851c342110c41870d225c08661c34b04022d870d085c0866
  | 6, 0, 4 => 0x1c342010d05870d08f408661c34201202d8000080431441c342010d2d870d4610312600091840219470d080458861c340862421800e1a1089051c342011669870d021842f61c342110c4980020844086500001040c49070d08ec0866
  | 6, 0, 5 => 0x1c342010c69870d361008b61c351810c998050041008651c358010c21870d08d80866
  | 7, 0, 0 => 0x70d0804a8661c342010c99870d080430b600386810c21470d2c1008661c351840219870d0844086600386840c494000041008641c342010c49870d080431061c342010c21800e1a1008b5
  | 8, 0, 0 => 0xe1a100865
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaf5ebc8b56ad5b77af5ebcfff9f3e78800000074fffffb00a952a4fc50a14300
  | 0, 1 => 0x4fffffc0200fe03f900a952a488a952a48856ad5b03a952a4fc060c1877
  | 0, 2 => 0xf9f3e788f9f3e7fca952a48856ad5b00ffffff8856ad5b03ffffffff00000074
  | 0, 3 => 0x56ad5b77060c1877a952a488fffffb00f9f3e788a952a488f9f3e300fffffb00
  | 0, 4 => 0x4ff50a14300060c187700000077ffffffff56ad5b00ffffff88fffffb03
  | 0, 5 => 0x74ffffff8800000000fffffb0056ad5b00ffffff8856ad5b00f9f3e788
  | 0, 6 => 0x4fca952a4fca952a488000004ff56ad5b00ffffff88f9f3e788af5ebcff
  | 0, 7 => 0x77060c1877fffffffffffffb00f9f3e7fc060c1803a952a4ffffffff88
  | 0, 8 => 0xfe03f900fe03f900a952a4ffa952a4fcf9f3e7880000000050a14374af5ebcff
  | 0, 9 => 0xfffffffcfffffb00ffffffff56ad5b7450a14300fffea688ff53fd88fffffb77
  | 0, 10 => 0xfffffffc56ad5b03ff53fd88fe0ff903ff53fd88f9f3e7fcfffffffffffffb77
  | 0, 11 => 0xf9f3e30000000003ffffffff0000048800000077fffffb74fffea688
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc3870c11c58b17723468d0e0f1e3c792f7efdcf1fffff860cd9b347ccb972f1f
  | 0, 1 => 0x79ffffc0040fe03f820cd9b306c3a74e88d3060c382c58b14700e1c386d
  | 0, 2 => 0xc1830712fdfbf7fec1830410c58b1060fffff8ed3264cb83cd9b377ec58b1470
  | 0, 3 => 0xcf9f3f7f04081060cd9b3470f5ebd060fbf7ef9f3060c080fdfbf060cd9b3060
  | 0, 4 => 0x71ec18307120c18306c00000712f5ebd7f2c58b1772fffff8e0fffff861
  | 0, 5 => 0xc18306cfffff86c0a14280dfffff8e1cf9f3860c58b14703264cb82f3e7cf93
  | 0, 6 => 0x79efffffcfd0810200c00000792c58b1470fffffff2f1e3c410cf9f3c7d
  | 0, 7 => 0x38f3e7cf8edc58b1772fffff86dcd9b377e02040801cd9b347dfffffc70
  | 0, 8 => 0xfe17f82dfe67f8a1cd9b377ecf9f3c7df1e3c7123264c881c58b17723e7cf8ed
  | 0, 9 => 0xfffffc7cffffff72fffffff2c58b14703060c382fffce8cdfe77f8adfffff86d
  | 0, 10 => 0xfffffffe00000302fe63f8a0fe07f821ff83fc30f5ebd7f2fdfbf7feffffff72
  | 0, 11 => 0xf1e3c71200000383ffffff7e0000008d0000000dfffffc70fffc204c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 95 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 95 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 95 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 95 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 7 0) :: stateWiresD n (ids >>> 7)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 7 0) :: stateWiresS n (ids >>> 7)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 9 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 60
  | 5 => 160
  | 6 => 119
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf87c1d9cf2bcb9b6eee19e42ec88e737e8980993e661d9ebddfd7baad175d382ce614978cc21f8b4c7819af4c31a4331c1566e17ba4af8d1b85834a8b57be3e5b2a19491b2028e2baf93d75bab34ea36a835f196a5b65452a4cbec08a4b74eea92e446198cd03260802cc7c67f19824a778cf20874f4b4ac6e57daf06d0c770960a298f85d8255485132e1a750ae8c455056bb4945a9be4243fc3f843f2d2a983f1cc3e13d990cac3b2f7f7c37a527642ad764d124fbed7e245917a5236acc2b227d0c6f11aa5f4f10275d0c0d2e3cf40d0943ef0aa9283e091209ee09059e1a085f2808040c8d3202b15a26019b629e
  | 5, 0 => 0x4a5c948d4328939341e1853d412119ea40ad272b40a8f76c3ede941d3ddf535a3bf260233b67b59c3b576e79396f66ea371896cc359cf99e3548f46734ea5b8f349d836b344c4fc431bbe9ca30a93f8c2feb7fd12ea01bea2e1cb79a2d8b702f2b389eb12a4617db29b3ef4828bb30b728b136e52334049f21f6eb2a203931f22008ff501f57deda1f15fa291e09a7b41c2963ff19a50bc118745f7a177657c4165fe77314d63394141a840e13e2dc1913ce79ba13cb9b85123ef9890fa8ef620f3db2d50e0202b80db9189f0d0870d20cd226d50cbc667e0918badf0715b17206bde0760633712f058fe4650576dc480291f4ec023ce5fb023a23f00012f3a3
  | 5, 1 => 0xb59bdcb1b4505e97b24ee3c8b062755bad675019a3ab733aa2644caf9bf0403c99c3140794463b6693d1f75c92ca019290fee95290eea4498fef63868f401e738f2822fb89b5896d8784a32c871e569286fa6bbb7df145547daf07ab7d5736af7d295bfe7c8759b47bde9db279c3c99879a4e9d478f74dbb77a90f51761748c275d023a07514ad7874f4b4ac74104413711932636ea3e6d36c6afc2e6b0d36f46a51b029682ffae2668f7c606676980d65223dac62a60910610028c55fc928cb5fb5d0f35d8363795c30179a5bfbff025a016ae85916b55258a3bdb7585a206b5673e09d5625e16a55cbafb4544e41bb522a80b34c5286964c067c424af15ac4
  | 5, 2 => 0xfe5f63b6f8552d86f71df82bf5c7b8d6ee8cbe39e43552a9e30ef97edfb202b9df8d72d9de1b5205d4da759dd3114326cfc74daccec1e1d5ce09bedcce03db17cdbdb488cd3c6ef5cc749ab7caf9e310caa5aecfca1953d3ca18f01dc6034d51c444ff07c428c354c1872af6c0e99b2fbf7d1381bf15f999ba0fc27db5ea062a
  | 6, 0 => 0x6917dfb567cd6ed166e558d16580f8fb60e5074d600da1ef5e6ee5bf5929e4ca5916ad9958fb8eb357be753e55d9e04755659c3d50d3c3545014fdb04ff25d8b4970cc8e48bdef89460f770545e89c563fcfbbf33f84ea353f42ac8c3eeadb903b576e793b388eb5396f66ea374878f83654b14c3645a90032acd74432320ccf315a125c303e70de2e1cb79a2d532f8b2ca0dbd52ac37c4c29ce8d8626cd203e2512194c2371b0c922bc7a4a228b45be21c360111ff92f211f7033c91d0bb3ba1c5f9d8d19fcdcbd141d8024140214ae12a2c9fe0f0fbf240dbd2b1b0d8a78630bf0396e0af1ee9b0aea33540641460f0514ee4f04b0da3b02a1645a023c9c4d
  | 6, 1 => 0xfcfb5a7dfa8c0fccf34f8eabe645f105e36264dde1ccd6d3dd60eb97d1b7ca50d0d157b6d048b0d9cfc0bdb8cf73437fc8918ba6bfbf85dbbf5f40dcb5005bf3b37fd439b2fcac0fb2f0e612af85f943ac6dc0fdaa0e7879a91e7c5ba873e607a7a8cba9a3ae2370a2328642a145a79a98f2bb2896ac9161915af28d8f977ff88f6d2d8d8eb098a68db76d598bf6bb2a8bed6b7e8a37eba789bd03a786e300407fa40e6c7cb1d1a97c8fff5c7c65767e7c3a3973794e7baa759fbe6d755363426eef96c16d13ab906ce020e06c512b576b4aab856a6fe81769753411
  | 7, 0 => 0xe9475e4dd975ad84a2db35a47f3856a267219c70578aea253c08d0233b576e791f8672b618745f7a14f99a1c058847cc05616d1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x408044089010481000010820180a2030000000704204811024010234402203000042070420480c220510220480203000000008101880c0405101904062034280c4088521081082201023000a203000902040603880c0407101800021020000c2048c104808140710180000002001082040000000400648800000a102
  | 1 => 0x10820600214410004088200081103001082080010040c0003082000801040008220600104410000508234484203208044060001840d0a01101a040a203429084064102880da24210210440203000822040002840c0c05102344022040000000a020288110a05101800000040001c2069010480c040310200806203
  | 2 => 0x2008200085103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x100811008401020c48804201070010006081010508100830008080
  | 4, 1 => 0x2042041020607081038b1028387040c00310080810820281
  | 5, 0 => 0x3c0099d0838d9c366cd0432080982e5c2162a5039326488901e0470d
  | 5, 1 => 0x54a542726042040804d9d4c940843c10124264d1a22e842020880f81
  | 5, 2 => 0x210216041d8811a08204006cd841c0020008c17ae5a2162b3668c84
  | 5, 3 => 0xe4cc0d52d00880804088081020166a020408099014c60e1b0211411
  | 5, 4 => 0x8202043c8420102212040270d01329c3842610204261000150049ad
  | 6, 0 => 0x2efc23e26919327ae593c2eedb3a64e55396ae0b975491b976c75a93
  | 6, 1 => 0x2691ab63ae5ba436c9213264d5353b059396a4d913364ceb87aa89c0
  | 6, 2 => 0x80c8e9b26a9213266cdb54811dbc2e755327a6dc2a7874bb576e553e
  | 6, 3 => 0x4d51364c89b9085dd975411cb83a5e0b57c5dac1
  | 7, 0 => 0x1b486d21b366cda43690da4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 1 => checkCutEntry dom_37 roots_37 4 s ws hint
  | 2 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 3 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 5 => checkCutEntry dom_13 roots_13 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_37 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_47 == dom_47) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 100 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 100 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 173 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 173 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 86 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 86 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 13 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 0 = true)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x2222222222222222, 0, 1)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_55 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_55 : Lower dom_55 roots_55 goal_55 9 :=
  lower_iso isoMv_55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

def isoMv_62 : List (Nat × Nat) := [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_62 : Lower dom_62 roots_62 goal_62 9 :=
  lower_iso isoMv_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (16, 0), (1, 5), (3, 2), (6, 2), (18, 2), (3, 7), (3, 11), (3, 35), (6, 4), (13, 5), (37, 5), (6, 7), (6, 22), (9, 8), (24, 8), (9, 11), (14, 10), (13, 12), (14, 12), (28, 12), (13, 15), (14, 15), (14, 30), (16, 20), (17, 21), (18, 22), (18, 26), (18, 50), (19, 23), (19, 27), (19, 51), (28, 20), (52, 20), (29, 21), (53, 21), (24, 26), (25, 27), (28, 30), (29, 31), (33, 32), (48, 32), (33, 35), (38, 34), (37, 36), (38, 36), (52, 36), (37, 39), (38, 39), (38, 54), (41, 40), (56, 40), (41, 43), (46, 42), (45, 44), (46, 44), (60, 44), (45, 47), (46, 47), (46, 62), (48, 50), (49, 51), (52, 54), (53, 55), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [1, 16, 1, 3, 6, 18, 3, 3, 3, 6, 13, 37, 6, 6, 9, 24, 9, 14, 13, 14, 28, 13, 14, 14, 16, 17, 18, 18, 18, 19, 19, 19, 28, 52, 29, 53, 24, 25, 28, 29, 33, 48, 33, 38, 37, 38, 52, 37, 38, 38, 41, 56, 41, 46, 45, 46, 60, 45, 46, 46, 48, 49, 52, 53, 56, 57, 60, 61]
def r2sG : List Nat := [0, 0, 5, 2, 2, 2, 7, 11, 35, 4, 5, 5, 7, 22, 8, 8, 11, 10, 12, 12, 12, 15, 15, 30, 20, 21, 22, 26, 50, 23, 27, 51, 20, 20, 21, 21, 26, 27, 30, 31, 32, 32, 35, 34, 36, 36, 36, 39, 39, 54, 40, 40, 43, 42, 44, 44, 44, 47, 47, 62, 50, 51, 54, 55, 58, 59, 62, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [67333225709568]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 3 => 62
  | 4 => 1017
  | 5 => 1970
  | 6 => 1165
  | 7 => 325
  | 8 => 56
  | 9 => 8
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe92f55a2dd468ad0d2758428d1830905cd27e2a8cb31f00ac327abf4c18c5a7dbf5487cabc511886b4b6ec06b2ab82f9b0092cf2ab30dd30a2d079db9d8832e99c2c09d89856b7c19730dbac97231fb69388728d9111fe548ed2847b864926698369540d8100df777c5b95c677dd7ce077624d4b7437de0066e2009b5adaf9d958f1c55152c45d12506da1104d12806a45ceec4c454f3fc13c6a71df3c2956bf3a19efc438264205356c30b0322e4ae53093e0ee2e80ac782e42112b28a09fec26dd9d352455444223adf58f237e90e222b389b221b3096a18eb764b16750212141f743b1194614207a7f19007942a8e06bd43fa066800cf
  | 4, 0 => 0xf90c83f0f893f230f60e7790f5e4b280eed90f90ed9155f0ed65ff70ec442120e34c78d0dbf408f0d99c3680d7912320ccfafb60c94677d0c7a8a1e0bcbbab60bc4c38a0b9533dc0b4f7d880b300a230a6b72570a658a370a527c8f094f65160949ad77092bc74308918ff7087cc6ab07e12ccf07cbc7d107821cbc0720873806a32d87069d218e06353074061e400005e2118005b3d64a059a0a55057e334a0570031004b40f5a049c7cf4044173eb0431bbbb042c5384041fa61f03bf09db031202e702f8372d02d48bd902840fea0275c0f00244f07a022815c301c9c97001b83d320192569a01767923011a6e1201114f7a010bdce60070528a00691263
  | 4, 1 => 0x1ff766af1fc299431f754c0c1f635bc41f4b479b1f1e0c8c1e994f441e85b9541e5797ab1e52e7d71e47bd311e1542191d22d8a91d1760be1cd877521cc1dfc51cbefa731cb2d3c11c6b76051c56583f1c4d0e271c0d1af61b9eee931b7ad13d1b2a34871abf6a691a9159d81a4c746c1a37d26a19f58f49194661bb18dee97f18ba4b5e1894a40918841c8d180a231317d36a2317991ba4176898d81704c73516ae71e716acab5f158e2ad1157a9f02155af0b51517aaaa142da04713b9005c1317b69812fb385311e3239211e0927b1147d024113ee21311372fc610cdcca01076cf3f106c615f106082311038e1ab1028c4510fc8ff470fc293950f9c53f8
  | 4, 2 => 0x2dfff49b2df1b5642de0d6bf2dbc9b262d8af6642d5feac92d584d9d2d3695742c9ae3e22bf30b5f2be6b9342b321e362a9d88b92a39200e29f9cc9729d44c34299b880a2985586529805458297d2a04296fae5a293db8fb289985f828974b1d2873db8d28626744285479822853a66928323fc12807e01b279294df27889f39275709652748529d2707aa8626e4b84426d7a4a526d1ca772672bb18260a5355251edece2517c0e824ccbc04246cf506243379c0242318fc23f8822e23f632912329d09822a289062294b84422864b7d2281688c227d27f6226ddae8222890fe22000bab219dfdff219bffe5218931a02186bd32214e0bfc20c20c63209f36b6
  | 4, 3 => 0x4126896241214d9240fcd24940f448784094e2624060e5b4400e85f93f979d273f6dd98b3eee954d3e776ec73ce67aa93c3f9d203c3bf9303bceaec13bc0781e3a9adbdc3a7c3b373a16458b39dbb7fc39653bf53901e1d238e0440c38b82e2038b3b4ab38264205381958b137c6316f370778f336f7a24636f7562e36d455f035c48a32358c9e39355c0a263514f3b534c6d4f434af8663340dcdd333ffb65233c1116433977fac33597fdd332bf5e0332740d5325c39a53220ed4931efec9031c1f58a3182ebf83132f6e13131228f312d52223117e052310049a730ffa5f330a504d4304b334d301f897d2fc421f52fb76fab2e713c882e6fa1f02e47bfc5
  | 4, 4 => 0x5083db6a50721902506966814ffdb1704fdb21964fda8aae4fcb596a4f42f65f4f1199584e8feb344e6e55b84e5df5d54db1dcf44d8802824d5177c14d428aec4d2a5aa34cb98b2b4cb2d1b94c8730b64c158cbb4bfb750a4bee9b564b9c69fd4af78b474ad3bdbd4ad188544ac9b70d4aba0f2a4a7a92234a6191244a586e964a255d814a1dbdea4a118cc2491a8ef648ff3b7648df663048ae1ccd48ad3afe487580fb485c84a747345822466e48d646645241465ed0d64625a9e9460dcb5b45ceec4c453d7c064508e89444dde98a44bcf06c44ac3861446eb8ba446e678c4426b8b643dbab0b438d38994311bab142f9e331423e9e524221ffbc412d57d0
  | 4, 5 => 0x602eda845fff86865ff793415ff1dcbc5fbd50d55f8fc9905f8b11cd5f27c7705f12b1515f0156655e6c5e815e57b53d5e475a855d7dba475d66b7fa5d4a13bb5d1a6dba5c8d5dff5c27b5cd5bdc61295b82c52b5a673c345a4dedbe5a30a3015a07541a59f64c4859e711ce59d47740587dff645843ab305830250457ff306e57d7798557d3beca57bac6e857b6f4a5577c767f569eaf3855df56fa55854e1255684fcf5522437b5518c7a654f90cb1544dea535425032953e884d353ca869753c1866553ab9fd753841ad153216d48530ed9d952fa387652d3350752d1f26f52b53bc7525ecda652383af351e7bd6a51e5104b5178901c515070ad50c5da0f
  | 4, 6 => 0x7017c8217010a37e700fce0c6fe9f3e76fe2f1a86f9acefd6f802e626f459a5b6ed86ac56e4122426e3819016df94a816db30cd66da5f5976d2db8b56c6275086c3ce2926bd14ebe6bb135196ba06c876b976ef86b848f1b6b7cb2896b3dea3d6a57d5fb6a4f31b06957b7ca68959cd4680163a267afe373677da7cb67627de7671a2de966ec027b66cfe8b9667cfde4665965f0663da2ce66346b97660b408b659b495b6581228e65370652652eef42652ec56b65028ce364700e6264667b6064078ace64072cfb63cee90563ce9aa063c72e9563a95cdf62ba338262a27e24620d9dc461efbd6761e8b2ee6177e62c6116dea860c2d6d960b1670060750237
  | 4, 7 => 0x800f70cf7fbb6a0a7f932fb97f6596e07ec754027eae02667e9c91e57e6f07e87e6a700b7e6a52dd7e3b968f7de60d717dd3844f7d2c82ab7d0387517cdb03c27c2928317c2370927bfbec867bf207fa7becf4b37b7621677b35bd847ad87aff7abf2d907aaa65617a428055799b281f796e272d79615293791300fb78cbdcb1788b3d5d787abeaf78367d0677e499ec77e1beba77d578a1775197577726dbed771ecae776c3c2807634e67f762e61d5762d61ce75b3be9a75175e3c74992d107476ff3b7455316f742632f673b6ed95739de3d0737694ee72ede5bf720c7c1571f6586171df22a470d007bc70ce620a70caf39570aef1897098eb277062bd4d
  | 4, 8 => 0x8ff824938f7812d58f76f3da8f69cabe8f363d188efd78ee8ee2453c8ea611f58e6893bb8e4e68a38e40aaf78e3cf5398dd5cc718dc033bc8d1a0ce08cf485c38ceb60f88cb0427b8ca101558c9b1a218c4a49318c07ea948be221488bd7f46a8bb535f58b16a3988ab7ca038a2eace88a0d494589ab728989883502897816aa891f6a7b8917d35789156d2d88c999b98897ee8a8854621d883b82738818295d881004d586e236af863ab3b6862509138613bf5885e313b385cc162185bbdcd5857f2aad85582ab9853ff3b8853a3c19846285f4844bc77d831aeff082f77255825910cc81c7541481ad9ad98158d8db8113061e80f38783809ed834807e0476
  | 4, 9 => 0x9df226769dd178ab9dccdbf49da6fb1c9da1dfae9d677b379cfdb9ba9bd1e3fe9b8b010b9b5523599b4259539b275c599ae016669ad3fb749a6eab5e9a39aa7999cc2fee99b167c099973c15991dd2099919d9c6991422279906f48998fdcd9098f1f79b98f0de0c98dda73198bb70c198b1b65198a42af7988931b998833d4e9855036d980e229997b078b3978388f5977ddded9734124d971e7d27971a4394963fdea59630d86795eb306f957679b3955c66ab95300ae69502122194c3eb37949badfe9498c73c9462f4bb9441a34a9423402a940d7ff993e35dfd9379918f935f38c192d349b092ae1c3391b15ade90ecd42990d986859026b028900010f5
  | 4, 10 => 0xac718480ac043a11abd813b0abd039baaaf4a937aadb1afcaa8e5b59aa4dd076aa4cd75caa3f330daa1eed88aa0abe75a9e13c0ea9d910a6a99ac745a9742bdda873ab95a84ee401a7ef04d9a7eeb0b7a7ed92c9a7a0980fa6df542fa6c5d733a6bc0724a69ae672a668a76aa63342f8a5f6d346a594fca4a54513b2a4d72f50a4d51c82a469e4e1a463c879a4591cb4a4437563a3ef6241a3bccebfa38a8fb7a383750ca326b446a2e56825a2c6d9a2a2bf8887a2b467b6a2b3291da21dde11a2077094a12182e0a1013bd5a0e07917a0cddc78a0b90267a09a7cd5a085d24da06e176ea0310f1b9ff1c1349efafc469efaacf99ed1c5cf9ea147d59e0be151
  | 4, 11 => 0xbe2f2cf4be2296eabddbad9bbda37a28bd6d6476bd54553ebd39b4a3bcde6763bc9e1ac7bc511886bc3eba01bc3026bdbbce1a02bb601b7fbb0713a4badf7d51ba8df9e6ba79aea7ba2cf108b9982e4fb93e155cb903bdb9b8efbb1fb8eeed10b86222fab7c0e7c5b781364bb75d098fb7568096b74d4dd8b6fd3e1fb6a45ba4b63236efb6080c64b524c9f9b518616db5121302b502b356b4a3f2dcb49730b4b40af529b2f80795b2c150cfb1a30610b153a650b0e3af20b0b76396b09b2ba0b04fb743af68096baf4ee9c2af331625af25ff2daecbaf63aeacfa17ae9cb294ae7bababae561f85ae3fa755ae360062ae207e03adbd0573ad274f97ace8d628
  | 4, 12 => 0xcc0fe1eccbff9109cbf51cd0cbcc11d8cb5d293ccb338501cb31f00aca415f2aca3ff25fca22b3abca0e1064c97ea897c949548bc901ed13c805a4ffc7d4a490c7d365f7c7998126c762e28dc73e1aebc727ad6ec6fec644c6d1eda3c6cf0f31c6ab078cc68f2e23c5d3fb91c5acf822c59a187ec582f4a4c55dccfac547818cc502f104c4e0622ec4b13935c49149a4c4366137c41b3920c40eeeb9c3f557aac3e82305c3e1aee5c3c184afc3b9a621c3aacd16c2f1b585c2d9cf1ac2d374bcc2b3fd5dc2a1a086c26dc643c269edf5c256b160c254e0e3c230857cc226ae55c21cb97ac21c7b8ac1b8b3f5bff54ec9bf8ee838bf34c345bf0a9d64be575f74
  | 4, 13 => 0xde208b46de1cc421de165bb8dde03669ddd7fa53dc88ccd1dc726de2dbc4987edbaa4c5fdba1391fdb94929ddb8432badaeb943fda942bbdda5eef97da5c106fda4506d3d9e5acfbd9d9223ed9d50fa3d9477b1fd8e503a6d8ca235fd8bb3ad3d8178398d7dd64edd78a6f98d77eab7bd6e57ef6d6a8ac20d6831ffad63914aad62ec6f1d590f426d58df813d57d4bc4d5381833d4b454a7d4a684c3d498b41bd3cd36f1d3aa377ad2f8bdf9d26cf138d25e5b1fd22548b7d220d889d2091302d1991bd2d195654ad156d160d130bbc5d12723d2d01a69a3d012970dcef94d80cebb041fceaed2f7ce93b7a5cde39d85cdc753c1cd0a661ccc88e8becc15f639
  | 4, 14 => 0xee2229edee090f9fede73f6fed9cd8d0ed612a5cecd04549ec831f67ec27934aebfe50ffebabacb7eb7ac7f6eb3cec0beb0e064feaa4da2fea193f54e9e08d87e9c381aee9adb861e9a40538e99d859be90ea99ae8d9e2fbe8c50247e8a027dce87f304ee875d735e816926ce80b03f1e7742aa3e750c256e73cb864e6e748e6e6d36007e6a6cb7ee5e7b4dce5158ba3e4b88051e474c4a4e3e0c20ce39d8773e3850cf2e3761487e3683367e2c4ad26e2ab8af7e27d7178e259f17de1c98e0ae1b2321ae1611c93e0b26034dfae36c0df99eb81df729194df4bf2cedf28922edf213711df0d6b0fdf0c16aaded01811debca397de79ba27de76ad92de2dcd95
  | 4, 15 => 0xff7ac470ff45e5d4ff02dc22ff023eb0fefe2bddfedaabe2fed75f2dfece7abafde832c9fd589267fd3a1df3fcecd91efce5e859fc9ee855fc901bcafc2ef125fbf19672fb2c402bfaf8802bfa2abed5f9c5d68cf9bdc052f94afea8f9375ad1f844840af8353a94f7c444b6f785c411f7265997f61b83b3f5c39dccf5c017fbf565be0bf533e62ff527a087f4b7811bf4981144f3995db5f373d18ff3296685f303da5ff2fe341ff2c0681cf2bc8024f278decaf26cf2d4f1796d42f1765500f0dee197f0b38fc6f056a183f002628fefa4f7deef9a1dd2eeec77e5eeb30a71ee337a49
  | 5, 0 => 0x785cbf10747322b06b17a93067875d606573edb06357e1405d1984d05c80f660587f62d0587ec760578a8ef0552a6c6054cee9e04ecfdcd04e62f9e0494267a048c9a13044d388e042a5a440422e9a1041b5d5f040ac5160400b60903fae36a03fabd3f03efdb4b03d8029403bf09db039e64c2034794fc0340c820030f1314030ed0d20309ed6602e9ca5c02db416c02d67a6502c7400a02b946720293dcff027befdb027689940268c0b20234546801c7c24a01b83d3201991d2a0192aabc018f3caf016f3047016ca00e01164a3300dcfac300d27ab300b4cf7700a4c50400989edb00972c520081a25e006a5ba1005b5c9f004b163c0030139500229875
  | 5, 1 => 0x104909b81048d72d1038b8d5102e4329102aa8de1024f0870ff2b17f0fc8461a0f60e7790f1619d60f0109400efc249e0ec442120eb4a7ca0eac2f7c0ea097760e8d23f80e409db80df908f90dde931a0daaa3ba0d8132db0d2b40cb0cfb77d70cf187a60ce5ab3e0cbefbc90cacf3de0ca3b5de0c94677d0c921d350c8a95070c18cce40c0095e30bf5cf130bf4e4020bc733450bc3900b0b23281f0b1b96b20af485760af14f750a7ea82a0a3686160a26dd8f09f7978509db921b09c94a7e09b6802a09aec5a609a08126097c308e095263e809367ac10934fa10089afb1108892e9a0880907a0852a7c00840f2fb0835220607fb1d9907e4855007cbc7d1
  | 5, 2 => 0x185525971847417617fcd5d517f380df17c2749117a156f2178373e8177ec10c172e0eee17256f3b1705d67916e7525316e38cc01672e03d1669a3e71648e8d4161226d715d3cca015af909115a2e7671597825715809683156894ea156158b31557c7ef154ef8f61530f17a150df732150de38e14e8f7e314d5292714b37dbe14ae1e84140ce08013c26f5b13b758ae139fd2cb13858e9d13856c17138247e81370e4a613294c791324873f131574e7130aeb5c12d884bd12d7476112a2c373127a2d9f1243bec91242355b1226b98d1225fec311f0822311d3c799119221a7114d6beb1147d02411457e92112a994b110dcd4410f8ba1010cbe99110561a44
  | 5, 3 => 0x1f17493f1f0a0efc1efa78ea1eddfd2c1ebf1d7a1eb43ea81ea93e511e9a0a381e8b07de1e83a5e61e7d39f61e711ade1e6e35b41e4e812a1e4447821e4431161e1872da1e070a491e06fbc81ddfe5801ddde8b71d978fe51d7ef0801d3d9b041d365b051d16dc6a1cf559411ce481901cd8254e1ccf9c051cbfe9e51c9813201c9568701c800d271c64f1271c55d3a11c2eae191be97a651bbda0ee1bade5e41b9b71101b71c0741b6f02a11b5cade11b5490af1adba2601adaed881abfe6cc1ab77db71aa8ed2e1a3752951a2fe0a019b84e1e199996bd198fac9d195d5497195a00f91931fe4418f1db5418e639a818d570ce18ca8eda18841c8d18671c89
  | 5, 4 => 0x268f6d21258a987b256e5c562555d91f2550506f254eea5c24ecaafa24e81e9d24ccbc0424cc837c24b074ac24a385e024737968243dee0c2437e3c0242aa79e241edb89240a1d1323dfe8eb23ca592e23be5be523a22c28239106b2238a1595238847752366726d2316e15922fe512222e8ac3a22e6705c22d5c6bf22c71b4b22b6387922928629228c929e227136402270cc8022206c402215c58421fd0c8921ddaf6221cc3a9321ca57a721b6de2c21b36e8d2192334f21912b9b217ece752177d99a2161bd992112cbfe2104fc1320fa1a1f20e3c374209d4cb8203748f61fe6ee421fda7bf11fd532a01fb180371f6ca1701f53e36e1f3ecb6f1f2505fd
  | 5, 5 => 0x2e6fa1f02e613a3a2e1f123d2e02098f2e0117372e0047072de5f21c2dbdd1f82d9d03852d308d152d1b5a732d0c65c62cf763992ce8ff682cab63432c9cb0ec2c47ef0d2c06cb6b2bf1bad52bebfcde2bbf7bcd2ba4e4d62b93ad542b52b4162b246aa42af74c512a72e3a02a66d9622a1a54792a0d3aa729e7567129d44c3429bcb9ce29877bcd29650d7029648860294a971e2934f8b2292b01f02921c4bd28ef425e288d52392878e8472873db8d282e2be727ff901927f4c8b327e9b06a27d955b227c1de0027b9370927b5fd4b2796c66e2796b46a276f07bb276e99bc27652d54275b1f002746747826e7ff2426dffabd26bf5fd426b2635f26a973e3
  | 5, 6 => 0x361a51223603764b35d9cbdf35909f50356c14323554f6f8354ae8fc354671fb353267b4350eadb63509cf5034e1202e34dec5a834cfe56a34cc3c3134aa0a46344ab1c4343c4ef5343532a9341745fd340dcdd3340839e433d91ce43360da92335a557c33597fdd3350dd2033399a69332740d5332185eb3305188432c50ec732adb8bf3288e5023281fe163280ccea326480393258d7383255c7f8324fef7731df38a331dd656331ce73dc31c1020431b7a8eb31b54b6231b25a0f319bbd273141dea0311520dc310c1b4a31026b9c30a26ad8307aa2083061e3e6302861922fcf9dfb2fbbd8912fab65f42f1125522ef408032e8c71582e82d33c2e7d3fa4
  | 5, 7 => 0x3d03209a3cf2d91a3cf1315f3cbf4d603ca429f23ca3ad663c66e4373c47fabd3c45ac153c2b4f7a3c2403843c11cf4e3bf260303bceaec13b9e77423b76c8c63b5ee7493b2325e73b1b885f3ade44243ad8e6423ad6d94a3a9adbdc3a5beda53a2d392d3a270c9a39e7149739a8f88f39987339398b49d53972c24a39104e2538d93d3638d7958838d5bca638c00fa538a5cb7738a284c238a0689a3878d7cd38627209385fb43638595932384d5f763844c419383c05ee381a8bb438042a7837c810b537b4373c378d0230378715fa377805c13763fba3374e17e73745080337215afd3703606c36fd098536b7d71936aba6e2366a354b364ab28e36427a06
  | 5, 8 => 0x43ba471243a6540b43a2bcf6439f098e438e025b43860157436c908b43590001434b13a443140dda4311bab14300225a42fba67042be3b59425dd7de423e9e524220bdaa420cb9dc41f8f84b41eb90be41e4668641d7cc8a41b5a54a417695194170e505415af29d40e69c6140d49f6b40b8d71a4094e2624074cd89406e2244404a71614034c185402e0c02400cb0e63fce5ad93fc272693fc05d023fb76f393f96d1723f7964a63f69ab1c3f60869f3f1dcdc13f08bd0c3eed69803ebb093c3ea78fc13ea20e333e6a0cb43e4132f83e3dba653e3798913e32149d3e2196f83df5ada83deacbb43dc98e983dbde04a3d963cad3d821aef3d42d95d3d221053
  | 5, 9 => 0x4aead4084adbdb4b4ab5f9d54aace67d4aa5014b4a8582b04a6f27364a0fffa34a01a36249ed1dba49ecf8de49e05a5a49d1013149b257b049a58347499a7145496242b14960bd534933552248e7508048dd5ba548dcae7348c0d1fa488ad6ee48795620486b4fe8483ffd93481c7d9848197aa348035d9b47cd91bc47b432f74791731a46fdec3c46e3ef4846e324f346cbbb2546a26b4b4677cab8466e48d6466157ef464a5dc14632c661462739504625aa4746164f1d4614d5044604769445d802da458a4437457eefe04570c2db44f1e1d244e3391544a76f5c44a6aee044925ec6446adcde445adabf442e06a1441ab5c44401567f43d47b8243c9d46e
  | 5, 10 => 0x54780c18544c18095437f89453d47eb253b5c91d539c5877532c614752e0313552c8ddf952c7b08b52a7685a5297b6a9528150e55278380e5252005551f4272c51e0a42851bcedc651920de5519188d551791e795120a21951011b3d50f944b350ceb28f5072ccb350525b104f9656644f8af30e4f6011b64f5e114e4f4dd8024f2aec434f1b149c4ef2ca634ee95aa44ed9eab04ed71cea4e9690e64e8aa7044e842e914e5df5d54e5411854e3604004e20f7a14e0461844df5e1104df457a24d6ba9b74d072bb34cf180a54cdcf2e64cb2d1b94c8b1c374c74a6d44c6d9a4d4bf7e17f4bdf9cae4bda3e5a4bd8033e4bb7049d4b51ebcf4b27b7c54aedc65f
  | 5, 11 => 0x5d5c42c85d570c985cf133ee5cd474165cc363995cc1ae0d5cad3f0a5c6544dd5c44d16d5c4197d75c27b5cd5c0345625bfa23f95bf6ab665bea2b025bbeca495b42e3b65af37e475ae6a1645aaa22605aa8545c5aa53d4e5a8dd91c5a48fefe59e711ce59b0e51f59ae6a4359a44fd55998438259945efb59920c225983afc0594b2c5e591efd4a591db17e591b4b505879bcb758477daf58380d22582c13b157e063d057dffd9b57cdf59957c07f0057b51b8957a23af057a109c4577c767f577914125769aa63571b5317570e88e056eff03556a1a6a85699aa2456934b0c56469e10556fb9485550e5af554731225532ada35518a29254d33a0054a89ec5
  | 5, 12 => 0x65ce0d3a65b65c1665b1838f657bfad2656cae9d64f14c7664d7ac1364a797ed64a4e48c64a0d894648c5bb5643caa2a6428f9e6640e952a63e97fcf636ab9c163687c4d63616fd262f528296298efb6628eaf686288b5f562631637624d8560623a5c6862139433620f7d8461d311d361af68ff617bc10a617594be614b8c546145fbbf614273e0613ef2586130bdee611f91c2610fd91a60c1f9bb60a64f2660772c5a60693c9d6046182c603bc5396033b3e05f95ba895f5ff2085f4749745f1189b75f0581635eeb5ddc5ee08a745ec87e1f5ec64e385ec0cb2b5e99736d5e940d4e5e57b53d5e20355b5df964f35dace1375d8fd1a95d88b2d35d738d8a
  | 5, 13 => 0x6de224bd6d9b17df6d9402326d5925af6d5410ac6cd473a56cc5043e6c8cd0236c8707f96c71fa206c3cfc686c16d7e46c0e8e686bfd09376bafd93e6b996bc16b848f1b6b530a026b5270e36b4fde5c6b3566cf6b24a3a66b12ef416af2abd96aca21766a91ab8f6a8fddb26a8e544469e57d8a698295bf697037996954f7516939f3786932ee636908398068c8b4d368b2db7168ae3f3568a985e0688cf773688ca8266872d4456870c1b66854e2dc684e86236818695a67fce5b467d6d89b67a3dd1c67994b5b6773025f67719e14675edb2c675ed721675b7bb5672b9553671b58c5670f4e8766de831866bee66c66afe02e669e6028667be7ca65d18bf3
  | 5, 14 => 0x73a28e9c733f78b67309d6b07308709d72df59dc72dd59c072d37d4472a83f5c727fe6e1726bc2d8722b112c71e42ddf71cbbb6371c4c7ff71964b38717f8df671657c5a7144251470ffe7f670d9e17f70bbf19770b7d76370b016e270998e1970936277708f4d007080a18c705c2c8d70512c2270272ba3701a2d237017d5fc6fffcb696ffbad026ff2f5d56fe9f3e76fd9f2816fcf4bc56fc53e256fc4d34e6f9acefd6f85c0d46f8100146f802e626f7a2dd76f7a040d6f518c7f6f0d5a946f03445c6ed762136ea85a166e8d3ff26e823a6a6e6d76a66e5080726e41632a6e3acbd06e23a0406e18d8c76e12433a6e0a2d536dfceb4d6df1ccd26de24eba
  | 5, 15 => 0x7e39112d7e0642837dcc86007dab1a927d9f43167d5d15ab7d1185e47cf430377cad8e447c80ba267c5832e47c3c597d7c3b8ff17c30c91f7b95cc1a7b7758397b37433a7b1d7f1d7ae8fbe27abe486b7a59b2087a2d22d57a29ce4b7a19cf0c79ec304579964b3a796e272d795edfa0794c9daa7945400378fa10a878ead58e78e75cfb78e69c1578d605f778cbdcb1789c7211782eadc177f371e177c7fb8f77b30e3e7792085a776faf7f773b0eeb7726dbed7707fa4477041d5f76c304ba7688fb91765abffd7650376775e893ed75d92ee175622dc5755d6681751d7c3674d1376674a185657499d371748da926748a559f7476ff3b7450e8af73aaec0d
  | 5, 16 => 0x86a886a08650fc528645a8e6863b669b863015f48612df7385e313b385c221ea85b247d88560152f854382828522faa3851d81e48511d60184a089478497b3db845c69ce843dd9be84045c6683e01b2683a621fa8377f2178350375b834093868319a1cd82f28e8982cd1e1182b00e8382a70dab827cabbf827749728260f9e2823f59db8237167b81f5d53681f2162981ece25681e1fe0b81e1eae781cc6c7e81ad9ad9817a5a918175fbd88151e2d5812f57d8811a60d380fd61f480d7487580cebf0a80a922a78062a942803656d1800c2e3c7fd53af27f7fd8607f7519267f5782357f50dfdb7f38239e7ecea71d7ec3c3687ea40e2f7ea3ec9a7e3b968f
  | 5, 17 => 0x8e286d878db8bc6a8dad344d8da888f88d99a9e78d7ffe958d7153218d32eae78d209e5c8d1a0ce08d0ea0e28cf715758cf5d29f8cc07a6b8cb598778c6ed5858c656fe98c5aac808c4bd22d8c49f0088c45f88a8c2f8b618c0c56728bf3f5f18b83fec18b2b7d658b0d01ad8af3aa8e8acdb90a8abb86358ab241538a9aa1778a92a64d8a8bc9748a7f6a768a5a0f888a35d3e28a0d494589e262b8895ce704894ca3588943f0c78936631b88edbacc88cfaabb88c999b9889c9891888e6c8d888a6b9b887b2796886042068837b7a388290c2f8815650387f7ffe187c2bafe87c1635287b9e91a87639a3e8723636b86ff5fa386d62f1f86c9d46686abaeff
  | 5, 18 => 0x967711c0966ac9cd965cf62396234ab6960881e095a7f1669596a4d5958ef45e958717fd9584e43d9570c349954af95b9522364a951b306d94ef246994c3eb37946d6f109458a44c9438ade893f4cef493db580093d7b77893a362da9384d7c4935f8fa093346d3c9322f833931209ac92d9458292d4852292d349b092a2127c9293e8409279628992732b839255f7909253039391f0ac4e91e5411891d43c05919236fa915327ba914596989141a1d591419a4490f4ddba90d0161890c28efb90b9a89b9082eab7905e2717903b77e690354ff99032f39c8ffa88458fec696e8fa22cc08f6d79e68f5dc7cc8f5232228f4e7abe8eac88028e725d5b8e42bee7
  | 5, 19 => 0xa00b6380a00938bc9fd97f109fd126b49fcb0fd79fc0aeb39f9eedb99f965c0f9f4a0b259f16bf089ef8db259eb85e8c9eb2caf49e934c599e818f6d9e6415319e61c4e29e464fd49e3901d19e387ff09e293b039e0b12689d2aa0e19cdb941b9cd4bbd69cc5ec879c9bcba89c8ef3c19c55f5579c3c56bb9c2746259bede7809bd220409bbf58b29b5523599b2760779ae3d1379adacecc9ad3fb749ac0a7919ac0a1809a92acbb9a6e14ce9a66106799bcf6a799aa927999973c159980f4da9979990999756e49990d858b9905765d98fc0b8c98c2cb7698656fc1985fb59097f3ba1e97e1ea5497aefa009793373e9707282596f983d696f3aeaa96d7c1d7
  | 5, 20 => 0xa801adf7a7b888c3a79ce899a79986f3a782ae8ea7705b2fa75f96b5a751c9c3a738ebbca7125303a69eaff2a69b46bca6803ddea65fc9efa6575819a6341897a63342f8a5f7854fa5877bdaa57a0541a55693aba524a179a5138a02a4b98053a4b36c93a4afd9c2a49c7509a4803d14a471da45a45e0bf3a44cd14da42c2821a3ee0b9ca3ca8ba1a3bccebfa3b78ee8a38a8fb7a38281f0a36f25b9a3345b44a32c1830a3285da9a31648f6a31107a1a2ecc2daa2d228d3a2d18ea9a2cc174ba2bf7ff0a2a52a08a2a4507ea287f110a23b7368a19e3c49a1846893a16f4f5ea1620eefa1408165a11ed0e4a0f50dfba0d8e61ba0c79f61a031be4fa022155a
  | 5, 21 => 0xaefb92ddaef0948caeea442faedd1b11aec4ed9aae9f930dae709721ae6b5be8ae508be1ae4cf4ccae494164ae381031ae22c2deae205704adfe05caadf54b7aadf35e7eadd0cf02adaea967ada55a6fad335d43ad17081fad080fb4ad00cfb5acf363feacf175a9accaf580ac9a10b5ac8e9e5cac8132aeac3d8624ac1b1cdbac043a11ac027389abe87760abdf80f9abc8a867abc4f829abb41d26ab947299ab7ed741ab0e7192aaf41bebaaf317c0aaba3109aab6d4bcaa8dfa57aa8a5b7caa445b61aa0cb4aeaa0abe75aa01c745a9d34f46a9c80597a97ca6a8a9746f13a962a8aaa8bf34aea89b2c36a897fd59a882eac6a8475f5da817861ea812cb63
  | 5, 22 => 0xb72bbc1db7203225b65b3597b6151a94b5fb8940b5fb2eccb5f9b3b3b5f1dfeeb569ed16b530441bb5234dcbb518ca98b518616db4dc3a30b4c5a7c7b4ba25bbb4b2578fb48e26ebb48db6c0b47b3907b4786cadb45ffca3b44f16fab44b988fb436d55cb4331864b3bb8ca7b3a69e0cb360e7d1b35b7b62b347e55fb3360065b23baaf0b214c29db212e7dfb2112b7bb207d262b1e0b745b1a2d651b1944901b1892626b17bd14eb162e320b15e2ae4b10625d0b105fbcbb103ae0eb0d17126b0c086f3b0aeefc2b040f683b03dcc2fb01ec85fb013b4d4afd5995fafb2e327afac064eaf5a2823af4b5773af3c0f1eaf23096faf144894af051295af029f92
  | 5, 23 => 0xc09e5733c0852cfbbff3e5bebfe0eecebfc65cf0bfbf8bf1bfbda2e7bfad7ee0bf78d04bbeedf960bec5e15cbe9d3856be890dddbe6da14ebe6000f3be592ff2be123475be0ddc44be0d24c0bddbad9bbdda7e07bda96e93bd9a93d7bd4f4d10bd473c85bd2fe67dbcf88bcebc9e1ac7bc61e057bc526349bc3a806ebbf19805bbaa6750bba37c89bb6ca0cabb601b7fbb511541bb438790bb42dd71bac3406aba70dcc4ba60ee0cba458af3ba230cffba11c922b9bc4dffb9ab16a2b978e126b95f2c07b9202158b919227cb917ba01b8fdb3b5b8cb2f77b8b1c5f5b887e422b84b1e81b7d9aa8cb7b4251ab798cc93b793685db773406db765a6ffb72ca95d
  | 5, 24 => 0xcaf05002cac1a1a1ca51f2dac9fb0d90c9f51632c9c9ea4bc9a6b78dc94fdefcc93220dcc90f9f1bc8ca6d31c8434c7dc7ff2327c7f60a50c7d4a490c7af7644c77eabecc77ea1f9c6ea8d94c6ad7d38c68f8c38c6476302c5d46a98c59db61dc5514bf5c5398b50c53810f2c4bf2a93c4a93a58c48e96d1c48266fdc469d049c43aab48c42feaa8c42d49ddc4299d51c41b3920c41917ffc3d89b66c3d307cec3d1e3c7c3bc3a28c384520bc357d1b9c34a11f0c341b165c32aff6dc2f1b585c2dcf9d5c2b6dc35c2b54f37c28f8377c28f50ecc2782d6fc23664fac208363fc1f27916c1b13371c17ef469c1646a1fc15c9395c14782ffc120bb2dc0cfa42b
  | 5, 25 => 0xd3cd36f1d39e079dd3611c47d3563d3cd34093ded31e42a4d2ec04d7d2c3f841d2af3d81d25d0c28d2573ee3d239b523d2091302d1f9f21cd195654ad1954441d18117a4d17ee759d1747da8d15dc2fed13fd9bfd12476ebd11417e9d0ce7898d0cc90f0d09651e6d0715089d02eae6cd02b86f1d015cb1ecfdac5e3cfa6f13bcf831dfacf4eacbecf1d26d2cf1615c4cefe096fcebb041fceb9e6cace6c82e3ce67ba0dce5394b5ce460a87ce150366cdc3b6e8cda327a0cd660045cd3a956dcd32edcbcd1f7301ccedfe93cce9d355cce0d399ccc5c403ccbdcc09cc3c0908cc2eac5acbdc43fecbba10f0cba07ab8cb62098bcb5cca49cb2f09b7cb05d6cc
  | 5, 26 => 0xdcd42e13dcd1a063dcbc9349dc899fdadc546e9bdc38ed1ddbf60d59dbc4987edb8348fbdb7605a4db4a84d1daf32c94dae00c61dabc8c39da760c62d9f18febd9c42fb6d96f53d4d94579f3d92b3203d8fe4023d8fbce72d8f8dd1ed8d397f0d8780eced8563d3fd84df4aad83f4aa4d805b271d8035d85d7910705d76981ced6ed1ad7d6831ffad653e4f2d649f749d634c792d62662aad621101fd5e70edfd5d411f3d5d23b83d5c3ea6ed5b18622d5a2778ad56ff41dd5627910d556beb7d5535169d535a0abd5331721d532805ad51e9800d4f6456cd4c3a1b5d4b454a7d484436ad4620ce1d444207ad43952f7d410d166d4032d17d3ec3fded3eafcce
  | 5, 27 => 0xe54af599e53cfeebe530e9c0e506c2b6e4e54f8ae4dddfc1e4cf5ec1e4aa3a68e49e8b1ae496681be44014dae4163de7e40e363ae3a2c798e39b0211e3803dcde32d106ee320b621e30e01a4e2d4b6aee2bad0b1e292253be2622b59e259f17de23bed75e21c7505e21617bae213064be19d80d5e19c1e40e192ba03e0e3f06ee0cb8fede0c13829e0bbe1bfe0a7b3f9e053c233e04e9750e032e8cae00f7dd1e00c659bdff4a235dfefff36dfae36c0df66e21bdf4bbd3bdef0c72fdecf9e71deb7c5bade95d5d1de896af5de860bc2de551bb4de3d18aade37f6dbddfe66c1ddbc7491dda46058dd94318ddd69a0cddd505e90dd49de49dd1531c1dcd54902
  | 5, 28 => 0xeeb5d28ceeb0d9fbeea32246ee8125a2ee7379a8ee70859eee652f3dee33c8e4ee2229edee16ee38edf3c95bedf3a5f4eddad014edc166eced854719ed1a081bed0ae3b3ed067cb3ecd8905eecaf68d1ec831f67ec40edddec387fadebffd615ebc32f0eeba93c4eeb679fdceb2dfb12eaf5e5aaeac82cf9ea7b6121ea73c6e5e98e412ae96d8b9ae91ce84be8f88992e8f220a1e8d9e2fbe8d68015e8ce3fefe8b2f1fce861ee3fe84c32fce8388857e81ea623e8173f87e80b03f1e7f68861e7e5007fe7a53acfe7709a3be7259e87e7243886e712b5f0e7095cd7e6e5c7c7e6d408cbe6c028b1e65dbfbce63c7dc3e6193bd1e5df0954e5cc1d7ee5a569d5
  | 5, 29 => 0xf8e721e8f8e6beeef8cd1e40f8be4477f8b0b2e6f873fa90f85b4ec3f83b3666f81d459df8119ca6f7db536df7a71018f79fad0bf7458591f70c3bfbf70bba6ff6fc5dfcf6f427def6ea48caf6abf565f6a1547ef69d349bf694ba82f67b3436f6756b0df64c914cf5eeb572f5918d63f5530d34f53607f8f5120b70f481b89af410de5af3f943adf373d18ff3664761f346dfaff2fd84bdf2e0a296f2dc98fbf2c5f541f291f0e9f2464999f22b6086f217895bf20be1ebf2011073f1e1c1faf1cd13c3f1b024dbf1afe5e1f17c3b58f12f5402f10ed0d2f0e90492f0da4dcaf0cf8ef8f07d6616f010b4a0eff72210ef2a66b8ef0d9da9eeea2725eed0809b
  | 5, 30 => 0xfff53131ff8f5b92ff4bdf88ff42ac67fef71f31fea6eee2fea53c17fea260e5fe41a5befe1e5981fdde1448fdd4a203fdc86f60fdc1a674fdb589e5fd91b17ffd658c8ffd530c91fd239a5ffceb7b0afce893f2fcd8c469fcb3a32ffc9ee855fc4180bffbe0a5bcfbd9dd45fbb2e876fbad3fccfba10ff8fba0a5c4fb6108b5fb53f0b7fb2f0879fb074bb9fb02cf4afaef1856fae6d521fa58550dfa3a8cb4fa373719fa2580d6fa1e8e95f9ea5b32f9c5d68cf9bcc0c2f9b184aaf9822ea8f963690cf92bed5f
  | 6, 0 => 0xd17fc840d064b110cdd0ed10cc577a90ca609070ca3b5de0c90d7150be39cce0bd38dba0b936aca0b4a07f50b41294d0b02e0320aecedca0a66c4250a26dd8f0a0135b10a001d7109ef9b9b099eac1309546d9608fba64908b67761083afcbc07d32e2507c40fca07be041f078f61350769c4d20721838d0714161c0713ad9106b40b800618246005dd9ef005bd4aa705b7045d05b5feb1052fbaab05247d6d04f9b35804ad838c03d8029403c7320303b907c703a6489c036e306f0352b377034794fc02fcfba80267b7d30246ec57023263c70202d62001f7e56501dcd02301aca859017eea9600f5f6d000ddc7c2006afb0b0056ed650049d246003da20f
  | 6, 1 => 0x1c0b9b861bdbd2981b9b71101b6cce261b5f56431b4ee8f31b24c4731b2409121b2384021a93166a1a8b3fe01a734a0e19a1f5741999e7ad1961d2841879cc9618691817186129df1852d9251813c9e517fcd5d517ef11681787dc3d178652cf17833126174b9d601737c635171ec94216fd880b16d022bb166eee13164ba3f2147fc18c146dd6781440a0c014198b9213e1408713856c17130a92331212aafb11b2c8ee11ab75d01165853c115559fa11400ca111236e47110faf28108fe769107520201004eba40f9671c10f7929690f3bc9c10f1c3f640ef859ce0eac2f7c0e4fef340e409db80e3d25250e2459f30decd5ec0dc001ce0d3ff5130d34b823
  | 6, 2 => 0x2721ccd62716ff7526e7ff242697626e2691c8df268150de2656fe3a25f26c9625bdb1f0258c1f26258b37e52550506f254231982522670d2482617e243a4f8923955e01234f95ec2340657023364b0222fe512222dd278b22d5c6bf22c8103622c71b4b22afacab2292c26b2215c584220bb7e421c672a6219b70f7218149bc218023042171f8c821527a2d2149be1b2081eb622081458f2066e6cd20612ea520492a72203a3b342033a1d52004ff3f1fe1919e1f2f9d661f2611ec1ee2e0dc1ea26b821e7452101e6f9c2b1e65352d1e53d9691e4382f61e23531b1dd0efc01d6b2d2d1d47c44a1d2e53a41cbe5c741c6a84881c59abb81c4f96891c2bf749
  | 6, 3 => 0x34e3650934b400a93491712d347a70d433c171e033c0d45033b4062933b217d4339f7a763360da92335ab2e0330232c632c4e9903274bf51326031ed321bb4b1318ee0e1317ad3343135d849311520dc3104fd8c30ad53f230a149b4300de2f72f6a65a32f1d70ff2ed6bd042e792aee2e39931a2e1e56e22e126bee2dcea5572dc4b55d2dbb37eb2da090572d5be8e72d04c22a2cf4bac22cf36aff2c8723562c2704f32c1ab1222ba58f602b5d17342b1eae1e2add87812ad7f6ec2ad0ed852ac2b91b2a914c7c2a78311329cdc066299593e92992cafe299230d4298cb976294a971e2948933b28d944a1287285a1284e48dc282f0dac27e9b06a27672931
  | 6, 4 => 0x3fe023a63f8bd1a23f6b2a0e3f60869f3f578f6f3f03ff223ef428f23eca373d3e9a4cb73e95406e3e551d7e3e540a883e2bce9e3e1a1fa63ded4b883dec5e483d3ce73a3cf66af43c9bd1dd3c3d5c133bacd3b53b931d173b89e0c13b76290c3b390ed83af777873acfcd6b3a6f35d03a2b89463a205bfb3a129cb93a0934bd3a08878a39e3274f39ac2850396bedae390bff3a38fc4d1b38a5cb7738953f893849c851383c7379383a55433814359737f8c19737c4503937a43e673783c7ff37741fea376f91ed3763fba336f4047336eb20dc36da9e5a36d305c83685c216366ca879364ad62535f13a8735cef79535c5b4c0356035383525287e35112e0c
  | 6, 5 => 0x4c11ee204c0ea6ec4b87d0634b69dc834b2a72744ae3de024adbdb4b4aac5c004aac2a9c4a993d914a6f273649f4b76449b257b049917fab495025a248d6ad2f48ca1ecb48b1438c489577224860a24a483f969447cd91bc47983db04791731a4768b00946e6af8046b487e946a190f946862b64460739dd45f574e5458723a74527c7474509536644cff07644cdc6eb449b20324471a6db446a10be441ab5c4440fef3b4407deb0437e2b72432846674300225a42fb229942f0dacd42b23a30427cd0bb42680124425dd7de425697df4220bdaa41efd8df41d6fad84124038740e3af2a40d6523340b8d71a4096188c407cf02a401fce324000eb013fe0c383
  | 6, 6 => 0x5c3096485c0b5db65be7f2bd5b3dfd885b20f0ed5ae1bfad5ad791c55a8dd91c5a16df6759ff028259f0224459c74b26598c8372597f657b58e075eb58ba944758b41f4a587a92565879bcb758477daf58007bea57f43dd257e54ba157e5191657d4ba1457cdf5995711788a57034e4e56ef509755ed264955c1868e5585f11e55429507552d250e5515f9ee5463c9cb542beedd53b5c91d53761e3652eee23152d5ebf452b52078529ce629527094425217a07351b0f22d51a760305178e1ba511c646b50f944b350b55e984ff89c0e4fe2f77f4fd041464f8b0f5c4eaf7d114e81afd44e70186f4d9925214d6e85b64d6e1f634d09ed444c8489b64c4209b0
  | 6, 7 => 0x6825478667f6105e67f3c00f679d0d956781da54675edb2c6662ce7e660c5f6665f68f0d65b94152658e5f1e657fe2ad655153df6475cc64643ec2736424a7e863c24b0d63a95cdf6392428e631510c66312f0076273cffa624696a16233ad0a620b26fc61a0ae8c6191d132617d2e646173e581614b8c546136ae8d61320c286125326b60b3d2b0609705a0608668116084d1e1603bc53960061c1e5febd42e5f4749745f28a0025f20ef8b5f16df6a5edcf4885ec7ac6d5e9085b75df3c6e45dd488585dc703c85d9914a75d86ca215d6d532d5d54eb515d40aa705d1c622f5d16d2f15d14871d5cd474165ca404d95c92903d5c6544dd5c57469d5c340da9
  | 6, 8 => 0x77d55d5277b7f3837790d11c77903123779000f7778746a777723d2f7762ca2f7692cae2762c0be27621581776132ddb75ed34f975ad1808757674b775717c267518d8e874cbd91473fa278a73ab752c73aae3de7393c27273161dea73066a4072f4a3d77269de79722d27637227688d71cd9da371a4c690712ee3c6712b82207102565c704ee355702e2dc57012390b700e03396fe953466fc53e256fb92bbd6f31d2bb6f0c006e6eb69ca66ea5a2aa6e80fa2d6e03d5726de4dab16d999fbb6d1e61e76ca844236c8cbfa96b3037766b014a8b6af40a1c6ad27c926a5ba43c699d5ead699558d9696b7a3d6930e8e66922cd8468c55f0f68ba7d1b6844c621
  | 6, 9 => 0x86e33aa086b5d35c863015f486034e9285f3db848543a1f2853577b684fe9bf78464f79d843a946e84262eba840b9ab683baf76783b5082c83a9361d839212a08377f217834e492c834a43bd82e740a282ba4ec2826fbbbc825c44dd822f98cc81c7ede48118f73880a174e3807d62ed7fec8f8a7fda213e7f7ee6a27efbd8917edde7c87e4c20e87df1f7d07dc513917db4ca097d6ddd507d61f6a97d5dd6c67d555cad7d4d87d47d4c508b7d003a757cd9e08c7c92aed67c53325f7c3b8ff17c2ec5ba7bcda61d7bb30d487b8d79597b34d17e7b26442e7a6145fc79a5b0017986976c7967948c78d605f778970dc2788d8e0a787c3f5c77e7ed6577deeff9
  | 6, 10 => 0x964fc73695a0de669584e43d953275e594a06b3c93758564936d9609932a6a2d931209ac92e1da2992bb54b99279628991f4b07f919f4890919236fa9188057d9044e080903cd2b9902187658fd95e2f8fb01a8c8f5a914d8ef5c4318e5125c08e3c87188e2091fe8e14622a8e07d4568df0f0f88dc9c2ba8dad344d8d90fe908d721cbe8d6502fb8d63def48d164d388c35c7dc8c217ea48c0d90c98c0d3d798bbc05368ba6d1c98b8474438b7e1aca8b4d3c3e8ae38bcc8adbff8a8ad97e2c8ac158348a619f588a5f06ed8a571dcb8a16fadb8a016a4b89d780c4899be397894f9e14892962dd88c999b988534ce7882d4239881b090a87f1fc2087a8f2cf
  | 6, 11 => 0xa55693aba504d341a4c32841a475fca7a472078ea460e35fa3f65fa0a3b5fb6ca26e880fa25c133ba21d500ca1f3856fa1dd9e94a19c448ba19558b2a1698f59a14c6cdca078f049a031c1eb9fdbf2769f55e59b9f4d5faf9ef4743d9ec79bd89ec5124e9e8316bc9e464fd49e3f63379deeb1199dd61ba79ce838699cb03dd19c8e9a989c5824829c4138ae9be93a109bce995d9b2760779b1312d19b0678d59af96bbb9a460e429a034bb699e9eea499712589993acfca9938ec6898cc9cb498b1244e98a810f1985fb5909852c3d2980620bd97f9b53a97b95c3b97a6fe939709abe396f7fb7296eee55496e504d996cc909a96c4e8f89688e845967bce82
  | 6, 12 => 0xb4c2699ab3a9a193b2e5166ab29284e6b2918ffbb2841bceb2801df8b244ed29b23a49bab1de2e29b1d5d551b1a93ab4b11ecedfb0b799b4b0a4b11db09b5804b06603f8afac064eaeb56adeae6fdaeeae6159eeae394532ae2b38f8ae286348ae205704ada8a14fad494909ad183cbbad1238faac83d718ac48456eac242068abcde8a2abc8a867abad4d25ab341b93aaf885ebaa8afb59aa63bf5caa62ce53aa5d8b1aa9e5bd60a9c4e3f7a9a71287a9a178fea99e60c8a99668eaa9869d62a981fa63a8936f64a849c0e7a827d0fea81923faa8100ecca7cfebdca79986f3a77c81b7a75deee3a6f7eb21a6e259bda6a7906da695d4cba5cae84aa59e9f57
  | 6, 13 => 0xc357d1b9c2e4a5afc2bde88cc2b3025bc2aa684dc28f50ecc25f196dc22eeda8c199886dc15c9395c148589ec14782ffc11c8fd0c04bec00c0334fabc026b5afbfde8c79bf238890bf0e01a1bee50861be88b2e0be21de03be0eba12bde1bb13bdc40297bdbdabb0bda2d987bd2ad776bcc41876bc51417bbc071426bbd844c6bbbd5bb3bb9ddd18bb6aac71bb422008bafcf120bad7e828baa0cbffba427324ba0f6143b9c5baafb98dabeab9891d3db89e078eb87bf7d3b80574d5b80554a6b80280cbb7f72a6ab7b4251ab793685db785a121b776346ab75414f0b733778cb661d71eb6151a94b5b4aa2eb5558cd3b5437567b530441bb4f99b09b4dfb468
  | 6, 14 => 0xd02eae6ccfc77941cf817425cf7cd4c4cf2afb4fcf19e7a3ce7ef8face5c2566ce521545cdbc5571cdb83a33cda327a0cd69fdc1cd386ce3ccd99029cca10e41cc592896cc4ae662cba07ab8cb2b7f09cb1b7ceacb012b74ca66f636ca6475e0ca46a382ca19529cca139d8bca01366fc9dd1169c9c20ec2c9bc489bc992171fc9872c5ec96d0e27c964cbe8c9098b81c8dac3cfc8b99a76c8b01da6c88f6293c8373744c8150fbcc7d3a0ebc7a73e8cc79572b5c70b138cc6f563b0c6b5958cc6459e5cc5d214fbc5ae0babc53f3af9c5330b25c532a0f1c4fe5c90c4c103a6c45180cec436fbe2c423d297c3d89b66c3d307cec3cc87e1c364cc1dc3593eab
  | 6, 15 => 0xe1318885e0c3b963e0bd6216e0a7b3f9e058e5ade01305a6dfe37d44dfdecfd8df65c7cddf50f847df418bbedf081fdadef353e0dee9c31cdee0f423de4578ebde3d18aadda16452dd9edbaddd614162dd176744dca77014dc69428edc53b466dbe3e432dbd944bddbd5b9f6dbd43088db7b7271db65c2c6db552218daa984f2da9520ddda7bb7b5d9fc770ad9db04e5d941f310d8dbc981d893046dd8563d3fd846a2f7d840bcdfd7d298e5d784daf5d72ef5ead712fd3bd656f88fd62662aad6241862d587ca40d586df2fd51e9800d4e199ccd49f5148d410d166d3fd57ebd3487b57d34093ded298a569d1a16f88d15dc2fed12476ebd0a0fc85d0662572
  | 6, 16 => 0xf2cf3093f2532aa5f2108087f1c02714f18ac3a1f021684ef015997ceff3908eefc8dbabef8956feeeea2725eee7d44ceee24b9cee59ed86edbca2cbed7f8897ed35c5c5ed1f6001ed1c10c2ed16472aec7225baec591678ec4833a6ec3c9cfdec03316dec02c7adebb2676deb6faa8fea2b5becea291e78ea29022ae949da2be90e278be8f220a1e80c2e7fe803160be7ff9483e7d7190fe7d642afe7829be6e729dec8e712b5f0e706ba57e6f4560be6c85632e6a8d797e6619732e62e9858e607eb9fe5ce00bde5a12c9fe57306abe4e0d786e3c94dc2e38405c4e3057398e2ebfc26e2c3e78de2b74d91e283d681e252cf60e21617bae165df79e15bfefe
  | 6, 17 => 0xfdfbb116fdce4a22fdc89c6ffd9a3511fd6e3184fd6b1811fcfa7ae5fcf2d5bffceb7b0afcb143dffcad0248fca93618fc7120effc5709f4fc1ae02ffbdfcff4fbc5e994fb91d991fb636a81fb622790fb52fd31fb49a418fb44553cfb074bb9fae42748fad1c2fcfaa71c09fa5ffd42f9faacb6f99ffc07f96744a7f9645d54f92c6503f8be4477f87de0d4f84af053f80f3ad1f7c0432ef7931264f770b90df74fef2bf74fcd25f6fad13df6a1547ef694ba82f67afa95f63cd655f63ad002f63aa638f62eac19f5d9ea3af5918d63f583b602f52e18d1f511229df436529ef41e4649f39f35d4f3664761f347aa24f2f7089df2f6838df2dc924bf2d77a0f
  | 6, 18 => 0xffdcadbbffa7ff26ffa73e40ff928bf5ff6bc70cff5d143cff33b1a4feb4140cfe5e375efe52aa85fe3051aafe1e7cfdfe14478a
  | 7, 0 => 0x38c3cde8366ca87934f9e75d33d8dee633447943312461872f205a4b2bc5a8372b369ed22b32a9b92add87812a45cddd29cdc06628d944a128b4279a2867d1d62859a79a25e941ca24cff8b524b2ec1a23a8da94234f3cc3220bb7e4218638ff217746ce20a373b72031c7b41d47c44a1b0adce71a8b3fe0197bf6e41852d925183d08cc1813ab01146dd6781451a0bb13237ad812e220cf12cddfa41256029f11236e470f8770120be8930c0b81d40c0b68f6050afb36990acc3ce10a75aa570a0eeb5708e98a9c085c326a07e718ab07890ec60461c898042e7f7b040130fd03c0dca0039a82b70313d48a02ef67e5028e4848024e1b8400f5f6d00085ffa0
  | 7, 1 => 0x69c3bd1866f737b2648b66e86480c37963d8096f6215c443609ba7105f9c6bac5f32d9935f16df6a5df3c6e45def98155d0780915ca404d95c0b5db65b5ff373586211b357e519165782ec2556ef5097551cc7915463c9cb53a8f6085319cac1513aedfc50d9f4c75052b94a5047ce89502db05250256e134ed5b1e74ed59d1f4dcc8f9b4d4cf2944d09ed444ceee8af4bc193f94bb79f484af79e0d4a993d914a19e0d6497e8ab7496b0a7848ef8fd34808fac947e84d1047e7582546f3f1d646e757da469235a245e52d8c4501ce78426801244179e8924103154f404e4e153fb353443e540a883d2279493ca819173b5f98d03a64eb7f399ffe6639532711
  | 7, 2 => 0x9a460e42990ecff198d34d2697ee209397e4107295dce18f953275e594fdc75094ad781793d89eaf93ab4dc9938619d4935179409324124c929b86ae926cbefc91a70ae991276de28f6410288de37bfb8d6502fb8c76a0dc8c3c637a8ad97e2c8a66eac7889d724e8773b64084df1f28848eec4d83e7e94782e711de8275282b820df30081c7ede481a4c97381974fd38192652781209f6d81082f9780e6101d80c572b98027e6d27f7ee6a27ee788007e9fa2557dbb73687d61f6a97d555cad7d3b9cc07c7711977c238b287af6f4c978ecff3a7619818d73e0022c71ab1f277161e709712b8220700a7c566e97bb3a6e55236e6c8ea2e86c88ece36b85809c
  | 7, 3 => 0xc9173a0ac9169c7ac8b07b0ac7e4a5b2c6c18d2cc6031c1cc571cb21c4f565aec4dac1d1c4762275c2f65881c24a82ecc1dceb80c12fd7fbc0334fabc026b5afbfced182bfcca165bf238890bdc84dcbbd9b4085bbe525d2ba81767bb9858bbbb6c7c0f2b6a84257b62b07ceb47bda16b3c56455b3bafd57b2e7a71eb2841bceb19e29acb1918fb0b0a4b11dafc09385af99e6ccaf5ffbeaaf3327ccaef7bd9eaeefafd7aeb79aaeadd7a1a0ada8a14fabe4ca8dab4303a9aa55b490a99668eaa8db3441a721d0d0a6f33c8fa5f03f91a5e5af93a575df5fa49191eba26dc4aea25c133ba22d7051a116d622a0c0f1179f3a6ec19e0c3f8b9d90c4e69b336ab5
  | 7, 4 => 0xfcf2d5bffcecae0dfb8c7b3ffaa71c09f8e80ab8f868b831f6cea564f5419c58f49d119ef41d7497f3278f16f2dc924beee24b9ceeb4623aedd05a80ecb5af8fec591678ec4f0149eb121e31eaff649eeadbb948ea82ed38e80c2e7fe7f2ae53e7e5d496e7b54e48e757a7cbe6fd285ae607eb9fe5e191b6e59d96b3e4fec953e4f15170e4952a83e405453be4014c9be2f3cdb1e0dd988de0bfa4ade0b0c46fdf74c175df3b3481df081fdadea5edccdd176744dcadc874da36c061d8d8429ed7e1ea61d7d298e5d52565f7d38196c8d248728ed0e8e541cf56194dcf48ff8acec1b5d8ce521545cd69fdc1cd592d30ccd99029ccb9c3cdcb9092a1c9e8e892
  | 7, 5 => 0xff57afedfe7895aefe236c5afe0c6c01fd536d0d
  | 8, 0 => 0xf24622c7f1f9cd03edb7d9dddbe7fdccd48d31c6d2784173cd52d7cdcca5cfb7cbc270a3c060a091be2f0ccbbdaf6fc4b647aabcb5e0fc76b19e29acaf99e6cca837e8f99916a4ca97e41072964bbefa92a93537924276378ac1d3287b5db3c9784995db7490fcab737651ba726d2f6e6bbf6b7e679e3ab863d8096f4fd73ea54d79e4744b36c4a046f3f1d646e757da4488eff63fab7cba36209e15308932df2f9bd66c2ac299d1292e66d92781934221f40ce01eaec2be1a6beff419e4b477193db1711867ad1412fd05a5117953520aa88b720935ca560621f9fe05604480
  | 9, 0 => 0xf92dd199e2cfac9ed43a869fb749d50a9ffe539c62a89ff744efaef63d084ce7
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffaaaaff00aa00c3c3c3c3c3c3c3c3ffffaaaaff00aa55f0f0f0f0f0f0f0f03333333333333333ffffffffff0fff0fffffaaaaffffaaaaccccc8c8ccc0c8c0
  | 0, 1 => 0xff00ffffffffffff00ff00cccccccccccccccc0f0f5a5a0f0f5a5affffffffffc3ffc3fcfcfcfcfc00fc00cccccccccc33cc330f0f0f0f0f0f0f0f
  | 0, 2 => 0x3c3c3c3c3c3c3c3c3c3c3c3c3c003c00ffffafafff0faf0ffffffffffc00fc00c3c3c2c2c3c3c2c2ccccccccccc0ccc0f0f0f0f0f00ff00fcccccccccccfcccf
  | 0, 3 => 0xcccccccccc30cc30ffffeeeeff00ee003333666633336666f0f0a5a5f0f0a5a5ffffffffff00fa00ccccc8c8ccccc8c8ffffffaaff00ff00cccc9999cccc9999
  | 0, 4 => 0xf0f0f1f1f0f0f1f1ccccccccccf0cce0ffffffffff00ff11ffffffffffc0ffc0f0f0e0e0f0f0e0e00000555500005555ffffffeeff00ff00fffffafaff00fa00
  | 0, 5 => 0x3333333333333332ffffffffffccffccfffffafafffffafaf0f0a0a0f0f0a0a0cccccccccc00cc00cccccdcdcccccdcdffffffffff03ff03ffffffffff00ff05
  | 0, 6 => 0xf0f0f0f0f000f0003f3f3f3f3f3f3f3fffffffff00000000fcfcececfc00ec00c0c0c0c0c0c0c0c03333323233303230fffffafafff0faf0ff00ff00ff00ff00
  | 0, 7 => 0xffffffffff00ff55ccccccccccccccc8f0f0f0f0f000f050ffffffffffccffddcccccccccc00cc44fcfcfcfcfcfcfcfcffffeaeaffc0eac0fffffffffff0fff0
  | 0, 8 => 0xccccccccccffccee0000000000ff00aaffffeeeeffffeeeecccc8888cccc8888ffffffffffc0aa80ffffffffff00ff50cfcfcececfcfcece0c0c0c0c0c0c0c0c
  | 0, 9 => 0xc0c0c0c0c0ffc0ff0f0f1f1f0f0f1f1f00001111003311333333333333303330c0c0c0c0c0f0c0e0fffffefeff00fe00f3f3f3f3f3f0f3f03030303030303030
  | 0, 10 => 0xffffafafff00af00fffffefefffffefecccccccccccccc88cfcfcfcfcfcfcfcffffffafafffffaea00000000ffffffffffffbabaff00ba00ffffeaeaff00ea00
  | 0, 11 => 0xffffaaaaffccaa88ffffffffc0c0c0c0333333333300330000005555000f555f0303030303030303ffffaaaafff0aaa00f0f0e0e0f0f0e0effffffffffffffee
  | 0, 12 => 0xfcfca8a8fcf0a8a00000000000ff00eeffffffffff00ff44fffffbfbfff0fbf0ffffbbbbff00bb00ccccccccccc0ccc4ffffffffffffffaaf0f0f0f0f0f0f0e0
  | 0, 13 => 0xffff0000ffff00005555555555555555ffffffffffc0ffd0f0f0f0f0f0c0f0c0ffffeaeaffffeaea0000000000ff00fa3333333333003311ffffffffffc0ff80
  | 0, 14 => 0xffffeeeeffcceecc00000505000f050f0000000000fc00ecfffffafaffc0fac0ffffffffffc0ffc4f0f0f5f5f0f0f5f500005050000050503333323233333232
  | 0, 15 => 0xcccccccccc00cc403333373733333737ccccddddccccdddd00004444000044440000000000f000f00000000000ff00bbfffffafa000000000000111100001111
  | 1, 0 => 0x333377773333777700000505000005050000050500ff05ff0000000000fc00fcffc3ffc3ffc3ffc3f0f0f0f0f0fff0fa0000000000f000a0fcfcfcfcfcf0fcf0
  | 1, 1 => 0xffffffaaff03ff020f0f0f0f0f3f0f3fff00ff55ff00ff55f0f0f0f0f0f0f0a0ffffaaaa00000000ffffffffff00fa500000000000000055cccccdcdcccfcdcf
  | 1, 2 => 0xccccccccccfcccec00000000003300330f0f0f0f0f000f000000000000ff00afffffffffffccffc8ccccccccccfcccfcffffffffffc0ffd50f0f0a0a0f0f0a0a
  | 1, 3 => 0xfffffefefffcfefcffffafafffffafaf0000555500ff55fffcfcf8f8fcf0f8f0fcfcececfcfcececc0c08080c0c08080ffffaeaeffffaeaaf3f3f3f3f3f3f3f3
  | 1, 4 => 0xfffffffffff0ffe00000505000ff50ff00001515003f153ffcfca8a8fcfca8a800000000003f003fffffffffff03ff07fcfce8e8fcfce8e8fcfca8a8fc00a800
  | 1, 5 => 0xfffffffffff0ffa0ffffeaeafff0eae0aaaaaaaaaaaaaaaafcfcfdfdfc00fd55ffffffffff00ff100f0f5f5f0f0f5f5ffcfcf8f8fcfcf8f8fffffffffffffffa
  | 1, 6 => 0xfffffffffc00fc54fcfcfdfdfcfcfdfd33333737333f373fffffffffff00ee44ffffffffff00ff40f0f0e0e0f000e000ffffaeaeff00ae00ffffaaaaffc0aa80
  | 1, 7 => 0xffffffffffffffea3333333333ff33bbfc00fc00fc00fc000303030303ff03ff00000000000f000ffffffffffffcfffcffffffaaffc0ff80ccccccccccffccff
  | 1, 8 => 0xfffffafaffccfac80000444400ff44eec0c0c0c0c0ffc0eaffffffffff03ff13ffffeeeefff0eee00000111100ff11ffffffababff03ab033f3f3f3f3f003f00
  | 1, 9 => 0x333322223333222233333333333f333f0000151500001515cccc8888cc008800cfcf8a8acfcf8a8a00000000003f557f00005555003f557ffffffffffff0fff5
  | 1, 10 => 0xfcfcfcfcfcccfccc0000000000cc0088ffffaaaaffffaafafcfcf8f8fc00f8000000000000cc00ccff00aa00ff00aa00f0f0f0f0f0f0e0e0ffffbabaffffbaba
  | 1, 11 => 0xffffbbbbffffbbbbffffeeeeff00ee44ffffffff000011110000444400ff44ffff03ff03ff03ff03ffffffff00000505fcfcececfcf0eca0f0f0e0e0f0c0e0c0
  | 1, 12 => 0x30307070303070703030303030f030fffffffffff03ff020303575703035757ffffaaaaffffaaeecccccccccccfcccefcfcfcfcfcc0fcc000000000003f007f
  | 1, 13 => 0xf3f3f3f3f300f300ffffffffff00ff54ffffefefff00ef000303131303031313ffffffffffcfffcfffffffffff33ff33ffffeeee00000000ffffbbbbff00bb11
  | 1, 14 => 0xfcfcfcfcfcfcfcecffffaaaaffcfaa8accccddddcc00dd553f3f3f3f3f0f3f0fffffaeaeffffaeaeffffffffffccff880c0c0c0c0c000c000000545400fc54fc
  | 1, 15 => 0xfffffafaff00fa500f0f0f0f0f0f0f0effffaaaaff03aa020000000000300030fcfcf8f8fcccf888f0f0f0f0f0f0f0f1ffffaaaaffffaaba0000555500005500
  | 2, 0 => 0xfcfcfcfcfc00fc54ffffffffff30ff30fcfcfdfdfc00fd000000000000fc00a8ffffffffff03ff57ffffeeeeffc0eec0ffffafafff00af05f3f3f2f2f3f0f2f0
  | 2, 1 => 0x505000ff50fa0000000000fc00f8000055550000554400000000003f002afffffffaff00ff50f0f0a0a0f000a000ffffffffffffeaeaf0f0f0f0f0c0f080
  | 2, 2 => 0xff00ea00005555000055500000000000ff00fef0f0f0f0f0fcf0fcffffffffff00ff150f0f0f0f0f0f0f1f0c0c0c0c0c0f0c0fcccccccccccccccd
  | 2, 3 => 0xffffffff03030303ffffffffcc00cc44ffffaaaaff0faa0af3f3f2f2f3f3f2f2ffffffffff00ff010303020203030202cfcf8f8fcf0f8f0ffcfcfcfcfcfcfca8
  | 2, 4 => 0xffffbbbbffffbbbbffffbbaafffffafafffffaaaf0f0f0f0f0f3f0f3ffffffff000050500000545400005454ffffffffff0cff0cccccddddccccddcc
  | 2, 5 => 0xff00ff11ff00ff11fff0fff5fff0fff5c0c0d0d0c0c0d0d0ffffffffccccddddcccccccc00004444ffc0ffc0ffc0ffc0fc00fc54fc00fc54ff00ff05ff00ff05
  | 2, 6 => 0xfffffffff000f050cfcfdfdfcfcfdfdfffffffff00005555fcfca8a8fccca888ff00ff50ff00ff50ffffefefffffefef0000000000000011ffffffffff0fff0a
  | 2, 7 => 0x3f3f3f3fcc00cc44cc00cc44ffff0000ffff0030ffffaaaaffffaaaffff0aaa0fff0aaa0ffffaaaac0c08080cccc8c8ccccc8c8cff00ff44ff00ff44
  | 2, 8 => 0xffffffffc0c08080ffffaaaaffffaabbffffffff00001010ffffeeeeffffeeaaffffffff00004444333333333333332203030303033303330f0f0a0a0f000a00
  | 2, 9 => 0xffffaaaa030302023030303030003000ffffffff030302023030707030307070ffffffffc0c0d0d0fffffffffffffffeff03ff07ff03ff07f0f0b0b0f0f0b0b0
  | 2, 10 => 0xff00ee44ff00ee4400000000ffffafaf0000010100000101cfcfcfcfcf0fcf0f00001111000011550000050500000555cfcfcfcfcfcccfccffffffffff33ff22
  | 2, 11 => 0x3f002a003f002a0f0f0f0f0f0f0f0affccffddffccffdd0000000000000050ffff0c0cffff0c00cfcf8f8fcfcf8f8ff0f0f0f0f0f0f0f5ffffffffffffffaf
  | 2, 12 => 0xfffffafafffcfaf8f0f0f5f5f0f0f5f0003f003f003f003fffffffffc3c3c3c3ffffeeeeffffeeeaffc0aa80ffc0aa80fcfcfcfcfcfcfcf80f0f0f0f0f0c0f0c
  | 2, 13 => 0xf3f3a2a2f3f3a2a2ffc0ffd5ffc0ffd50000000000330022ffffffff03031313ffffababffffababc0c0d5d5c0c0d5d5ffffffff030357573f3f2a2a3f3f2a2a
  | 2, 14 => 0xf0f0f5f5f000f555ffc0ffc4ffc0ffc4f000f050f000f050ff00fa50ff00fa50c0c0c0c0c000c000c0c0c4c4c0c0c4c4ff00ff15ff00ff15ffc0ff80ffc0ff80
  | 2, 15 => 0xffffffff00005454fffffffffffcfff8ffffbbbbff33bb330000000000330077ccccdcdcccccdcdcf0f0f0f000005050000050500000500000000000000f005f
  | 3, 0 => 0xffccaa88ffccaa88ffffaaaaff33aa22f0f0f4f4f0f0f4f4ffffffff00000101ffffaaaafffcaaa8cccccccccc0ccc0cccccccccccccccdd3333222233002200
  | 3, 1 => 0xffffeeeefffceeecf0f0a0a0f0c0a080fffffffffffcffecf0f0f0f0f030f030f0f0f0e0f0f0f0e03030202030302020ccccddddcc00dd00cfcfcfcfcf00cf00
  | 3, 2 => 0xf0f0f5f5f000f500fffffefefffffefa0c0c08080c0c0808f0f0e0e0f0f0e0a000000000000300030000444400004400fffffffffffcffa8fffffefefffffeee
  | 3, 3 => 0x101000001010ffffafafffffafaaffffffffff0fff5f0f0f0f0f0f0f0f5f0000000000000005ff00ff40ff00ff400000000000c000c00000555500335577
  | 3, 4 => 0xfffffffff0f0f5f500000000000f000a0000404000004040
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x85c2c61500848c280103183802133028341060108848c02110818040c0f30700c1860706830c160103180414063008241060103818c0a0401980802003
  | 3, 0, 1 => 0x38103a60e11874c3c040c18382e22310810306200e034c1c1c069804081f30f0103a6190e034c360d0618380818307068186010880cc1a0c07986408183
  | 3, 0, 2 => 0x7060106040c03cc501c0698384e183070184460102098c1c1c01981c380d3128103060e0e820c0e040c18103a0f30a8040060404888c1c230c189002063
  | 3, 0, 3 => 0x1c1c1518042e0f3100341862900818c020a0b98381a0c30081c2e61906830c220d111838020630d8701a61900818c1c1c0d18701a0f3
  | 4, 0, 0 => 0x1c0f41a2241e004083b4120e8662241c804580d41c0046e104070c400224070a81022400828083641a8c008184008d008334070c402324170c402034070c0380d407004082f4170b4582b407004380d4
  | 4, 0, 1 => 0x81c084c4168b01a464170040809418880021a40091c96464251140844407004924840091c10464189140e444070b034224218101a224210041a08407004824041f8c4020d4070047c0841681c580d4
  | 4, 0, 2 => 0x7158464440088c060f4070044655400828a80840714c580d4008c00c5242880408034148101a224280101a2240082866084008e89e3341881c062240081c082a4070041a4e40700474174188041a4d4
  | 4, 0, 3 => 0x7004465d4070b41a5c41a8c0380d40081ca8404070541a224140b4580d422910100f407004665b40081c2408416828580d4009680e0041688058034020dc76224070041a5942c078084442b80406084
  | 4, 0, 4 => 0x81cc00d414004082a401820440f4070b4ce0d4008101a66432810562243218c02034008d0460d4169686e0d41f810c422412004460d41c004220d43081cc00d417004c02b42f8101a4642f00460064
  | 4, 0, 5 => 0x3281076224398101a224071c81a714070b458704071bc0c6e436804080d400810d812435810880f41203410224070040008407004c003402034446a41c054020d4070d40206400810d20f4340101a224
  | 4, 0, 6 => 0x91c100f400810067a4008349e0841a8c02e224071ac880841f80c1022400038081d30100408124020dc242243c8c01a0c40f010887843b8041a764008101a7543081c0608418034185243a004080d4
  | 4, 0, 7 => 0x3581c580d40080c10464170041a76425004460d4008d0080341c0e4020d40081c7436400a081a8141f8040869400a001433407010fe2240081c740040091c960f410004087e403810fa7c400810247b4
  | 4, 0, 8 => 0x12005180d4458c00818407004de06445004080d41c080021240381006894071ac58034188040e88400810540f42287808874070b054864020344485400810068441c0383422400810980f41a80506064
  | 4, 0, 9 => 0x70352071407004540840081c464440082806084038344476447804080d41c0041a8e40700498084070040806403a34083b407010762241a8c0461d41c004665d41f80476084070d41a0c414804665b4
  | 4, 0, 10 => 0x7004347b41c24c021a4070052433400950800f4488101a2240712406224008e8143640f0041a4e4070b4b40d4008e8d82b401038021a400848100f41c0047a0d41f8b4580d4070108e22400840100f4
  | 4, 0, 11 => 0x1c0040847407004664c42500408034318041a08407005304c40f0041a59407114884e4009801a0f4008112e464188041a9642d0101a464010352a224008e866844008341094416880581a407004581a4
  | 4, 0, 12 => 0x7278e40d4189dc02444168b01a9d41c080020341f97c080d410004581a4072701a22407004564e40700492334458c0380d4070b5369a4072641a08416880b40d41c0046e1a414804080d42b8101a224
  | 4, 0, 13 => 0x32810062241f80408624008101aa5407115483340203444a3451004080d407054020d4070101a0c4070054233400a80083340708c1a2240727c02004070102422407010202240711488594008106e3b4
  | 4, 0, 14 => 0x8101a6a45401d180d4358b01a0f40a8041a7640081c340840708c88784538046e0d4008e86c0f4070b4583e400038081830083410a640081d363341c8101a2242500474334021f4f80f42281088664
  | 4, 0, 15 => 0x88c880f41f810fa7c4189dc020041a8c046184072781a904560101a224071144687455804080d40383410894071ac581a400834108440703554864071f4107c4008d01a084120041a0840081d52334
  | 4, 1, 0 => 0x38380d357804d80d403810887840082858334008108e664071acb40d41c0046e3e4008ac10964072b8020d4008112e0f41701076224071bc0cad40700510764020344446403a34080341f80406084
  | 4, 1, 1 => 0x72d866224188040e1a4188040eb54100100622407004ce3345a0101a224598101a22453805640d4588041a084008101a094170b4b40d41c038021a4580101a2240083466844170c4020041011408444
  | 4, 1, 2 => 0x5d004d82b4188040e3240700408474120c4020d42281c088745c8041a08407004740640081170a345b8101a22454080580d4250041a084128101a2241200548334140101a22425004081a40080c109d4
  | 4, 1, 3 => 0x88c1a6641281088784070117c22407010307841a8c03a0841a8057a06407005363640203578224009b01abb448804080d4070040676407004920341c080021a41881c002241f968080d400810220d4
  | 4, 1, 4 => 0x18804d80d407010e022400868100f4618046e0d40081c1a4e40203444c241b83444bb460804080d4328341022407004580040083580084170102422400a6c660f41681c5803400a80080345fac0080d4
  | 4, 1, 5 => 0x81c1a594010c4020d4640f41a22463804082b40700408104009686e12400aa4660f407004064e4008101ac64071c834224008101ac5407070580d40709c1a2240f08c1a224378295a17462004080d4
  | 4, 1, 6 => 0x1a8c0380340708c562241c804080d4070b4582a40700408884008e94033407004065940a81c1a2240081c665b40709c88784008101aa3407158581a4008101ac94149bc0cad400a00d80d4071ac58444
  | 4, 1, 7 => 0xaa5a83340081124d341a805a406412005a20d410004460d40734008cf4100040812402110f00f403a341a08400810066640081c08ce407010342240701088cd40700446cc403b2c1a084008101aca4
  | 4, 1, 8 => 0x828665b437ab42e0f46a0101a22407005b2334039c81a7141f8101a22418805b00d40f010062241c005ae3340081c000841a8c04e1841c004143340081c087e41a8c00c224008108ed646a8101a464
  | 4, 1, 9 => 0x8e86e1241a805b606407010304442c01c085541c0046e4c4071c806714228110e0f41003410224100103422400ab0080d46d0c0380d400a08084741c0b8021a41200456084071101078416ac0080d4
  | 4, 1, 10 => 0x9b05608400b84080d4008101ae040737c087d4168b0060f400ac0080d4071150e08407260902246f0101a224188e4020046e8c00818430ac0080d40081006dc4070041a064070b4b41240719002034
  | 4, 1, 11 => 0x5b804080d4718101a464038107622412804080d40700408e2414004080d4070c41a224070056c3341ab481a0c400a801a0840a95c020d41681c581a4072906622428004460d4008349c0f41a8c030084
  | 4, 1, 12 => 0x210101a224070107c224008ccb60f4169680e0d400814080d40082808484020ec44464070046c5b400834b20f43b80408124168d0580d40097c08124020f47622430814080d46f81c08cf4120b4580d4
  | 4, 1, 13 => 0x8119c0f407114081d4010045633400038021730700466e64328041a0841000474334070b41aaa472804080d4188801a2241c1b01a2240700466e44070b4b40340211c444640081c581a41c038d6444
  | 4, 1, 14 => 0x1480408034280040803474004080d400834106640700466e74318040608400810fc0f412004240844f15c1a90407004c055407004e41a41a8c0381a4070044e0d405010662240f004081240700408704
  | 4, 1, 15 => 0x100040870412004c00d40f03410224250b4580d40081012964070b41a0c40388c1a2244f8040e004168801aaa40381024224070b01a86439034e20f4070059c08400a9140334748c008184640047a0d4
  | 4, 2, 0 => 0x100b01a86475804082b41480474334280047433475004ba084070041a4b40081056a341c804740d46801c080d4070540203407004462b4070b01acd40708c062240700446cf435ac0080d407004fc084
  | 4, 2, 1 => 0x770101a224189dc1a22407004349041f804080d4768041a08400810066a412004085d4168b0340f41f9c81a71407010002241801030524010042408407004083241a80460064070041a0c40700466ec4
  | 4, 2, 2 => 0x228108846400810568e4020349e224121ac580d4010041af14008101af045d0046e1244f01c1a904070b54833407004884e46f8119e0f4020ec440f42281c0844407010d222412004060841c005de034
  | 4, 2, 3 => 0x200c444646f004080d4070ec10224570040e0d4008b0340f4008681e7b400a48660f4073cc1a904378255a0840727806904170c41a2240081d10764169681a0f4790c4020d403810062240211c440f4
  | 4, 2, 4 => 0x73d8080d41f81c083b40081006854189d0020d407011ea7c42282808444180701a5240700400764071ac1aaa40700548334070b4b41a41c0040e1a4070d4081840f00474334070041af440737d9e084
  | 4, 2, 5 => 0x378280cad40081076464070040c33407004461240701054224100041abb41f8108e22405010062240701098224038e866224008107a3b412914084443c8c0380d40081c083b407114081841a8c01a0c4
  | 4, 2, 6 => 0x7004b41a40081c0676421004080d412804082b4148041a084280041a08407035540c41f81076f842b834102240081024a34211c81a71411834440f407005ee33428004081a402048440f41281006224
  | 4, 2, 7 => 0x318101a224070481022407004468742281088c240081c580041c005f60d4000040809300b8408334541686e0d41c004d80d407005f40d4073e4080d4059bc0cad4008108e46402034449440f0044e0d4
  | 4, 2, 8 => 0x709c062242b80408034148041a33407010c42243081c460d410004083e414805300d4008280854417004462b41d0286622400b00060840715080224071144e444228784644421010fe2240100406954
  | 4, 2, 9 => 0x810346a412005363340081066bc400bf4080d40f004081a407200662240081c460d40081c08124340041a0840081056fc41f88c1a22407004924c40081c08104071801a2241f810242240708cfa224
  | 4, 2, 10 => 0x378195a0f40203444a64009b0582b4008d058334071ad483340081006a347f8101a2240081c08884170ac102240088c1a464008102446407004460344f035200f4070041afe400834106a400a6c68334
  | 4, 2, 11 => 0x1a0101a224120101a22407006000341c004340f4008dc2408400b840812400ac0081241c005b00d407005181243784424ad42c17c082b403834102241c8040803402034447a403810342243784420ad4
  | 4, 2, 12 => 0x1d0cc440f41681d180d400810760f480804080d412804460d40700408694020344484407010380d422b50084441f9140844477004080d4070e86c22400b5c0812400828460d418804be0d40682044464
  | 4, 2, 13 => 0x8dc20bb41f81006f8414034102240081006464070b4587e437ab42e164020ac44964070047608405034102241c804743341a8c0382a41f81c0803400834108540081034854008e866a3481004080d4
  | 4, 2, 14 => 0x200d3a2241f8e866224070c48a4442281c0855400ac00803400014080d300b5008334378455a0343081c74334070048e4b422810889d4070048e0840088c1ac2481804080d4008dc24bb40708c88224
  | 4, 2, 15 => 0x8e8664641c0046ece40088c1a0f4128040803407005305441400408034070c40622400810200f407004082a400038020631f8040847407004587e4070110e78407004084c4250101a224008101b044
  | 4, 3, 0 => 0x7004461a4008e9c233402035802241681c1aaa407004b400400ac074334210100622407004200840081006bc4838101a22483004085d41f8117c224008101a944828101a224070701a8641c0801a224
  | 4, 3, 1 => 0x84ac0080d4070b406aa40081c4e0d40083410a341c006100d407004a84040081c08704008441abb4010041a76410004082a421004087f402068440f4008117c46407004240841200408b840715948334
  | 4, 3, 2 => 0x1f80408124008101b0c40726c6622407004467d4070044e0340f004460341c8041a084359400844412004665b4858101a2240081006c24008dc06bb43b8040800432810fa7c401080020d40081214124
  | 4, 3, 3 => 0x378103ead47f804080d4070b0068643081c081a4072a466224008e866bc4000381a0c3578b40e0d422878880841f8101b0d40700420334038b01a8642281c4644407068102241f804460d407004c00d4
  | 4, 3, 4 => 0x8103446407010fa7c40081c083240088c1a9d4008101b0f4128044e0d46801c08034008101a7a40081c081a40081c08b541f81c1a0841f8103422418854020d40a8040e034008101b0e407114581a4
  | 4, 3, 5 => 0xac01a08489804080d4070041b12407005181a41201056224071ac580d4070b446444140b01a864008101a844070c4021241f83410f8400834964640700407114038100022407004091040083410464
  | 4, 3, 6 => 0x140041a08400c501a7b4168b01a6a414004081a416878580d410004060841c038027e400828081a4340b4580d400a081a7b4188e4020d4068213a224070c40288400b50080341f8040803407004081d4
  | 4, 3, 7 => 0x1c0dc242241f8101b1640081d4833407005e80341e0107622416835540f4021b0562240700446444008101b1540081d304840703444764071241a224008117c0f4128041a0841c004d8124070b01a0c4
  | 4, 3, 8 => 0x1700424084070b434aa4070040817400810069d41f804743341c80408444120c402004008101b17421034102240083410bc41f8c41a2240089c1a0f40081c007640700408974500101a22400810e00f4
  | 4, 3, 9 => 0x1480406084008dc58124168b01a8541f80408be40081c083e400004220d3028101a894160350c0f4070101a18407004e00842288c880f40083410c24070349c2241a8c0060c4070c4020343081c083e4
  | 4, 3, 10 => 0x1c1146e44400834960f4070ccb622418880020341c004d803400810340f4008e8669d40f004c00d40700434aa4070b0348640082948334328101a22407034b2224210040803400c1c080d418805600d4
  | 4, 3, 11 => 0x700434084070119c2241a804601341c0b4be0d407114c04441c0dc0622407005363340203444664578b6140d4318100622407005183e407006303341201024224070040c5b45d0041433435940580d4
  | 4, 3, 12 => 0x7006320d4070040818403811960d4368101a2240f004060841c31c020d40081c46034071ac4644407010fc22457838021a47580456084810040812400810249641c8040800400968d80d4071681a864
  | 4, 3, 13 => 0xa90660f40380c10224070b4581248d804080d40700548364008108ed3400a60900f4100043408407004671a40203444dc42281c8808475010ba22400b501a0841f8041a08400b50081a41f804081a4
  | 4, 3, 14 => 0x7006384842297c082b400810d24643581c0844400834109d40f0044644400810349d4189dc02034008106ece4121bc0cad40700434bb407010887841201006224070b4380d41f810d22240115c020d4
  | 4, 3, 15 => 0x8109e034073d81a0841f8ec102240727a3a0d41a8c0340c4070c4021a4008107c0f4070c402b54071ac582b4
  | 5, 0, 0 => 0x22878020d042838080d114896420e008101aa0e0081006f8507012400d1128001c450221d0000e00834ec91f378c00cad5228040e2306a838ee010211141c0106a4080b1e468101a225008b01a3307a83802440182141c9b0203444a01068cc1e7b5
  | 5, 0, 1 => 0x70101a223da838025a068214526f022b406a0e00810200d51c0040e0d19aaa070011b8355be01038101aa351808c8878507494020401a81c080d111c541c01920101ab23008c00803501038080d1128006a30020610486f092b410a0000810d82b4
  | 5, 0, 2 => 0x1c0b8026c06a83a4c010200d41ca90203444a3800810d80d5070046e03042838080d114594023a0203578a01050101a2251f8051a041da8fc1c01020ed41c56008101aa001681c580d412004083706a838082c0688940038008dc2480e2280446035
  | 5, 0, 3 => 0x7054020d04283802d70200d41c010501006a3518035548650097c080d15a8001c2d1600d06a303e820f8a0e0081c743353781012ad4b2838023a19889460040688a4ea354680c102251c038023301a8380803111c54700e00a6006a0e37ab59c085
  | 5, 0, 4 => 0x70101a1a112cb00230024ad46a451808d0ea38008101a7b507494082c06ab207e010203541c9f008101aa5e950101a2250715c020d0428d4d6301606941c01118341ea3500ca4080d51c008020406a8d6500d04089470041b83444a00070041a4e4
  | 5, 0, 5 => 0x759bc082b56a8a4de3a19ab541c2d0088c1aa0e02034447852f0b4602c06a8385a01020495d46f5697410a5610004080d522878080d222838025a068cd45001940101aa0e16880580d51aa78600d4828388a01158214de0415ab546a50008101a335
  | 5, 0, 6 => 0x188040e0d222838087d0688941c010203662b30070041a085578b8020406a87802040682140065008101a82d02034440f51a8065e2306a808de125682147f2e0203444aba07004081251a9bc600656a8001c010696501c0406cb444a0103810460d5
  | 5, 0, 7 => 0x70046c03042890dead018214706f77ab406a0012004081241a806500401a9841c01118354c20e0081024a0e008e814335000d4601c06a11402070200d41c010208c06a24378115a5d50003802332da03a64010203546a019503410a0e06820440f5
  | 5, 0, 8 => 0x75004080d07a8385a0d0408941c450211010b3500a341a085071ac020415a80070011b80d01c2d0206844a3500b6c080351a8b51a2c06a8000204069991d60e0083410a6102034440f507006680406a83802ef0200d400630081006835999c81a715
  | 5, 0, 9 => 0x170b4020415a8393c0d0424141c31009681aa35182d8662259ace0080d112b6860040688941c011d03410a3f02034440f53781056ad4728001c010233926e8d0203444a0e008e8081a5011bc1aad78a81c080d0408941c01024d81aaba378dc24ad5
  | 5, 0, 10 => 0x128065e0406a8001c01021f901c0401b3c44a6f490cd5a0f55d0b8020415a8d402301d01943c010203466a0e0083672085070b48a2c06a83808030408941c01020361aa3800834100f5308b40e0406a8003c0406889002070203490a0e6f8101a785
  | 5, 0, 11 => 0x1aced1a0406ab6803280203545a01038101aa0106910100f575038020d04280674300682166a3039034e2a2e008101abb5120041a330428fc5a040688946277008101aa0e378355af450081d480406a9841c0d0408941c041580c44a770081c08035
  | 5, 0, 12 => 0x22804460d07a8d402db1d0cd41c0406a6844a450f00408445003a802042ea08002040680d46a3002060f0a35008c13636507005480401a83802070206941c010206844aba0081c080d51fa341a081128fc1c0d040894000e39034e283f008e8080d5
  | 5, 0, 13 => 0x2034447107a838020d041194c207022301aaa807168080d5170c4020406a83a7a0406ab541d3c008101aa02008345608512038020406a8b802070200d46a019781006aba0700408035308fc080d1128e01c01068d945a01020348ca070203466225
  | 5, 0, 14 => 0x70041a08a028c402070680141c0106821f0a351809c1a225000b4580d07a0d4032a520cd40230068227ea3518010e0225070106603112838020419b3d47001068cc1ea000081c060846f804080d07a8393004018894780e008101aa3f008101b3e5
  | 5, 0, 15 => 0x1a804600327298402040691941c040688912a001200408034070b4028c06a8d460720d08941c53008101ab23468101a2251a8c0382c06a8fc02070203541c452f8101aa0e3781866ad507004090a01a890bc010682141c011611066a0e008101a845
  | 5, 1, 0 => 0x81c080d26a8fc02040691947045008dc1aa3f00a34080351f838020401a80414a40203545c01400101aa0e008101b41507004743307a8a4de0d5682141c010215056a6f020495aa3507494020d0428040e044603547e01020f41ab23008c01a085
  | 5, 1, 1 => 0x385a2c0d21bdc20419ab547f35020ec44a0e02034b62250700474a419a839be01068214706f360355aa2d00828080d507034102238a838020406d0941c010223006a2d1000408035170385a2c06a804740406a7546a6b180b088a0e020ac447c5
  | 5, 1, 2 => 0x81c740419a83803180203546a011800cb2a020083410955001bc080956a038020a06821462070203444a0e16804743351a8c04e443c28d4ac30160694502d008101aa5807004080d51f804080d7c2ae8020a0203541c01021b01aa0e0203488225
  | 5, 1, 3 => 0x7004080d912c78028d0203546a2d180b054a000737c08cf407005360406ab746004068894bc011800c10a0e00bec080d500038083b112008dead01a5541c45009801aa560f004080d55d038023a19a83862011d03541c016b83410a0e008101a705
  | 5, 1, 4 => 0x1a8c0084466a8a4de0d19ab54c20e008e866a0ea2004080350081c080d38ad0e70040688946b28160350ca01020353a2250003862010020a4de9806ab54de0a021515aa0207004080d52b804080d0428fc080d111c54dead6000c10a010208c1a0f5
  | 5, 1, 5 => 0x10c020406a038de495693141c451183488a0e2b1140844507005520406a91402040183d41c01020362ca35680c008cf50711402042aa8b44004160354492a0203444a00070b4b40d4071ac022306a978d6301603540024008e8668351801034225
  | 5, 1, 6 => 0x70b4020438291402070682141c011183410a359c01006225070040812042d1c60040688941d46008101ab45008c0080d53781066ad5e2b746004221e146a014680c10a3546810fa7c5070c4020d1128380204019c54de0415ab5f8a0007004581a4
  | 5, 1, 7 => 0xa4020406a1bc08ad01a8d4023a0501066a35181101078507004080d8d28908a010203546a019789c1aa0e00812900d5000c4020701a0388a010217546a019403410a0e0088c1a2b502034102207a83802042a10146a019401034a0e06aa810225
  | 5, 1, 8 => 0x1a804600d0328380204069e145c0e009801aa01520101a0f507004086006a8d403490203546a300206088a310081c1a7651a8c0e40338aa78ae010203544001020b01aa42008101a225008101a4807a83a88041603546a016d83410a0e2280406085
  | 5, 1, 9 => 0x54038080d1128380887018894ca0e0203444b4b180101a225a5038020406acd4602306889402070203554ad5008101a0f51f8065c0406a8380280020cd41c01023601aa0e168041aaa5070b4580d4329bc6e125682141c01020365aa6f7081024ad5
  | 5, 1, 10 => 0x70041acc042838020d240214d601038101aa0e0080cba085000382a0106a038020406d3141c011183466a0e00810fa0d50703456081128001c230688901c01020681ea770081c1a08500038081211207802040680d57401020341ea0e020346c225
  | 5, 1, 11 => 0x10004080d0d28d402db4c03541c01020a90ca2e00810060f52281c080d222b74032f0203545c0e00810aaa010203466a351ab7c60043ea8d48a30438214c2070203410a6f6b81024ad502034662207a8d460982408941c010200d54a2e0081056085
  | 5, 1, 12 => 0x700408125dabc81c04068894840406888e2a39008101a335378e866ad51a8385a010682141c010200e9ca3518290662251f8101a0811280002030403d01c010204176a0e00810820d5071ac020401a8d402db068cd41c015203410b4d008c0080d5
  | 5, 1, 13 => 0x1a0020406a0d402305b0cd41c01160350cb3500ce0080d56d004600406a8fc02040683d41c450088c88a070203406225170040e0d0428d4032f0682140207020359eaba070041a0859b8051a0406a8fc080d1588940135038101a801a78c0080d5
  | 5, 1, 14 => 0x7006140d0429841c010206941c9e0682044a380700488335170380203042804080d041194000102034d482e12004080d5578040e0406a8381a330408941c0102036a4a359981006225578385a0106a83803510682140204460341eb5007004080d5
  | 5, 1, 15 => 0x25114020406a9bc6e1056aed4c2070203466a31228040e0d507006a80d042abc1c010200d4bc010203546a0e008101b5351f8b4020406a838a80d0408941c011d0106ca0017010562241c090020409280048010682106a01180d8b6a0e068212a225
  | 5, 2, 0 => 0x16880020d0428e05c040688946b570203444a0e021f466225008e8083307a8b440010206941c015203466a3879004080d51f8051a0d0428fc1c010682166a451801088a6f1b8495abb50081c1a08482838d60416035460040688aaca0e008101b555
  | 5, 2, 1 => 0x408370922e81c01068cd41c01ac8101aa0e0080c109052f004609b19a838d6011d0cd46a01180cdc8a3f02034762251fcd408031128040e980203541cd00081006a00038101a224ac038020406a8fc080d198894700e008119ca0e00a301a085
  | 5, 2, 2 => 0x71bc08ad2628d48a30020754020a0203410ae3008101a0f50081c085406a8040e3a0200d40204069c41ea001a8046017407004095a06a838020d551c541c014001024a9e0081c080d51a8b4600d5528001c9e06a410c23f008101aa0e0682080225
  | 5, 2, 3 => 0x918051a0406a838020401a5541cf3008101aa6f020415a0f5038101a223e2838023a1982141c2d0083576a38009686e0d507278020401a838ac01118354000e378195a835008c04e0d517004082b4b2804080d1991946a0118010e0a000203444464
  | 5, 2, 4 => 0x7080080d112838023a2a02146a01180cdcea2d008101a9d50756c1aad0428e0de3756b3948a010381088a0ea20041a085070040823222ba8020406a5941c010215006a0e37a60a8ad507004080d44a8040e0406aed46a01181c834a580f004080d5
  | 5, 2, 5 => 0x7004080d2da838020d041c5402b00203466a0e160341090549838020406a838028c068cd41c010200d76a001c038021a407004080dae28040e0406a5940204238348ca01038101a405228041a0807a838031d020355d4010381006a0e0200c447c5
  | 5, 2, 6 => 0x378e9c23356a80014040688903c01020b01aa0e378415a085378115a035e28d6700d0408941c010200d2ca580711408445831bc08ad2ea8d6ba049f08946a2d1803418a0e168c4020d5070b4742c06a9a002041603546a30160350ca010381006225
  | 5, 2, 7 => 0x1a8c0580d66a838de54569014de1106ab576a010211c1e4651a8c046031128d4023011b3d5ba01180101aa35008c0fc0851a804080dafacd4603a198894000e0081076801050101a33507004080daf2838de125682141c011d1b01aa243781170ad5
  | 5, 2, 8 => 0x121bc66ad2da8101a2207b4d41c2d008107ca0e008108848500038020423a0385a01400354020406aa81ea6f1bab406bb5000040e0d3b20fc0204069c54ee010381088a011d0280803507004090806a9bc1aad0428d41c310081006a00070e866224
  | 5, 2, 9 => 0x10004080d22295802070203547e01020ec44a01038101a1251ad88080d1128388aa90211141c01b08101aa07020b01a22507005360415a8001c012480d0d601020341ea0e1681c580d507004080db0297802b00203541c2d1603444a0e2281058445
  | 5, 2, 10 => 0xf004080d3c2838020d5502141c011183406a0e2b004080350758c020406a9841c01020f941c041600c44a0e228101a225071bc203356ab7c02070200d40002008352a80e00a0008035228101a4407a8b462200083546a011803418a35008c066ec5
  | 5, 2, 11 => 0x4f8040e0406aabc02040683d4700e169681aa38008e86e0d5071c8080d112838d6010682141c6b0081034a24008b01a3350a8040e0d04283808441988946a011806920a040680c440f5170041a0807a804080d6783d41c040695444a6f1d0cd5abc5
  | 5, 2, 12 => 0x9a804602306a83acc040688941c5f0203444a3502036ca22507004081a0428388a04221e146b330682044a0e02034ba225b21bc600656a8e01c0106a1941c014d81066a35168c1483350081c080d43ac181c010203541c450691010a35008c0884e5
  | 5, 2, 13 => 0x7005520419a838dead01c4541c2d4f03410a5600828080d500038022306a0001c010204906af31803520a0e3b8101a2251aa7860034828381a03040895500e008101aa0e008359e08500834109007a9941c010203569601180101aa000700408104
  | 5, 2, 14 => 0x718c020401aa7802040683d4020406919a6a61038101a03507158023a19a8901c01020494de0406ab508a0e008105678500004080d51a0e002370688941c0401888f0a0e0083466aa500a60080d07aabc1c010682146adf1833c10a07021f41a225
  | 5, 2, 15 => 0x1f804080d15acd460040d08946a6b1803554af207004080d514804080d2da8fc080d018894840102034e2a35008c14833512004080d51a8fc02040682140039008101a801021501a0f507010fa0311280474040183d55e01024281aa0e008101a665
  | 5, 3, 0 => 0x54080020406a8c4025a038354700e0204844a0e00a601a0850081c740d04291402042203d41d67008101aa383b804080d51a91460040c28001c040d089002040683d76a42998101a22502034447c07a838580d111c5470012f8101aa010211c1a0f5
  | 5, 3, 1 => 0x7004080db428d40230030cd41c011d00c10a0e00c70080d51c1bcd81256a8d4600415089448011d0101aa6f8a0355a7b5008101a03232804080d07a5940204069001ea0e4f0041a08575004080307a8008a1e0211101c1e0203444a0e0083466085
  | 5, 3, 2 => 0x70041a085da83802043e8cd41c0d04088f8a3518035540c50081c0803242838080d480894023002036aca0e00811240d52c038022306a8380204658354bc01180ccb6a010200c440f51a8b6502c06aabc1c01068cd6d201180101aa0e009501a085
  | 5, 3, 3 => 0x378355a085e28b402070200d41c01068212caea0700406085008101a084ea80408030791947e010203476a0e228041a4e50081c1a08112838dead7a00d41c014d88c1aa0e02036d42251f804080d19a8388a01220214003f038101a8011d0101a845
  | 5, 3, 4 => 0x7004462c06a80414040680d41c6f022b42ea0e008105812500004080d2320d4023011a1d41c010380c10a3c1f8101a225070040608112838087d111f144801038101aa0e008101a4c50081c740d19a89002040688941d6b008101aa3500ca0082a5
  | 5, 3, 5 => 0x2b004080d07a8380254068cd40204068481ea011d0281a0850f004080d2228040e04069f14082c068881ea3518150802251a91460272228b8de12568214080d1103cf6a0e168b01a0f5000fc080d7c203862010682141c01020a81aa3f02034447c5
  | 5, 3, 6 => 0x5600406a038020406db54b061038101aa0e0083466bb5001bc220d56a0e00e04068896d801180101aa5817004082b517004086c15ab7c02040183d4700e1683444a380711408445308040e0401a8380204069d941c4500834b2a240700408035
  | 5, 3, 7 => 0x7115480406a8e01c04018894526f5680c10a0e0203444865008101a334ea800080d4e88906b6e0203444a2d03810580d507005000d0428081c0d0408941c6b0081088b21070041a0851c00408370928fc02040188946a30119f444a351809c06225
  | 5, 3, 8 => 0x70b4082c01a838020406a0541c01b78101aa0e6f804085d507158020d042ae81c013603541c010684810a580081c080d500080020401a11402040699940207021b01aa0e2b004081a5038101a441128d403380682141c2c0682044a2400ac0080d5
  | 5, 3, 9 => 0x70c4020d19ab748a300211141c2d164281aa0012804080d40737c02030428e0de6c5680d46a011808c06a4a008e8080d5000a0020406a038020401d0946201038e81aa00070c41a2241c090020d19a8380254069014020406a1c1eb35008c074335
  | 5, 3, 10 => 0x71bc0cad2da8388a041b91157e24008101aaba3782866ad53081c082c06a9601c010200d4023a0503466a0e008101a4e50081d360406a83802043600d41c042200c44a2e00810582b507004460d3c29841c2d1603541c2d0081054a3f0203656225
  | 5, 3, 11 => 0x21f41a2207a838b4040688941c014d81006add18010062251c008020d0428385a01069ed47e041603444a00188040e0041a806e20406a8901c011d0cd40401038101aa0e00810067051a806e00d0429143c04068894040e168041aa35358c148335
  | 5, 3, 12 => 0x810580d2329bc081256a594020406918f6a0e00810067b5070b01a33112838020406965462010383444a0e1697c080d5070041b730428081c010200d41c0106a1c10a0103aa4080d564038080d11280084040688901c041b80c44a0e02036e4225
  | 5, 3, 13 => 0x8e81a0807a8a41c010203541c01390101aa0007004087045d0e0023706a8d460040e035400011b83576835180e86c2251c0b4023706a83802041996d41c0106821a6a2e0083456085000385a0d5520005c010204901c015481006aeb378ad5a085
  | 5, 3, 14 => 0x14c7c020406a8388a010233146b740203444a38008106e03516880022c06a8388a04158894700e06888e2a01038101a1a507004085422283802042a16d4000e0089c1a80e990041a08530838be0406a8003c011183501cc7008101aa0e3e83410225
  | 5, 3, 15 => 0x7006280406a8001c451191107e043e83444a0105010580d51acbaea0d1128808a010203540207023601aa0e021f41a7c500810064807a9bd30ad2403d4020702034f0a3500b6c0608507004be0406a83802820203541c0422088f8a0e0081290035
  | 5, 4, 0 => 0x8e81a3307a83802042e9214025a020dc1aa351808c882251add8080d1128b402040183d4c20e009801aa0e008101a5c5170041a084aa8002a010383501c011d0b066a0e008100678500834102207a8d45a30161f940207021f41aa00070b01a864
  | 5, 4, 1 => 0x1fcb0080d1128b402070206941c010192010a3f025e81a225378106ead6728041a080791947e010203406a0e0099c080d500038022315a03802030403d41c040688af2a0e390101a71507004080dbc283802043e80d44801020341ea0ebb8101a225
  | 5, 4, 2 => 0x2034440f44a8e01c01118354c2010200c1ea0e008101b7c5008101a0f4228001c01020690d00e008101aa38070040810521006660406a8396c040688940204069f01ea0e008b01a715168040e0d042838097b0688966a011801034af20711408445
  | 5, 4, 3 => 0xbe8040e0406a8385a2c06aa94480e0083410a6f0213d5a0351a80460041528040e0401b3d40035008c00c835008c0587e50081c08030428d46004439e147004068881ea010203456965070b402030428380204069a94482d008101aa0e4f8c4020d5
  | 5, 4, 4 => 0x3782808ad1b2838022b198214b001020341ea01021b01a0f502034882207a838020d041f15d40e0203444a000f0040803412804080d3c2df81c010203544804068cc44a0e0088c1a4451a80460982a29840207068216a00e0081006a2d020b01a0f5
  | 5, 4, 5 => 0x70107a0d1128e01c0d0408941c012a0ac10a0e008100780532d0c080d1128008a070211100e8d0203444a0e008101b6a5308380203042838027206a194706f1b8415aa3f008341022530890020406a8007e010203506a300e0350cb7f180101a225
  | 5, 4, 6 => 0x1a95860a419a838de49569214783f008101aa02008101a0f51a80460230d283802043e9f145a070203488a0e168b01a085070b4082c0d2800400106821002040680d3aa0e008dc460d507004098106a8004001020690029b020341ea01038101a9a5
  | 5, 4, 7 => 0x578385a2c06a83862010680d46a011815080a58070041a0850081c083301a838026c0682141c0d2202044a0103a6008035008101a4f19a8000e040188901c2d1603456a3f008101a7c5171bc080956aa34080d1111941c04068888ca61038101a895
  | 5, 4, 8 => 0x1a804602701a83ac601020494000e00a6090861038101a44507114460d11283862010200141c014d83410a6f050cd5a08507494080d1128e07e0406889402070203512a6f1d13c66ad5071ac022c06a80552040683d46a2d1800d54a0e378e95a175
  | 5, 4, 9 => 0x1a8c03408112838020406a194700e068cc44a0e6f8101a2251f8101a441129bc14545682146a01b70101aa0e008100689501038020d042838020dc102141c0113834f0a0e16968080d5070dc1a081128d4609b1988946a011808cfaa24008e808335
  | 5, 4, 10 => 0x735c080d1128007e041d88900204068681ea0e00aa41a085070b4580d19a8381404068894942d008101aa0e00aa4081a5168c4020706a80474a00203547001020348ca0e008b01a085070041a083da8040e040696d4000e00a906680e00810581a5
  | 5, 4, 11 => 0x8101a7807a8c402070200d4bc6f180195aa3f020dc1a225008101a442328d48a301606941c01020359aa0e008cc104051a8c05803432838de335696d4c20e2d0101aa0e00810065b52f0c00803112ba802041b83546a30548cc44a001a8c01a0c4
  | 5, 4, 12 => 0x1038020d19a8001c01020f930801180101aa0e00e0c080d500aa5a80406a804087d0683d4bc019503410a0e00968080d51f804082c06a838029b068cd470011b83410a0e00950104051c038028c06a8e0de1106ab54702d100041aaa80700408125
  | 5, 4, 13 => 0x1c038023a19a838020d041e140038009b01a83518010fa7c5070101aaa4828e002d702035400010211c8c80e00834667b50700446b206a8380298160354040e4f0041aa9e2b8041a08510004080d432b201c010203540042008101a80e0083434085
  | 5, 4, 14 => 0x700474332da8d4d630160354bc301d0cc44a35168c04644537810d81256a838027d068214020a0203488a0e0a804080d500828080d2da8b4020d0403d41c016c8101aa0e0083410f1516804081a07a9140e040688941c041183444a0e4f004580d5
  | 5, 4, 15 => 0x700536044d28d403740203541c01021f4f0a010200c100f51a80460040ea8081c010690141d850203444a38008dc1a3351c038020d38a80070370688900e720203444a356d8101a2250711408031128388a010233d40001050106680e169c81a225
  | 5, 5, 0 => 0x1a8065d7506a994020406889402070203400a0e008e86e335011bc081256a8385a010d02146b87468101aa0e390100622507004820d042838022c0690140204160353aa6100834100f5121ac020406a8380386020354020401b3c1eaa83081c080d5
  | 5, 5, 1 => 0x1a8c0580d062838620116035400010388c1a838008dc1abb5000040e040921bc0812569ed4ee070203444b3007004080d5378349ead0428040e04068d941c56168b01aaa80081c080d51f804087d06ac181c010200d41c01c403410a381700408125
  | 5, 5, 2 => 0x38022301a0380377020355500e0081006a0e0080d9e0851a8046023222838080d221e14de80050cd5aa0102035340f500078020d042038098906889448010203410a0e0203598225070101a48112838020406a8d41c040197444a0022810880f4
  | 5, 5, 3 => 0x170388a0422280408330183d41c01025ec1aa0e168101a225378115a4c07a838087d0691147f2c008101aa014c010060f500010062207a0fc0204bd03541c39008101aaeb07004080d507290080d1128d45b701603541c010203714a0e008ac06085
  | 5, 5, 4 => 0x1a80460040ba8388a1e0211140007068204480e008353408554038028c06ad601c0106821402040683d12a00071148808407278080d4828d4032ac583541c014d81088a2e038101a2255d038080d1129bc08ad01a115e401038101aa0e00ad8080d5
  | 5, 5, 5 => 0x90080d1120001c01020010700e358041aa0e378100cad530838080d11297802301183541c01020ccbaa0e024281a2254f0040e0d0428b81c04018894706f19ab4baa35168c034aa51c00408032ea8a4de335696d5e40e0081006a010383466085
  | 5, 5, 6 => 0x7004080d472838023a021216fe01180101aa6f052b4060851c1bc1aad4728d460040686146a01181c010a0e008cc06085008101a5b07a804086c068ad41c6f5693010a0e00a60060850081ca80d0428001c030408906a300693844a0e00d681a085
  | 5, 5, 7 => 0x7004080d722838088c0688941c018e01006a2d100101a225070041a0844a8e00237068494702e168041aa3f03a34080d50700406084aa839e601068214de10568201ea00189dc020d400810060f4b28fc1c040688941c7206888e2a0e4f00406085
  | 5, 5, 8 => 0x70063a0d042838020406b9941c6f490cd5aa6f2a2b4800f510004740406a838d62c068cd41c01118349ca0e008107a0d51c038020d0429bc740a568d940061038100683807004081a5378e8d82b56a9bc24ad0403d41c012a00c10a0103a34080d5
  | 5, 5, 9 => 0x70041a082da80002042383d0bc300682044a35008c034aa51a8c0581a4328051a04069194000e358108880e168b01a03507004098c06a8e05c010200d4003f0200c4486f1d0cd5a8451a8c01a59112a4c1c0102069404010203456a010383410405
  | 5, 5, 10 => 0x71bc66ad262e341c01020354703f008101aa0e00834115e50700408032628380204221e166b2a0203444a0e37a615a4c51a80460062da8393c0406a1941c3a020cc44a3f008101a895000b8620106a0c402070682141c010182080a35180ccb6225
  | 5, 5, 11 => 0x7004920401a8b8025a0203548a04068881ea35008c13633507005600406a880020406889402a4500101aa0e008106e1a50763c020406a8a4de0406ab541c450081024a0e008131c0d500004080323203a8804068894020702034eca0e008101ae75
  | 5, 5, 12 => 0x1a805b6332da808020406a5557e0e008101aa7202034440f5c8838020406a838020d0458141c200081006a3807278020d507640020406ac7c02db0203546a011806810a016a0101a4451c038020d19a8fc02040691141c6f248cd5aa3807005300d5
  | 5, 5, 13 => 0x1ace0087d3e28388a0d0408941c45008110ea0007004084c4000040e3a19a0fc02041b835462010383466a001881c1a2241a9ac60232228941c010203546a30021f844a0e00834665b514038020406a83802980696d54e0e008101aa001f804083b4
  | 5, 5, 14 => 0x15c020d0420b88a01020ad452011d0101aa000088c1a0f41c038020d20280002040903d247330203444a38008dc1a035008101a3607aaa002040683d402040691902a0007004082a407006de0401a8d4023002061400010501006802008101abb5
  | 5, 5, 15 => 0x8101a444ea8fc8a040688941c010203726a010200c1ed353081c080d2aa8005a201603501c45021f444a35008c148365378e95a3607a9081c040688946a01180ce34a0e020344592507004080d7629848a070203541c720682044a2d0081c580d5
  | 5, 6, 0 => 0x1a8b4601c06a8b8080d1103d4020702034aaa0e008346c085121bc1aad042aa01c01068215e401020341eaa807004081a5070101aaa1128b81c011183545c0e0081024a010381058035228040e0406a838020411835402040683ccca0e1680458035
  | 5, 6, 1 => 0x22804080d2328b8025f020ad41c01160ac66a0006820440f40003802542020040e720203546a016d8101aa0e2280408035071ac080d1128383c011183541c2d009c81aa351801088785070c4020d2228fce40406889402070211066a000700424084
  | 5, 6, 2 => 0x79038020d042804be070203546a011847090a012a034100f507004e40401a838e40d198894020406919aca9e00834100f500004740a19a0e01c01020f94de0d5682108a0e00e14080d500834660807a8385a9b1603541c2d520101aa0e008101afc5
  | 5, 6, 3 => 0x834104007a95894010203540282020348ca35008c0380d507004be0401aabc1c040688943c011d0101aa0e16804087e507004d82c06a8001c01400cd0020d0403d76a010383406085170381a08112838080d678894000e009801a801022481a0f5
  | 5, 6, 4 => 0x703410901129bc1a3356a1141cd5008101aa0e2280474335170fc080d1128948a010203541c016583410a003081c1a08407004099406a8005c011582106a301502044a0e00a90080d52c038be0406a914020a020354de2b568212ca0e3b80408035
  | 5, 6, 5 => 0xf004080d1128e00207020494de04068255aa0e4c0101a225038e8080d1128000207020690700e1680424a38170041a0850711474042228007e0d0408906a301606844a0e168b01a1a51a8046041202ae81c010203541c72020b01aa0e0083411955
  | 5, 6, 6 => 0x7010a80d11283802f70203541c3a0200c44a35008c01a4e5008101a7b69a80048010203506a01180e82ea0e023d41a225070101a951128b802040691941c9e0203444a2e0700408035070101a3b112cd51a040188953e310081c1aa0e00aa4580d5
  | 5, 6, 7 => 0x4080d422038080d112ed470011b8b01aa0007004743641f838020406a8380272069c5402070203520a0e188041a005071bc740656a9bc08b856a8d41c2d0083520a0e0f00408035000041a082320380204aa0354000e021f4f885807004c00d5
  | 5, 6, 8 => 0x7658020406a8385a04069c541c011603434a0e10004081a5071bc92ad01a914020406b09400070203512800071ac580d4071140e04222df402070200d41c450211044a01020341e81507004088c06a9bc081106ab541cc3008101aaba379b056ad5
  | 5, 6, 9 => 0x57804083706a8007e010200d0702e0083466a0e228044e0d507004080d26a8d402300696548a1e0088c1aa0e02034449652c03802042aa9bcd80d56aed41c040690044aea070100622507080020d042800023a1983d01c010200d20a352b0c046445
  | 5, 6, 10 => 0x4082b4b24d4032a0203545c0e008e866a00008281a0841d028080d1128c402070680d4de0d56b0010a0ecb8101a22516804580d07a8d402301996d41c310203444a2d008341e7b55403802041f28381a081121941c070200c44a0e0096808125
  | 5, 6, 11 => 0x8101a5507a8041a0807b4d41c800203444a0e71804080d51c004080d4b2838082c06a4141c0401889f0a00070044644400810580307a8c4020702001402040183cf6a38168040e0d50700474042a2890020436035402040683f32a0e008101b985
  | 5, 6, 12 => 0x7158080d1128385a2c06a6941c450088c56a0e02034242250081c580d042838de04082b540272020341ea380081c080350081c080d43280536340203546b9a0203444a38070b402035070b4022c0d280408441983d402040683daca020081c1a085
  | 5, 6, 13 => 0x70045803042804083706aed40234020b01aa6f020355aa350711402040d289002041603541c010200d0ca0e6f81006225070041a082ca8385a0406aa941cdf008119ea0000810069d407004083b1128081c01018214de80360355aa3f0701076225
  | 5, 6, 14 => 0x7004080dcda8d652040688941c2d009681aaea008106e03591806660406a8380244198214020d018201ea00070c402034070044e0406a838020d2a82146a3039034e2a1e00810460d50097c080d07a8d45a30161c140282020341ea010381088035
  | 5, 6, 15 => 0x70040847232c2448010203540035180103a80e02036e6225070c4020d3b28388a01021f541c0406a1c44a0e008101b9c522878020401a8380254220214700e168b01aac81f8101a22521038020406a804b4070203540314020341ea0e009c81a085
  | 5, 7, 0 => 0x70047404092838080d1134d45c04068ac44a0e168b01a4451c0380204262838020406aa941c04160350ca0e0097c1a0850711408232229bc089256b4d41c010697410a01038b01a33507004b40401a8d4d630220214700e009b01aa3f22804080d5
  | 5, 7, 1 => 0x7005ae0419a8e002040903d47404068881ea0e0082808335071ac020406a80002040d03d05001020350ca3837b5c66ad507004583301a8fc02720203541c014c0b006a383782866ad50a8040e0406a838023a1183540065020344480e3b8041a085
  | 5, 7, 2 => 0x8101a9007acd51a0d0408973a0e008101aa2e07004081a500038029b19a0e01c01548354ca0406888f8a35358c058035121bc56ad04280408370684941c013903466a35180b054865070b46e2c06a9bc14335696d41c010208c56a01020341e6a5
  | 5, 7, 3 => 0x1c03802120428d402300201941c45021101ea0e00e1808035070b53c0406a838de0d032b541c3a0682044a0e0081c460d500038021a0420b40204069a941d9e0083410a0e0088c1a225378e86e1256a83802040908945a1e008101aa38378dd5a4c5
  | 5, 7, 4 => 0x1c038020d0d2839a0010203541c04018881ea0e18914020d53081c740406a838080d1168146a3006a40e2a35008c05408517004740415a8001c01548cd01c040688a1aa0e008101b9f507078020d0428c402071603555e0e008101aa45008101a9d5
  | 5, 7, 5 => 0x70040803c528800204068214003f0083410835008c0581a51f8e8080d1129bcd82b56821470011b83488a2d038101a22507004082b2429bdc20406ab541c2d2281088a0e0200c9022502034440f23283802046792145c3f008101aa390081c080d5
  | 5, 7, 6 => 0x8e8080d232808020d0403d46a45181109ca2e008105622507004085406a8e01c01090cd41c011d01006a24070101a225308388a04222838740d1988941c01023d41aa0e4f004080d5070b40803112cd4028d0200d4702d008341ea0e0383410225
  | 5, 7, 7 => 0x53838022306a8381a08113e141c6f568d8b6a0e008101abb5070105633112804580d0403d5d401038101aa01068201e7b51c004080307a8380204238354020406a181ea0e008101ba151e038080d1128000207020011500e168b01aa61038101a225
  | 5, 7, 8 => 0x7004080d4b280408440183d470010383410a6f19ab4b60f500090020415a038020d19a414de0a022b490a2d008101a8551f8107a0d1128e01c2d008694000e02110f080e009241a0351a8b4609b4d29841c040188947e070203444a0e00a6008485
  | 5, 7, 9 => 0x70041a084328d460230688947024008101aa01020344446507004081a432800020d0427507e04068888ca20008101a3351f83808031128d48a302216541c014d8b066a0e00a900833507159480406a80040040688906a9e181c81aa0e4f0041a905
  | 5, 7, 10 => 0x378115ace07a8380204c600d4046f158cd5aa35228c14833500038dead0ba038de3356b9941c01160346ca6b28004080d52c038080d1128040e0d2202147e0406889f0a012d0101a0f507010d80d1128d46004068314700e0080c10a35008c142335
  | 5, 7, 11 => 0x1c0101820b6a0e0081006465
  | 6, 0, 0 => 0x38082c0688946a6f6dab4060861a804602c06a19a6a30020b01a2261a9140230119118bc01180101a22614c7cde0406ab58000e00a00080d51a8051a3a020358706f020dd5a0361a8b402300682186a4500ca8080d61a8b51a040688981c6f021515a5b61a80460042083586a6b008c008036
  | 6, 0, 1 => 0x1a804600406d5585c6f06ab4109561a8051a0406cf986a302a0341022607114023a0203586a01180e80836600039be010200d63e01180101a5b6071be280406ab586a9e180341022600038ac010203541c01020b01a3361a8c01a33040898000e008101a125378115a032403d8003500ce0080d5
  | 6, 0, 2 => 0x1c038de04082b586a30068208022600038020406a1d46a011800c109061a9ac02301d0cd86ad0008c008036071bd5a032402181c6f5680c100f61a8c0087d1988986a01182901a336121bc080d5683d8de3a068cd5a0f6071bc08ad2e9218003500dc0080d51a9ac60041603580143180101a225
  | 6, 0, 3 => 0x1a804603a198218480e378355a0861aa7802300200d8000e008101ad351a95802301183580035378c00cad5000b80204068ad4de04068ad5a9660711402070203581c45008101a226540385a0102035a863002034447c61a8046004ad03586a011803554716378101aad07a11800354f0c01a905
  | 6, 0, 4 => 0x1a8c0580d0424186a8d02034447161a8c00803111f19506107004080d6071bc56335682186a01180e8a808637810d80d5683d8003500ca81a08507004e404068898000e021f41a2250000474040683d46a0118010464461a80460042a00d86a6f18260a8ad69a8c0087d0688986af3008c0080d6
  | 6, 0, 5 => 0xd4603a1988946a6f181515a406071bcd80d568218000102034440f5378101a4f19ab58000e008e81a085011bc080d5683d85c0e008e8080d6964d460040688986a2d180e8580d69a8c0097a06889a6a01180101a036071bca82b5682186a01180101a5b6000d403330203546a011803410716
  | 6, 0, 6 => 0x1a91460a902111a6a01180341022601038de0d5682181c6f06e095a086000b402070203545c0e008101a2261a8b4602c0688986a451801058446121bc740419ab58000e008100648500004080d079194000e37a615a485000fe6a01020354000e00810060f51a80460042212186a01b8010580d6
  | 6, 0, 7 => 0x71bc08ad0196d9d46f020dc1aad6000901c01020354000e008e81a33507004080d2202186a0118035540861a8065c8d0203586a011808c1a0361a95802300200d86a30020b0062261a9146004068898000e16804080350003802070682141c6f06ab4107b600038020d040894700e008101a086
  | 6, 0, 8 => 0x1841c010200d41c2d10004080d61c1bc6e0d5682186a451803488086071bca8ad041018003f008101a225071140204118358000e0081056335000380204069f146a30390101a2261a9ac02300682186a6b008c0081a69a8046004069f186a300211066226071bc66ad04101800610081c080d5
  | 6, 0, 9 => 0x7004082c0680d86a300680c102261a804600d678218000e16810580d51a80460040d0218000010004080d41aa34080d040898700e008101a3361a9be54335696d8040e3783466ad61a9146004221e18bc2d008c0080d6000e01c040688941c01020dc1a0862f1be540d5682186a011826c08336
  | 6, 0, 10 => 0x37828080d5696d81c6f06ab410f161a8c00803111e186a011803466aa6001601c010203546a01182a408336000380204360354bc30020346622600038080d2208946a2d4f0c01a0861c038de3a19ab580038379b01aad5000d402301183566a3002034882261c1bdae0406ab581c6f068cd5a7b6
  | 6, 0, 11 => 0x1a8c0580d111c581c01020dc1a336000081c01020354000e020dc1a225378115a030403d8040e378355a4061c1bc6e0d19ab581c45008101a0f61a806542c068cd86a30021f4062261a8b4028d020358000e00a6c080d5001bc140419ab541c6f1d0cd5a5b61c038020406aed86a56008c074336
  | 6, 0, 12 => 0x1a804611c0203586a4500cbc080d61c1bc6e0d56aed86a9e008c01a086070b48a0102035a0c0e378115a036071bf100d568218702e3781024ad60003802a90203541c6f1d0dc66ad61a804600d1982186a01182601a0861aa34080d198898000e008101a7b5000d460040d08966a0118010580d6
  | 6, 0, 13 => 0x308388a01020358005e00ca8080d51a9140230220219d60e378101aad6000e002041b83541c6f15ab4060861a80460043e8cd86a3006820447c62f004603a020cd86a3002035202261a8046004658358486f020355a086071bc080d56a8d86a01181501a0861a804600406da186a01180e806086
  | 6, 0, 14 => 0x1a8046004150358706f022b4065d61a8046023160358000e008101a7851a9bc60045685d86a011800c102261a8c0087d111f186b6b008c0080d61c0380204068498c20e008101a556000380204068694de0419ab4060f61a91402300693986a011826c460d637a6008ad0183d86a3002036d4226
  | 6, 0, 15 => 0x378115a0307a5981c6f020355a8e6071bc74045692181c014d810580d6071bc66ad018218000e00834100f5378101aad2d83d8de043603456ad61a806543a020358000e00810fa0d5071bd30ad0182186a45008c01a5961a8046054068cd81c6f020cd5a5d69a80460043e8358002d008101a0f5
  | 6, 1, 0 => 0x1a91460a40203581c6f020355ae66000385a01068214000e16804081a51a8c0080d112199742e07004080d6964d4023002035a6a0118012f40d61c038de0d5682180061008101a0f5170385a010203586a6b008c008446071bca8ad018218706f1b83424ad61a8051a04069c581c6f5680c10956
  | 6, 1, 1 => 0x71bd5a030410186a011808c1a7861a8b40230020a986adf008c0060861a80460540690181c6f06ab4105b60036802300203546a2d1801058036071bc098c06ab58702e378115a0361a804616f0203586a56008c01a086000040e04068214046f0203456ad61a95802300206986a301603410226
  | 6, 1, 2 => 0x1a8c0080db9089a6a01468101a2261a804609b0200d8bc6b008c0080d61a806500406a1980061070041a0850003802041580d46a011801006706071bc08ad0193186a6f180195a5b600038020401b3d4000e00810060851a8046004069398c22e07004080d61a8c0084401889800000f004080d4
  | 6, 1, 3 => 0x40e04068cd41c6f06ab4116061a8c0580d1988980000038101a22400038020406a694486f950355a0861a8046004069658000007114084448f9bdb60406ab581c01038e8080d6070047404068898700e3783466ad61a804600d438218700e008101a0361c038de9806ab581c6f248115a036
  | 6, 1, 4 => 0x1a8c0fa0d0408986a01181c8080d6000d40230021c14000e008106603500038de04569314000e00a6008035000001c040188906a0118010665b6071bc1a335696d801351801006225000d45a3006aa946a01182a408036071bd300d5696d86a6f6d8cd5a5b62f0046004068218046f020355a956
  | 6, 1, 5 => 0x1a8c00844111f186a0118012900360700408370680d8526f1d0101aad61c038de0d5690181c01038101a226001bc08125683d4000e008101a8951c1bc6e0d5680d8de0406ab46c0f61a80460042a11186a0118010a85b6000d40230138354006f050115a0351acc80230068218046f020355abb6
  | 6, 1, 6 => 0x1a804603a160cd800310081c080d507004740a0203586a01180100678617038de04092b580035180b01a865000d48a30119114000e008101a5b50017860040688966a01180101a446071bc080d56e4d8de045680c1ed361a8c0087d069f186a8d0203406226070b4020406a1986a01468101a086
  | 6, 1, 7 => 0x1bc740a19ab546a30025ec1a2261a8046003240218de0d19ab4100f6071bc080d56bf186a30390101a71600038de545690146a0118010fa036071140204068ad86a6f6d8101aad60037402300203564601180101a22600038de125682141c45008101a086071bc1aad1b02181c010203444f86
  | 6, 1, 8 => 0x1aa34080d111f18000e228101a2251a804602306911a6a45180101a2261a8b4602c06aa98000e37a0066ad5378355a0807aed86a2d008c00608607004082c06a698de04490355a0f600090032a0203546a01468101a336379501aad0403d80035008c0081a51a8c16c040688986a01180b01a716
  | 6, 1, 9 => 0x1a8051a04018898702e378355a0861a8b46004160699740e378101aad61c0380204160358000e390101a2251a805b63a0203586a01180101b6a61a804607206a19a6a30390101a226000b8de2b5682164630020344471600004080d0403d4de0d56820800f61a804600d041f181c45008101a336
  | 6, 1, 10 => 0x700474040683d8000e0083456085000001c0111835000000700408124378101aad3db4d81c01548101a446000380204068d940024378101aad51a9bc603a5685d800a807004080d507004082c0691186a30069101022617038de045680d85c0e008101a0861a80460043e9f186a2d180b01a086
  | 6, 1, 11 => 0x1bc74335683d46a01180101a8661ab7c60040688981c011d290080d607004080d0424181c01020dc580d61a8046027069e18006f020355a84500038de3a568d94000102034660f5000d402304c12146a451808c1a2261a804609b068218000002034440f41a9ac02301603581c6f025501aad6
  | 6, 1, 12 => 0x170380204068cd801351803410225000040e040680d46a01182a41a0861a8b4602c068cd8002e070101a2255d038023a020358df2a020355aa361a80460a9020698702e3783466ad6003c81c010203546a01180b01a086d14d460040688980035008c148335070b4023a0203586a0118010581a6
  | 6, 1, 13 => 0x1a80460540410181c5622804080d600038020d042554c20e008e8080d6001bc082b56a594000e4f0041a08517038de3a19ab58006f050355a08500038020d1982146a01180101acd61a80460330410186a6f180cd5a5b61a80460040196d80000070341022407004080d1103d8bc6f180355a086
  | 6, 1, 14 => 0xe05c0102035400001f8101a224378355a0807b4d8706f020355a9661a804600d0d02181c2d0081c080d66e8046004069e181c2d008101a226378115a03079ed81c6f1d010a8ad600000c207020350486f021b01aad61a804609b068cd8000e009501a085378101aad07e658000017004082b4
  | 6, 1, 15 => 0x1a91402300233d86a2d181c81a2261a804603a1996d86a01181f41a086378106e0d56aed80000008101a464308380204068898040e37ab406086004d402300200d46a300208c1a22600038020d0410146a9e008c0580d61a804600d041e186a30020355490617038020406a5986a0118260580d6
  | 6, 2, 0 => 0x71bc1aad2e82186a56168c0580d61c038de6c06ab586a2d008c0340861a8c0e4040188986a01181041a0861a804602c069018df14020355a0f61a804609b022699d46f020dd5a0361a80460043e9e186a30c28101a226378355a030403d87e01468101a2261f83802040688986a451801006226
  | 6, 2, 1 => 0x1a8c0087d0691181c6f6b81066ad61c1bc08125683d86a30520101a226000001c011d0cd06a01180101b8a6000d402301180d41c6f0501066ad60711402040680d86a011800d9e0861a8c0080d221e181c6f1d01024ad600000020a0203506a3002034902261c038de045693186a6f06ab411656
  | 6, 2, 2 => 0x9a91402300203581c0102034065d6000d40362020354700e008101a446000040e041603546a011803534086000385a011603540035228c0880851aa78600406a418de041b83424ad61a804609b0211180001020341ed3507004080d111c586a01182d8080d61a8046004bd83586a2d180101a226
  | 6, 2, 3 => 0x9a8046072020358000102034060f5918046004069c585c6f1d01056ad61a8c0e40d111c586a9e008c0060860003802040695546a01180e8084861a80460330182186a0118260060860003802041600d400351800c102251a8b403280203586a01185681a0861c038de125682186a6f180100cad6
  | 6, 2, 4 => 0xd4020406d9546a0118034105b62f00460041603585c0e008101a036000d4d6300211146a2d180b01a0360700408370691186a6b180b01a336071bc082b5692186a011808c1a4e60003802720203546a0118150060861a804600406b9186a011847008036000380204220cd46af3008c01a086
  | 6, 2, 5 => 0x1c1bc08ad0183d86a01180101ae761a8046004221e186a9e180101a866011bc1aad0403d81c011d0101a2b6071bc085406ab58700e3784866ad6071bc74045680d86a301d0106622600038ee01020354000e00834060851a80460030410181c2d008101a0f6070047404068218000e0097c080d5
  | 6, 2, 6 => 0x1c010206906a01182601a5b607004080d1588980135008c01a0859a8c074040688981c01038101a086004d51a040688941c010203410226071bc080d56a59800243781056ad58497802300203581c6f248355a036071bd3004569218b00e22804080d6071bc080d56aed8de0d568201e7b6
  | 6, 2, 7 => 0x3783466ad079ed81c6f5680c105b6000d40230020a941c6f026315a0361a804616f0200d81c4500810580d61a914600d0408986a45008c008876308385a010203581c011d0101a3361c038dead018218003807004081250003874040688946a0118034665b61c090de0406ab59503807004080d6
  | 6, 2, 8 => 0x378e8080d56af186a2d008c058036121bc083706ab581c01038101a33607004080d1988980038378dc24ad5000380e040688941c6f020401aad61a91460043e88981c6f920101aad6000007e01020350006f021b056ad590838de0406ab586a01180101aec61a8c0e40d040898000e008101a905
  | 6, 2, 9 => 0x71bc14045680d86a45008c0080361a9ac60040688986a2d008c0e40d62c0b81c010203586a01180346c0861c038de335680d85c0e00810d80d6308380204460358700e37a615a0361a8c0080d550899e40e008101a4461c0b8de6c06ab58706f021b01aad6071bc6ead0182186a0118010460d6
  | 6, 2, 10 => 0xe00207020354706f020355a7b61a80460720200d86a303903466226000e01c2d0083540123180101a2251c008de0406ab586a0118614080d600038080d113e146a2d1826c580d61a8b460a40203581c6f6b8115a036071140204069e180001020b01a0f5000d402302a10140001020341e7b5
  | 6, 2, 11 => 0x1a80460cb068218000e008108803500038de335696d46a0118290080d6000001c310083501c56008e8080d65d038de04092b580001038101a44500038022c0682146a2d008c0087e6000e01c010200d4000e008101a86500000020406a7505c0e00810580d6000081c010682146a30020359e226
  | 6, 2, 12 => 0xe0de375680d46a304c0101a22600038025a0203546a6f6d8115a03675838de0d5682186a45180e808446071bdde045680d86a2d180b01a1a6071bd5a360182186a3039010580d600090de04092b5400450f004080d51a804600d0465586a300682120226071bc740a19ab586a45008c074336
  | 6, 2, 13 => 0x7004080d0403d9742e3781056ad61a9bc603a032b586a2d008c01a9061c1bc1aad0403d8003518010fa7c51a8c008540688986a301d0100622600038022c068cd41c6f1d0355a0861aa786004068898000e378115ace50003802041b80d5d46f020355a0f61a80460a91603586a019c0101a226
  | 6, 2, 14 => 0x70b40204068ad800ea378115a5d5070b402040682186a45008c04e0d61a8c0080d200898000e22804082b51a804600401a4186a2d180101a7161a804602c068699d40e378355a086000d4d6301603545c6f020355abb6121bc1a335682186a451801088226000d402301d0d946a01181c81a716
  | 6, 2, 15 => 0xd402301191141c6f020355a8460711402040691181c0102034660f61a804603a021518c20e008101a08600038080d1103d4706f068cd5a0f6011bc1a2b568218480e378101aad65d038de045680d81c011d0101a0361c0388a01020358700e378355a3661a8c01a081121986a6f6d8e866ad6
  | 6, 3, 0 => 0x1ab7c02300233d81c45008106e0d61a95860040688986a2d180b01a9a6070b40204068cd81c01038101a03607004080d018898000e168101a225004d4028d0203545c6f400101aad6071bc080d56d0586a2d008c0581a6071bc74335683d81c6f0215056ad61a8c0082c06a4180024378115a035
  | 6, 3, 1 => 0x1a80460270203580061070101a2252f1bc60ad018219740e378e866ad6071bdae0d568218046f06ab410956000e002040683d41c6f050355a0861a804602c0182186a45008c0081a61a804600401a199746f050101aad61ab7c60040188986a011803410596071bc086c06ab586a2d180101aaa6
  | 6, 3, 2 => 0x1a91460041191180038070041a08500090de3a19ab546a45008c0087d61a8c0080d438898702e07004080d6000fd1a040688946a011815088086000fc1c04068894040e378101aad600004080d2203d400ea07004080d51a80460720682180024008101a335308380204068cd86a011811066086
  | 6, 3, 3 => 0x3a4a010203541c6f021515a40607004080d111f18bc01180346608600038020d2202146a6b008c0080d6071bc08125682186a01180b0660360000002070200d06a0118260580360003802040691946a01180e8460d61703802040691186a2d180b01a4461a804600406aa986a30020b01a866
  | 6, 3, 4 => 0x1a9bc600d032b586a301d03410226000d402300d02140038070041a3351a8046023068898000e6f804080d5071585a01020358000e02034447150003802370682140035008c136335378101aad2403d8000e22804460d51a9bdb60d5682180029378101aad51a8046072068cd8de3a0501066ad6
  | 6, 3, 5 => 0x1a8c008032408986a01180119e486171bc082b5682186ad0008c0080d6071bc1aad2402181c6f5680cba0861a8c0080d116818005e008c008035000d40230548cd5746f020355a0f60003802d70203546a01180101b9f6071bd000419ab580000070b4580d41a8b53c300203581c011d010580d6
  | 6, 3, 6 => 0x1a8c0740d1988986a9e008c0080d65d038de0d5682186a2d1801006226071bc081256aed81c0103810580d6071bc08ad01d3981c01020b01a226001bd5a030403d41c6f020415abb61a804600401e2986a6f6d83466ad61a9bdb69806ab585c6f022b4060f6378101a3356a8d86a2d228c008446
  | 6, 3, 7 => 0xd46004221e141c6f1d0115a3661a804609802121870243781024ad607004080d0192180024378355a0851a9bc60ad1b16d81c0102034060f617038dead01821800450081c080d507004080d158218000e00810460d517090de0406ab581c6fa88355a0861a80460042a03586a01180e808036
  | 6, 3, 8 => 0x1a80460040d21981c2d008101a0361c038de0456b3986a011826c583361a80460a4020cd86a5618290080d6378e808335683d86a9e008c01a906071ac0204068cd800001c0046e0d41c038025a020358003500b6c080d5000388a010200d46a011803466906071bea80d568218005e008c074335
  | 6, 3, 9 => 0x1a80460030416d8000e00810065d507004080d0425581c9e008101a08607004087d068898de0a020355a08600038080d15889400770081c080d5000d4de305685d41c0102034660861a804602c068d981c6f4001024ad600038080d040894006f020dc24ad55d038de0d19ab586a011803410866
  | 6, 3, 10 => 0x2040183d01c6f1d1515a0860003802a4020355d46f020355a966071bc08545680d86a300203445226071bc08ad01a5580035228c008875071bc74335682181c01021501a0861a804600d481018c20e008101a0361a80460440182186a304d8101a226171bc082b56a598000e008101a485
  | 6, 3, 11 => 0xb81c010200d40035168c058035071bc08ad01a598000e02034662250000002070682106a01180e8662261a8c00803111c581c010203410406071bc080d5696d86a30548101a226000b8020702035400ba07004080d51a95802300203581c6f022b406bb61a8c0082c0688986a45008c046036
  | 6, 3, 12 => 0x1a8c0080d9688986a2d008c0460d61a8c0080d111e18000e379255a035071bc080d56d818700e008e8080d6000380204460354002d10004080d51a8c0080d0d0898003f07004080d5378e814045680d800000700406084000d40230069394000012004080d437828080d19ab581c6f1d1b01aad6
  | 6, 3, 13 => 0x1c1bc743706ab58700e008101a2260003a88010203546a01180d806086171bc1aad0403d8000e008e8083351a80460041180d80035008c0665b51acc802300203581c01020b01a0f61a8c0087d0688981c011d0101a4460700474040696d80002378355a955071bd00045680d80035008c01a595
  | 6, 3, 14 => 0x38de04082b541c01038101a4461aa78600d0424181c0102034882261a804603a0682186a01180e8081a61a80460049b0358000e008101a715070b4020416035a0c0e378101aad61a8b4600d0408986a4518010880860011402040683d46a2d18010342260700474041b8358b06107004080d6
  | 6, 3, 15 => 0x70040837068898000e228041a0851aa34080d9f0898006f020355aa3537a60080d5683d8c20e00810580d60000062010383501c01020b2140d6000d40230021f945c0e22804080d61a8c00803678898000e3781024ad51a804600d9c82186a2d228c0580d61a8c008030408986adf180101a786
  | 6, 4, 0 => 0x71bc1a335682181c010203406086071bd300d5682185c0e0097c080d6378101aad07aed86a300203534226149bc080d5696d8486f020355aa361a80460a40200d8de042a0355a0f6378e808ad0183d86a011801034226070b402040686980035181c81a71512038de04092b581c450f004080d6
  | 6, 4, 1 => 0x71bc089206ab58000e35804080d5071bca80d5682186a6f1801866ad6071bc74ad018218002e008101a0f51a804602c220cd8486f1d0101aad6378101aad07a598000e008101aaa5378101aad2003d9d46f022b4060f61a8c008330188986a011801066cf61a8c130040188981c010203406cf6
  | 6, 4, 2 => 0x38080d018894002e070041a0851a8b402301d0cd8000e008101acf5071bc1aad0425986a300203488226000d45a30160695d40e37ab4060861a8c0080d2d88986a01180e9483361ab7c02300682186a300682044716378e8080d56a1181c6f06ab410bb6000388a04069114000000834100f4
  | 6, 4, 3 => 0x1c1bc0837092b58000e0083410905071bc1a3356aed86a6b008c0460d6171bc086c15ab586a01180101b22612038de045680d81c6f2a03466ad6378101a125683d8de3a050355a086002bc1c0102035400356f8c008cf51a804609b020358de0a020355a0361a8046004069c181c6f020355a4c6
  | 6, 4, 4 => 0x71bca80d5690186a3006aa8102261a8b40230021c18000e4f004080d51a8046023068219740e379b01aad6071bc1a12568218000e00a60080d5000040e3a0203546a011801006716000d402301606941c6f400355a0861a91460230691186a56228c0084461a80460a902035a420e378355a086
  | 6, 4, 5 => 0x12038de3a19ab58000e008101abb51c0385a01020358000e02034447c51a91402300182181c0102034880f61a804600406c698de3a0503466ad6071bc086c5680d86a0118012900d6120380204068cd8000e00810a80d500038023a0200d46a0118010a840607004082c06aa9870243783466ad6
  | 6, 4, 6 => 0x30838020406a2581c6f06dcd5a086070b40204069118040e378115a0361a8b4023006aa986a2d180b01a8661a804600406cb58000e008101a96500038020406901400ea07004080351a8046004069e18040e008101a086000040e040688947002378355a0865d0e01c01020358000e2280408445
  | 6, 4, 7 => 0x171bc1a2b5682186a011803490086000b8de04092b546a01180101b4c60003862010203546a011808c1a33607004082c068ad86a0118010fa0d6000d46023068894000e0081c08035308e01c010203581c6f022b4067b60003802040188946a30020346c2261a8c008870188981c01020b01a086
  | 6, 4, 8 => 0x6a01182901a086378e81aad0403d8520e378101aad63083802040691186a0118010548665d0e0de3706ab581c2d008106e0d6001bc6e0d56aed46a011801006aa6071bc08335696d81c6f06ab410d3600004740a0203555e0e00810580d6
  | 7, 0, 0 => 0x1a9bc609806ab4b6e001a804600406a69800001a91460042228d402301d0101a227000d4028d0203444c001a804600401b3d81c6f1d0101a2b56b8006a01180100608600038de0d5680c10c35378c15a0304101c1c6f1d0101aad0438006a6f020355b6561a9bc600d56820b6e2e071bc080d5680dc003516804600d0430006a2d008c0081a6
  | 7, 0, 1 => 0x26a01180101aa35008c0082c06a69c0035378c0a8ad203000de0406ab41e7b61a91402300203410e35378c01aad1b021c5c0e37810d80d56b800000e008101a035000d4023002034b6c3516804600406a19c0035008c0083301b0006a011826008036000006a300200c44a0e378e8080d19ab5c0038071bc081256b0d4de30068cd5a5b7
  | 7, 0, 2 => 0x6a300682044a3516804603a02035c6a01180e9480406b8d402300203410907000d4de301d2b46cc0e378101aad0403dc00001a804602306a8d40230548101a447000d40230020346cc35008c0082c06911c000e378106ead01b0006a30390101a2261a91402300203466e001a91460040688980038071bc08ad01b000040e378355a086
  | 7, 0, 3 => 0x1a91402300203406e001c038de0d568218702e071bc080d56b801d40e378101aad600090de04068cd5ac001c1bc080d5683d80035008c01a082030d45a01180101a227071bc080d19ab41ee35378c074042a2b5c0035008c0a80d0430d4ac45008c0080d7000d53c011803410c001a804600d1982181c6f1d0101aad01b800000e00810580d5
  | 7, 0, 4 => 0x1a9bc603a022b406e001a804600d0182186a01180e8080d043800003807004080d5000d40230390101ac001a8046004220cd8005e378c008ad01b0001c6f6b8101aad6000d40230020b006c001c038de0d19ab58000e378dc1aad0430006a2d008c0580d61a804600406888e2e0012178de0406ab5800001a804603a19a978de30068cd5a087
  | 7, 0, 5 => 0x1a804603a0203466e001a8c0740406889800001a80460040d28000035468101a2251a80460040682044e000003802041b835400001c1bc6e0d56a8006a6f6d8101aad600178de301d0cd5ac35378c1300456921c1c6f020355a03243838de0406ab4060f7071bc080d15ab410e002f0046004068cd8000007004080d2228d4de30021501aad7
  | 7, 0, 6 => 0x1c6f5680c10a0000090de0406ab546a45008c0080d3c38005c0e378115a036071bc080d5682080e005d038de0406ab586a01180101a33113800006f022b4060f5000d402300203520c0e37810a80d56821c000e378101aad2430d4de305680c105b700038de045680cbac0e378101aad04255c1c6f0203466ad0438d48a0118010580d7
  | 7, 0, 7 => 0x1a8b402300203410e00000001c010200d00035008c0580d19b00000000081c080d41a9bc603a06ab410e0e378e8083706ab5c6a6f182b46c030438001c6f1d01066ad6000d402300211006c001a9bc60335696d8005e378c01aad043038de3a020355a5b71a95802301d0101ae001a804602c0682180035008c0080d4330e01c6f1d0101aad7
  | 7, 0, 8 => 0x1a9bc60042a2b480e35008c0080d111f1c0035008c01a440430001c6f4c0101aad61a9bdb60406ab4b6e00000388a01020354002e071bc1aad0430d45a01180101a3371a80460040680c44e001a8b460040688980000378355a0807a8005c6f020355a0f61a91402300203488e0e378101aad01821c00002f004600406a8d402301d0101a037
  | 7, 0, 9 => 0x6a2d180b01aa00071bc080d56a598000e378101aad2030d402301d010580d7003a81c6f022b406c02071bc080d56821c00356f804600406b0d4ac2d008c0080d7000d4600406888e2cba1c038de0406ab5c000e378101aad5db0006a45008c0460d6000000001020341e824071bc080d19ab5c000e37810a80d56b0001c6f1d0115a036
  | 7, 0, 10 => 0x1a8046004068cc10e001a8c0080d0408986a2d008c0080d01b8d4d601180101a337000d48a011801006c35378c07404568d9c6a01180101a032438006a0118010460d600038de04068495ac00071bd000406ab586a0118010580d113800de3a050101aad61a9bc600d5692010e00000001c01068210bc6f180e8080d56b800002e07004080d5
  | 7, 0, 11 => 0x38de3a06ab410c001a8c0080d1988985c0e378e8080d56b8d4023002034104071a9bc600406ab4b6e35378c0745456821c0035008c1480406b000de3a020355a0f61a9bc60042a2b406e35378c0743356821c6a0118010a80d0438001c6f020355ad36000b8de04068ad5ac001a80460040692186a9e008c0080d0438d40230021f41a227
  | 7, 0, 12 => 0x1c011d0101aa38071bc080d19ab5c6a01180101a44113838de041b8355a087000d4023002034e2c3516804600416035c000e37810563356b0006a01180e808336000901c6f020355ac00071bc740d19ab586a01180e8080d2238d402301d0101a5b71c038de0406ab410e00071bc08ad019218000e378115a0307b0000035008c006085
  | 7, 0, 13 => 0x1a9bc605406ab410e35378c074ad01821c0035008c0080d5530d402300203406cf71a9bc600d19ab410e35008c0080d01821c6a6f182601aad043800000e0081c080d500038de0406ab4f6c000003802040688941c6f020dc1a3356b800040e378101aad61a8b402300203434e38071bc080d56aedc003522804600d0430001c6f021b01aad6
  | 7, 0, 14 => 0x1a80460041603554e35378c0a80d56901c00354f004600406b0006a0118260080d65d0b81c6f020355ae001a804600d042418000e378355a0807b0d4de302a03466ad7000d460040680c44c001a804600406b3d8700e378101a1256b800bc6f950101aad6000e0de041b8355ac001a9146004069118bc6f180e8083356b8006a6b008c0080d6
  | 7, 0, 15 => 0x38de0419ab406c000003802040683d4000e37a6008ad01b0d4de30020cd5a5b72f1bc600406ab410e001a80460040188986a0118010580d0438d45a01180101a4471c038de0406ab406e001a804600406901800352280460042230001c6f020ad5a036000d4600406888f8c00071bc08ad0182180035008c0085406b0006a01180e808036
  | 7, 1, 0 => 0x1a80460720203444e001a8c0087d0688986a45008c0080d1138006a01180101a8761a9bc60ad0192010e00001841c010203541c6f1d028080d56b8d48a01180e8080d7000d5be011801006c00071bc080d5696d800352b004600406b0d40230020b01a337000d460041603444c00000385a010203541c6f020dc1aad01b8d4de30021515a5b7
  | 7, 1, 1 => 0x1a80460040691010e2e071bc080d19ab5c003516804600401b2e81c6f1d0101aad7000d402300682044c001a8046004019218006f0203466ad07b0006a6f182615a486071bc740406ab41ee00071bc1a2b5682180000071bc081256a8001c6f020355a366000d402301d03410c2e071bc080d56821c6a6f6d8e8080d56b800de0406ab4100f6
  | 7, 1, 2 => 0xd460040691044c00071bc1aad0410186a0118010580d01b8b81c6f020355a967000d45a30020b01ac001c0b8de0406ab58000e379501aad043000002e3781056ad51a9bc60545682080e3522804600411835c000e378355a084ab0006a01180101a7c600038de0d19ab410c35378c066ad04101c6a6f180115a032db8006a01180e81a336
  | 7, 1, 3 => 0xd40230021f41ac35378c130ad01821c1c6f020355a032eb8006a01180101a786001bc080d5683da6c001a80460040686980000071bc743356a800006f050101aad5000001c010203466a00000001c040688906a2d22804600406b8006a01182a4080d6000d402304d8101ac35378c074335696dc000007004080d15a800000e008101a085
  | 7, 1, 4 => 0xd4de302a2b406087001bc080d5680c1ec35378c0740456921c6a011826c082c06b8d4de3019ab406087
  | 8, 0, 0 => 0x1c6f1d0101aad6000006a6f950101aad6000d4de301d01066ad71a9bc603a020355a5b8000006a6f182b4060861a9bc600406ab4104081a9bc60042a0355a088000d4de30020355a48700000000007004080d41a9bc6004068cd5a0881a9bc600406ab406488000006a01180101a44600000000e378355a085000005c0e378101aad6000d4df2a0203466ad700000006f020355a0f5
  | 8, 0, 1 => 0x6a01180101a226000001c6f0203456ad6000001c6f020355a086000006a01180e8080d6000d4de301d03466ad7000d4de30022b406487000d4de301d0355a087000001c6f020355a0f6000000035008c01a085000d4de30020355a407000d4de30021501aad7000d4de301d0115a037000d4de304c0101aad7000006a45008c0080d61a9bc600406ab406088000000035008c008035
  | 8, 0, 2 => 0x700e378101aad6000006a6f180e866ad6000006a01180101a336000000035180101a225000006a01180101a086000d4de3006ab410407000d4de302a0355a087000d4de30068cd5a087000d4de30020355a367000001c6f020355a036000d4de30020355a5b7000006a2d008c0080d6000d4de30020cd5a037000d4de304c0115a037000d4de30022b406087000001c6f0203466ad6
  | 8, 0, 3 => 0x1a9bc603a020355a038000006a0118010580d600000000e378115a035000006a01180101a0361a9bc603a0203466ad8000001c6f020dc1aad6000d4de3006ab4060871a9bc603a020355a088
  | 9, 0, 0 => 0x1a9bc603a020355ae00000d402300203540035378c01aad0430006a6f180115a036000001c6f020355aa35378c0080d5680dc6a6f180101a3356b8d4de30020355a087
  | 10, 0, 0 => 0x6a6f180101aad6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff35cd7ff0035cc0033cbf2f3003cbf217ff35cd7ff0035fe10ccfe3f8cf00fe3e10ff35cd7ff0335cc07fffffffffffffcdefff35cd7ffff35cdef00ca3280000ca3210
  | 0, 1 => 0xff0033fffffffffff00ffcc0000ca32800fcca33f833cbf2f30ffcbf3fffffffffff03fffe17ccfe3f8cf00fe0c0000ca3280003ca00073301c0730ff01c1ef
  | 0, 2 => 0xcc340d0cffc340de8cc340d0cf00340c00ff35cd7ffff35cdeffffffffcf00fe0c0033cbf2f3003cbf21700ca3280000ca3210ccfe3f8cffffe0def00ca32800ffca33ff
  | 0, 3 => 0xca3280000ca0000fffffffff00ffcc00fffffffff03fffe17cc340d0cf00340c00fffffffff00ffcc0000ca32800fcca33f8ffffcd7ff00ffcc00000000000fc0001e8
  | 0, 4 => 0xccfe3f8cf00fe3e1000ca3280000ca3210fffffffff00ffcc00fffffffff00fffe10ccfe3f8cf00fe3e1000ca3280000ca3210fffffffff00ffcc00fffffffff00ffcc00
  | 0, 5 => 0xff35cd7ff0335cc07ffffffffffcfffff8fffffffffffffffffcc340d0cf00340c0000ca3280000ca000000ca32800fcca33f8fffffffff03ffcc07fffffffff00ffcc00
  | 0, 6 => 0xccfe3f8cf00fe0c00ff35cd7ffff35cdeffffffff0a00000800ccfe3f8cf00fe0c0000ca3280000ca3210ff35cd7ff0035cc00fffffffff00fffe10f0ffc00f500ffc400
  | 0, 7 => 0xfffffffff00fffe1000ca32800fcca33f8ccfe3f8cf00fe3e10ffffffffffcfffff800ca3280000ca3210ccfe3f8cffcfe3ff8fffffffff00fffe10fffffffff00fffe10
  | 0, 8 => 0xca32800ffca33ff000000000ff0001effffffffffffffffff000000000fc0001e8fffffffff0035cc00fffffffff00fffe1033cbf2f30ffcbf3ff000000000fc0001e8
  | 0, 9 => 0xca32800ffca33ff3301c0730ff01c1ef00000000003000007ff35cd7ff0035cc0000ca3280000ca3210fffffffff00ffcc00fffffffff00fffe10cc340d0cf00340c00
  | 0, 10 => 0xff35cd7ff0035cc00fffffffffffffffff00ca32800fcca01e833cbf2f30ffcbf3fffffffffffffffffff0000000f5fffff7ffff35cd7ff0035cc00fffffffff00ffcc00
  | 0, 11 => 0xff35cd7fffc35cde8fffffff0a00ca3a10ff35cd7ff0035cc0000ca32800ffca33ff3301c07300301c007ff35cd7ff0035cc003301c0730ff01c1effffffffffffffffff
  | 0, 12 => 0xcc340d0cf00340c00000000000ff0033fffffffffff00fffe10fffffffff00fffe10ff35cd7ff0035cc0000ca3280000ca3210fffffffffffffcdefccfe3f8cf00fe3e10
  | 0, 13 => 0xff10842ffff10802255dab6a531ddab232fffffffff00fffe10ccfe3f8cf00fe3e10fffffffffffffffff000000000ff0033ffff35cd7ff0035cc00fffffffff00ffcc00
  | 0, 14 => 0xffffffffffcfffff8000000000ff0001ef000000000fc0033f8fffffffff00fffe10fffffffff00fffe10ccfe3f8cf00fe3e1000ca3280000ca3210ff35cd7ff0335cc07
  | 0, 15 => 0xca3280000ca3210ff35cd7ff0335cc0700ca32800fcca33f800ca3280000ca321000000000000003210000000000ff0001effffffff0a0000080000000000000000000
  | 1, 0 => 0xfffffffff03fffe1700000000000000000000000000ff0033ff000000000fc0033f8f3fff2ff503fff617ccfe3f8cffffe3fff00000000000000000ccfe3f8cf00fe3e10
  | 1, 1 => 0xffffcd7ff03ffcc073301c0730ff01c1eff0fff28f500fff610ccfe3f8cf00fe0c00ff35cd70a00000800fffffffff00fffe100000000000000321000ca32800ffca33ff
  | 1, 2 => 0xca32800fcca33f8000000000030000073301c07300001c000000000000ff0001efffffffffffcfffff800ca32800fcca33f8fffffffff00fffe103301c0730ff01c1ef
  | 1, 3 => 0xffffffffffcfffff8ff35cd7ffff35cdef00ca32800ffca33ffccfe3f8cf00fe3e10ccfe3f8cffcfe3ff800000000000000000ff35cd7ffff35cdeffffffffff03fffe17
  | 1, 4 => 0xfffffffff00fffe1000ca32800ffca33ff000000000ff0001efcc340d0cffc340de8000000000ff0001effffffffff03ffcc07ccfe3f8cffcfe3ff8cc340d0cf00340c00
  | 1, 5 => 0xfffffffff00ffcc00fffffffff00fffe10aa25495ace2254dcdccfe3f8cf00fe3e10fffffffff00ffcc0033cbf2f30ffcbf3ffccfe3f8cffcfe3ff8fffffffffffffffff
  | 1, 6 => 0xfffffffcf00fe3e10ccfe3f8cffcfe3ff8ff35cd7ffff35cdeffffffffff00fffe10fffffffff00fffe10ccfe3f8cf00fe0c00ff35cd7ff0035cc00ff35cd7ff0035cc00
  | 1, 7 => 0xfffffffffffffffffff35cd7ffff35cdefc0fe000c500fe04003301c0730ff01f3ff000000000ff0001efffffffffffcfffff8ffffcd7ff00ffcc0000ca32800ffca33ff
  | 1, 8 => 0xffffffffffcfffff800ca32800ffca33ff00ca32800ffca33fffffffffff03ffcc07fffffffff00fffe10000000000ff0033ffff35cd7ff0335cc07ff35cd7ff0035cc00
  | 1, 9 => 0xff35cd7ff0335cc07ff35cd7ffff35cdef00000000000000000000000000000000003301c0730ff01c1ef000000000ffca33ff00ca32800ffca33fffffffffff00fffe10
  | 1, 10 => 0xccfe3f8cffcfe3ff8000000000fc0001e8ff35cd7ffff35ffffccfe3f8cf00fe0c00000000000fc0033f8f035c00f50035c400ccfe3f8cf00fe3e10ff35cd7ffff35cdef
  | 1, 11 => 0xff35cd7ffff35cdeffffffffff00fffe10fffffff0a0000080000ca32800ffca33fff3ffc07f503ffc407fffffff0a00000800ccfe3f8cf00fe0c00ccfe3f8cf00fe3e10
  | 1, 12 => 0x3301c07300301c0073301c0730ff01c1effffffffff03ffcc0733cbf2f3003cbf217ff35cd7ffff35ffff00ca32800ffca33ffccfe3f8cf00fe3e10000000000ff0033ff
  | 1, 13 => 0xfffffffff00ffcc00fffffffff00fffe10fffffffff00ffcc003301c07300301c007ffffffffffffffffffffffffff03ffcc07fffffff0a00000800ff35cd7ff0035cc00
  | 1, 14 => 0xccfe3f8cffcfe3ff8ff35cd7ffff35cdef00ca3280000ca3210ff35cd7ffff35cdefff35cd7ffff35cdefffffffffffcffcde80000000000000000000ca32800fcca33f8
  | 1, 15 => 0xfffffffff00fffe103301c0730ff01c1efff35cd7ff0335cc0700000000000000000ccfe3f8cffcfe0de8ccfe3f8cf00fe3e10ff35cd7ffff35cdef00ca3280000ca0000
  | 2, 0 => 0xccfe3f8cf00fe3e10fffffffff00ffcc00ccfe3f8cf00fe0c00000000000fc0001e8fffffffff03fffe17fffffffff00fffe10ff35cd7ff0035cc00fffffffff00fffe10
  | 2, 1 => 0xca32800ffca33ff000000000fc0033f800ca3280000ca3210000000000ff0001effffffffff00fffe10cc340d0cf00340c00fffffffffffffffffccfe3f8cf00fe0c00
  | 2, 2 => 0xff0033ff00ca3280000ca3210000000000ff0033ffccfe3f8cffcfe3ff8fffffffff00ffcc003301c0730ff01c1ef000000000ff0001ef00ca32800fcca33f8
  | 2, 3 => 0xfffffff3a0301c807fffffff0a00ca3a10ff35cd7ffff35cdeffffffffff03fffe17fffffffff00ffcc003301c07300301c0073301c0730ff01c1efccfe3f8cffcfe0de8
  | 2, 4 => 0xf5ff35c5efff35cd7ffff35cdeffffffffffffffcdefccfe3f8cf03fe3e17fffffff0a00ca3a1000ca3280000ca3210ffffffffffcffcde800ca32800fcca33f8
  | 2, 5 => 0xf0ffc00f500ffc400fcffff8ff00fffe1000ca3280000ca3210fffffff0afcca3bf800ca3280000ca3210f0fff28f500fff610c0fe328c500fe3610f0ffc00f500ffc400
  | 2, 6 => 0xfffffffcf00fe3e1033cbf2f30ffcbf3fffffffff0a00ca3a10cc340d0cffc340de8f0fff28f500fff610fffffffffffffffff00000000000000000fffffffffffffcdef
  | 2, 7 => 0xf5ff35c5ef00ca3280000ca3210ff10842ffff108022ff35cd7ffff35cdeffc35cd0ff0035cc00ff35cd70a00000800000000000fc0001e8f0fff28f500fff610
  | 2, 8 => 0xfffffff0a00000800ff35cd7ffff35cdeffffffff0a00000800fffffffffffffcdeffffffff0a00ca3a10ff35cd7ff0335cc073301c07300301c0073301c07300001c000
  | 2, 9 => 0xff35cd73a0301c807cc340d0cf00340c00fffffff3a0301c807ccfe3f8cf00fe3e10fffffff0a00ca3a10ffffffffffffffffff3ffc07f503ffc407cc340d0cf00340c00
  | 2, 10 => 0xf0fff28f500fff6100000000f5ff35c5ef0000000000000000033cbf2f30ffcbc1ef000000000000032100000000000000321033cbf2f30fccbf3f8fffffffff03ffcc07
  | 2, 11 => 0xf000d70aff0009ef3301c0730ff01c1eff0fff28f5fcfff7f800000000000003210ff10842ffff1080223301c0730ff01c1efccfe3f8cf00fe3e10fffffffffffffcdef
  | 2, 12 => 0xffffffffffcfffff8ccfe3f8cf00fe3e100f000d70aff0009effffffff3a03cbfa17ffffffffffffffffff035c00f50035c400ccfe3f8cffcfe3ff83301c0730fc01c1e8
  | 2, 13 => 0xff35cd7ff0335cc07f0fff28f500fff61000000000003000007fffffff3a0301c807ff35cd7ffff35cdef00ca3280000ca3210fffffff3a03cbfa17ff35cd7ffff35cdef
  | 2, 14 => 0xccfe3f8cf00fe3e10f0fff28f500fff610c0fe328c500fe3610f0fff28f500fff61000ca3280000ca000000ca3280000ca3210f0ffc00f500ffc400f0ffc00f500ffc400
  | 2, 15 => 0xfffffff0a00ca3a10ffffffffffcfffff8ff35cd7ff0335cc070000000000300321700ca32800fcca33f8ccfe3f80a00ca3a1000ca3280000ca0000000000000ff0033ff
  | 3, 0 => 0xf035c00f5fc35c5e8ff35cd7ff0335cc07ccfe3f8cf00fe3e10fffffff0a00000800ff35cd7fffc35cde800ca32800fcca01e800ca32800fcca33f8ff35cd7ff0035cc00
  | 3, 1 => 0xffffffffffcfffff8cc340d0cf00340c00ffffffffffcfffff8ccfe3f8cf00fe0c00ccfe3f8cf00fe3e10cc340d0cf00340c0000ca3280000ca000033cbf2f3000cbc000
  | 3, 2 => 0xccfe3f8cf00fe0c00fffffffffffffffff000000000fc0001e8ccfe3f8cf00fe0c000000000000300000700ca3280000ca0000ffffffffffcffcde8fffffffffffffffff
  | 3, 3 => 0xff35cd7ffff35cdeffffffffffffffffff3301c0730ff01f3ff00000000000000000f0fff28f500fff6100000000000000321000ca3280003ca3217
  | 3, 4 => 0xfffffffcf00fe3e10000000000ff0001ef00ca3280000ca3210
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe1384f0d8e10180cce0f83c024e0f043ffe1384f0d8e103bbccfc3f0cf27fc3e44001cc730f031cce07ffffffff0d8ffc1bbffe1384ffffe13dc4ffe1384f0fce131c0
  | 0, 1 => 0xf27003e7fffffffff0d8ffc180ffe338cf0fce331f8331d07430d81d0380ffffffff0fcfff1c3ffff3fcf0d8ff0180ffe338cffdbe30f873303c0f30d803c1bb
  | 0, 2 => 0x331f07c3fdb1f0fbc331f07c30d81f0180ffe3f8ff0d8e3c1bbffffffff0d8ff0180cce0380c024e03040ffe338cf0fce331c0ccfc3f0c000fc003bffe338cf0fce331fb
  | 0, 3 => 0xffe338cffdbe30f84ffe338cf0d8e3018000020080f03020c3ccce2f8bcf27e2fc7fffffffff0d8fd0180ffe1384f0fce131c0fffff84f0d8ffc180fffdff7f0fcfdf3c3
  | 0, 4 => 0xccfcff3cf27fcfe47ffe338cffffe33dc4ffffffff0d8ffc383ffffffff0fcfff1c0cce0380cf27e03c44001ec7b00001ec23bfffff8cf0d8ffc180fffd3f4f0d8fd0180
  | 0, 5 => 0x1cc730f031cce04ffffffff0fcfff1f8fffd3f4fffffd3fc4cce0380cf27e03c44ffe338cf0d8e30180ffe3f8ff0fce3f1fbffffffff0d8ffc183ffffffff0d8ffc1bb
  | 0, 6 => 0xccfc3f0c000fc0000331fc7f3fdb1fcfbffffffff0090000100ffe338cf0d8e30180cce0380c024e03040001c0700f031c0e04fffd3f4fffffd3fc4f0ffc00f048ffc080
  | 0, 7 => 0xffffffff0d8ffc3bbffe338cf0fce331c0ccfc3f0c000fc0200ffffffff0fcfff3fbffe338cf0d8e301b8ffff3fcffffff3ffcffe1384f0fce131c0fffffffffffffffc4
  | 0, 8 => 0xffe338cffffe33dfc00000000f27003c44ffe338cffffe33dfcffe1384f0fce131c0ffffffff0fce131c0ffffffff0d8ffc380ffe338cf0fce331f8330300c30d80301b8
  | 0, 9 => 0xcce0380cf27e03e7f331fc7f30d81fc3bb001cc730f031cce07001cc730f031cce04cce0380cf27e03c44ffff3fcf0d8ff0180ccfcff3cf27fcfe44001c0700f031c0e04
  | 0, 10 => 0xffe3f8ff0d8e3c180ffff3fcffffff3ffcffe338cf0fce331c0ffe3f8ff0fce3f1fbfffd3f4fffffd3dc40000000ff6ffffefffffd3f4f0d8fd0180ffe1384f0d8e10180
  | 0, 11 => 0xffe1384f0fce131c0fffffffc0b4e03140001cc7300001cc000001ec7b00001ec23b0000c03000000c003ffe1384ffffe13dc4330300c30d80301b8ffffffffffffffdfc
  | 0, 12 => 0xffe1384ffffe13dc400000000f27003c7cffffffff0d8ffc1b8fffdff7fffffdffc4fffdff7f0d8fdc180ffe338cf0fce331f8ffffffffffffffdc4ccfc3f0cf27fc3c44
  | 0, 13 => 0xff80200ffff802000559ee7b531d9ee23bffffffff0fcfff3c0ccfc3f0c024fc3040ffe1384ffffe13dc400000000f27003e44001cc7300001cc203ffffffff0fcfff1c0
  | 0, 14 => 0xffe338cf0fce331f80002c0b000002c03b00000000f27003c7cfffd3f4f0fcfd31c0ffffffff0fcfff1f8ccfeffbcf27fefe7f001c07000001c0200001c0700f031c0e04
  | 0, 15 => 0xffe338cf0d8e30180001ec7b0f031ece3fffffffff0fcfff3fb0002008000002003800000000f27003e4400000000f27003e47fffd3f40090000100001cc7300001cc203
  | 1, 0 => 0x1ec7b0f031ece3f0002c0b000002c03b0002c0b0f2702fe7f00000000f27003e7cfcfff83f06cfff0c3ccfc3f0cf27fc3e4400000000f27003c44ffff3fcffffff3fc4
  | 1, 1 => 0xfffff84f0d8ffc1803303c0f3fdb03cfbff0ffc7bf048ffc2bbccfc3f0cf27fc3c44ffe13840090000100ffffffff0d8fd03800000000000000023bffe3f8ff0fce3f1fb
  | 1, 2 => 0xffe338cffffe33dfc00000000f03000e073303c0f30d803c18000000000f27003c7fffffffff0fcfff1c0ffe338cffffe33ffcffffffff0fcfff3fb330100430d8010180
  | 1, 3 => 0xffff3fcffffff3ffcffe3f8fffffe3fdff001ec7b0f271efe7ffffd3f4fffffd3fc4ffe338cffffe33dfccce0380c024e03040ffe338cffffe33dc4ccfcff3cf27fcfe47
  | 1, 4 => 0xffffffffffffffdc4001c0700f271c3e7f001ec7b0f031ece3fffe1384ffffe13dc400000000f03000e3fffffffff0d8ffc1bbffe1384ffffe13dc4ffe1384f0d8e10180
  | 1, 5 => 0xffffffffffffffdc4ffe1384ffffe13dc4aa61184ace2611dc4ffffffff0d8ffc3bbffffffff0d8ffc380331fc7f30d81fc3bbfffd3f4fffffd3fc4fffffffffffffffc4
  | 1, 6 => 0xffffffff0d8ff03b8fffffffffffffffff001ec7b0f031ece3fffffffff0d8e301b8ffffffff0d8ffc180cce0380c000e00000ffe338cf0d8e30180ffe1384f0fce131c0
  | 1, 7 => 0xffffffffffffffdc4001cc730f271cfe47f0ff000f048ff00800000c030f2700fe7f0000000000000003bffffffffffffffffcfffff84f0fcfff1c0ffe338cffffe33fff
  | 1, 8 => 0xfffd3f4f0fcfd31c000020080f27023c7ccce0380cf27e03c44ffffffff0d8ffc383ffe338cffffe33dc4001cc730f271cfe7fffe1f87f0d8e1c183331fc7f30d81fc180
  | 1, 9 => 0xf03000c04001cc730f031cce3f001ec7b00001ec23bffe1384f0d8e10180ffe1384f0fce131c000000000f031ece3f001ec7b0f031ece3ffffffffffffffffff
  | 1, 10 => 0xffff3fcf0fcff31f800000000024003040ffe1384ffffe13fc4fffd3f4f0d8fd018000000000024003078f0e1000f048e10080ccfc3f0cf27e03c44fffd3f4fffffd3fc4
  | 1, 11 => 0xfffdff7fffffdffc7ffe338cf0d8e301b8fffffff00901cc30300020080f27023e7ff0ffc03f048ffc083fffffff009002c13bffe338cffffe33dc4cce0380c024e03040
  | 1, 12 => 0x2c0b000002c03b0000c03000000c03bffffffff0d8ffc180001ec7b00001ec23bffe1384ffffe13dfcffe338cf0fce331f8ffff3fcf0fcff31c000000000f03000e3f
  | 1, 13 => 0xccfcff3c000fcc000ffffffff0d8ffc3b8ffe3f8ff0d8e3c180001cc7300001cc203ffffffff0fcfff1fbfffffffffdbffcf87ffe338c0090000100fffdff7f0d8fdc383
  | 1, 14 => 0xffff3fcffffff3dfcffe1384f0fce131c0ffffffff0d8ffc3bb331fc7f30d81fc1bbffe338cffffe33dfcffffffff0fcfff1c0330300c30d8030180001e0780f271e3e7c
  | 1, 15 => 0xfffd3f4f0d8fd03803303c0f30d803c1b8ffe1384f0d8e1018000000000f03000e04fffd3f4f0fcfd31c0ccfc3f0cf27fc3e47ffe1384ffffe13fc4001ec7b00001ec000
  | 2, 0 => 0xffff3fcf0d8ff03b8fffffffffdbffcf84ffffffff0d8ffc18000000000f27003c44ffffffff0d8ffc3bbffe338cf0fce331c0ffe3f8ff0d8e3c1bbccfc3f0cf27fc3e44
  | 2, 1 => 0x1c0700f271c3e4400000000f27003e44001ec7b00001ec03800000000f03000c04ffffff4f0d8ffc380cce0380c000e00000fffffffffffe13dc4ccfc3f0c024fc3040
  | 2, 2 => 0xf27003c44001ec7b00001ec20000000000f27003e7cccfc3f0cf27fc3e7cffffffff0d8ffc3bb3303c0f30d803c3bb330300c30d80301bbffe338cf0fce331fb
  | 2, 3 => 0xfffffff009000c103ffffffff0d8e301b8ffe1384f0d8e10180ccfc3f0cf27fc3e44ffffffff0d8ffc18300000000000000000ffe3f8ff0d8e3c1bbffff3fcffffff3dc4
  | 2, 4 => 0xff6ffdfec7fffdff7fffffdfdc4fffd3f4fffffd3dc4ccfc3f0cf27fc3e47fffffff00901c0300001e07800001e0238ffffffff0d8ffc1b8ffffffff0fcfff1f8
  | 2, 5 => 0xf0ffc73f048ffc283fcffffbff6ffffeffccfc3f0c024fc3240ffffffff0fcfff3fbffe338c0090020138fcfff80f06cfff0c0f0ff078f048ff02b8f0ffc0bf048ffc0bb
  | 2, 6 => 0xfffffffc090fc0300ffffffff0fcfff3fbfffffff00901ec33bffe1384f0fce131c0f0ffc70f048ffc280ffe3f8fffffe3fdff00000000000000203ffffffff0d8ffc180
  | 2, 7 => 0x3f4b1fcebff0e3008f048e300b8ff80200ffff802e04ffe1384ffffe13dfffce1380ff6fe13cc4ffe1384c0b4e03140ffe338cf0fce331f8f0ffc08f048ffc0b8
  | 2, 8 => 0xfffffffc0b4e03140ffe1384ffffe13fc7fffffff00901c0300ffe338cffffe33dc4fffffff0090020138001cc730f031ccc040000c030f0300ce07330100430d8010180
  | 2, 9 => 0xffe13840090000100001c07000001c0000fffffff0090000100001c0700f031c0e04fffffffc0b4fc3340ffffffffffffffffcf0ffc0bf048ffc0bbccfc3f0cf27fc3e44
  | 2, 10 => 0xf0e3008f048e300b80000000ff6fe3fcff0000c03000000c003ffe3f8ff0d8e3c1bb001cc7300001cc23b0002c0b000002c23bffe3f8ff0fce3f1f8fffffffffdbffcd84
  | 2, 11 => 0x3000040f93000d043303c0f30d803c180ffffffff0fcfff3fb00000000000000200ff8320cffff832180ffe3f8ff0fce3f1fbccfc3f0cf27fc3e7fffffffffffffffdff
  | 2, 12 => 0xfffd3f4fffffd3fc4ccfeffbcf27fefe44030007f0f93000f3ffffffffc0b4e0f143ffe338cffffe33dc4fce1380f06ce130c0ffff3fcffffff3fc43303c0f30d803c1b8
  | 2, 13 => 0xcce0380cf27e03c44fcffffbf06cfff2fb00000000f03000c04fffffff00901cc303ffe1f87ffffe1fdc7ccfeffbc024fef27bfffffff00901ec33b33010043fdb010d84
  | 2, 14 => 0xccfeffbc000fec23bfcfff88f06cfff0f8c0fc070c000fc0200f0fd070f048fd0280cce0380c000e00000cce2388c024e23078f0ffc7bf048ffc2bbfcfff80f06cfff0c0
  | 2, 15 => 0xfffffff00901e0338fffffffffffffffc4fffdff7ffdbfdcf8700000000f03000e3fffff3fcf0fcff33f8ccfc3f000001c0200001c07000001c00000000000000000023b
  | 3, 0 => 0xffe1384f0fce131c0ffe1384ffdbe10d84ccfe3f8cf27fe3e7cfffffff009000c103ffe1384ffffe13dc4ffe338cf0d8e301b8ffe338cf0fce333fb00000000000000000
  | 3, 1 => 0xffe338cffffe33dfccce0380c024e03040ffffffffffffffdfcccfc3f0cf03fc0e04ccfc380cf27fc3c4400000000f03000c04ffffffff0d8ffc180ffe3f8ff0d8e3c180
  | 3, 2 => 0xccfeffbc000fec000ffff3fcffffff3fc4330100430d8010180cce0380cf27e03c440000000000000000300020080000020000ffffffffffffffdc4ffff3fcffffff3dfc
  | 3, 3 => 0x1c07000001c0200ffe3f8fffffe3fdc4ffffffff0d8ffc3bb3303c0f30d803c3bb0000000000000003bf0ffc00f048ffc08000000000024003040001ec7b0f031ece3f
  | 3, 4 => 0xfffffffcfb7feff7f0000000000000000000000000000000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 419 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 419 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 419 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 419 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 12 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 3 => 6
  | 4 => 354
  | 5 => 1187
  | 6 => 1525
  | 7 => 718
  | 8 => 192
  | 9 => 21
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xaca3bb3a77e499ec6308ab7a44e39b5b1b9eee9300ccb514
  | 4, 0 => 0x2e69ea512d9d03852c57d91e2b2828c92aae113e28aaad3327f4c8b326c8fdcd26b83d6c25889f2224b9729722b6387921dc668120a8d2412081458f1eed49821eddfd2c1eae0d891dedb6b41dd6c8051d3b1ce21cd4129c1b8b14a71b5ab3181a47dd611a29d429193db1711902776616eeb27b165e535e15dbf27515d3cca015c95fde14e8f7e314be9c121452b12313294c7912c0e68912b9171c1164646d10cbe991108b57d9102e43290f6821060d2b40cb0c50d8bd0b6e0c1407f8639507ac5a01066fe782061b3594043fc69a0396ea6c03494a810341597802fd285302f4c7bd02378ebb01a06f19019800920192aabc011f0c4100d27ab300a46f94
  | 4, 1 => 0x5b10f08b5ae4c70c597f657b5879bcb758477daf57e4d422578322145620868154569ac553c5a0195367fc9f52fbc27052ef6c095199699851855f7b5167462f515c33c350525b1050265b804f59f55a4ebdc9e64bf7e17f4be57c9e4ab864624a2f14e649ecf8de4960bd5348774d4747bbe26146e3c79646a96e7a4607eb96456b558b455009ad4367fa0b427ec14241d6fad841769519413cf798410d63c6404a71613ff716413fd869883f60869f3eca373d3dda88383d7eb6a53bbe90693b5eb7913a7bae463a0934bd38d93d3637d953f636e8f7ae36a07140365f1eed34285aa133645d653326fd1a31e9c90e2fe41d2c2f0ac3752ea8c1722e718fff
  | 4, 2 => 0x836bc0ef82f671d9816403268111fd8d80f664957f50dfdb7ef9a4377e9cb54c7e0642837ca35eee7c61ed94797d8b8e797d857d796bce857965890c781a755077f371e17707fa4475f3e18a7589a35b74b794ee7471c3ad746580b77463333973ab19c7732a530d72a83f5c719062c9700e03396ff2ae486fcb33466ef8ca486e80fa2d6e3acbd06db4d3546d8c48ed6cd473a56aa562fb6a69297b69b3604469b08e8b69899bcb68f2875c68ad7573684e8623675edb2c6616c05b65c209aa6516809a6480c37963e97fcf63e939036191d13261320c28612bb35d607c33df5f95ba895ed1c6675ec7ac6d5dfe155b5c0934885bf1c0b35b8a0a495b431c35
  | 4, 3 => 0xb214c29db1c13e2fb1a2d651b162e320b11292cdb0b34468b0158d61af9105caad8ac66bad28f918ad1083c8acc4cce1ac9f478cac027389aae4a6a6aa8459dca8c0cc4fa8642b90a816aeb3a4b36c93a2cbb2eba2838bcca2791e25a1a68ee8a1639889a09b9d70a0529df9a01c2c629e818f6d9be3ff5a99f99c2b99a107dd99756e49996fbeb7984a8fe797f5e3c1970bfbc195052ce094f6247f94a06b3c946531319458a44c9405673b939624679324dbcc91f4b07f915d6cd590c1cafd903847838f05be388ee398d98cc71e388b4ad1e28b3d02b68b2b7d6588ef25df87c2bafe8697a1638692c377855b93ef83fa37bc83e7e94783c75d418377f217
  | 4, 4 => 0xda74b36bd9c42fb6d92b3203d6ce80a3d54f9ad1d4e21f46d4c3a1b5d403f2d4d3563d3cd2d23011d1a16f88d191c15ad12476ebd0fe7cbdcfe2ca23cf2afb4fcf2a8afececb83cece5394b5ce1cdf50cd6f20dbccf0e6aeccf0ace1ccae7d1acc592896cba43d86cb1011f3cac2f01eca900088ca5ce52fc90f9f1bc8923d64c6b36c5ec6a4db82c645f007c600b5f1c5f90b9dc5514bf5c489017bc436fbe2c3126350c01bc9cbbfbf8bf1be297cbdbe123475bdac3489bda96e93bc98f64ebc3a806ebb45cf2ebac3406ab9a32186b978e126b87bf7d3b874d721b85ee93cb76f52b9b68c341cb56bee88b4f1ab8fb3bfe6b9b360e7d1b34607a7b23a49ba
  | 4, 5 => 0xff869d14fef42cf3fea53c17fdd24bbdfb6108b5fa58cdcdfa58550dfa025c20f9aff60ef7458591f6b0fcb7f41d7497f1604110f10882b2f07d6616ec5b7747e9e3b3f8e949da2be8e54899e8b7c329e8372d70e7d01bb0e70f8bbde530e9c0e455001fe37979d1e027507edfe37d44df4c399addcb4925dd798decdcbf4479dc80323fda9ce61e
  | 5, 0 => 0x88665b0085c326a083ee0310824a551082068b807d29fb807bacc9607b706c00767ff750713ad9106758105064869f90630298d05e805ff05d3e3720547c4d2053a3a8f052fbaab04ee11c304d0bdf204cacc3504c52f2b04b1c5a204af50930472fe48046ed02d043f41d6043b065a040b5ace03cb9adb03c770e403b9f87203b48fa503a6489c0396ea6c036431500352b37703323311031233bc030bf1370300638e029928f3028e7fd2027a77b1026e2728023c5c2a023b0137022dc4df0225855b01fe2ff801dcd02301a4e92601a06f190198c317015dcf95015d6608014c287d00eeeee200b13c3e008e3eeb005013a1003e2db900262b3700057ba2
  | 5, 1 => 0x15eca2d71564aceb14e38bf614de923814d8cc4514cbaf1814b0202f14ad4a5f147cf64214509335141d761a14198b9213f32fae13bc1fe513a0876d139ad1b6135ce04c12e8510612d09f4c12ba4b0512b6008312a5c9bb1256029f122faad1121a88f011fda4e111f499af11a617381194d4a51158bc87110faf2810253c980fd220200fcc111b0f94c0310f6d3bba0f6903be0ee204da0ed0f4a60e9bddcc0e3c384c0db5e1220d895d750d5a4cfa0d576a4a0d327f7a0cd9be220cc577a90c2b95260ba81b6e0ba79a4b0b68f6050ab28c780aa88b720a9db26d0a749b1c0a6968750a2975440a26ff9009ef9b9b09a50a720986ca74097bb3c2093a1e82
  | 5, 2 => 0x1f2ae5741f270cca1f0b32121eef9cce1e7407221e6e2a4d1e59e5361e4382f61e0599181de67eb91dd5c6de1dcc9dec1dbdcad11d9155051d80bc641d6b2d2d1d579b461d14a1e81ce1cb441cad5eae1c8dbd9d1c72576c1c08bb7f1bfffad91bf7c17b1bed533c1be08c651bc965961bc5cf0b1bc3c8021bbc95421b7c5f541b6199e51b060f261aead1c11acd56a81a29976a1a245a7e199a186b19923f911961d284193e1ce7192bc0301908cf3418e318a818dd739818dd3ff818beb4d6186d7753183d08cc17bcd20b17715b6f175a002f174b9d601737c6351701643f16fd880b16e5d74516e26d1c16d022bb16b3032d167eb4d416533e23162f0dac
  | 5, 3 => 0x286731132859a79a282f0dac28293d27280bcf6127aebcac278e640227895833275e959b2752818f271e6cd2271a26d926eb6bde26b83d6c26a8efe426a178ae265cbbd826359d4d262c2dfd25c5f33525b2ed7025990d2125423198253f8912250d46ee24fb923624e7e64024bfca652491f0b82483a6c4243b29db2436e7de23ed0e5123d96b1723aa3fc3238cd4732341e232232e0b3d22daa34a22c8c658227e202c2266c531220bb7e421f0d1c121e2114a21b3e3d021acbd3e21a3bb3d21842789217d2f97216aaeed212ee9e720fc0c6320d39d9220a28def20a1ddca2081458f2000a29b20001c321fa9d6fb1f9d8abd1f97e8e11f4d41c51f3a9bda
  | 5, 4 => 0x34ad83a0348b2aa2344b6896340e3fdf3404a1d233c0d45033a6dddc335ea63332939f0332693f1b321fe3bc3204fd4231f9fafc31e4bbeb31bc60ad31a548d1314c697d3144fc0730f245ba2fd9029b2fceb2df2fb962692f967b502f7c21672f533ed92f4f888e2f49b21e2f026ad22ed88ed92ed750de2ed6bd042eceff0b2e89896d2e74257f2e69ea512e120e8a2dee96732d7ae6cb2d6e729c2d15ee2d2cda26be2ca6c8882c5341d92c1ccf602b94ebb32b85f43e2b6cd8332b6983942b2c57152b1129632ae4bc882add322b2a9e4aa32a98e5c92a8cd45f2a5ed8de2a5bf76e2a5a77692a2530e529d90a2f298c551629751e59293555432867d1d6
  | 5, 5 => 0x4007cf743f6ed1c13f5e67ee3f578f6f3f35794c3eba55453ea31bd83e91d7c73e2ff4e43dafa44c3d4cd6473d3d14f43ca089473c916c553c369b9e3c23b1043c1b97093bf1843b3bc63e2e3bbcf2043bb393db3b7e5e613b758a8d3b6574983ad7304e3acfcd6b3ac110313aac9d073a9791183a8088e43a6f35d03a10d6af3a0934bd39f030db399ffe663999dcfa398c33b3397df9bd397d1a343948a5b138fab9e338c0c4473881e05a382756d337f8c19737e9889937e2886b37db835637d953f637d334f837b51e92376816a936f40473368063de3679c46b3616a05735f955cb35f2f49e356a0d603546815334fe3a5234ed6d6334b4fd0b34b08a5b
  | 5, 6 => 0x4bb45ab14ba08a454b49a3a64af79e0d4af12acf4a9ad68949d9bdb349d12ada499fe44f4943f83a491af3fe4900c67f48b1438c489dad894899f952486ca1cf485dee79485b11ea47e7582547da483d47983db04715e27a46f3992146e8bc1146dc6bf646c86e3c46a96e7a469f0b4f4632998d4627769645c2514545afbfff45943070456b558b455ee1a24549b18b4501ce7844e4213644d4393644cf4f3244b825bb44a0ac484479564544736a05446a10be444b224e43f21c5e43c8a18843aaeef643a95ad44313a33c42fb229942f603b8427ec14241fdf88341f1c79741efd8df41cd9b88412fdfd24100c93f40d6523340d19615407d8608400b0e9b
  | 5, 7 => 0x57613e76572018df5614f07c55e0398255daa6aa55c2f873558c25f9556a1198555a495e5549510c54df99ab54dccd0f54db09ce54d99f435495b8395471d8885449efc5541be3ec5388bd11537579a05367fc9f534e83745319cac1530a9a6552fb3366528c68b0524868565237f2e4521f22c8521b5a475217a07351d0b41e5171acc9515fcedd510c39b85027ad694fdf39c34fd041464f4965144ee6ec644e15acde4e0de4914e0bf7a74db7c2454d9925214d86eb2a4d79e4744d45447b4d1fe22b4d1ae9ce4d1aac5a4d09ed444ceee8af4cb9adc84ca90d1d4c4b9f0c4c4562964c3a63b34c322f444c11ee204c09a4e14c0569fb4bf209734bb79f48
  | 5, 8 => 0x62d0226862be4c6a62b4ed2162b353f2629d123762905d976266ce32621334c3619a29386175a626614ae649613555966125c7c760fa3c3760f75158609e9b3b609df6ee609bf4cb609705a0609259f56084d1e1604495825febd42e5fccd9e15fbbb40b5f62a0a05efc10385ef31b345ed752445ec319bd5e1af6bd5dc996d85dc703c85d9914a75d14fc595d09c5735d01a13e5d00aac85cfe844a5cfbc0305cdde79a5cd8b3c35c677c485c0934885b84963a5b4ebeae5ad05e5d5aa8d92e5a81f42c5a7efdea5a4a5d565a16df6759b7de6f59990cd759322b43586740c6586211b3580a9b26580889b157e54ba157e5191657e085d157a921dc576bce3b
  | 5, 9 => 0x6e90bddb6e80fa2d6e296a246dd934836da0d1156d95ed846d77ad176d72d3c06c88ece36c8322946becff2e6bb094c66b754f9b6b24b36e6b171b8c6af83fb46aa562fb6a6e35616a4693af6a3a2b966a2b06316a0b5def69b147bc698467de696d4bb2695b84e2694783036935e5956933144b69265467691401c868cb2bd068c0931a68bf9567688f4c4a67d64a7a67ced9bc67c1b3db678ad436673ec1076713d8bb66f737b266dfaf6466988e3e6693399865f68f0d65f1d2ef65cd51c4658e5f1e656146ff655af9a1652ae1b06501b02c64e4153b64b5924b6486f65b6480c379642f484363e83e5163dcc0bc63b91fd163a95cdf638a498e63234b22
  | 5, 10 => 0x7ca957c27ca35eee7c9043457c5019867be22fb27bca42087bb387e67badf9e47b7cca9d7b74be2c7b47a4cc7b34d17e7a604ec97a26199879ffd685796cec377961c69378e0e47678a4f9b1785acf627836c529783421e1781a75507813fdaa77fccf8d77e8bde577b8c05977b7f38377b340dd77a48f50777cb22677723d2f76fcb7f77671e2e7762530927619818d756842ed753be005753a9fbb75141b7e7507e1d074feb03574c5d049746e6a0874633339742a805a73fa278a73721fb4736a4ad072b518777243b2d8723ae9347227688d71da7476714aaeb170caaa2a701167a9700a7c567006b65f6ff2ae486f88f0746f81af2d6eab9e166e9a5ec4
  | 5, 11 => 0x89dd374589d780c489b8bc4989b569e889767845892f10ce891efad98918a3f8891470a388ef25df88534ce787e39b4f87dfae6c87d529fb87a8f2cf876511bf8750536187363414870b9eaa86f1246386ccf2c986b4402486a1f9518688c973867a4a88865dfd4785b4cf1e8562937f85620d168533a8b785219cea84d3843e848b89b384802ee2840b9ab683e7e94783771a508332e0a482e740a282a6f3a4829ade5882834bf28275282b826e834c825c44dd820df300816df18e811929c38118f7388111fd8d80bb5ad78063590f801e2f497ffbeddc7f8dc3cc7f6b13397f181bf37f03e6587eb508297e9fa2557e45098c7e1c6b437d4c508b7d003a75
  | 5, 12 => 0x9950f6999902381098cb28e79863fcbd984a8fe797c3ef52979ef76f978eb114975a7b4696eee55496e504d996befef096819b9896762be49627e13794a06b3c949540e59423e0d1931ab10092f9715d9258f482922eae3f921572af91f4b07f91c8a4a8919fcf5a91647537913197b391262c62904645c19044e08090299a228fe24fb08fdbb2dc8f91160f8f8603b48f5a914d8f4b430b8f2b9ac98f05be388ea954138ea09f048e57b19c8e3c87188e2cf68b8d90fe908d55ee398d50b5a68d3334208d3089ad8d1115b08d02367e8cf6292f8cf5bb678ce938388ca6b8f98ca2f15f8c2012018bf953528bb1eaa48ba3fa118b9977de8ac16b8689f1f38d
  | 5, 13 => 0xa96e8259a8db3441a816aeb3a8073716a7d722f6a77c81b7a772d26fa77164b0a769746ca70b8919a701cd90a69638b2a68e2e68a6802eada5b71ffaa59ed1e2a59e9f57a56eafb4a4976a30a478f56ea3fbbf0da3f65fa0a3ce76bda3bda45ea3a4f1b9a36afc1da3512d4da340ab77a32cc88ea3117677a2fb04eda2543c50a24db43aa1f1ebfda0fae804a0ebd1a5a0b608f4a07aa9aea00e8deb9ffe539c9f6beb079f5f34e19f4d5faf9eb7a9ed9e51dd7c9e17d3d79ddef6c49daf54a69da2482a9d6c51479d4b797d9ce838699be3ff5a9bdc31039bd84cd59b336ab59ac955359a4517349a16edef99e9eea499d8c903998188b49974c550995b7486
  | 5, 14 => 0xb776346ab74b6dcab733778cb6a4bf57b661d71eb651d48db63b51bcb5558cd3b532322ab5204a01b51c5d20b4eb4885b4c2699ab403d5b3b3c0dbdeb3a3dfc7b36e3b04b35cc3f2b3187b49b2c58048b26abccdb24abc96b22198cbb201d255b1e8caf4b1d5d551b1c13e2fb1a36da0b0e53b52b0d3cc4ab0d2277eb0b31158b06dd1abb03ae238af5610bcaf046c8aaef7bd9eaedf4e08aeb79aaeaeb59d69aeb56adeae6079f4ae5526ccae38e0d2ae2b38f8ae083277adee039cade52f9cad866022ad78df97ad183cbbacc72399aca67a6bac9fb9c2ac83d718ac6c26eeac3145a0abda17a8abd47cfeab72428cab2aef2eaac34bb4aab720dda9dbf8cf
  | 5, 15 => 0xc9d0169cc9c7da00c9a079eec992171fc96d0e27c9169c7ac900fce1c88f6293c8595710c8373744c7fd99c3c7b3fd49c79572b5c78298dec71a5913c71228d7c70b138cc6f699eec6e1b971c6e04e62c6b461e8c6b4564cc6609125c5f8f684c5a0704cc53b4d9ec52bc370c517190bc43f58d0c3593eabc33f33cfc3126350c311789cc2e387cfc2c0426ec27f3294c26a6c06c23fd87ec2257aa3c20dc50ac1b3adcbc132978dc0648843c018e2fbbfe3e510bfacd732bf9b7d98be881766be4b6c79be028617bddc833abdcaedeabdb8cd86bdaf6fc4bc05fdb8bb8d0e16ba0f6143b98dabeab8f7f452b8e32489b8b66141b8aa6b39b88a9887b7f3b1d7
  | 5, 16 => 0xe027507edfe37d44df65c7cddf081fdadea5764dde773887de7298c8de23add3de06ea95ddefc17cdd5a3ad7dcf48afddc6baaa4dc53b466db302768db173cf0dabb9f7fda6fb6e6d9fc770ad98c713ed97f9920d85a0bc3d82c795fd829586fd7b870e7d712fd3bd69b2cd9d6519fb3d64c1addd5e2d3ead5b7b53ad59d2190d5606d00d3fd57ebd3bc9231d3662004d35393a0d253a965d191c15ad18c63c8d0e8e541d0b4af73d0b4a40cd05a3098d00fb81dcfc340eacf37ef72ce8ebf33cdc910eecdb83a33cd936023cd30caa0cd1d564fccb9c3cdcc500840cc220a6acc1ab434cbd8b950cb88f7b2cac947ecca7711b7ca6475e0ca5b2dfbca3cc819
  | 5, 17 => 0xf6034f99f5eccdcaf54bc3cbf5419c58f513ee9ef4c86b5bf49d119ef447b4a9f436529ef41d7497f39e77fcf353dd85f335bb86f2532aa5f2511e95f1db353bf1b4cef2f1b4688df09426b3efc34f1cef3971a8ef2cffbaee0cb7edee0189dcedd05a80ed35c5c5ed16472aecbca3e8ecb5af8fec82abd5ec4833a6ec032edfeb8da356ea9071b7e9e21fc6e9dfc3d5e99491a6e98db92de9311f57e860f683e7f2ae53e7d07430e78e031de6f02300e696aed4e65af97fe65269cde632023ae5926892e5712536e56741f1e4b43791e3bd7530e3779c4ee35cf2c1e3381ee3e2cfac9ee2c18a0ce2ae416fe1282d1fe11578cae0e7bb61e0c7467fe0aa128c
  | 5, 18 => 0xffce1d9ffed3166dfeb4140cfeb14d0cfe9fd5fafe1e7cfdfdf3d4cafdd7e1f6fdc89c6ffd91e3a4fd6e3184fd18e759fc7120effc383854fbf26713fbd81cc8fb783719fb3265d8fb2c2739fb23d564fae42748fad1c2fcfac7fa56fa3d5d59fa025c20f9faacb6f9c25198f9a10f2ef85104f4f84af053f788e0c4f73e54e9f6d784a1f6cea564f6938897
  | 6, 0 => 0x505abb7050336bf04f2070f04ef910f04ec9b1d04dda6ba04d3866a049b0f2204992fd1046fa2800461c89804530b5e044be66b040130fd03e79c0903e3ce5703e23ff403de198503cb9adb03c0dca003b9f8720397756103822c080369fe840369f9ed0362d318035ba3ab03463630033233110331e46b032e9d4a032bd82702edc42f02d3d64802c0414902ac339a028ae43302742a11026e272802356057021bfd88020846f701ff27a801dfcf9f01c7e46101791a27017483980165a99a015eef17015ee61201584eab012c441100e6bbc300d77bef00bca64900a601ac0085ffa0006d02b8006019170043e393004313db0039050a000838150000ae14
  | 6, 1 => 0xa607c080a26ff9009f382cf09d9a6ee09c722a309a2f3b509a0ee14098d08c60947a61a093ee3fb0935ca560934d9d9092f2577091a981808fa4c8908f5508208e98a9c08d2606f08b04d1a089a8e5808753377081beaae08097232080628b507f6409f07e7742e07daa59107d9cbee07d29fb807890ec607802f33077bfd0207660845074653b10743971e0715f17206f1cb1c06ded17406d4bce206d2ea0c06d2a3e90694e2e106906984067140420624c84b061e3e79061712aa0615621d05e9152705e610f905b5ac3105a2b0420594ade00591c424058aa61b0575aa5405713c070560448005507f07054eed31054a693c0547e93d05156add050785ba
  | 6, 2 => 0x1256029f122fa8b611e7797f11e428bb11e1b48811970919118dbab611820db1117b8de511795352114289f710a75f1a10a6f21a109dd97010864695103cc68e10371a70102a46410ffa09b00fe7789e0fcc97700fc207a00fa5c4ea0f840f210f5bf4b00f5b48a00f4b44350f269af10f057fe90ef82c4b0ed7fcd40eadf6070e863d970e5f836d0e5bca800e570a470e1c1ef70df6d63f0dedc5380db3f0d80d9656ed0d43624c0d41604b0d3bfa7d0d2d13ab0d1e9f720ce2b07c0cd3e63e0c3ba7e10c2335aa0c22af410bfd66280bc6051c0b986cf10b81d40c0b7b036a0b58221f0b4c2bde0b2e57eb0b2d9e2f0aff4d7b0acc3ce10aa88b720a9f31ac
  | 6, 3 => 0x195e11eb19530405193db1711918586819109d1d1846d112183d08cc182f345818101f1d1801695817c40c5717a688d01795def417715b6f1764d5bc17605be51744698f1714bee916e9070e16bc98a516a1094516993e911697b5231646a5df15efa60c15c4c4c115a9e46615865e54157ce86c15594295150ffd8714fce2db14ed98b614e448ad14e38bf614d01c2b14a73c331488bfa51459ae821451a0bb14202474141aad97141157d113fcdf0413c6de1f13bc1fe513b6cb5a13b47df413a7cabb13a6fbf11395c416138ce5311363938a135bdc791348e9d41327aecf1315b9fa1309054813065cb812fc37ca12c776d6127f3f2d127bc565125d141d
  | 6, 4 => 0x1fb94d7f1fb5e1391fa6eba91f8310341f7d41031f5aed031f1682031f0b32121f09c3bf1eeebe541eebc00d1ee8c5db1edb90481e5f999a1e5935ba1e27b3661e03d3b51ddd21931dd7081b1dcc8d031d9146751d7fa11b1d6dc0631d423dc31d37c1911d0701631cf8e9aa1cc9bc491ca576dc1c9999f21c9505c01c8def821c7c80b21c7a01341c575c201c1fd0cf1bf7c17b1bcad8221bb6835f1bb3c5711baab8851b9167dd1b8e68201b7e28671b7c5f541b6aa6401b55e3101b3e049c1b3cb33d1b15363e1af0feb41ab6ef9c1ab264321aa99f2a1a89aca21a38bae31a0e15231a0a0f9b19ef482b19e7e91219c7d2d219b4ec6919a478be19947787
  | 6, 5 => 0x276a724327636e1827617222275b92052725340f271e6cd226f03b3226939c6b26788b852652310c26332f2a262c8d32261fd70c25f2a78625e6021725b2ed7025a0feaf255941e42550bb62254c146c2525e911251468bc24ef5fc424eb7cd124cf144424b68972248162f324670cdc2462ea552426591223a8da942380075d2362378b2349d99c2346b85222c1e4b122a89b9e22855f75227430f0226a944a2258a943221ff36422134d8d21fccc9e21e042a4219e428e218bc0b72189f760217746ce21704b74213c9800213b1d0921089e302105b95f20d7901a20d0c24c20a6b53020a2b72c208612e220646be5205c04d9205a1874204a48571fd14ba8
  | 6, 6 => 0x2d3b618b2d2ec8f72d23c1252d17d0282d112eee2cd6d4902cd2dee02cc388492cb2b9352ca6c8882c77c2252c6c1fe02c5f740d2c5341d92c533c472c5047972c3bf5ca2c3958d62c2e97792c2258c42c1cf3232c1207f62bcbfe9a2bb100092b76ef2c2b5066672b4f6d8a2b2a19142af154772ac299d12ab7c2f42aa4a26d2a7a9ba02a6826172a6801ac2a5a77692a52f5ec2a37f1572a1c3b2429eb090f29dbbff329d3d670299cde69296ea00429467e3e2925793d290e566528f8854e28f1a76728e471b728bee5d528846e2a287c452828735a9a28694d71284ccc1f284366e827db7a3327bb8a2f27aebcac27ac73d0277e8567277d388727700141
  | 6, 7 => 0x34b6ae9b34b4fd0b345e1b1e3418692533e6c75e33e3e2d533d8dee633d88edc33b966f73391bada3387c5c4335ea633335e513b335d1b2c3344abce334479433337d8d9332a509332fc742532f9cedf32e0228f32cc899e32b84f9432b57656329cc85432519094324ed57f324e1334323126c7320dba1b31e1c1f131a25ba53192f4db3183eddf3163bb45312dbace308932df30473a9d303a369e30399b692ff9b6dd2fd5b6dd2fbf72492fb0ade52f9bd66c2f974de82f4389592f205a4b2f0647762f03cc332ed82b142ed750de2ed581162eb6fc152e9d7be92e9b4c422e7d94492e7610682e5881182e14d43a2e0275612df788e52dc48c1a2d47937d
  | 6, 8 => 0x3d1276b83cac373f3ca0ed673c62b4d83c4934ac3c4329ee3c15cc363bec69ee3be0ec2c3bda16fa3bae2e243b758bb43b4a37763b49e74f3b468ce73b4212873b2ab8db3ac477de3a64eb7f3a6481f23a5e71f83a3ced213a241dfa39b3917639a90e5f398a4b87397a56ea394759213922522539136c88390b5ec13908c38f3900d65238fab9e338c8079538c0c44738aa00c23899424f3881e05a38429da3383d73db37e50f46379a01c837971c7137946e75376816a93758cdc23706925236b8846736952a5336724e2a362bd38f361fdd443601a05d35ca45ad35763f94353782a7352727a1351a468a35162b06350bf4c535074ac834f982fd34dfb325
  | 6, 9 => 0x44b5c62f44b42e3644a92c33449d2565449ca37b446411ed44541fad442a8bfd440bfce743b4df8843aaeef643a5ff144398f41543596aac4321227542f603b842ef944e42eb55fd42e949ed42c7556742ba2ed1429e1fef426192a2425bff87424db041424ac44f42410cd641b8b2c541a1380a41170aa740ffa95340a587a2407b1dcc40679c5640601937404e4e153fd948143fd26a683fb8967d3fad6b363fab7cba3fa3c6b43f92d84e3f86b4833f77036c3f4c9bef3f3c58c53f1f693f3f0bd8bb3efd5a953ed973913eba55453e9fe6763e99dcfd3e7c8c623e78f4743e41a2a03e32101e3e2523183d9ea80b3d7972fa3d76c4773d5bf6eb3d227949
  | 6, 10 => 0x4f5987b74f582e314f0717e94ec5a3e44e8d0d3d4e749f744e59d8e84e581f874e546cda4e1ab8cd4dbbc5b74d79e4744d497a014d3e91114cfce4c24ceee8af4ccbe22e4cb998af4cab88fb4c4570e94c3010f44bd7bb364b56499e4b536c044b4001ae4b252bbd4b1ed9a64b19bcc94b0585cf4a8592a04a6baa364a6696814a35be9b4a19e0d649ffd5fa499822b1492b0e314926af2f49245e8748f9a7f148f898f948ce673548b547e048a1b19e4847035647e84d1047db811f4785f7d34778cf05469d6c71469235a2465f6204464cf2b74647d75846223e7245fc57e945f8eec745dcd94e45cac2eb456cf6bd4548b991454301e34523634444cc2bc8
  | 6, 11 => 0x5699bff4569431ab56899d56566678e556541499563bcee956380ab655ead21e55dff02a55aad32e5570ba6b5554e3685537b313550e968954fd1d5f54c48e7054866994544e692254409614541d94cb54088a6353ddf87a53aab96c536f327253657cf35362ffbf53442c5c53324b645331544b5308737252d32c8f52cf1c0752cef11e52c10bfb52995b7b528fa428525e1569524999dd5233f13a522aef785223a61b52170c1f51fe7f9d51ec7445517a170051770a77515c06ad513aedfc5111827750fd6a4450e3419450de5bdd50c7476b50a8ee265052b94a502db052502490b050174cf94fed0df44fd73ea54fb8a43b4f8d79e94f67e6a24f5b4ca6
  | 6, 12 => 0x60d0045660ca03d1609e9b3b604d1369604335f56026c47a600afdb85fda3fb55fccd9e15fb9dc645faae0665f5a861b5f56fba85f4f40df5f29ece05f289a395f22c33a5f01e4355efda6bb5ed0a8a75e7913125df64ccf5d8eebb55d5f21c05d3460525d0cbd085d09c5735cfff10f5ceb6c865ce4f43c5cd85a405cc635ce5c9e94b85c7857655c550f695c22728e5c184d2d5c0e27205bf8c5355ba757465b456ffd5b1caf255b18a40e5afc6e515ad9f2475ad1d8365a7d345c5a79f25c5a1435cb59e42eec59bfb9ad59a0ce9a595cf0b058fc078e58b8d3bc585685e4581762f958040d4c57f1d83f57bef1b8578e25e7573347eb5707d13a56a310dd
  | 6, 13 => 0x6b3bed706b2fd94b6af83fb46af69ec46ad5f1ec6abd68616a53a82a6a4804216a20c7716a00c46d69e9e85a69e3dee669d4162a69bf76c269904ec969822c3769813fd768fde63468e17ce268c45cd168a827146887bbbf6863770c6849a51a6847c94668206fe1681328b267d61af56787e8aa677982896776443567072fdc66dc954a66be18ed66a2f16e666ebba0662abf9666209bcf65d4b94765a13e1165805611656e2c3065600f116556b3716545fc7765333af3650f90bc64edfdba64b063a764a35fe36491450164621cbb63360a3c630a393a62b62dbf625d241461e37cfe61aec05a6199ddc8614bf2b6614aeb776127c706611562ba60e10285
  | 6, 14 => 0x737651ba7364c2207339dc32733792f873234f7f7309176772db83b372d476d372d0a1bf72cdeefd726d2f6e72527458724e4581722864a872283bc27225b6d171e3f08471aa89ec7172f21271691e237160ba3a71106ac5710e466071035fdd70f2b4f270f1373270db8cfc70d7387a70a066007088ae0470802bef705533d1704b308870122f84701167a96fe55b666f8176416f5e2fcc6f55fb756f46f5736f30cd0f6f07bdb46ee6ac826ecd18826eb809986e91165b6e6fa4d16e4ea5486e0136236dd934836dd27d3d6d6071ea6d4517226d3891da6d130bf86ccda9ea6ca95f7e6c82b2096c653ba96c4bfe3b6c1d00746bc5ff6e6b7f9ede6b3f4875
  | 6, 15 => 0x7e5d28987e58185c7e4e35437e16e2937def38eb7de02ffb7db385cb7da8c1f67d8f3d1e7d13c2797ceb2eb57cbd52747cb36a097cad6ff57c82443c7bb393f87bb387e67b8dad6f7b890d867b5db3c97b0b0ef87af6f4c97a2e46f77a10503f79ffd68579e5942e79c90bd57996f7767982e6ee7953415d7914e1a67909bb437908fec278e976ca789bd766789841c8787c735d78714935784995db7847989678030a2777f54c3577b7a6fb77839736777bbc4f775f08cf7754c8de771dc2ad770a151a76f7ab8276ef1fc37631bf5175fbf9b775f2662875c340cd758480d37547ea4374cd5a187490fcab74884e0d7480c4e374491c0a7433604a737d4613
  | 6, 16 => 0x8681ca0f86817ed2866c2f908612758385d22e778593b89885786d54855428a18550a2b28519d3fd850876248506950084fa7c8f84e3dfd084df1f288497f17c84802ee2846a341e845b261084555100845285cf844a259c8416f88b84148f7e8403f02383b15f4983aeca8283a77c89838a66ad82f8da7f82d04c3982b3093e826a50c182112942820d106281f40ac281df10ce81c9321481b06de481a4c973819411788192652781754c43814b004e81414c0581241a4881082f9780fdff8480c572b980c1d04a80b0b74680a0040c803f21b780085bc07ffa2f217ff215107fa2c70a7f843ec17f32f77b7f29928d7f0638eb7ee788007ecb2de07e643763
  | 6, 17 => 0x90dc408090bcc1e5906b0990904975b990465d15902a8dc790044a908feb6c898fba96978f76f1858f5abe4b8f4b430b8ee10ae38e61a22e8dcf7ce58d95146b8d70dd848d6c01208d2603708cdea8ee8cc49d718ca8a82a8c989b5c8c94859d8c8ce7708c7227d68c276cb68bf68d2e8bde55c78b6f5ba68acbfcf98ac492ba8ab930ab8a66eac78a3e2cc98a1e2caa89e91b6b89dbb30089d2d5e7898023d5897301ac893ed25f893d89888929f6ea8919667d88fcfe5588fb98c888f7df8e88e43f1c889d724e888713c78883a7818876c4d98873aeae88289692882683c6881e083387a6e6bf87a14221879d4f288771de698711790686f1760286939e0c
  | 6, 18 => 0x9bf16b0e9bbc95dc9bac7a7c9b6dec8a9b3293979b1d2a039ade18459ab66b039a9d8cfc9a99738b9a650f3c9a5b73e19a47cf399a469f399a3b353d99a41b9e99a245f1999141779938081e9916a4ca98f04cfc98d85fe79865228d982d18b8981e219397fbc08d97dccd5997c3ef529790c9619780e7699774d2849773282e976174bc9718854396fab15096e5dec396e390ac96c72af9969a7f6d968cb34696739883964bbefa961fa5c29605933b95f9a56095d689ff95a5e4cb95a1d351959196d195548b1394e11ba794ad11d5945989e593965f8f938619d49335c7f493283db19324124c92f9715d92f605ca92a2cae191331cb091276de290e7a1bb
  | 6, 19 => 0xaafbcc06aaf78a09aa827421aa6e22ebaa4d769eaa046e4ba98bb3d4a927675ca8d63566a8cf075ca8b7be00a87485fba844c9b4a82b5118a81127a8a7bcae8ea7b03dd5a77e7d4fa731d57ca70ede3fa6ee0fb7a6c144c6a6c0be5da6a7d7d9a68e2e68a6844ed0a6308de9a5f9bd52a5e5af93a5df74c7a5b03ef9a5a30fa9a57b8e50a51a8761a4c303e4a4c22295a3bd12b8a3ab0e28a28cd46aa2846a2da23009aca20a8592a2030598a1ca3acea1c6b151a1575764a052e1bca0179baa9fa3bad39f7bb5d69f0db6649e8aa2039e3322fd9e31fd9a9e0c3f8b9dc876b99da945899d90c4e69d90b5a19d5702039d4f9ccb9d13e04e9d0ad80f9cdb5e9d
  | 6, 20 => 0xb95f2bccb8f7f452b8c59f6db8a55e16b7677803b72be6d2b6da48cab6c7c0f2b6a84257b68ea2a3b684b211b6724209b651d48db647aabcb6282004b58fa136b4ef1602b48cbe6db42f14c7b3d69058b3bb767ab3a2d0cfb39ac8e9b35cc3f2b350dc5eb30d834fb2b55145b2908ab2b2469669b23d7a5fb2161be0b1e71873b1a55eb3b168cb7bb119902cb0d2277eb08e8598b028aa01afdbc26faf5ffe05aef6404eaeefafd7aeb79aaeaeb3da15ae8f2019ae5036eaae38e0d2addf3b81adc53c5dad9d0d4ead961656ad93eb88ad78df97ad69920fad621ad9ad5bbb25acf63f78acdc1e1eac08cb57abd47cfeabbc3461aba9064daba89fe8ab308713
  | 6, 21 => 0xd0b4af73d091cd05cf5e4fb4cf5a9b7dcf1bb415cf0fe2a6cec1b5d8cd891067ccf2f78ecc84ed25cbc270a3cb8ff15dcb614e73cb14ac26cab5edf2ca69fcffca0a8616c9d44567c9a079eec92fbaadc9169c7ac8b07b0ac7f98d7ec73e2833c71228d7c6ea77a8c6bacb3cc6031c1cc5fc5f16c5a6fbecc52ecac5c4c23f24c4762275c435c9c8c3a1df8cc398896ec3520e80c2e4532fc2a39849c286e059c27d942fc26bb657c1dceb80c12fd7fbc12a8f9bc060a091c04cd5debee7f8febec9f106be4808f9be2f0ccbbe2274eabdc84dcbbdaf6fc4bd410609bcb9f7f6bc9e62b2bbf143febbe525d2bb759f36bb3fe29cba854cc3ba81767bba678007
  | 6, 22 => 0xe6fd285ae6e8abaee62342cbe61ea8cee5aa64dae591f606e5865fbde4980a53e4283bb0e3ca679ee3c14cf3e3bb9297e3b55017e39955eee3281e73e2f3cdb1e2669816e20f60d9e171ab75e13fa015e1267b5de10aff81e0dd988de0b2cea9e08dd43adff2cd6edfc108d9df8679dddeb9a89fdea5edccdea127fcdde0bb0adc6baaa4dbe7fdccdb70ca4ddb1ae542dadc8617dabbdaa5daad6b28da98ca0dda495f3cda361bcbd9d30363d96222e4d8dbfc72d8d8429ed8207108d807f8b5d66f7932d5d34e32d5bd6480d480697ed4786470d4582998d43a869fd38bedb9d38196c8d37f5438d2ca470cd284a381d2784173d274fcdcd1cf6918d18c63c8
  | 6, 23 => 0xfe7895aefbd4bda9fb908a51fb2f0c33fb23d564faeb2285f975baa2f90e1c94f8e80ab8f8abf192f868b831f84a20a2f7e60b61f6e8349ef649929ff5eccdcaf5adf8a4f5419c58f4fed360f4dab981f476b7b5f1f9cd03f02dedddf008252eefe6f692ef803792ef4fee75edff6332edc8e30bedb7d9ddedb562cceda0518fed4ea3ccecc0066aecb5af8fec4f0149ec0799c1ebeb83dbeb81fcfaeb763476eb479886eb45defdeaefea6eea9d62e7e93e8a12e90ddd6ce8b907f7e85acb63e800257ae7b7f383e75e9919e757a7cbe73c5771
  | 7, 0 => 0xdd23b870da078970d6e0a1c0d609d650d5061c40d426c3a0cbbf41b0b951c780b22ac710ad79ab60a9db26d0a96dfe50a91a4800a7164bc0a4597640a3782cf0964659508b1646c08a606f008314bdd0828fed7082669e9080ba27907dfd88f07c4122a077e2cd20773fb57070b6e2706ffc3e20694c235067d842d06640e8a065df0bb0621f9fe05f76b1105f4b00505dba0bf05bda34a05a7c7630577ce0a0548f5060532d23704fe50d304ea83da04dbe27c04cf90f3045d85de0455f55303f6682e03f06d25033b4a620329bb5302742a11022b3d7c01a1c665018e690b018511c701770a730129179e00bea4e100a864bd00354fbc0025143800161144
  | 7, 1 => 0x1ace357e1aa9f0cb1aa66adc1a70570a1a0b4c3a19f66a1f19e9842d19e4b47719bffc4819b6a7f519b2ab3b19ab192a194a9f681944a5f31929eff619230f09190492ac1779933a176fb065172babbb16f8c3a616f028f616e9d9a216c4ecbb161b607615c44bac15c20c2115653d681553bcd11547ff7414f4bb0214c8626d14b726ea1420f60a13fda56313c0319913bd58fd13b2f0c213a474e113422bc3133936981332ca0113277c4412ed65f812e4438b12e418d712ae33391288b046126d3e391195ba9e1117f30010fecef410deced5103a58260ffc9cf20f4449ac0f1ed3ff0ee725f10ed4fd100e74b7820e61e44c0e5ec6ec0e499dbe0e3f3ef4
  | 7, 2 => 0x24e6f23424cd70e924b52e1b24b086752498ee172469e7b424103ef6240e8c90240bed8923fa636723eaeaeb23daeaff23b05c12232f93e222ff759422c6a5ae225a93b822399ae021ddcc2e21c7f00021a95e26218a6456217f69ff21770d2e2125b167211b861520e3ccf62064bf0e2018f6fc2000db241ff874121ff38b5d1fb4d60b1f3600981f25c4b81e8931f11e4ab73e1e33ca591dd9276e1daf8ff81da432d71d9a85901d88e7511d5b21981d3d18831d1ff9bc1cf485621c79c3121c6741301c6686f61c62757c1c473e2c1c152d3e1c1442061bb5a1481ba9074c1ba793a81b6db4001b4c6fab1b298dd21b27f6a11b1a2c101b0c122d1adeceda
  | 7, 3 => 0x32e67dcb32aa1efb3269a87832639f263260b7ac322fc16031f1293e315be4bb312ec5163111a79f30cb533530a3a257302f8f99301f8a552ff888b42fef3bb52f9ee6832f5a3c382f30e13b2f2b22c22efd31502ef9e3c82e1077d12ddc86752dcf806a2d5188b72d23b30f2d2059702cf1b6862cf130142cba5f7d2ca016f22c7d73e92bc960ad2bb51fbb2b5b5b652b528ae32b3e626b2ad2481e2ac2ed1c2ab9c2332a6bb053294b05cf2937db832910648828e13c0c28db9d7228cd630528c3a7c32880dc40284c211d2817f98f27e83d33278e64022718a76926cec7cc26c65b7f2676ef69266de23f266a556d265ef7f125b75869258055f12539b90c
  | 7, 4 => 0x3fb8967d3f52fe363f2a4c753ed3612f3ece7dc33ec4b5983e6f2c4c3e24cf863d1276b83d084ce73ce72ca13cd54ec73cc98e253cc314d03c83af333c70c7283c64a6693c5fea2a3c26b22d3bb97b6b3bafb82d3b0ed6ec3aca21403ab3f1113aa3bb013aa265f23aa0418d3a91810a3a6372fa3a12271c3a11e40339f45ca439c22b49396084a938fe1c8a38e27ed338a459d73899b8e13897bfdb3816f1a838019ffe37dfeac337da325737b032a837933150376c7ff0376b9c2737604dbc36de6b3b369bcabf363957f73620a03035f7d9e035b6e27935747c4034f982fd34d143a2347251f23462a773341f8ccd341c5d5033be834033b2c29e331cad42
  | 7, 5 => 0x50af34d550a374335044101550259939501f633b4ff05cd84fe097ec4fd73ea54fb638164f9537884f7253e04f2072f54ef44e0a4ee29ddf4e4f84774df500aa4de6ff734dadb1d94da5a56a4d63a3c24ce406bb4c81aefc4c6a421a4c0b12164bb7a8644b4269114b36c4a04a6281b749f3771249d82c034952ac1d492c588248d8cc2148ca8c1e4869a69c48634b79485d290d4838012c47ef23c54721384b464f4da14605121e45a12e34459d8afc459a7aba457c41b34515936d4508ab2444efaef644e317154488eff64482e00b435f04dd435b07024328f2a342e15e9142b1834f429bb6704231e648420e6036418491fc40eb14fc40d2c0a340811af0
  | 7, 6 => 0x62a89ff7623d3a1b61db876d616b7c266119fd2760fa53d46093a58e608f820d606a7450605741ea600bb61c5f83829a5f604e405f445ad45eff11cb5ecb72975ec89ae05e1af6bd5da38a7c5d8c50af5d6fd37f5d301b5d5d0bef375c93f05d5c876ec45c8704475bf04d775bb5672d5b8f15b95b87694b5b5fdde15b2eea535ae0b15c5a4c8fe459ed1cc559b6cad9597460c8594ea2b9594545ac5941b19858ee519858c02ca058789f6e584a720b581d9ded5702d8b1561796ef5604f2995598dbc45596ed5155929e8355887170553dfa355463c6335413fa3e53b0cae1539dd12352f94f4d525e156951f7116a51d54e5151535908513d2ffd50c02e30
  | 7, 7 => 0x76fcb586767c438776405ad27611e12075d2558a74898536747604f7740f45f77394c7a2737651ba731dbe6e72c83bec72ab5f4f727d876d722c32ca7206812871c573ca70603e88700bae0e6fd9346f6f43ea976ef1da2f6e791f316e74d7686e73d4596e3b3ad06e1721966dd8543c6da94dd96d4f0de56cdf4af96ca5bfe46c6b07056c4701e86bbac6636baaaafb6b58ac7e6b1c94c36ae8dddb6a44d0bb6a23331b69bc6b2669adf1c269904ec969273a4168d51c6268cb2bd0689eda7667da6bab67b412a8679e3ab8677370d4676ae4a9670425a966145b6d6600713c65de5ff6657a4aca65606ba26553fd0e645c959f63e13bf2639cc93c62ddcc13
  | 7, 8 => 0x93a352a7939c81439390b364938b73e293063c5392427637916dc82d90e7a1bb9061903f905c2a4a900848458fdb3a438f533e868e01b9bc8d83b3e68d12678a8cdf43cc8c764e5c8c0f8f5c8c0b0b678b683f6f8b2a314a8ac1d3288aa2abe88a58178c8a4748088a2276df88efc140885bec3387bae68c86851894865fd91e865c96ba84cb1d40845b963e82512c7c8155656081414c05812e63fa80a8b227806c43f77fcf8a267f6da5457f6c93bd7f66aec77eee8de77dd910967d7cd2857cf9986b7cad6ff57c9f7e7c7c3ff2747b9b5bac7b3759e07b002d047afac6a87a6635da7a2080c57922799578b0ddf77899a25d784cfa0d784995db77670e05
  | 7, 9 => 0xb7475df9b6e09ef9b647aabcb62437aab5fc7d5ab5e0fc76b50ba963b3842a74b24eb1d4b1b90588b16572d0af9acea7ade3b525adb0dd5dad19d481acc72399ac04c400abe68b3cab8fb66faaf26b51aaadf602aa82b041aa74657baa3a10d7a9be683aa851fff4a837e8f9a750f316a70aea82a6d1560fa6768364a53d40c8a42ac53aa274679ca1c6cff6a158caaea05519b2a037fc62a01eb4169ffe539c9f6991079e672afb9e31fd9a9ddcc1c49d2403979ca5fdc19afa18d89aa647319a8c13909a6d841a99df6de79971689f9916a4ca98fac2fe98f04ae198438c5997f0de9997c3ef5296eae86c9601915a95fbc9d695720ec9956e983295253d28
  | 7, 10 => 0xeceb61c1ecd8b37fec20b13cebef881eea35fc83e85a7ff3e6c9bcbee448eac9e3ca679ee2cfac9ee0c2b91fde7f93e3ddc87365dc8e32f7dc8a43c0dbe7fdccdb1bb34eda2fd49dd9f2ed8fd9c9159dd6092565d5c21cb8d43a869fd1fc5af8cfe5b64bcfb93b24cf3c6e47cf07a581cee27a34ce21c356cd9cf7c6cd52d7cdccece49bcba48baacb76685acb69ce5eca65ebfec90b667ac72ac26cc60535c9c5b0ec7ec542b189c509e417c42df33ec3cff06dc3618f92c2c09000c082312dbffa6a97bfc1787dbf7fc0f7bf11bbafbe196fedbce42993bb759f36baf6c6d9ba054df9b978f1bfb95c5ab2b91232bfb90eb55fb8a2641cb796f8c6b749d50a
  | 7, 11 => 0xff083ac1fe3c5e7afcd6a6fbfcc5abf9f92dd199f8e15da0f6efa5f2f5f16f3af3c445d7f3c21666f325ddd4f22b8cd0f041e202efbe885f
  | 8, 0 => 0x3387c5c431b30d7c313507a6307f0a6530797d6f2fc34c442ee5f83b2eb8b4e82ea7d59d2d46a6c32ad2a9b42a980ae429e93d172990644b28f2496d28910cf8276f815f24f1d90e249d63ef2472ac89225227cd2238b79e220a9a9b21a9023c212bd5321feab86f1f96edc61f28e87e1eb180c41d42c60e1c8b4a7a1c02e4e51ae554351a52295d1a51558f1a4426601a28899f1a20e56a19b15e681803566014c25be714755aa714445611141f8fdd12a036a6126ac74e11f546a611c9fc5910eee49c10bcd6ce0f970d4b0ecd7e060e62c7b30de1f81f0ba05b630b8bbf6b09d69a710907828d08012779076954520499b2c103b9f87201c0cf2f002f4827
  | 8, 1 => 0x710ae1ed70e422b06b58cb236aeac5db69904ec967522322655e0be16438425e63ff7f4763f39e0963716914636f1d96630363cc62a89ff75f938c875f3220dd5db7a25f5c808a965a9879b358bcfd2358845ced56cff38d56a6587656713ef9562852a05619d07f555e780a545907f853d94335532b31af52652dd5509cfade4d8457f24cecc0f04c88dd064c1021324b43cfa049e52408470ecdb2467e6c0145d1eda143a4cbbe42a809fe422b9d8a40fd5c8940f62fdf4048337b3ff1a89f3fd89f2f3fca2da53e0800243da3a9703da141243d084ce73bcc4b8e386dc6753860df7e382614fb380b1a5e376a4f6936a016f73578c84e33c0c90033ac4949
  | 8, 2 => 0xff89d50dfaa9c538faa3a2ccf7a272fef1de1c4aec58a0dbe9f6ba3be7baf5ffe72b167be4386609ddb2f137da5e734ecbf192e9c972257ac7b80108c6676fc9c5f96a81c3254894c18ac36bc11b76cfc02126d4bfa320febd541193bb32f41db5bdd37bb3c7f7b0ae9fb3e9ad1f9a1ca888922ba61c3eeda26835d3a1ea2ffd9f9b20929a80d3c49a02cdee99f9d8c397b3be83967edfc894ffe11f9492ddb28f9730f68f66a91b8ed4acb68c0b847c8911bc2488f2ca4188a3b6dc88626890877f470c83974926824ebd768128f3f37f81512f7db0481d7c40e7c27a51c30476abcfae7596bf2d75910ad37560ce0374c0030e745985b37204439571e3fb21
  | 9, 0 => 0xee12c54dc708d5a6c68acfd0c43bc065b40748eea0e187958ff96af68f8b65ae77cbd18269904ec95d017f515b40b6ca49134c5c46d95771448b58423ef2c9303e51fe3b358f846f242a74e017a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x101c0b2128080000000000024000000c609000000000006105609800b212809d8424c10390100000000000007158c42402404eaa12208808080000051304802126228062a02761093140e404849882a01c808000004830480000001828490100000210c12000000084982404000000020442000000146090000000000c1106ea3220b182806000010430480000000000308380000414c1200000008418240000000c12108000000000000028000030406200001282898260000000c102880000000000000080000048c1200
  | 1 => 0xec21262988808c53101642501398848040720246406058c1403ce1828a9088060000109304802122002803202700c505909404000006090a40109610c13010100000120609007018553109404208800b212809d8424410390101c6c02c84a02731192540e404a6034a6a128094006941425013b0849826020200000140c120000000429824000603816425013886082c84a027014505909404ec2126a80c80800000003144243cc2a9884a02000000000a1070029082982601c06550903901000001822410000000000c910a
  | 2 => 0x32a60908606dd2101640502c004c82807182165012500640b8090a0b1088164146495101011324c02c80a058180a058c14030031a0b2026160002816304c0c008082c42985e15844040a40beca020b10a817c45241630500e92c428a86a06405950180a40bae8140b202817456114930500e020d1aa42205879845250140b000000010820000000004244080000000608800000000000008849800a01c80802018164250103ccaa1220202731090180e4048c8140b182807d842441101012880d28a84a027610935402404
  | 3 => 0x2aa022a014817d92141630500c004c8a80718271588514c1403ec10a0b1088194861149435033b06090a42201d21845250140b6e9300b2028160006016424c132aca20203205800020180e3042e834a4a028160001816304c0f2ac220242205b64060590140beca120b082809d54040602902fb28690805206001854048430b001800b18260800000001204032ac218242201801190500e3048e8b00b182806852101630500c0c0502c80a0580000000c1102ce10a8690881806028164350313aca182052018001a5250130b
  | 4 => 0xec0820b080809d4624c101900e3a4c02c60a01a75944340640c8090a6a908817d5620c102900e88c028a84a025241a520c1403002120301c609496154840502e2aca98242201800980590130bce08284804808993045402900c00848a801182000d80590930442b08a49828060026515038c13b284880032027518542402404e2a0203014817452654440502fb28092803205f64c11500a4034eb086080c8060003816424c13aac418242201d74840590140b8e834a49828079d404d521102e026c908032058000205909304
  | 5 => 0xc2b0860814807d56110d211030000302c809859741a5250d40c2eb00848808091d0694530500f88a482c86a06078840590140be430a6080c80715624c121100f2ac420242205e70854340640c003086081c609480694930500f90a2a8860a01f51894340640c8e9080b182807c94040602902f3820a1220202721455110140b2c8b00b2028161542414019011b24282c80a05b55854048440be030a8480c8080046416304c0f92a2a8860a01f158830406403e428a0b202817956510d0290300084828071822741a514c1403
  | 6 => 0x429080b2028179c105090190112a60928032018000605909304eab00848808081d069454250130ac221a05206275843040a4034eb08a4982807013648402902d3ac221a42206760410590940420a120b080809c55254840502faac2a1a052065758051509404cab288480c809956510102902c0000000000069550d1500a40c0030aa62126085d6510900901388c4a1a05206000c405909304000b00b2126095d0181640502dbaca202422058001a53109304c0b008480c8081e6550d211033aac218242201b640a0590140b
  | 7 => 0xa4034a4a1a8180006945424c128ac229286a06574980590140beab10809088160002816404c2c008a80407182374580590140ba2034a2a1a8199c2150d029032880d28a80a05a75844048440b0000000014201c46250102902d0a4202c86a06711490590140be2b106081480600424d4008c138ac4202422058000000006100002120100c609d8214164350300020880071822150d0588440cae8b00b2028175d6114940502c00c62120318262588514c1403aeb08a4a1a8180042540314c11828a90a42201d2545520c1403
  | 8 => 0xec2020b108817012101621502faac2a0205205e558042440404e2a900b202817896210101902fb24202c42a065058051509404ea30a80814816c12151521100fb26090a42201800c145484303000800a00c60800600c5038c10004a80c07182760850588440b0f310a2a02817492154830500c00809aa42185801844240e304ae10a0b20281795620c121100dba0d28a80a05b65010588540b001800b21260800610c1300c11ba0d29280a05b051921006403e2b126080c8060062501210c2e8a0d28880a05801012148430b
  | 9 => 0x1824290860600650c1210c0fb2a428880a05f64c1250064030f300a2a128098561109009010008c880071821550915002404848800b082809d94040602902eba4282c80a05f54c10180a403e428aa221a818553045402900d824282c42201800d90590130b002120a00c608c12140602900fb28482a032020018c4240e30460a3242014807c9614c102900f0ac229260a01f644005841404eab0880908817956110d211030ba0d29260a018001a5150130b4aa1a4a00c8180045406038c1000c6212011827114150109404
  | 10 => 0xa480c0b202817d92101621502f8ac418242201a15954048440b002322a01c609d56150121502e8aa4a8880a05f65011500a40b0f1300b1828069d1641640502c00849a803182514060590140beca024200c817d9434840190303cc229260a018018051509304ce2026a9088160006941424c10008a92a07182000c4058c5304cab288680c8180065109008c11820d22a42201f650910002404e2b10a2a028161e6114943503312c421a03206575885150140b001820b212608591601630500f2aca21201202434840588540c
  | 11 => 0x212a2182608856150121102f2a8080c05205801944240e3048c9820b10a8075d0694930500fa8c298205201d240a0590140b003220b1826060030416214c0c000d28a6098180195424403042eb288080c8161e6214530500f12c418203201c6549058c1403000820b212609496214540502e32a282c60a01d141a510c1403a28140b202817d94048402902d824202c42a01a7544058c1403ae834a2a12809440694530500c004c02c6098180194424c13044eb08609088060056101210c2fb04282c42201f11893040a403
  | 12 => 0x3288480c6080010016424c1390c2a0203205a140a058c1403003008481c6080042402038c1000622806298221588514c14030000000000008954049401902fb08090a05205878580590140bcab2860814807d92101621500d0a0302c60a0180194424c5304a290aa2182806000694d424c10006282c849825201a5250140b00302a6212608000000000000bb08090a42205f51894040640ba4834a42028160045441100c13b2808aa05205a15894048440b4e834a2a02817d84048501902c006002807182001091500e304
  | 13 => 0x21a030146180061501018c2c00caa1a421860000035002204003088680c618000000201881000a2a8884982001953040a3030031260814606000001640482c00c428a80985801012140630b00292a41826060021416210c30006090805181801954040a30b001300b21a6180006915210c0c00caa1203182001012500630b00034a49826060016416404c2c00c2982051818001a3548430b00308a49826060061101028c2c000028062902001490590130b00132a22026160001816434c30000502c869860019442441304
  | 14 => 0x30a8480c6080062145304c0c00a282c869860001a5150d30c002880b2026160051544404c2c00c298242981801855210d30c00308868146180030454028c0c008a92a2018200195424023040032a809086160046495100c10008080c05185800580590130b000004a81c408000001630480c00c4a1a03186001954340630c003288080c6160005509018c1000a4a9080985800551500a303000008a90840600214d5210c2c00a282c84982001954040630b00308a4a1a6180030406028c0c00608aa05181801894040630b
  | 15 => 0x292a421a6180021515210c0c002c02c609818010d1540a30c0030a848046080030416210c0c00c2a1220182001012100630b00000848044080061109018c10008682c42986001495150130b000006001c4080052416434c30008c9aa42186000004048420b0030a868146180061548404c2c008690803186001954340a30c0021a4a80c6180026515100c1000ca9820318180099058c1303003106080c6060051544434c30000d22a20182000d90588530b00282a02126080051416304c0c00c229280985800850590130b
  | 16 => 0x2324200c6180026416104c10008092a03185801954048530b000828a8806080021016404c2c008488001182000854348430c002122a8046080010509100c1000c421a05186001894348430c003288690a61800610c1210c0c002c82c609818005542402304001b2420146160036515210c3000ca202429858000005909204000348a908618000011503881000ca21a05186000c12140a3030010a0b1826060060109008c1000a482c6098180145510c130300312868146180046440008c10004282c421818018151109304
  | 17 => 0x2322000c6080030495018c0c00a4a8a86986000000080e20400202420146160043494018c3000ca21a0318600000050062040021a420146180040455028c2c002a982051818018142402304003106081460600650c1028c0c000d12a20182000d90588530c0032a8690a6180065101210c2c0042a2a421860019542441304001080b10a60600624c1214c0c004202c86986001854340630c0012a4a00c6180026416404c2c008682c421860000030484203003286090a6060042416104c1000c4a0205185801854040a30b
  | 18 => 0x8a8804080061141424c10002aa02051858001a520c1303002820b2126080061549404c2c004aa0203185801944040a30b000000b1824080016016434c30004ca888698600144058c13030028aa0a126080021016214c30008c9080518600109054063040032a030146160042440018c10004202c6098180184304063030028a0b2026160040454028c2c002ca80849820001a5210130b002020b1086160015454008c10002002c209820018042406304000000000000600620c1210c0c008482c201820010d1500a30c
  | 19 => 0x1824280c6060010509018c1000a2a9080985800c1250063030010a0b21a6180005414018c1000c298203181801884340630c0012a4a00c6160040485028c2c008c90803181801885150d30c00034a4a1a618001550d028c30002a8a805186000954340630c00034a220261600610c1028c0c00c4a8a60981801844048430b0010a8680c618000008521080c0020a12011820001a510c1303002900b20261600000d4018810000000c071020009530406303000006a90841600650c1018c0c00c4a8a809858018142406304
  | 20 => 0x1080b10a6160062101028c2c0042a886098180099510c1303003108080c616000001403881000000800710200115214843030010aa41826060000109038810004c8a80518180148058c1303000aa2a0146160052544404c2c00ca9824298180000058c5204000002a0044080061548304c0c004282c421858018930406303000000b10a416006110d210c30002c92803181800001500e204000000000000c000014430481000c220203185801804244030400000429084160061109008c10000008207102000854340a30c
  | 21 => 0x8690841800000c101880c00000aa0110200000524c1203000006090a4060000085210830000010a05101800000000000b000000a80c408000001621480c000012a20102000001500a20c000004280c416000014440482c000021220902000005110d20c00000a22124080000040018810000021a0510600000510c1203000008090a416000009501882c000000c05106000003040a203000008690a418000014830480c00001aa42106000001540a20c000006201c4080000109018810004280c05181801884048430b
  | 22 => 0x80814416000001621080c000012a031060000042440204000004a80c4060000016434830000012803106000002140620c000002a8144060000016100810000008201102000005010920400000a29824060000016104810000029086906000002100620b00000000000180000115210830000021a03106000005150120b0000003014406000014840482c0000292869060000010440204000004280c4060000145424810000029280905800000180a20b00000a2a1a418000001621082c0000202031058000025006203
  | 23 => 0x10a2180000000210430000000020882000000000a10c0000000080208000000002840c000000005085800000000610c000000010a206000000040442c000000003081800000000610b00000428144160000000008410000000003082000000588420c000000001c2080000016214830000010803106000000008410b000004a00c416000008402880c00000a805101800002140a20c0000020004408000000021040c000008203102000001540a20b0000042014416000008401880c000028284902000001500a20b
  | 24 => 0x2122080000000434430000000060881800000008510b
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x100100c0200400
  | 4, 0 => 0x40000006004020001001012044100040f0380d008040300b02801024080080001c000180400405
  | 4, 1 => 0x1818044010101005c160080104015000040500600402014060300e038050140104c100080500401
  | 4, 2 => 0x1c200040007c1e0441d0181c0040006c010440503c0806801028000000104019038010080c04006
  | 4, 3 => 0x10010a8290a006000070100f09c2600802014010040200004000250142408c22000210100001416
  | 4, 4 => 0xc804034040000a0240c08c0f010010003103406004300c0010bc2e0180c0b4060a80d0b0000ac00
  | 4, 5 => 0x400084060440d0dc020d8350080608c0d044050081105801018040300503c000d0040cc0000010
  | 4, 6 => 0x4020841600421010250402204000010000001d0740000010004110080a0100003c060043900838
  | 4, 7 => 0x20050043c0183b008230180d00402010010180508c0f010020180208c11040060e8100183a00804
  | 4, 8 => 0x83a008010304208441100060fc020081d01805010040000f0883e01804008110201d010050403d
  | 4, 9 => 0x80400816008000000500401118071140603c4403c0410c1d0140008c0507c19004010000400423
  | 4, 10 => 0x1200500004018350083403c4701423004120dc2a0400d0001108c1e014010dc250000503c040000d
  | 4, 11 => 0x404
  | 5, 0 => 0x17c110145e1745c16c5a164580005715855150531245201402124510305013c4e1340c1304b12849
  | 5, 1 => 0x1b06b01c6a018191a44a12468030671980e018650000f19049178630140812462030370106103060
  | 5, 2 => 0x1d411000431f07b014081907a01479124781dc761cc75124741cc391c80c1c470018010306f1b86d
  | 5, 3 => 0x22873028892208701005014780dc86000852100203c0404483208812007f1184a1247e044011f404
  | 5, 4 => 0x264010f09803c491481125c960a04900895124000389424c9203c912408f2388d230800088b00801
  | 5, 5 => 0x1c00f0644929c0f0dca6294a428c482880e1e0a1190a01fc0027c9e0140f01c052749c1a80226c9a
  | 5, 6 => 0x2e4b82dc0415c0f2d8b52d0012cc492c8012c4b0124af16cae008ad1a4ac12437008ab2a8a92a000
  | 5, 7 => 0x1287431cc6314c41586930cc2304c02fc49004641e4110140e2f86012c492f4012f0492ecba01011
  | 5, 8 => 0x348d1014000e8b512402044d02f45b18c01004cf2e8ce00483014cd124cc2accb010ac12cca324c8
  | 5, 9 => 0x378ac12c9e374dc044db36898364051dc053604b35c190cc0203c9d3580f354d41c00a34c1903c04
  | 5, 10 => 0x1240f3a4e8010b20ecb139ce6064053940003c431244b390e3388e11e407124e037c2e11401010a0
  | 5, 11 => 0x3dcf612401064c13d4f43ccf212864014113c81130049044113c4f0004013bcee03c003b4ec3acea
  | 5, 12 => 0x400493fced3f806004062a411124fd12c70124643f0490dcec3ec493e80f044000089d3e4f80083c
  | 5, 13 => 0x18dd1a84142d0a2dc49124f41250932c01009050050841cf541802414f212d040140140d0212501
  | 5, 14 => 0x45c010785845848455011e405044064510d44ced124bf2f5124451043c49014c0020420850e4350c
  | 5, 15 => 0x4050050f4711a3b0061246946c1e1909d03c0f468050441101519118410e8f5451094601137048
  | 5, 16 => 0x48921480020440547c430011e010490140201d170e80104448005011251d11801124011141100510
  | 5, 17 => 0x1240f3e129010013c804018b7044f303d2804527079260090f3b1253cc00124494680f03c9949123
  | 5, 18 => 0x14411125330213247849030804c4594c0f93e0054bc4c45d2e4b40f044494b004130494aca60052a
  | 5, 19 => 0x128490313001c010153a4e40818cd04e00100449124494dd364d4fa0107a01002005341241101860
  | 5, 20 => 0x4c4e31254301142504015013f43411014044f8491d4011e0bd1d800164784f4464f049018054ec4c
  | 5, 21 => 0x44490040812449528491e0645241e5204d51d461e0050210a28d450140451078124800048107811
  | 5, 22 => 0x19049540dc168064880f1e14f538045354c28c1112c4926c491914b008b103c020448600875014eb
  | 5, 23 => 0x4400014f304411004000380512c043b0f855419021080ec01011540080054c023b0371240154951
  | 5, 24 => 0x1240f5704956d5a3e8493393056400044c712516560ec0440f1244952449038a300157315560186f
  | 5, 25 => 0xdcdf0043a12565124491244a590114200a0440535963589300096119005580c557c00578490155d
  | 5, 26 => 0x5a5680dc040040c00167044020201158c05014f3045660001e0140f578740080501048124f3190ce
  | 5, 27 => 0x5c16f1256e0454d004113b0645b4053ec4904401120f30656c44086004025ad6a0dc051244939801
  | 5, 28 => 0x1793340f4b00f2181105c005e00229977124f001019005765d4015d0f003c025cd721240400571
  | 5, 29 => 0x400600f3008040e97f12c491257e014494c17d0157c128005a44903c05120900140a5ec045e800
  | 5, 30 => 0x614ac03c19008490141103801014080e8016100160ca600982125810140107805124021244800536
  | 5, 31 => 0x140202891010860058b6218a1280225d83124d712c0462588005870200212587004111298601405
  | 5, 32 => 0x64590008050458f015276380703c3a000081a97063005124080198d6316d2b001124490081e01811
  | 5, 33 => 0x14cb078280646665805020024c04900180044ec65594014490001901593014f3648050446404404
  | 5, 34 => 0x440802049014001240f0b8040140f03c490180812c490e804014050204965c49124670118901811
  | 5, 35 => 0x1259f004de0e8496799d0048600049015556704900405008000000f0040666d9a3b8043704b66598
  | 5, 36 => 0x800680051244a004051259a01804028193b0490652f04405044494b00403cec28454044000cc00
  | 5, 37 => 0x11010f3
  | 6, 0 => 0x6c5766c0640654a1598a6bdae6b5146b1ab191aa299a9299a16a1a169da6695a3691a34c130689a1
  | 6, 1 => 0x3cd50705c06fc766f5be541bd6f0646edba6e50d6e0fa6dceb6d93f191b51284969cc76d1b3125b2
  | 6, 2 => 0x739cd731304c18a67dcb728bd725a36d5c871dc6401c5190fa201b97104a70cdc6fc64434947081e
  | 6, 3 => 0x7700512ddb769d9709d8045d7539d63b0643adbb079d56f9d474db9725d2745d06fc4a065cf079c6
  | 6, 4 => 0x79dca799e56d5e478c806eddb25165770f3124bd78819065e1725e0191b36998a77dde2f550371dd
  | 6, 5 => 0x7dc1e6f9f67d5f41d84b159f3725f27c44a541c4129f0251ef7b9ed125ec6d5eb701ea7a5e837049
  | 6, 6 => 0x129d11250d7fdb0124c774de17f97568dde0653f7f5b57f1df121cc7edfa7e5f8124eb7c574201ab
  | 6, 7 => 0x745e18320b815a282849825e93adac746086cdce81dc9401b381a058101980e023e8eb6d601801f5
  | 6, 8 => 0x7a00f70900124fa8504984d24849b86e1f183e11682106f411181a76c5a66d45683e0e79e0d1c849
  | 6, 9 => 0x6e5d1079a17e21e8741968df229a1c86c1986464191aa851ad8684a865e48621768616855be685c1
  | 6, 10 => 0x88c1e0453f888dc835bd6b1c312114885e6880f3079e175c1e77819065d6708dc87d0d3e9ff125d8
  | 6, 11 => 0x8a62881e27899a740064299d95944a3cdb975dc388130895cb89091529d1891c76da0d129a262950
  | 6, 12 => 0x7fc9474449785308c10d8be2e8b5bf76a2c8ac0e6f5508a90d689301921686880064493b1ea81616
  | 6, 13 => 0x190dc3adf5401e27e1768dd7412a1d120bd8d864886357881e15930786348cd3f8c84871631190dc
  | 6, 14 => 0x880ec79e3d8f1de745df8ee3a542395bc558163876891880197adfc79a05868646cc80825ff6fdbd
  | 6, 15 => 0x7849859e88bde61224584e4490d50908eb0457431e12906405d1de1923f68864200498c8558f900
  | 6, 16 => 0x92a4b7f5d378c0f065c2769bf6e0eb3b1bd929d38cc568a1a76ad9e9244a686482519e91e4606550
  | 6, 17 => 0x64fe1265078e2190213064fa67e4b2f64e859e972c1971e4f938a6935506ee201b24c730490650d
  | 6, 18 => 0x786584c01992217065da95c1995a3906655952187760794da790a529357476a266bca68625178cf3
  | 6, 19 => 0x9765c6d0f3870c77bd02299e2691b070e5b8d1b576a3281e5a2f5e391de11225981dd3709a10452f
  | 6, 20 => 0x29986065a03cda33fa479284a986601925f4fe16769146e9d097a32078bd681cb925a1120eb688dc
  | 6, 21 => 0x393088c1e7e8f34c1b08cddd6ae6571076965cf738f3992269004a98d658161698a58370bd6fc5f
  | 6, 22 => 0x708641226a73819891da72a699a21c859c399e667404a932418ac48244ec810a6680dc841a1975b4
  | 6, 23 => 0x75c645392f752429b8721c91488e6d2f66c731b0768bd3fa6b9041992864969ef710491c86481080
  | 6, 24 => 0x8704a6a9b379e676d21369de99c5af595e83ce7012894121a06d5de2f5c43ae6f17c64039be12464
  | 6, 25 => 0x72674784198a9cd6cdd0124643e849725bf88d50542737b049065c498a498604a12658372729adce
  | 6, 26 => 0x9e0bd12449125c7810644c0646b20475277401de065c06e213991bd9bc1e700499da117724073275
  | 6, 27 => 0x159b3014806b6396c81e9a5c070dd67796f65c19400641ca7a31dc01c8641da5578c1912e793e9aa
  | 6, 28 => 0x6bdac836779fdc929a2307a7e451c3190ec4bc1903d307ec1e9f67c12db66b5de4fe7631e7b74270
  | 6, 29 => 0x371ee7021693656159e615891a0480128fa4f849959a08d4647fc91a00646e50076dc9065b986419
  | 6, 30 => 0x8ce760653f7446499464779c979a04125a33cd744c1a1859d084d241928370848912829ec1e400ec
  | 6, 31 => 0x3ae5e6f5ee7b9746ada28e9a278491a159f4fc64015db0659e1c8487b1c97ba1ca021668a8420250
  | 6, 32 => 0x6b5a376a8a6f56f8612f8844a6a90da25e10784aa2049a1e8282080595e8299de6c12477a866fde1
  | 6, 33 => 0x435e1845ee158ec884563acbd78613741a768080015a9785c2121b84fe8a528c73e9da124199ccec
  | 6, 34 => 0x9704a4367f81124a3604a301e755ee9d28b7a57572c196e5d16b4a66793f93e0791de16a27e88618
  | 6, 35 => 0x1ca627e1b307a21874bd7840c70a1c12e04811b693a2e6e1da7684817c4b1ca086a9c32f68e3b01e
  | 6, 36 => 0xa453f124ec704564fc4a68690298dc8ca4b154640640c79a7c4fdcb1d9d11268f4c10d191de99419
  | 6, 37 => 0x7f5b5a5019191f80661d2f5a18f8198d4649fda65404a6e080a4e626b2008b856991ce769a7a490d
  | 6, 38 => 0x12419298648624a78cf384cfa92a26121f8128723cc7692dd604695245c4124807d9b57e8f381232
  | 6, 39 => 0x3b04a69d003b1a78b8487a4fa70c480668d778f394e9159608a5019066826d4fa04647a227f065b9
  | 6, 40 => 0x12216125b804464682364fcc7a59d1125b01265c201b39a0a60644862a3b128fa125be1204988464
  | 6, 41 => 0x7240506419736089023c6f279701ec12665724ec125b5064f3a464a12805400eb6d9741222493211
  | 6, 42 => 0x8e29b451f61284a7244a12849a68eb72645064192463ba650007a65a6019126979981929a6f3704a
  | 6, 43 => 0x1419120f3791f2192758bdb33f84b129d1370193ac19014118304a540f3a72267863c9b1f412480
  | 6, 44 => 0x1263ca757606449748eb1284a929e3128dc1204912449961b012e0344e3b079a91a9d17d84b781e1
  | 6, 45 => 0xa6811065ac708640441e9901906464a169f3b2659f01912448a784aa3c4918019079b30444812819
  | 6, 46 => 0xa8cec1204a12819064642001180411192a24bc49a85c412819078ec06694a8064064641298a3cc49
  | 6, 47 => 0x80120491281906448190767086403dff74c19015a40641e1241e
  | 7, 0 => 0xae2b5892b7adab5ad1ceab6b3a9eb2ab9ceac6b0abeaeab6ac06464aaeaa71ea96eaa8a9ea6a96a4
  | 7, 1 => 0xb05ceafea86da6397ec0afe6aafab11920ca9638af6ba891ce9a9ce98ebcaedb6aaebaae5ba6daa7
  | 7, 2 => 0xb22cdaa6a8b31f7b2ea8b06b971ebaacacab16a9b26adb2263b1ec6b16c4a9e6a6eac3b0aa6a0eab
  | 7, 3 => 0xb15ce7dd9790ec4b528fb4e63b3abeaf65fb4ad16da6aaf2d0aeaafb16aab2e87b3ec4b3a24a1dce
  | 7, 4 => 0xab1f7ae2d9ad6639aad8b5ed6a9a6a832c4b32c6ac68b62ac5a1ecaaded5892c073a2473a6ab226a
  | 7, 5 => 0xb7ec1aa2be83019b7aa2b76c197d8aafaaf97edcb26beb42bb6eac4ac2aab6eb0b6aadb1aad8e2c9
  | 7, 6 => 0x832dab060cb16ca832dfad2e0b2ac1b46a9b36d3b82b8afed0afea8a2eafaeaa4b1ad8afacbb16da
  | 7, 7 => 0xabedf066b2af5f762ad3a0eadb6aa2b2ec1b7edab0edab86d47c2b2a89c7ae5ceabe636284ab0ac7
  | 7, 8 => 0xa9abeb9abeb5ee5b1ee28e1f0066db192c2aa1b6832a8b6ee4b726ab1019b76dfb36bfb8ee2b56cc
  | 7, 9 => 0x6624aa1ceb8ebe7ddb6065baba66ab2283b1ea6aee8fa8abc066b7b7ee189197ba1f0b82e76dace
  | 7, 10 => 0xab6b2b91f7aa6a26ead9a3ecdb36b09aadfb82e3aba8362aad066e8b22c37c2b76d9f79aadfb92c8
  | 7, 11 => 0xbaae571ebab704ab0e0caae83a9aa2a99bab865fb4ee1b79f06dabbafedab26ba8e1c7ac20cb5019
  | 7, 12 => 0xafee3b860cae6c0b12acabebf7dec1aaaae832a7b06b16dab9a96bcac1f77c2ad73ad3b12adaa2bf
  | 7, 13 => 0x6ead1ad9ceac6dfb82d9b06a2831ba7de24a8ae0066ccacae19a819af819b12cbab2a8aeec9a89c7
  | 7, 14 => 0xb2c4a6daca62ac190ea9b36cbb2597b02d3b16a9b060ca3c19b9ebd71ed4aac4aabea2ab2e1892d7
  | 7, 15 => 0xb32cab6a5f8318a1284ab16a2a98196eacfbb58ab76bcbb6bab12acb366aab28fbb1f712ababaed2
  | 7, 16 => 0xb1adfab819832c7b2abbad1c7af2cbb46cbb06cdb58196eaad0658aafac8b6864aeac9b36c9bbeee
  | 7, 17 => 0x65bab7ea9ab18ab5019b2ea81298a65ebeafaafa898a62a63abeb26ea389aab1b4ec6a3ef073ab7
  | 7, 18 => 0x6e819afedc066ceb120caa2ebae6abb4ed3ac2cdb52adab6a27dec362a24aa1cebb2a7acac9066da
  | 7, 19 => 0x19064bc6c3afa38b0643b6aa9aedb697e837debbac6e6b9aa8b3e0caa2c1aadf762a24065ceb12c3
  | 7, 20 => 0x7dedfb92b3b16aab7df7b4ea2afaccb841973ab0832e0b35f7ae2bb066cc1298ab318a066dbab5ba
  | 7, 21 => 0x6464baeb0ac6f3ae86406597af18a065baa9ef2a998a0658ab71ce6eadfaeee0b518aaa6a2b15ba
  | 7, 22 => 0x62819192dab4ad1aad8aaf1f79aac9a0d8a
  | 8, 0 => 0xbf2febe6f5bc6f6beef1bd6f9bd6fdbf6fcbcaf1beef5be2fabd6f8bcaf9be2f1bcaf7bd2f6bd6f4
  | 8, 1 => 0x90efabeb00be702bc6fabcb01bf301bc6fb65ef1bb2f1c02febfaecbcaf190efbbfefdbeaf2bf2fa
  | 8, 2 => 0xbf702c0aecbeafdbe2f4bf2f7beaf8ae2f7c06f4bff0162af262af1bd2f5bb2f7be2f2b9acfbdef4
  | 8, 3 => 0xc0af5bfafb65ef6bd6f8bf301bf2f9bc6f2bfef6bd6f6c0ef9bb2f5bdd97bdef4beaf5bf6e6be6f9
  | 8, 4 => 0xbeefabeaf4bc6f2ae2f4bcae6bc6f2be2ffbcb00be98abeafcc0b00bb2f7bcafdbef02c0ef9bdaf2
  | 8, 5 => 0xbef03bf2f1bf997bf2f9bd2f2be2b8c06ecbef02c0ef7be6f1bd6f5bcaf9bb2fdbf2f5bdeffb9ae6
  | 9, 0 => 0x2b890e4365e43ae2cf65e4365eb890ecfae197b3d9765d9790ecf
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 5 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 6 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 8 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 9 => checkCutEntry dom_60 roots_60 5 s ws hint
  | 10 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 11 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 12 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 13 => checkCutEntry dom_28 roots_28 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 10 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 32 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_32 : ∀ i, 32 ≤ i → i < 48 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_48 : ∀ i, 48 ≤ i → i < 62 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 14 48 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 62 → Z 3 i = true := (range_split (range_split z3_0 z3_16) (range_split z3_32 z3_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 64 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_64 : ∀ i, 64 ≤ i → i < 80 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_80 : ∀ i, 80 ≤ i → i < 96 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 272 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_272 : ∀ i, 272 ≤ i → i < 288 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_288 : ∀ i, 288 ≤ i → i < 304 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_304 : ∀ i, 304 ≤ i → i < 320 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_320 : ∀ i, 320 ≤ i → i < 336 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_336 : ∀ i, 336 ≤ i → i < 352 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_352 : ∀ i, 352 ≤ i → i < 368 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_368 : ∀ i, 368 ≤ i → i < 384 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_384 : ∀ i, 384 ≤ i → i < 400 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_400 : ∀ i, 400 ≤ i → i < 416 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_416 : ∀ i, 416 ≤ i → i < 432 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_432 : ∀ i, 432 ≤ i → i < 448 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_448 : ∀ i, 448 ≤ i → i < 464 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_464 : ∀ i, 464 ≤ i → i < 480 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_480 : ∀ i, 480 ≤ i → i < 496 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_496 : ∀ i, 496 ≤ i → i < 512 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_512 : ∀ i, 512 ≤ i → i < 528 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_528 : ∀ i, 528 ≤ i → i < 544 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_544 : ∀ i, 544 ≤ i → i < 560 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_560 : ∀ i, 560 ≤ i → i < 576 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_576 : ∀ i, 576 ≤ i → i < 592 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_592 : ∀ i, 592 ≤ i → i < 608 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_608 : ∀ i, 608 ≤ i → i < 624 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_624 : ∀ i, 624 ≤ i → i < 640 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_640 : ∀ i, 640 ≤ i → i < 656 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_656 : ∀ i, 656 ≤ i → i < 672 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_672 : ∀ i, 672 ≤ i → i < 688 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_688 : ∀ i, 688 ≤ i → i < 704 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_704 : ∀ i, 704 ≤ i → i < 720 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_720 : ∀ i, 720 ≤ i → i < 736 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_736 : ∀ i, 736 ≤ i → i < 752 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_752 : ∀ i, 752 ≤ i → i < 768 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_768 : ∀ i, 768 ≤ i → i < 784 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_784 : ∀ i, 784 ≤ i → i < 800 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_800 : ∀ i, 800 ≤ i → i < 816 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_816 : ∀ i, 816 ≤ i → i < 832 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_832 : ∀ i, 832 ≤ i → i < 848 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_848 : ∀ i, 848 ≤ i → i < 864 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_864 : ∀ i, 864 ≤ i → i < 880 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_880 : ∀ i, 880 ≤ i → i < 896 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_896 : ∀ i, 896 ≤ i → i < 912 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_912 : ∀ i, 912 ≤ i → i < 928 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_928 : ∀ i, 928 ≤ i → i < 944 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_944 : ∀ i, 944 ≤ i → i < 960 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_960 : ∀ i, 960 ≤ i → i < 976 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_976 : ∀ i, 976 ≤ i → i < 992 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_992 : ∀ i, 992 ≤ i → i < 1008 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_1008 : ∀ i, 1008 ≤ i → i < 1017 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 1008 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 1017 → Z 4 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 z4_240)))) (range_split (range_split (range_split (range_split z4_256 z4_272) (range_split z4_288 z4_304)) (range_split (range_split z4_320 z4_336) (range_split z4_352 z4_368))) (range_split (range_split (range_split z4_384 z4_400) (range_split z4_416 z4_432)) (range_split (range_split z4_448 z4_464) (range_split z4_480 z4_496))))) (range_split (range_split (range_split (range_split (range_split z4_512 z4_528) (range_split z4_544 z4_560)) (range_split (range_split z4_576 z4_592) (range_split z4_608 z4_624))) (range_split (range_split (range_split z4_640 z4_656) (range_split z4_672 z4_688)) (range_split (range_split z4_704 z4_720) (range_split z4_736 z4_752)))) (range_split (range_split (range_split (range_split z4_768 z4_784) (range_split z4_800 z4_816)) (range_split (range_split z4_832 z4_848) (range_split z4_864 z4_880))) (range_split (range_split (range_split z4_896 z4_912) (range_split z4_928 z4_944)) (range_split (range_split z4_960 z4_976) (range_split z4_992 z4_1008))))))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 400 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_400 : ∀ i, 400 ≤ i → i < 416 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_416 : ∀ i, 416 ≤ i → i < 432 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_432 : ∀ i, 432 ≤ i → i < 448 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_448 : ∀ i, 448 ≤ i → i < 464 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_464 : ∀ i, 464 ≤ i → i < 480 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_480 : ∀ i, 480 ≤ i → i < 496 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_496 : ∀ i, 496 ≤ i → i < 512 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_512 : ∀ i, 512 ≤ i → i < 528 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_528 : ∀ i, 528 ≤ i → i < 544 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_544 : ∀ i, 544 ≤ i → i < 560 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_560 : ∀ i, 560 ≤ i → i < 576 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_576 : ∀ i, 576 ≤ i → i < 592 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_592 : ∀ i, 592 ≤ i → i < 608 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_608 : ∀ i, 608 ≤ i → i < 624 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_624 : ∀ i, 624 ≤ i → i < 640 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_640 : ∀ i, 640 ≤ i → i < 656 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_656 : ∀ i, 656 ≤ i → i < 672 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_672 : ∀ i, 672 ≤ i → i < 688 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_688 : ∀ i, 688 ≤ i → i < 704 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_704 : ∀ i, 704 ≤ i → i < 720 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_720 : ∀ i, 720 ≤ i → i < 736 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_736 : ∀ i, 736 ≤ i → i < 752 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_752 : ∀ i, 752 ≤ i → i < 768 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_768 : ∀ i, 768 ≤ i → i < 784 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_784 : ∀ i, 784 ≤ i → i < 800 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_800 : ∀ i, 800 ≤ i → i < 816 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_816 : ∀ i, 816 ≤ i → i < 832 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_832 : ∀ i, 832 ≤ i → i < 848 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1968 : ∀ i, 1968 ≤ i → i < 1970 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 1968 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1970 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split (range_split z5_240 z5_256) (range_split z5_272 z5_288)) (range_split (range_split z5_304 z5_320) (range_split z5_336 z5_352))) (range_split (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416)) (range_split (range_split z5_432 z5_448) (range_split z5_464 z5_480))))) (range_split (range_split (range_split (range_split z5_496 (range_split z5_512 z5_528)) (range_split (range_split z5_544 z5_560) (range_split z5_576 z5_592))) (range_split (range_split (range_split z5_608 z5_624) (range_split z5_640 z5_656)) (range_split (range_split z5_672 z5_688) (range_split z5_704 z5_720)))) (range_split (range_split (range_split (range_split z5_736 z5_752) (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))) (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912)) (range_split (range_split z5_928 z5_944) (range_split z5_960 z5_976)))))) (range_split (range_split (range_split (range_split (range_split z5_992 (range_split z5_1008 z5_1024)) (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 z5_1088))) (range_split (range_split (range_split z5_1104 z5_1120) (range_split z5_1136 z5_1152)) (range_split (range_split z5_1168 z5_1184) (range_split z5_1200 z5_1216)))) (range_split (range_split (range_split (range_split z5_1232 z5_1248) (range_split z5_1264 z5_1280)) (range_split (range_split z5_1296 z5_1312) (range_split z5_1328 z5_1344))) (range_split (range_split (range_split z5_1360 z5_1376) (range_split z5_1392 z5_1408)) (range_split (range_split z5_1424 z5_1440) (range_split z5_1456 z5_1472))))) (range_split (range_split (range_split (range_split z5_1488 (range_split z5_1504 z5_1520)) (range_split (range_split z5_1536 z5_1552) (range_split z5_1568 z5_1584))) (range_split (range_split (range_split z5_1600 z5_1616) (range_split z5_1632 z5_1648)) (range_split (range_split z5_1664 z5_1680) (range_split z5_1696 z5_1712)))) (range_split (range_split (range_split (range_split z5_1728 z5_1744) (range_split z5_1760 z5_1776)) (range_split (range_split z5_1792 z5_1808) (range_split z5_1824 z5_1840))) (range_split (range_split (range_split z5_1856 z5_1872) (range_split z5_1888 z5_1904)) (range_split (range_split z5_1920 z5_1936) (range_split z5_1952 z5_1968)))))))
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
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1165 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 1152 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1165 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480)) (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560)))))) (range_split (range_split (range_split (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)) (range_split (range_split z6_640 z6_656) (range_split z6_672 (range_split z6_688 z6_704)))) (range_split (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)) (range_split (range_split z6_784 z6_800) (range_split z6_816 (range_split z6_832 z6_848))))) (range_split (range_split (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)) (range_split (range_split z6_928 z6_944) (range_split z6_960 (range_split z6_976 z6_992)))) (range_split (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 (range_split z6_1056 z6_1072))) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 (range_split z6_1136 z6_1152)))))))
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
private theorem z7_320 : ∀ i, 320 ≤ i → i < 325 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 320 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 325 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320)))))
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
private theorem z8_48 : ∀ i, 48 ≤ i → i < 56 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 48 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 56 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 8 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (14757343380060020149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [2, 1]⟩, ⟨.or, [8, 10]⟩, ⟨.not, [6]⟩, ⟨.not, [11]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [9, 14]⟩, ⟨.or, [15, 13]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132792__k11_aux

theorem PEqualNP.Outside.V_meta_132792__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757343380060020149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757343380060020149 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132792__k11_aux.upper, PEqualNP.Outside.V_meta_132792__k11_aux.lower⟩
