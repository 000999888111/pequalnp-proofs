import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129259__k11_aux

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

def dom_13 : Nat := 0x3333
def goal_13 : Nat := 0xaff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0aff0
def roots_13 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0x3f003f003f003f003f003f003f003f003f003f003f003f003f003f003f003f0
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xfffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0fffff0f00000f0f0
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_28 : Nat := 0x11111111
def goal_28 : Nat := 0xf000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff00f000ff0
def roots_28 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xabf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0abf0
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xff00ff0aff0aff00ff00ff0aff0aff00ff00ff0aff0aff00ff00ff0aff0aff0
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xfffff0f0a0a0f0f0fffff0f0a0a0f0f0fffff0f0a0a0f0f0fffff0f0a0a0f0f0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff0ff00f000ff0ffff0ff00f000ff0ffff0ff00f000ff0ffff0ff00f000ff0
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xafa0aff0afa0aff0afa0aff0afa0aff0afa0aff0afa0aff0afa0aff0afa0aff0
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffff0ff0afa0aff0ffff0ff0afa0aff0ffff0ff0afa0aff0ffff0ff0afa0aff0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffff03f0aba0abf0ffff03f0aba0abf0ffff03f0aba0abf0ffff03f0aba0abf0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_13
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (1, 9), (12, 4), (12, 8), (12, 13)]
def r1sG : List Nat := [0, 0, 1, 1, 12, 12, 12]
def r2sG : List Nat := [4, 8, 5, 9, 4, 8, 13]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245880730628]
def xsM : List Nat := roots_13.map (· &&& dom_13)
def goalM : Nat := goal_13 &&& dom_13
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb9ef265f69373d643fc525303859c938
  | 4, 0 => 0xb9ef265f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x44462220c0f300c0c2200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x461a34d466883
  | 4, 0, 0 => 0x8c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 14 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x398c1fc3800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x19cc55aaac8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_13 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_13 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_13 == dom_13) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_13 goalM u ys) : RunD dom_13 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_13 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_13 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_13 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_13 roots_13 goal_13 5 := by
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

theorem low_13 : Lower dom_13 roots_13 goal_13 5 := S_13.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (2, 6), (12, 4), (14, 6), (10, 8), (12, 8)]
def r1sG : List Nat := [0, 0, 2, 12, 14, 10, 12]
def r2sG : List Nat := [4, 8, 6, 4, 6, 8, 8]
def mpG : Nat := 0x7f
def pool6G : List Nat := [15453527475204]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xe1357170
  | 3, 0 => 0xe6cf062d8773d62f61f8bd7622eb90ac1d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x22221416a2a505088880156a805450
  | 0, 1 => 0x4400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x148314731363154314334323
  | 4, 0, 0 => 0x1433
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x969fe58681fc78
  | 0, 1 => 0x30
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd788e9d287711d
  | 0, 1 => 0x0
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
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

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 4), (20, 4), (16, 48), (20, 52), (32, 36), (32, 48)]
def r1sG : List Nat := [0, 20, 16, 20, 32, 32]
def r2sG : List Nat := [4, 4, 48, 52, 36, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [22076467708932]
def xsM : List Nat := roots_52.map (· &&& dom_52)
def goalM : Nat := goal_52 &&& dom_52
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x62972e65
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4400440000000220000002200010001000100010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 53 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3038a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb1b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_52 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_52 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_52 goalM u ys) : RunD dom_52 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_52 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_52 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_52 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_52 roots_52 goal_52 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_52 goal_52 := by
    have h0 : isConstB dom_52 goal_52 = false := by decide +kernel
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

end S_52

theorem low_52 : Lower dom_52 roots_52 goal_52 4 := S_52.noCircuit

def isoMv_28 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_28 : Lower dom_28 roots_28 goal_28 5 :=
  lower_iso isoMv_28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 10, 11)] (by decide +kernel) (by decide +kernel) low_14

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (1, 9), (12, 4), (12, 8), (12, 13), (45, 13), (32, 36), (32, 40), (33, 37), (33, 41), (44, 36), (45, 37), (44, 40), (45, 41)]
def r1sG : List Nat := [0, 0, 1, 1, 12, 12, 12, 45, 32, 32, 33, 33, 44, 45, 44, 45]
def r2sG : List Nat := [4, 8, 5, 9, 4, 8, 13, 13, 36, 40, 37, 41, 36, 37, 40, 41]
def mpG : Nat := 0xffff
def pool6G : List Nat := [49672052016132]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 17
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x11182865
  | 3, 0 => 0xcefe3dc5418b15f62d15c40f17c2dd31
  | 4, 0 => 0xfa516518f482d151f26c1373acefbd139ff398f88ca51f5d8bd349dd8325b32f65758a115d45a58f564318464a869d454623bc333708a55a316bc0870dfdead90a4382de
  | 5, 0 => 0xda2fe0caa8aa46bba69388dd6d6501a26be951bd5044673d111e74520f07b6740d5ee7a6
  | 6, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000444430300000303cccc0000440333300001313cc000000cc0303000001010cc0000004c0303000003030
  | 0, 1 => 0x8000000080033330000003388880000888803300000033888000008883333000000008c8c00008c8d11100001111
  | 0, 2 => 0x202000002020ccc00000ccc30000000300044cc000044cf3220000332288000000880101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x202
  | 3, 0, 0 => 0x38cc65180c83018c023
  | 4, 0, 0 => 0x38c0d401c60350c1345022c450e26454811450d06450c104534cc470c0d450c0f4701ac450c0b450c09450d26438c084
  | 4, 0, 1 => 0x5568d4
  | 5, 0, 0 => 0xa1828d550c0d42814302100a1b4c8a90c0d5554606aa8606d940a182c8a181a65
  | 6, 0, 0 => 0x50c0d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 14
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff30f0ffff0fffff0f0f0f0f0f0f0f0
  | 0, 1 => 0xa080ff8fac8c0f0fa080ff80af8f5373
  | 0, 2 => 0xa080f0f0f0f05f7ffcfca0805070
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff33ca2aff22ff3bcaea3511ca2a35d5
  | 0, 1 => 0xc0ff15accc3515acccff00eeee5333
  | 0, 2 => 0x24c4ffff00c07737eeee88c81111
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 23 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 23 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 23 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 23 then wireAt i else 0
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
  | 3 => 1
  | 4 => 20
  | 5 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x4a0188a8
  | 4, 0 => 0xea773f6ae1d82146d506118bb55469d2a50db5e29f2fdf7d95b0734f90d2d75077194fdb72f31b1d6d99e3ad674102a35c81ec145b82771b4a8b2f3e410bc3103acbca93346b5c721b2bb57007dd3bd5
  | 5, 0 => 0x9877aea99660f0cb90d2d7508c23bb307fefc1c26f5bcf9557d9322047453ff32b4b11831ab71f56
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100021000a1000610000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0xc091885c323051
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_13 roots_13 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_45 == dom_45) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_45 goalM u ys) : RunD dom_45 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_45 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_45 goal_45 := by
    have h0 : isConstB dom_45 goal_45 = false := by decide +kernel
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

end S_45

theorem low_45 : Lower dom_45 roots_45 goal_45 7 := S_45.noCircuit

theorem low_53 : Lower dom_53 roots_53 goal_53 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22002200220022, 20, 21)] (by decide +kernel) (by decide +kernel) low_52

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (12, 4), (20, 4), (12, 8), (16, 24), (16, 48), (20, 52), (28, 24), (28, 60), (32, 36), (32, 40), (32, 48), (44, 36), (44, 40), (44, 60)]
def r1sG : List Nat := [0, 0, 12, 20, 12, 16, 16, 20, 28, 28, 32, 32, 32, 44, 44, 44]
def r2sG : List Nat := [4, 8, 4, 4, 8, 24, 48, 52, 24, 60, 36, 40, 48, 36, 40, 60]
def mpG : Nat := 0xffff
def pool6G : List Nat := [30907054687236]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 7
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf79b86d7e895150399859e157b30a6022e5b6ebd0c31dcc0007a74cf
  | 5, 0 => 0xd3febf1ace11fda890cbf55b8a6aa157872987d569d022d71b2067e019c518d4099c5c18
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8800880088008c4444444000044460202020202020200001111000011118888888800000004444404044444042200220022002201010000010100000
  | 0, 1 => 0x11111100111111008880888088808884440440044404402222000022220000101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x691543184439a5439874357446154432104
  | 5, 0, 0 => 0x391843c915539150539154503154439b155329155039574391585
  | 6, 0, 0 => 0x39154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1cebfc17e39cfc17fc00e3fce3140388
  | 0, 1 => 0xe3fce39ce39c03e81c63
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x34cdfedfa68d6c1ffec0b7edcb328280
  | 0, 1 => 0xdbf2efbfcbb293e05972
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
  | 3 => 1
  | 4 => 13
  | 5 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x3a0016c5
  | 4, 0 => 0xdcd60f90d77fb34dce5726d3bd80ab068edf29518890cd1977ba514c729331ec6e8c76584a652f613bbb95d431466e0b2ae51a07
  | 5, 0 => 0xf07aa1cdefd9b35ed0aeebb5789b6152729331ec67c4e5854a69f4f64211f51b27253feb1edfd11c164ec41e037515a8020372d9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3080000000040004200008510000000000020040000142013480200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 29 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x67feb5c651
  | 5, 0 => 0x36db6dbcf6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_60 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_60 goalM u ys) : RunD dom_60 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_60 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_60 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_60 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_60 roots_60 goal_60 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_60 goal_60 := by
    have h0 : isConstB dom_60 goal_60 = false := by decide +kernel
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

end S_60

theorem low_60 : Lower dom_60 roots_60 goal_60 7 := S_60.noCircuit

def isoMv_29 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 4), (0, 8), (1, 5), (1, 9), (12, 4), (20, 4), (12, 8), (12, 13), (45, 13), (16, 24), (16, 48), (17, 21), (17, 25), (17, 49), (20, 21), (20, 52), (28, 24), (28, 29), (28, 60), (32, 36), (32, 40), (32, 48), (33, 37), (33, 41), (33, 49), (44, 36), (45, 37), (44, 40), (45, 41), (44, 60), (45, 61)]
def r1sG : List Nat := [0, 0, 1, 1, 12, 20, 12, 12, 45, 16, 16, 17, 17, 17, 20, 20, 28, 28, 28, 32, 32, 32, 33, 33, 33, 44, 45, 44, 45, 44, 45]
def r2sG : List Nat := [4, 8, 5, 9, 4, 4, 8, 13, 13, 24, 48, 21, 25, 49, 21, 52, 24, 29, 60, 36, 40, 48, 37, 41, 49, 36, 37, 40, 41, 60, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [49672052016132]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 17
  | 5 => 526
  | 6 => 1105
  | 7 => 317
  | 8 => 24
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc6e8a923c2808ec7ba775814b333feaca3d1bd568a038d9b7873d2f6394d181438ee675c1eceb8ee1e7008361d283ac61aa2f22915a82b920b781e41041d2be800249303
  | 5, 0 => 0x1ff961601f5275fa1ef032771ec1c8651e6317ad1d51a38c1d15279d1d1229431cad4e2b1c7bfd231c43610d1b3464fa1b10ba1a1b05dd861abe75541aa4cc6c1a1614b719d528231966ee49194914c417fae1661722b54215edf67f1583c6a8144b22e51435a1ab1385ce5212c74be6123c07f6118af650108a790210644eb910478cfc0f5770040eee279f0ea6bc8d0e8b3ea40d7e9eb00c8fa0860c28cba60b781e410b6d64cd0b6b2db80a568cdd08ee361408a98a1d085b54580851f2ef07bc632d063b29e006376bb70632a4c4058cef10045a5b0b026f7ea3022bf0250210cdeb01c08ed4015338f000c9007b00bc6bd10084d391005dbb190039b35f
  | 5, 1 => 0x3f2af2df3f1f9ea13f1089023f0dd6843d4154ba3d3293423c75fd303bf225193b2a3fdb3964ac3e3905fb8638ad374c37e40ed8378f0efe35ed420e3592857935395fea34daaf32348b2b9e348541d033e81707338660693195561730b133913095b5a8303056ee2fe1c2162fab27c02fa311e12ed5ee352e5e9ca52e3f74b62dc5e5602cdca8902cc6edfd2cbb93172c3785552b4854fe2ab2e7702a72482f2a43bdb52a1e3041297e133b29705b192946ea6128b75f1527db8189278c3c58272d8ba0271e088526faf6db25f8fa5c25f67d672592a2a32533f1eb2525d7bc247dd8a224044c9123e113af238262f721e6119421e2c53d2196d45d21932ea8
  | 5, 2 => 0x6196324961598d1d5fc138ab5f100a4a5e9c13515e69beb25e3438cf5de96f355da56bf65d9278d25d7f94155c62d2695c5fcb065c5b1e0c5bca80265b099bb259458e3c58aaf370576e2c47547e99d353caf4c453b8fa87530d56d652aea61e52a9175252a34b38510eb0825047e23c4fbbcedd4fada2e44f9d38044ed165014e7181654e61a3284e12d0ad4de8788a4dd9b9464d3f87884d2f182e4cc4e09d4cb72b864a2fe36a4983f840495fa1cd48e94d284894dff847aab6a5478315934761850046aff19a4596b9f9439d24af425b2b24422de770422c88e240e4bb7240cc3f6940860aba406d8eb1404631313fda34fd3fb6bc293fab61433f47def9
  | 5, 3 => 0x846c4448844a20dc843a85db842d6c2b837e62007fc1f2ee7f5986a37f5294eb7f3c85187f0745647e6649257dda35c67dbeb7dd7d6e3eeb7bf48a4a7bc19f8b7b20b95f7b0d10077a7b4f7c7a3545dd791c9a8478fd6a92788610b677f8d34977d5638677555eab773861d476f668a376a6b9957656c44275ae9b33755dfee373768150735964f571c0595f7161a8a771533d3d70735c7e6f9b27286f69eb456f45860d6e9b1f1e6e2e8bff6da453506cc800da6ca5480b6c6950226aa6462b6a84008269cbdf97694ad9f7690002da68e97a8e68c5cfae6833a5786805d9b7676c936e673d5be866fe2a58660540cb65698cf064dd799163f0956b62843902
  | 5, 4 => 0xa396aa24a3334de6a31302f4a302de3da1800a58a14e56f5a096035ca000b04b9fc974689fa258349f9630589f8d0eac9f1495ce9eadf2309db7f1b39d115e1f9cc124609c867a959c7bb46e9c6273a89bfa67369bbdd6ea9b9d8e1e9b1483989af49d1c99bd7a689996f70198303c639808dc7d9758e59f96b9bf28963d42f295b4f9cb955fcc3995404f6493e3bdb49349c027926466759234fda69219a69a921170dd9101caeb903b63f18ec84c0f8dbdac1e8cd4b4358cc59e968cb709ec8ca618888c8a9a9f8c48a0d68ae7a8d689a64314899ea38a896a89b3880fb7cf87e1305b87551cfc86b3c94c865aff1086514eea854d8dba8509817a84d6343b
  | 5, 5 => 0xbbcc83efbbc46e2abaf47489ba97fd7bba7d166eba1e65b6b91a42b3b8d075a6b897fbe6b7d7d97cb78a09c4b73a03efb6ed44d1b6e7999db6db5337b6ac9347b68e9419b68bcfa3b5d80ba6b300f83bb2928f25b2849dcbb20a464eb206665fb1f3e612b1e14d14b195355ab10e8c60b0afdba8b0787784b067f8ccb04018bbb0094814afec6425afe0a241af680e38af29307daeea3562ae638d51ae1c139dadc00e47ad615d8fad5a87d0acf9d54eac9eb3a8ac316c4dab5f239daac649f8a9920330a81d8c3ca7f99e61a7e7ff04a7435f8ba7267bc1a72082e6a6faa3d0a6b6bb10a604f096a4d7ddb6a4921fcfa46a63daa451d856a425bc41a404fb87
  | 5, 6 => 0xd64ae315d5c4cd63d5789ba6d56d8842d538ba04d50a3290d468dee0d42380d9d3f0ec94d3923bdcd302a34ed2444bccd22eaa32d1ff3670d1bc72e2d10cb2d1d0ae0219cff2a703cfe6a035cfda5d4bcd7507e8cd07aa7fcc87c227cc60ff23cba47410cb004294cadd3e13ca5ed4f0c9993847c983b998c976b51fc956a147c8b0959fc7ceb114c74e7defc6de3e1dc668e7a4c560e0fbc4ed7768c3d5e0bcc3ba62d3c3b5db57c313a4aac2af5c30c2af3925c24e8381c1e21f57c1dad902c1ad0428c14e5370c14882fec050e8d2c0447618bffd5d69bfc9891cbed30e2fbe9e2913be3f785bbdf5ce27bded6671bdb61824bdaabd3ebca17749bc5034b2
  | 5, 7 => 0xf95602b0f93c6fb4f88e3a1bf860d1abf79f254cf73d8485f6cc1d38f65e5891f5906a24f53284caf4e20f28f3dc434df2e9b784f2740083f1e4d44ff1ba111bf0f1f966f0b747b8efbfb55aef9a736aef6bfc28ef6104a2ef5e556bef18e3f6eefd37abeec8a4dfee636ac4ee4b18f0ed9736cced65d124eca6ea30ec84a487eae81369ead9f04deace04a4ea067dbce9af1405e93dffede6ee1197e6de1d96e5d86c21e46ed4bce4049cc6e3c558b8e374beeee36c8f67e289ee08e1f6122ce1a61641dfea133adea6c9f7de5bc211ddf07985dd549095dd14c5cddc7d61a3dc691aaddbfbfe8bdb8a9258db463241da6c1f80d99138a6d8ab31c2d75b58a8
  | 5, 8 => 0xff005faafdc14ee9fda179b9fd58e29efd099110fd07c91afc7e41c9fc7bf381fc35e9e2fc18a2e5fbaa8c39fa95bf21f9d6078bf9b839f9
  | 6, 0 => 0xe3b84b60de725430d8d17020d74921e0d2e664a0d14f4620cfe2d5a0cf98e2d0ced94a60c9c6afb0c7219fb0c20c48d0bec9c250ba7686e0b726a110b6b2db80b0a0d470ad0dd9c0ab8cfff0a81c4440a7df9e80a105bd40a0f7d8309c5cbdb09a30c00099fbfb7098448750964813309445b48090723fd088f5b20083c7b0507fd437207fc8dd807dfadf107ddca4d07cc997207a9f3cf079e92ba06e00d0c06a33364067a38a3064ac4e10607b0b9055117fa0547f87504f2674204a5c7f403fc830603a4773203706fa7034013370321c9ce02ddf20202b1d46002723e8301c169240171deaa015338f00141b99c01132df200c6600f00988d36007ae5d9
  | 6, 1 => 0x1b9a05171b3dfcbd1afd350b1af280801ae0fae11ad5203c1a3237dc18f451c718a5625d188e2c5417bb591517ab75b716de645816c0ba0f16a25f60165250f916164c01160193e3157fd61215068971145aaf3b1452e45c1435a1ab1402bb0c13e2e65e13a1637e138f51e213563d92133ac6d5131e458e130f100a12f84f0812be50b112b473af127ca36a12782e18126f517a123c5269123c07f61210a0c211f0900b11ec1f3611b0819811600bd710c8f014108a79021082ca661064af33106286b0104cab730f962cb10f70c5ed0f47d8700f4114950f377bf90f31fd0e0ef484be0eea1ddc0ee927b80ed4e4720eb7adf10eb501360e9a356e0e4944db
  | 6, 2 => 0x28960ff828885e3d27fc4ade27f2ddde27b149e82762a8a4275299302692c3d4260e1191260acbc026059f8c25ac5da425974e29256c3388251e33bb2513636d250d82d0244e871c2442449f23e1b79223b78a9923adcaa3237c4b5123023de522d0d7132296a761223fc9f021e2c53d21d771f321d6144021b2e97f216d3f01214d9a3f21487540206b8f0f202bee99202571912011469a200cde571ffe542a1ffce2b51fc707d01fa4cc831f8087921f3093441f0c50991eff1a811ec510e71e81441f1e32bf511e13f64e1dfddfd01dfd05b01dfb0b3b1dfaa2761dd0329a1dcbb9561d80e3f81d6ca59f1d01a1981c8402f71c0cf2311bde04401bbbdcf2
  | 6, 3 => 0x3a1af7bb39d87d8139beef61398aadc93944aea6393df5b338f9eecb38ede8d638d45f0e388f381e3868c92037b2e47537ad0469379238a136bdccf4369dbcfb36503de63608b439358d480d356a1d2e353f972e353984d534db400534da4fad34abd181340aea5333a51c4a3380696e32e5fbbc322c4a9131ed082a31bde17b31a4710f31430c2d3100ae8d30ead96730cc863230b6f8ce2ff844772fb3e8632f6e49b52f5b2bd52f349eed2f2c94922ee5e0202ee22acb2ed5ee352eb3c6e72e491b2d2dea6a752d8e20c52d75a4bc2d299f7e2d23623c2c2385d22b6f3fe42a39bccf2a087c4c29dbf89529d4cf5d295090ee2908269628f8cef128e9dd2d
  | 6, 4 => 0x4919a62248f39a7248e3e2ba48cc845748c248d2488532024837c43a4830846647c95b2447a8465e479f329a473d6492473552604712da574700022045ed84f045c4f61445b0c4e945ab9a4845a50b4d459f59df44afdd2a449839e443e2c35c43b26b004367db604335da1043094b2d42fdf04742dc702f42da25c942c236e441f4aa52417d63344106101c4102c68840bda86c40803a2b40745a17405811df40218973401583394008330240003edd3fb6bc293fab61433f78dcf43f559bb83f4a542c3f135e693ed9bc033ec988593e1d58843df4d4423de7e0a73d68c0e33c3acca63c1827e33befd8773bd7cf943bac76e23b3cd6063b1ae6b83a580f0a
  | 6, 5 => 0x5971662d590234f558e0758158b01ea558a3843d588dd3105880155f5834445f57eed491579023d9575bb6cd57395e0956d6f5fc56c8c1ec56c0ea7256b43e5356848cfb565f28395648566955f8799c55f1909955ddadd45592dfe15553781c54b0ac2c54a056785444efd15441a5c0542f4e375414431953eb0fd253b59261535d0b26534194a0530d56d653007f7f52eb35f452bf7f6b52aea61e526dc4f1504427884ef1b1134ecc219f4ec847354ebe8c6e4e61a3284e46392d4e23a7bc4e0c57614ce89eff4c9490604beac60e4bb825e74b4cc2f04afca5f14aee12384aedb5bd4abdd9484a9ddf6a4a31c5e94a30969649b4329d496c1a9d495217e2
  | 6, 6 => 0x66b68a8e6685bbcb664341e8661d4de5661590b566096fec65d9e4296594a4ae6555c318653e34866513c23164d6165864cfd2c7647fab516475cfa363fe7eae63ee085b63cb61956312faee62f8a4c862e0403b627a29e5627165bc625eabfc61b7d0a061b2cb5a6186961a6127e56260fb85df606f1443605b5d7f604de7885fad04265fa5a59f5f8585315f44b4c85f3e9b105ec2022a5eb096645eaacf295e8ab9875e808d765e69beb25e2e70655dfca2905df502ea5df47a175d95c95f5d8d0f645d2604d55c4dfbef5bcfe9955b76b8005b6d6ba35b32308d5ab5e4ae5aac00e45a569ccd5a51808f5a33ed0059fdf30259f7ec1559eaa948598e4854
  | 6, 7 => 0x74c1d5d974b91d2274506ab4744bcd4e737ff050735964f5734b8e1372b9042d72ac35d072a604c0729535bd728ff02d7279d0b37236850571c74ca771c4878a71bd864471ba4c0571aaa56a7196cd2671803946716ca02d714bf4b270eeb79570e894f570643e85704f6a7b7036e9786ff9d9486fc4add06f8c34cf6f368d816ebd57ef6e0a7dd26df992576dc4f0fa6d8441756d7f24286cec40806c53edee6c3659b36c2fff5d6c2f9d496c1a9ff86bfe72e66bd6a0e86bb21b446b8e3c296b5a594769fdb3846970f286695f393b68f8421068f24e6e68ef806568afc54b682c651267e79b9367651b5567510db2674945356706f06a66dda59a66c7d284
  | 6, 8 => 0x8340c70b831f32c2831b47fa82c2cb1b82bd0fd682bc97c581b541e48171e0ae8161187f815e7021815ac80a812b12af810267c780dd4dfd809b1150809a5b558016a2b1801619aa7fc0c51f7f8a064b7f5585d07eda77787ec5bc0a7e8bd46d7e6c0e627e53dab57dab303e7ca047737c68dc7b7c25cbec7ba8d0147b49e7f67a6869d77a09b91f79f9cd9e79f099be79dc567879d44c5679bc1d3b79a4238d797da5c079600a997942f6bc790159e178e0a8197843c5ea7835d85077b98c71779422d477910e297789e4f17727fea077080f757705a68276a6b995764b69a2761fc9887611015075e1f3c475b1607275669c00755459277517cdda74d7e0ad
  | 6, 9 => 0x9158140991240e5190f7ab0390eecba490bdacac90ae60da90778a13906ead75906afa54904f427f90160847900ffcbd9005c1389003ac318fafdd938effd2e18efd4baa8efa32328ee127168e72be008e640b2e8e4c076e8e296fab8e2168928dc5061a8dbd48968d9f164c8d30fd568d00c4668cff69c08cc364c88cbd805b8c7e9ded8c74b1078c5a27c58bf7d2038ba063bc8b1dd6778b14505d8a047f3289aa97d489a5ce7a8971c60c896a89b3893215f2893213ee891ac6ba88993fae88369e43880ed97e880d249e87c17e8787b9bfce87a267fb8743b743873dc3a1861b729a85fbe9d38562be0d856219fd852721da8400f28f8384a20283461fd7
  | 6, 10 => 0xa16aa7f5a0b59513a0336356a022da85a01cb7e5a0149a539ffe83d59fd5389a9fa5e7b89f8187fd9f7f1ebb9f777c8e9f7687e29f6d49a49f5651309e9d4b659e6aeb0a9e4941f59e2eba729e0c3a529dba36d29db7f1b39d3ea0c29d3508ff9d115e1f9cfb53bc9cc46ce29cbfe4629c81ae189c29fde39bcb15519b8d38f09b771d799b49b8c99b2e88389a69739a98f5940998f1dc7b98d62e1798a2cb51988113159852f4fe97f58e079758eedd9721303196fc4b2a95fefcd795d2248b957373d394fb764f94cb9cfb943cf66e942d68f79407a22d93904339938a29819360afdc92e61e9592b70abb925a0b3691eeb64291ae4cd5918eaddd9162a2e3
  | 6, 11 => 0xaf459a58af3fe534af2f2b9eaf1ec7faaeea3562ae56697bae2c6efcadf13280ade56b06addbcc24ad76e9bdad6ae5bbad4ae950acfc1c58acd19f27ac17f8c1abbace4eabb50ed8aba98fabab5e5382ab4c8047ab4adef3ab478e66ab0ed9fbaa9acde6aa2d8235aa031183a9cf9bb0a9c70c8ba9a98d54a9931483a9192247a7641195a7267bc1a71ed7c0a6b74a89a6b46a5fa6821376a65cf9aca65899d1a5f239d9a5e01288a5c2d779a5a15095a510cc61a44567b9a430b761a3e6b599a3e36942a3de63dea3d6b845a3b38d84a3ad8f30a396aa24a381103ca2aa506da265c1c0a246fd57a23af9efa22c929ea21c8bd3a1c958ada194f8f5a1840059
  | 6, 12 => 0xc0942f47c0866f22bf5fbafebf4917c6bf333747bf2ffbe6bf010a46bea7cfa0be9b85fcbe500da3be04800fbdf15cebbdb61824bdb31a36bd4d40a0bd2ad0debce7aa24bc522414bbad0b68bb3ee657bad50313b9e4b2ddb9d8ae23b938f644b890e0b3b87d7526b86636deb8322ffbb82815c5b7d4bed7b7c9650db79c0266b7766034b76ac133b73d51aeb7141afcb6ce9e51b69fb3f2b6476d72b641033ab625f5bbb5f5843eb5e8bb0cb576a120b44f99e1b4233395b418b767b415d9aab3dc70a8b38ca408b3544462b3015292b2e377a2b2e279b5b2c8d7c5b2b79cd3b23cc466b225c437b20a464eb0b27892b063fa5dafff3aceafce7e45af589e78
  | 6, 13 => 0xcccca186ccb68affccb62dd4cc3269eecc2f5768cc2ccca1cc150ba6cbb65aeecbb4d6a2cba47410cb79af71cb5e20d3cb024ba3cacd285ccac15be0ca62ab28ca064381c9ab5aaac95a0973c9294ec4c9113a5fc878f768c83d3a6ec825ff6bc812f186c7fe73d1c7f40393c7de89b6c742d0f7c6651da3c60e3780c5e4cb44c5c78d20c5b30f05c5af86c8c58b717ac52b8e1fc4ff5e1bc4bd2509c467b958c463bc0bc43709a2c323a93ec306b421c2cce36ec2be4c71c2a48ecec29795dfc280de30c26e32b6c240d00fc2222d78c200e2e2c1e21f57c1bbb059c18bff01c12b96e4c12042a6c108a728c0f33c6ac0e51fdac0dedeb0c0ca2c5ec09a51e7
  | 6, 14 => 0xdafc49ffdac4cc40da9d9947da80b964da305e43da06df54d9d71069d9cf4590d95d0798d8ddae40d8c965f1d7e23895d79951a4d772c0fcd6bfe655d6718569d66eecf0d662773fd5cb98c9d5b63666d59691a4d53c801ad50f01e6d4ebd9f9d4e91e8dd4db892cd4d01ba6d4a21bb1d4716aeed424980ad420c70bd40bf047d3c21653d3bea8c5d39884abd3979c4fd3667cc4d2f8a0bad2ba175ad292ba91d27a48e3d26c8d5bd2614eddd25c3106d2372aebd210eaf4d1bc72e2d1b6856dd19e029ad1737a2fd119816dd10cb2d1d0f5c5e5d0ccc5a4d0c8a784d0ae0219d045f5a7cfec73a6cf6a5778cf3140fdce85c049ce4f0824cd3f1bdfccfd49f6
  | 6, 15 => 0xee22ba00ed65d124ed35e97cecf1f586ecf05579ecb2f57feca0fdf6ec65e227ebd59835eb38d342eb014306eaf8e615eada228ae9f2de2be9a93a26e9531d87e90cd113e857be31e7c503a3e7b125aae79548b3e76c8e69e76652ebe6fc8342e6de1d96e6d02556e6a6f20fe68991cbe671749ee602c141e5eeac60e5984232e5134bd5e5112b25e4e0e440e4a185cde494df46e408cbe7e335c3d3e2ecdce2e2c7b8bfe2c0c6f8e25b306be2179a92e1f8d6bde19cca3be144bfe1e0c208e0e09cb756e044f46fe00f20cadff9a956dfe643b7df89049bdf2a53e3dec49936de63766edde28673ddca0a6add32d492dc691aaddbab3428db463241db34c799
  | 6, 16 => 0xfb3fd64cfb0d333efae14c1efab131ecfaa058effa9942b8fa86b4bbfa598f90fa0c502bf9803cccf96fe3e2f91d377bf8de110df84fe37af84c0da7f8386f5cf7f92999f7bb7936f7674005f75ea2e8f700b5dcf6b07b91f64c7153f62dadc8f5ab74e9f55a08faf54c3218f5360c22f4ba6223f4ad4080f4acd9d5f3e866bef3cdea7ef3c52b8ff39773b7f385af17f37294b3f353b522f34b7220f332c9ebf326fe5ff31da1acf2ed90e4f2d73ca8f24535a7f23a5ff6f1a53aa1f1263432f0f2a8acf0ec06c6f0ebcd70f0c8bfc5f09db285f0896f3ff02abe87eff00f83efd1a167efb699f9ef8adb71ef8a74c8ef7fc82def18e3f6eec8a4dfee69f427
  | 6, 17 => 0xffdad9cbff5a2405ff598dd9ff47816cff34dafdff0d5be7fe6ea56efe2dab6bfde075a5fd54e1cbfd0db40cfc8b3068fbfe21f9fbe44e57fba64814fb8586e0fb7e49c5
  | 7, 0 => 0x3b68b60b399ca66b393df5b33848117737f6284337bbfe18358d480d34e41ba734dae907343d686b3426683c32e1b836327939dc31a0703c30ead9673004e6ab2ff1d6852f1459e42efcc05d2e5426bc2dbb72532d6c78762d299f7e2c9b71eb2c694f432a26680829989ac227770a2126460bbe25974e29253422e624a032fc243b9df42306141d228918452100a2811c9766421bde04401af280801a81b71a1a1fb86a1794ea17174486b616da2179152d7348145aaf3b136346e812af04df126e845a121598db120450361201c27a103f816c0ea8706b0e75550c0e1515b80dc70b680d4a772e0d14f46204dd395404c36f2003b5e5e9018aaa5000006513
  | 7, 1 => 0x6e66862c6e0a7dd26dd63c3a6d3977476cdac68f6762bf3a6711cf2a6685bbcb66096fec640080c563a4a6ba61c1332d6070cf115f3e9b105e540abd5de2eadb5d356b9e5b4d5b5459e2dc9a58d37f4e57bfc064559928b055835f945499cd67546d3160545cd50b524699ac50e66cfc4fee7b674e2ffb6d4c06e7864b29f2c94afc36454a9ddf6a491f9f7048ce277c48512ba447bcca59479898e7470ee362470002204637ada7460e446945ab9a48449839e444417414441a245643fbf3be43e2c35c43bc545e438ca306437d8b7f43008fa742e5c3df42ca8537429af5ec42871327418d44024149bbcb40bda86c401f7a963fb6bc293ddc935b3d0c9a15
  | 7, 2 => 0x9c94cf369b84d4069b697f0a9a8ed05998cb39c298c15e149852f4fe9816f00698031e829744333996f744c996dcb8859696e22a96035f1193f13410938a29819360afdc9204ffa79132a11390b5a53b8f59f5068e9d0f008e72be008dae27558d170dcb8c7e9ded8b84ec7a8b14505d8a3d1f0a89de6e5288bbe233887adca888369e43868dd36a8610d792857113ac848fb5f98415637783cdf057827b89de81a5147181357f02807908ce802e4f707fae091b7f3f611b7dffc10e7d1812c87d0dd7437c14e9957b80e0d17acc46037a391361790fa3127853c260782e51cd775dd8ee76ccbbd776ade48575a9f64d744bcd4e7445d9ac71b9153070235e05
  | 7, 3 => 0xd56a5321d5012384d46e68f6d410a580d3798aa9d21d3d83cff11273cfee29d9cd718b83ccee59c2cc9e836fcc3269eecb6cbea2cafecd51c99fd69fc7ac3e4dc7a5af52c628a439c610db75c2be4c71c274fe1cc208d707c17980f9c14af831c0ca2c5ebf6964e8bdb61824bc5ef589bc58b30fb9ada86eb8be70f9b76ac133b70e598cb5810d73b4e69fc1b3ce3ca8b2b79cd3b0b46aecaf7648c1af2a4383aeea3562ad8e852dac092051abdc9c9aabd57362ab5134f3aaf972f6a9fceee3a975d895a6e0c42ea6821376a5e25b97a5b82e9ea53a4606a4d17b18a44567b9a3491945a2201e7da16452a8a081e824a07719289ffda9b59e1bd5bf9dbc80f7
  | 7, 4 => 0xff18b6cdfc3f9204fbf13dc3fbdcfa7dfb7e49c5fb439ac1faf24518fa367c55fa1ea177f908b37af7e1bbdaf71871dff6b9c127f68c5e80f64c7153f62dadc8f5fffff6f59ed49ff4e5e058f4a6a8c5f3d1f12df3ab496ff354f555f34c98b7f2500e80f1fa7d4df1120e1af0bdfbf4ee30414eee1b43fdebd8eed4eb41a4efe8865fd0e81063c6e7146636e68852d7e6804f56e4f948cde3a73dc6e335c3d3e2cd9f8ae1f4d5eae1c2782ee02f146adff5a6efdff51e1cdf966d64de4e9ff4dd7e052cdd32d492dbdb81addb720a32db02d8fadaa42842da547b24d95c5ad2d7f91da1d7e23895d6b15031d614e71ed5b63666
  | 8, 0 => 0xe8865fd0e3c1d732e335c3d3e054aec2cc9e836fc7ac3e4dc57e2f84c50133acc2be4c71b9bca21db479dde1938a2981788d0285782e51cd76e6845d6888f6dc653667d859e2dc9a390efd9130ead9672f8f293226460bbe1acbddc71944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc0c000c03333030033330300cc0ccc0ccc0ccc0e222222222222222cccccccc8888888b333333300000000cccc0000cccc0003003300330033003
  | 0, 1 => 0xcccc0000cccc0c0f300330033003300c0c0c0c00c0c0c0c00033330000333300000000ccccccce0202020202020200cc00cc00cc00cc2220222022202220
  | 0, 2 => 0xc0ccc0cf3003300003300330c0c0c0c0c0c0c0c033003300330033888c888c888c888f232323223232323888888888c8c8c8d111111111111111
  | 0, 3 => 0x40404043333333303030303cccc0000c0c0000333300003333300040404040404040411111100111111000c000c000c000c03030303030303030
  | 0, 4 => 0xcccccccc88888080000333300003232cccccccc88888c8f333333300000303cccccccc80808083333333330303030c0c0c0c000000003333030033330000
  | 0, 5 => 0x88888080888880833303330222022208c808c808c808c823232323232323238888880088888803333330000000000ccc0ccc0ccc0ccc3000300030003000
  | 0, 6 => 0xcccc0000ccc000003030303000000008888888880808083033303300000000cc00cc0000000000000000000330033cccc0000cccccc03333303000000000
  | 0, 7 => 0xcccccccc8880888111110101111101000000000ccccc8c800033330000303000000000ccccc0c22222202222222020000000044444400300030033333333
  | 0, 8 => 0xcccc0000c8c80003333333333303330c0c0c0c0c000c002323230023232300c0c08080c0c080800030003000300034440444044404442222233322222333
  | 0, 9 => 0x44444444444440433233323332333238c008c008c008c00000000022222222cccc8c8c000000023222322232223228c8c8c8c8c888c8b322332223222322
  | 0, 10 => 0xc0c0c000c0c0c0033333333232323230000cccc000000ce222223222222232808880888088808b333333300000333cccccccc888888cf333333300000033
  | 0, 11 => 0xcccccccc0000040632323332323233388888888888088800003033000030330000cccc0000ccc2222223322222233cccc000000c00003332333222222222
  | 0, 12 => 0xcccc888800000002020232320202323cccccccc40404042322232222222222000000008c8c8c8e2332233222222220c0c0c0c0c000c00333033303330333
  | 0, 13 => 0xcccccccc8c888c8b033000030330000cccccccc888888033330000333301010000000044444447300330030003000cccc000088cc0002323230323232303
  | 0, 14 => 0xcccc00c0cccc0003333303022222020cccccc0088888801111111110101010cccccccccccc000000000003333330088888c8c88888c8e323232223232322
  | 0, 15 => 0xc0c0ccc0c0c0ccf030303020202020c8c8c8c88888888b33303033333030344444440444444433333333000011118c8c80808c8c8080302030203020302
  | 1, 0 => 0xcc8ccc8c8c8c8c8f333333333003300cccccccc00004040303030323232323cccccccc888c888f333333311111010cccccccc00cc00cc033003300000000
  | 1, 1 => 0xccc0ccc000000003333330033333300cc000c00cc000c0232323230000000088888888888888cf233323322222222c888c8888888888b333333000000000
  | 1, 2 => 0x88888800000000033332222ccccc00000000003333323200000000808080cc808080cc0000000333333308c8c8c8c8888888b333333300000030
  | 1, 3 => 0xcccccccc00000046222222222222323cccccc0c000000033333333010101018888888888888081111100011111000c0ccc0ccc0ccc0cc030003000300030
  | 1, 4 => 0x808080808c8c8c8c3030202030302020000000088888080000000033333322cccc000040400000000000003030303cc40cc40cc40cc41000100010001000
  | 1, 5 => 0xcccccccc0000000f333333300300030cccccc8800000002222222322222223cccc000000cc00022222222222322234040400040404000000000033333000
  | 1, 6 => 0x8080800080808000303030003030300cccc0000cccc000f33333331111110000000000444440433233323222222228888800088888002222222222222200
  | 1, 7 => 0x44444444444444022222220222222200000000044404442023202320232023c0ccc0cc8088808b322332222222222c080c080c080c083303330300000000
  | 1, 8 => 0xcc00cc000c000c02223222323232323808080c0808080c332233223322332288c888c88888888b3333333111011104444444444404441011101110111011
  | 1, 9 => 0x4040404011001100110011cccccc88cccccc8b300220033002200c8c8c8c8c8c8c8c800011110000111188cc88cc88cc88cf333333320222022
  | 1, 10 => 0xc000c0101010101010101cc00cc00cc0ccc0c000000000030003ccccc0c0ccccc0c33333333333330300c0c4c4c0c0c4c4f333333330003000
  | 1, 11 => 0xccccccc0ccccccc3030003030300030ccc0ccc0cc00cc03333323233333232cccc8888cccc888b333333333333300cccccccccc008803333320033333200
  | 1, 12 => 0xcccccccccc88cc8800000300000003000000000c0c0c0c0000003300000033cccc00c0cccc00c3300300033003000ccccccccc8c8c8cb333000033330033
  | 1, 13 => 0xcccccccccccc0c0f330333030303030c8c8c888c8c8c88b333333300030003cc00cc00cc008803000300000000000cccccccccccc888b333232333332323
  | 1, 14 => 0xcc00c000cc00c3333003333330033ccc8ccc8ccc8ccc8000000033003300000000000ccc0ccc033003300300030c0c0c0c000c000c0000001100000011
  | 1, 15 => 0xccc08880ccc08880300030000000000c888c888c888c888000033300000333ccccc000ccccc00000010100000101088c888c888c888cb300330032003200
  | 2, 0 => 0xc8c8c800c8c8c8033333020333330200000000000440047301330133013301cc0ccc0c0c0c0c0e222222222332233ccccccc8ccccccc8000030300000303
  | 2, 1 => 0xcccccc0ccccccc0f333333333333322ccccccccccccccc3333333322332233c800c800c800c800003000300330033c0c0c4c4c0c0c4c7030303030203020
  | 2, 2 => 0xc0ccc0ccc0c0c0c0000000000000303cc00cc00ccc0ccc33333333303020200c0c0c0c0ccc0ccc03300220033002200c800c800c800cb333333332223222
  | 2, 3 => 0xccccccccccccc003333333330203020000004040000040733322223300220000c000c000000003333303033333000cccccccccc0ccc0c000000033303330
  | 2, 4 => 0xcc00cc44cc00cc47232323232223222c8c8c8c8c800c803333333330303000cc0ccc0ccc00cc033303320333033200004000400040004000000030003000
  | 2, 5 => 0x80c080c080c080c30303030303330330000000000004444000000300000003c0c0c080c0c0c083333303033003000ccccc888ccccc88b333000333330003
  | 2, 6 => 0xcccccc00ccccc000003000303030303cc00cc0ccc00cc0f030303030302020cccc4040cccc4043030303033303330c0c0c0ccc0c0c0cc000000000000033
  | 2, 7 => 0xc0c0c0c0c0c0c003333010133330101cccc8888c0c08083333333333333232ccccccccc800c803333333333003000ccccccccccc8cccb330323033303230
  | 2, 8 => 0x40004000400043333330030303000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x83408144010040013400838240d4008381a1140100400104078381a04401010120c400810120b401000080c400800080b401004000a4018080209401004000840100400044038180a0440180802004
  | 4, 0, 1 => 0x85808154
  | 5, 0, 0 => 0x12890020e0c288c3c01070614440f0708408a0210038081550100430140fa8783a0e02055404050206418a1c07060080b500814081905a838301b0602d404010706034a0200814141950103810150628041c160c0114020e0405416a010c01028175
  | 5, 0, 1 => 0x83868040aa80466040a8c940431070102aa3000838302c5038041c18162804302f0a02d4042e0706018a23010042a145000080200022008020e16855404010c0b028a010c0ac280b515004522802289c04010c0514040e0c0104ca0607060080b5
  | 5, 0, 2 => 0x1004303e0a28081c18080f14020e0c0107aa02070102a3c500838300a1da808020e1d055404010706072a010c0107014500838301a05a808020e0c04d404370706010a1e008106c145010041c1808a8c002180505140602008a450a020c0d4280c5
  | 5, 0, 3 => 0x1074300a0a280802480705540602238382aa020c0b0280c500860581405a8c0020e0c0f94041d0706058a46008cc8a045010041c440aa808020e218b1404011404084a0e05054180b5010041c410aa8086e0e0c029404010706080a3f01038300c5
  | 5, 0, 4 => 0x838301305a944a0010706140401070609ea02009389a15500008020404a0081c18088314020e0c04416a020086c2a145008a4500b26292c020e1605540602148a018a03008a4500b518838081505a808020e25055404010706092a1e0083858365
  | 5, 0, 5 => 0x10040a4a0ca8081c180216d454010706058a2a00838305a50116430040a2808025807055402160c01064a02008a4ae2b50111c1c040aa95804010c0514040e0c010aaa02008383054501004a6150a280c0e01070614a4010706008a0207060260c5
  | 5, 0, 6 => 0x103894150628041c4a0a82d4040107054c6a01070600817501004c4150a2878020e02185444010708422a300083820155038041c100aa8080204301094be010706008a2a0086014145010041c182f280452280202d40401071742aa02070102a5c5
  | 5, 0, 7 => 0x11b808150a28083a0e080554da02008382aa02030102a14501808d80e0c28081c15061ad41c180215416a46009a84204501808d2180a2808522804031402291402016a0200838306853380408150a2808020e0c1994ca020706018a0200838c8155
  | 5, 0, 8 => 0x3838300406299c020e160554600107060e2a0107060147250100430710a281c0c0e02055452280203016a02148a0140c5010402a1406280452280502d402100a85016a560f0041c365010041c700aa808020e0c0b14040107060b4a6f038041c155
  | 5, 0, 9 => 0x10601014062808020e0c0f9402180405016a023b0041c155010181c2c0aa808ea01070554040e0c0303ea020e83830085010045013212890020e0c04149601070102aa0200860e8145000042c18022008d80e0c0114e623008382aa010705416635
  | 5, 0, 10 => 0x3d0041c040aa80c04011495d4040107060f2a021b838305d5118081c150628080229141054040e0c0b018a0107060580b50180468180a28041c182d02d454011495c08a500083830105280041c040aa808020e161e1404770c01028a2a0083820155
  | 5, 0, 11 => 0x41808020e0c28041c181f02d504020083830a2200838422c5408040815402958040107061444010703408a020084c2a145188383004392808020e298554040114810fea02009f82a14501004527d1428c0f80e020554040107060f6a020e83830745
  | 5, 0, 12 => 0x43004662c0aaa14020e0c0114ca01070603ea02008a4000450c028280c05a80802182085140401071882aa03010181c1550103830351e2808020e42055404180205078a0e0c0b0180b50103c1c180828081e0e02055404012c0a450a02008a4506b5
  | 5, 0, 13 => 0x1038dc040aa8080c0e020554ac020706018a5600838300b51a06008140629bc040107055462180205016a0200a2830145010041c890aaa20020e02055404011495c10a02008142019501038361506280c04470c0514020e0d85416a0200a1c1c155
  | 5, 0, 14 => 0x12391a040aa80802350a8514547c070102aa01072102a0b511808022914280802580c051404011785428a02238600814507838081505a958020e4605540401170382aa011495c080b5010041c1838a808020e0c22d404011495c14a02008ac2a145
  | 5, 0, 15 => 0x10041c1849a8041c040a8ed4461e008382aa01070600892501004520404a81d1c010c011404010c24428a020083834155010180a040caa40020e0c011460010c04028a30008102a1450380408150a2918028f140114041802050b8a30008385e155
  | 5, 1, 0 => 0x180041c2c0aa81c020e160554041d0205428a020c050186b54a8041c040aa8041c183882d404011605428a0e08054180b5010dc1c180828086e0e0205552801070102aa1e0e8383004503038081505a8fc04010705540406070282aa0107060203b5
  | 5, 1, 1 => 0x7060100c05a9cc46010c05144801070605ea0207838301150180802994c280c040114109404010704c2aa02008a4501b50083830724ba8081c183a03140401070442aa01070102a965010741c182ea8083a18080514da020086028a020e8386a155
  | 5, 1, 2 => 0x10b02a140628a80218080514028a1a06028a0116054280b51500408150a2808020e0c279404760086028a020e83858155011d402180a2a74020e020554069c0083830a5000838302b5010041c9b0aa89002180205145401070ac2aa0200838309a5
  | 5, 1, 3 => 0x180802150a28041c110a82d4020e0c0ed4aa0301004526051180830140628940401070614ca02008382aa010706008a450128c1c180da83c1c210228940401071242aa0200a8430a054f8041c18022808020e0c111404011401084a020083830415
  | 5, 1, 4 => 0x10041c1854a95804010a85140401270609aa02008a01042544004522802280802180d8514020e0c03408a7a00860081450181c020e0aa92c020e0c0b14ce01148a008a0200854284c5008383004542808020e0c29d40401070b14ca02071f82a0c5
  | 5, 1, 5 => 0x838304105a8041c040a9c940401148b850a02008a01442501ab802180a280802040a85155a01070102aa020083830ac5010a4501006280452280802d404ab0205428a0207060143c5010041c18552940020e0c16950c010b06008a2a0083858155
  | 5, 1, 6 => 0x18042a1405a808020e0c18d406023706028a0207838303550103c30040a28041c040a85d40e01070102aa020303894155012640898062abc020e0c011402990226016a0214010840c5008a0084205a8041c18081c94040e0c10418a0207060085c5
  | 5, 1, 7 => 0x1004300002280802b20705544e02008382aa51010041c185010603614062804301b0a02d404010405428a020e838301b5010041cb10aa808020e0a87d402150a02c98a0207060940c5018082a14062808020e580554020e0c12816a0200838d0155
  | 5, 1, 8 => 0x10a4086006280452043002d4de070083830a03120041c1855a008020e0c28086e29140114020e1785416a020083830b3501060a61406280430530a02d47e02008a450a070081408195010041c2c0aa808020e2d0554020e1585416a880086008145
  | 5, 1, 9 => 0x338041c181628041c040a8e1404011495d6ea023e03808b6501940020e0c281c1c040a831404011706028a300083814155038041c0a0aa8081c182e831404010700008a025a83830045010386a15062a54022914011402040a85016a020083830705
  | 5, 1, 10 => 0x838581505a80cf401070614020e0c0bc76a0203038302c5010041cb916280802180d05140401000a008a02008387c155120041c180228041c2108a8940401148a026a0300ae01c155010040a2c0ca8041c180598d460010c0bc28a02008a4fc285
  | 5, 1, 11 => 0x1004300404a86020140602d40437070606aa0200838f215502054280c05a8086e1802051528010c01028a6e0c010280b5010282a1406280414150a02d47e020086028a020e838141550100574150a280430040a0ed4a0010706008a02070b02a0c5
  | 5, 1, 12 => 0x12ac1c040aa80802180985140401070617aa303e038300450100430110a2890020e0c0294480107060e2a010c010289652b008020e0aa80468040a851406020783830a7a00838300450107430350a2808020e0c2f1404015d86028a950086008145
  | 5, 1, 13 => 0x10040a9902280802000210946001148a008a03010181c185008840814512808020e0c2114ca025183830a02078383004501004ae042128a802181585141c2c0a83016a03010040a19501ab8020e0c2940020e0c029404011495c20a2a0083814155
  | 5, 1, 14 => 0x10041cc00aa81c020e250554ac020705418a020e8383011501004fa150a2958020e0a82d40401070617ea020081408195010041cbe0aa8081c180d831454010706034a6501004301450100494150a2808020e04055404014383830a86008cc302c5
  | 5, 1, 15 => 0x2b0041c184628083a29140114040f0706014a010706056725008381a04512808021861851400010703408802008a4502c5010042a1435a80830040a155584020083830a020083830c150103830530629bc04010706140406070402aa020c1f8280c5
  | 5, 2, 0 => 0x190020086028a07470040815500860081439280802910a85150c01638102aa030103830265010041c186328a8f80e0c0114020e0c21016aad0086008145010041c740aa808020e0c31541e0e0c01016a0200b109a155
  | 6, 0, 0 => 0x398080218080518041d07060500463980802040a8518040114838fa186018091c01148618040107060584d6110081c18020f180401021802a146018080205070618040e35060080c600008020e0c069404010c1140814600838d4180202d8040107060502c611004302102051804010732408156
  | 6, 0, 1 => 0x103830046703183c0200838300a6110041c210205180001070282a0b55700802180205180401070b02a1960083830046702d804cd00b30300460732c30040602d8000200ae81c155000041c18020ed4ce010706008ca60106050040a0318020e0c10c080b60086050040a02d8048e00838301a6
  | 6, 0, 2 => 0x100430100a261804012c0a41c18669008020e0c029804010706008d160100408150a2618000e0c040180b501005880e0c0b18040107060361560f0081c18020318040102838201560003808150602d4040114838306b60f0041c180202d9a003010041c18601808020e0c33d80002070282a0c5
  | 6, 0, 3 => 0xb1030040a02d8040114838305d601038300a0a03184401071a84204600838300a0a02d8040102838300460100452180805180401070cc5815601075880e0c011804d3008385e1560100452040a85180401070b02a366010041c1802351804d300838306b643078020e0c011800020086058145
  | 6, 0, 4 => 0x10041c180235d804010c010284260103830046b031804cd0086008146408081c1802031804d300860201460083830046b02d8040102054280b601005aa0e0c01199aad0083830046408041c180202d81c1802050180b6000083a0e0c0d5404d3008102a1460131030040a031800020e86008145
  | 6, 0, 5 => 0x1238f80e0c011804010c01028326698c0020e0c0418ac03010041c18601038302c020318e602008385815600008020e0c0454020e0c0b0080b6698c0020e0205590c020086020146011f0020e0c02990c02008102a146000041c180225940003010045228501360020e0c0118441e0083830046
  | 6, 0, 6 => 0x137c020e020558048e00838307e60134c020e02289804010c3780814668008020e0c0118040114860ae04600008020e0c04d404016e83808156010041c180233d9b89400838300460136c020e0c0b18540107060500466d008020e0c0299b2020083830046010041c1808a898f80107060080b6
  | 6, 0, 7 => 0x1004520e2b811804011483858156230041c1810811806020083830286010041c1815b91804e300838300460100452e20c0118480200838300460123802290c0219c203010041c1566d80430040a02d804e000838300461100802180805184402008386a1560137c020e0c04184402008102a146
  | 6, 0, 8 => 0x7480c040107055804e80083858156010041c040a98580401070b02a0b67380c0401070558002a0086008145000041c21022894040102838500462b008020e0c011804d30083858156010040a040a865804010706008e66338041c180205591c2a00838302b60000802291401140401070102ae56
  | 6, 0, 9 => 0x470a802180205180401072e408156010141c180203190c0200838581560123802290c029804017706008146008141c180202d8040107234081561180802290706180401073b43004676008020e0c0118060200839d6186012380229140118a0020083830046010041cea020558040102838300a6
  | 6, 0, 10 => 0x83830100a82d88c0147838300460100430f1020519c202008380815600008020e3e8554040607060081566fa20020e0c011804015c03808156010041c280805580065010041c18511809a60107061800020083894155010041c18023c180602008382a19677808020e0205591c0114860080b6
  | 6, 0, 11 => 0x3d008020e0c011844020e83830106110083a0e020558040107060588c6680081c1802031804470732c30046680041c180202d8000200860284c5000080229140215a00200838300a6000081c183f0314021802050163260000c04010c0514040e0c0402a0c611008020e1605590c0247004300a6
  | 6, 0, 12 => 0x18081c18140318060107060500b60000802291402940002008402a145010041c040a865804010706008f360100430040a3c9848d3008383004601808020e0c11580401658102a14600008020e0a9ad5d202008380815673808020e0205580401071f430146010041c9902055806024700430146
  | 6, 0, 13 => 0x8020e4885548c02008383010601004520502055800020086008145668a8020e0c01188c02008380815639808020e0c06d804d33b0041c18618838300405bd1800025586008145000085228020314040107060286b6008383028059318040107060b4e460000452280202d4020e0205416e56
  | 6, 0, 14 => 0x10049c0e0c0b18040107060e2046010041c182281180602008a41c156470041c18021c98060200839f0186010040a18021098040107060ae2b601238020e0c0d5800070083830045010041c18023dd804f6008380815601005ea0e0205580401070606aa26000041c18021c9404010c01028a26
  | 6, 0, 15 => 0x10043057020518000200838301f501004302c0a851800010c050164c501808020e0c1098020e0c0a0080b601004520e0c06d8000301060280c5010041ccb160558000300860280b5018099a0107061804010c3e40814601809a601070558060262038300c6010041c043005580401140102a196
  | 6, 1, 0 => 0x1100c0401070559b8300083830046010041c0a0a86580401070102a986010041c18023f1804fb008383010643008020e0c06d804fb008380815601238020e0c2c195c020083830046010041c18023e9804dc008600814601808020e0c0c9804d300838301b60000802180405150c03010041c156
  | 6, 1, 1 => 0x470041c181582d854010706008e46010041c2c0a8518040107060fc15601004520e020558040e02054320c60008c04010705550c0119860081560083808150c82d80401070102afe66d99c020e0205583c02008102a14600008020e0c0b14000200838305a5010041cfd02055804010706020986
  | 6, 1, 2 => 0x11808020e0c05184402698041c2f643008020e0205590202008102a146110041c211401180002070606a0c5010041c1802109800010c010280b5013a0020e020558041d0706008a26180041ce20c0118048e00838302c601238020e0c16980602008619214611008020e0c06d804017f83830046
  | 6, 1, 3 => 0x1808020e0c3918020e19860083260103830450203180401160102a1460100430040a3298020e0c114080b611009a601070d584801070600900611009a60102051902024700430046430041c330205580401070608a0a64700430040a02d8001e0083808365010041c18020c98048e0086014146
  | 6, 1, 4 => 0x1004302802109804dc00838860460706050040602d80401070620404633804520e0c0118040e0c0a0140c6010041c040aad98020e0c0a0140b601004520e0405580401148605010611008020e0205580401148a00815601404020e0c0118047c008102a14639808020e050558040107061bc046
  | 6, 1, 5 => 0x1808020e0c415804018203830046000081c181603140602008399615601006060e02055804d30083972046000041c181602d40401148381415600088022102051404014c860089860f008020e160558040107060104260137c0229140118000200838303e5110081e0e0c011910011483830046
  | 6, 1, 6 => 0x698041c180802d805060083830046010041c18051099a601070102a0b600008300a0a0315880e0c010180b600004300a0a02d40401070a0084260134c020e050558042907060200c6000083a0e0c0294022907060200b60000802ba0c05140429070102a0c60180802180a85180229070102a0b6
  | 6, 1, 7 => 0x8020e0d85550c02070102a0c6010041d070c011804010706014326430041c040a82d8040107061e2046011f0020e160558ca0200838301b6010383004210318020e0c010840b643008020e050558001802050180b5230086e0e0c01180401028102a14601004522e0706199a0107060080b6
  | 6, 1, 8 => 0x698c0020e0c0bd80401070605e15611008020e05055804012703830046150041c182b811804f6008a43004601808020e0a851806020083830a26010041c18024298040e0c010183260134c021817851804010742430046010041c18158558020e0c0101632601808020e0c42190c0207060200c6
  | 6, 1, 9 => 0x10041c181a8559a63000860081462321802330c011a180301004301460100430040a851804010706036146010041c18024158040114860086060137c020e0c0ad8440207060200c600158040107061404010742c0815600004681802051404010733008156110081c040a83184401070102a0b6
  | 6, 1, 10 => 0x1018020e02055804df008600814601808020e0c15d80602008102a1460143c020e020558600107060081568700c04010706180e01070600815601005ba1802051804df00838302f60106192040a0318021864810280b686808020e0c011804010706008f2643009ec010c011804010706021006
  | 6, 1, 11 => 0x100452180226180401070102a1467080c04010c051804010706014e46698041c18020ed804010706008a267da54020e0c011804010283858156013ec02290c01180401070621004601238020e0805587e02008a41c18601809b8010706180401108102a1461100802181a85180002008a4ae045
  | 6, 1, 12 => 0x180802990c051804010c010291260100430040a39588c02008a450046018780401070558060200839c4186338041ccc0c011804010c010291168800c0401070618040107060087f60083830047202d8048e008a4ae046470a8020e0c0299be300083830046010dc520e0c01180401071f430286
  | 6, 1, 13 => 0x10041c040abd18040107060581568a008020e0c011a1c020083830046010041c18310518ac1e010041c156010041c18141ad804010706036a067480c04010c0518040107060091360019c020e0205540401071a808156010041c187c81180401071282a1967380c04010c051804017a8a450046
  | 6, 1, 14 => 0x1004520e0c04d806020083830ca60103996040a8319c2020086008146338041c180205180002009f4301450083996040a82d804010c0282a146010741c18020558e602008a450046010041c43020558040114838307e60100450040a851804018a838300464300452330c011804d33e03830046
  | 6, 1, 15 => 0x10041c180246180001070402a0b501238020e0c2f983c02008380815688008020e0c011800020303808155010041c21160558048e008383008601808f8010705580401070102ace60106008150a031804018b860081460134c020e0c1f98021802054280b6010041c1802459806020083858156
  | 6, 2, 0 => 0x69008020e0c0418000200860286b574808021802051806020083830c9669008020e020559ce02008600814600008020e0c1c54ac020083858156110083a0e0c0d5804fb008a45004601809ec010c051844020e860081460f0041c040a8d98040107060581b6000081c100a83143c020083830106
  | 6, 2, 1 => 0x103830100a0318020e0c040280b6010041c18022999020200838081560103808150a031804d300838309b68c808020e0c0118440200838301160083808150a02d8040e0c01018a260100588040a8518020e0c01016a260123802040a865804017ac2c30046010041c0a0a851804010706014a26
  | 6, 2, 2 => 0x10041c182b8299b4020083830106018080205070559b40200838081560100430041b05188c020083830356010041c28160558047c00838301062300802180205190c02008a45004600008020e0c1d15a001070604204600860081405b9580401148a0080b60134c0229140118ce010706086046
  | 6, 2, 3 => 0x708083a0e0c01180602008a4301466e0041c180202d804db008102a146000081c18040314031507060080b600838081505bd18051a008383004601038302c0a8318020e0c15c080b603808020e0c01180602008602898600838302c0a82d80401070b09a15601005ea1802051854010706008156
  | 6, 2, 4 => 0x1808020e0c0558040162038581564300c04010c051804010c010291b600838300405c6183c02070102a0c60f0041c040a82d8020e71060080b601004530b0c01183c020083814156110041c21022898060269804301466f8a8020e0c01188c02009a83004611808020e0c0a184402008a450046
  | 6, 2, 5 => 0x100430040a2618048e008a40815601004520e0c0bd8047c0706009006010040a0e0c041804fb0086008146010040a0e02055804990c010280c6010041c1816065802990c010280b643078020e0205580002008b02a14501004520e0c0ad80401070602a4c6010041c18024758051c0083830046
  | 6, 2, 6 => 0x8f808020e0c01180401070cc302c601004520e0c0d580401148600814611078020e020558040102054284260008c04010c05140401070605836611009a601070299b66700860081468f008020e0c01191c0107060140b60123802290c04184403010043014601809be01070618ac020083830156
  | 6, 2, 7 => 0x46618020c9404d300838303563e0041c040a82d80002188383004501238f80e020558000200838fc1552b00c0401070558040e160102a0c6408041c18020c98048e0086008426230083a0e0c0118020e160102a0b60083830046502d80086008cc08155011f0020e050558020e0c01017206
  | 6, 2, 8 => 0x83830c90202d804010706009216013ec020e0c2c58e60200838302c67b00430040a02d80401149a8300468600c040107061804010706008156430080218020519a0020083830106012380218020c99a0020083808156430091c010c0418600114838300460136c020e1605590c024700408156
  | 6, 2, 9 => 0x1006460e020558000207060083c5018041c180a82d80002008a45010543008026a0c01180602008385015611008020e024018040114860101460100408150a20184402008600814601808020e0c2e5804019103830046398080218050518040114b2c50046010041c183f0518040e0c324080c6
  | 6, 2, 10 => 0x10141c040a83180401070600912601004300a0a26180205070102a0b6010041c180405580002008a00842501004520e0c0b18000e0c028180b500008020e0c105404010706009116010040a0e0505584e02698041c186010041c181406d8020e0c054164c62b008020e0205580602070602a0c6
  | 6, 2, 11 => 0x8a430040a02d8060200b2c30146013a0020e0c0b180401148601414601074520e0c011804010706008616010041c181602d8041802051300c601808020e4c861804d300838302c6010041cc702055804016e860500460086008144c02d80401028600819692008020e0c0118000200a6408985
  | 6, 2, 12 => 0x8020e0c129404df0083830be601808020e0c0659de0200838300466980430040a02d80003010042a145010041c040a9e18040107498300460134c021805051804df00838300860180802c40705590c0200838302c6010051e0e02055804290c010280c6698041c181782d804010749430046
  | 6, 2, 13 => 0x2300c04010706180002008603614511008020e0c0b190c020c010280c6010040a0e020658020e0c0102a0b6010041c4d0205590c010c010280b6010041c2c460558052800838300460f009a601070119a63000838300a64300802180505180401070a008156010064e0e0c0118003107060080b5
  | 6, 2, 14 => 0x1809b6010705580401070402a1961100830040a03180401070605f00601004681802051844010c010280b6000080218298515be0107060080b6018081c040a831806027b0041c1861100802180505183c010706008a260137c020e0c0298000200838561550180802f507061805290083830046
  | 6, 2, 15 => 0x8383021020c98ce01070605004601238020e0c1ad8f4db00838300460000802040a85140002008a4086050134c020e0c0f990c0107084081567080c040e0c0319a40200838309b60100430040a401806020083830606014a8020e0c0118048e008385615600008020e1785544402070606a0c6
  | 6, 3, 0 => 0x1808020e0c4b58040107114081567380c040e0c031804011481430046110041c210205590c010706008e560123802180805188c0200838300460123802040a8518003000838081550001c020e02055460010706009006010041c18024b180401070625604615004520e0c01180002008386a155
  | 6, 3, 1 => 0x180041c180205180602008a41c1860083850040a82d844023e0041c04601005740e0c0558040e0c2e4080c639808020e080558020e0c2e4080b601808020e7e86180401070a01415600008021831051406020083830986010049c0e16055804f60706008e46010041c1822841806027d8041c186
  | 6, 3, 2 => 0x23008020e0c021806810100430146110083a0e0c029804010c0125e146010041ccb0c0b18006700860081450706008150602d9c20207060080c601038300a0a83180401074b83004601004520e0c1318020e0c0282a0b601038302808031844010706008e560083830280802d8040e140102a0c6
  | 6, 3, 3 => 0x83a0e02055402c4070102a0b60132c30040a031804011483820156000081c18061ad4040107060092d600b2c30040a02d9ce0207060080c6010041d310c0118040e4c860080c6010043043020518020e4c860080b600008020e160554041d0732c30046010181c040a865804010706009306
  | 6, 3, 4 => 0x103830040c831800010c040280b50000808150a0314020e0c010320b60f0080218020518000102054280b501334020e02055804d3008382015600008dc1802051400020e8383010501238020e160558a0010706008e46013101c040a83180602008a430286010041c180226180002008282a145
  | 6, 3, 5 => 0x118091c0107061804e80083830046230041c180202d80401070602032669008020e0c0d580401070102a3266900802180205188c0200838300a6368091c010706190c020083820156010041c18081098040107060581460000830100a03140401148383004669008020e0c0bd80401070102a426
  | 6, 3, 6 => 0x6d8041c040a82d80073118041c185010041c18024d9844020083820156010066a0e0c0119ec0107060080b6013d41c180203180602008a41c28601808020e0c4d19b40200838302b60100430046b051802f507060080b6014cc020e0c06d80401074c830046230081c18020318041d0706008146
  | 6, 3, 7 => 0x10041c040aa0192a0107060500466699c020e0c0118040114860500460100592040a851805370083830046010383004300318020e0c010c00b6011f0021802051800240083830045010741c6a0c0118022907060164c668008022914011804010c0b00814601808520e0c0318060114838300b6
  | 6, 3, 8 => 0x10041c1808811804011488450046013ec020e0c02980002070b02a0c501006700e0c01183c0200838302c60134c020e0c2f980001070b02a0b5000a8020e0205540602008a45004600860081405bd1804d3008383008601004520e0c2f98020e0c08408a266d008021802051804010706008b66
  | 6, 3, 9 => 0x83830044c02d8040107060fc286470a8020e02055804010706026046010041c189a011804010706020e4623008020e228118048e3a8041c186010041c180526180401070102ae467d8041c180202d804017703808156010041c182505588c22008384204600140020e0c0114040107060aeb76
  | 6, 3, 10 => 0x1808020e0c4018040114860500860008c040e0c0314022907060080b6150041c18020519b4020083830b0628238020e0c0118040181838300460123802290c0ad806020083a1618601039fa180203180602008399818600839fa180202d91c2a00838301060103830044c03180401071f430156
  | 6, 3, 11 => 0x4080830040a0318040114a3c500464080430040a02d8047c00838302c6010041c180a9ad804010726408426430091c010c0ad8040127038081560083a64180202d80002008382a4c5010040a180205180003010041c1559c80c0401070618040f0083830046010041c1816359804d30083830716
  | 6, 3, 12 => 0x2040218022014042907060100c668008021802051a76020083830046008a41c180402d804290c0a0080c6008a430280202d8048e00838301b60000802183f0514040114860500a60100430100a85180602008383014600158040107055674020083830046001e8020e0c01140602470041c156
  | 6, 3, 13 => 0x11008020e0c1d180401070402a1460143c020e0c0119b6010706008966010041c180828980401070102aa2600008020e0205567202008383004601808020e3506180401148388a04643004661822811844011483842046010041c18488559c2030111c1c186010041c4a0205583c023e0041c046
  | 6, 3, 14 => 0x1483830040602d806020732c300c6010a41c18050318040f0706008a26010040a0e0c0b1804d300838500a6008a41c180502d806020083830436000081e0e0c01140429070a0080c601808021814051804e30086008146008a41c280202d8040114ae81c18601018020e0c011a7803010041c186
  | 6, 3, 15 => 0x1370020e020558000200838101550134cf80e020558040107060ae106708088e0e0c01190c0207060140c611008020e22811804010715c08156000041c150593140003010382a0c5014f8020e0c0118061e010041c1860000c020e0a82d4053d0083830046698041c180502d806020083830ce6
  | 6, 4, 0 => 0x137c020e2b811806020083830d669e008020e0c01184602008383015601a040401070618060207060280c6018041c180a02d8060200b1030146010051e1802051804db008a4500460137c02e20c0118040107060092f62b078040107061800020081408195000081c180d8314000107060360b5
  | 6, 4, 1 => 0x430046618020c98060200838302c6010041c18099098040e85860080c6010041c180540180401070b036156010041c189f8118040107060e30060083a16180202d8f4010706008ca60083998180202d83c020083820156010041ce202055938020083830046110081c18050318020e0c050164c6
  | 6, 4, 2 => 0x10041c040aa99a320200838081560f0041c18020d980002008605614500838081505a898048e00a64300460f008020e0c01180001070102a0b5010041c1802505800020303830045010041c18108b18600107060500460083830048002d804014c8102a14601808f80107061805400083830046
  | 6, 4, 3 => 0x100452280210980401070102aca6012380218020658048e008605614611009a6010704180401148383041600008021817851404011486008e46470041c180802d91c01070102a0b601809b6010c0519b86700838300460100408150c851806020c010280c62b008020e0c0b18048e0083814156
  | 6, 4, 4 => 0x3808020e02055804010c01028f7643008021802391804f6008102a146010041c182d01188c0247004300460100466040a85188c0200838305d60100408151b05180002008606a145011f0020e0805580e01070102a19601005420e0c06d90c010c08408146470a802290c0118020e0c010280b6
  | 6, 4, 5 => 0x300086008145
  | 7, 0, 0 => 0x1005ea290706008e00010041c1808055800004300466180228080229070cc300472300802290706008e0200839961802055c00024700452180230099a01620383004773a1804010706008ee111008020e0c011c0002008141c18023368048e008383004700009b6010c01028c0000838300405bd1800da010041c18023000047c0083830046
  | 7, 0, 1 => 0xc04016203830c02008a41c180202dc04d3008a41c18023b8404010732c30047018091c010706008e000000802291401140003010041c1814300004010c010288062308804010706008e0266b6c020e0c011ce602008a41c18023808020e0c0102a1472321804010706008e0068008020e0c01180086012380218023000000200838307e5
  | 7, 0, 2 => 0x218020e0c08408c8611008020e0c011c0002470041c1815b008f80107060081570000c04db0083830c0200838302c02055c00020083808150cb000060207060080c611009a6010706008e2201004520e0c011c048e008383028023a1804d3008383004700008020e0c0a008c000000c04010c05150c02008a41c1802387804010706008157
  | 7, 0, 3 => 0x10040a0e0c0102ae00010383028020318000107060500405b000e602008383010600008020e0c0a014c0039808020e02055800020083830450230004401070604204639808020e6586008e000123802180205180000180041c180228091c01620383004700008020e198102ac00010041c040a8d9800000100430040a280802f50732c30047
  | 7, 0, 4 => 0x2180205016a0001334020e0c01180002698041c180830000401070102a0b600009a601070102ac00013101c180203190c020083996180238000002008601414500005880e0c01016c02698041c1802401c0002008a41c18083000040114838081560134c020e6586008e0000008020e0c0b1404011483996180239cc04010706008147
  | 7, 0, 5 => 0x43008020e0c01028e0011008020e02055804010706042040ab808020e0c010280b70134c020e0c01028e22010041ccb0c011c06020083830040ab8099a8e008383004700008020e0c01064c0043008020e0c041804011483830040a38010c02008380815600008020e0c01084c000000830040a031404010706008144c3809b8db0083830047
  | 7, 0, 6 => 0xc048e0083830c0200839970b0c011c000001808020e0c2b4804d3008383004701238020e0c011c8e00470a8020e0c0118440200838d418023808020e0c0a00815700008020e0c011c8c0001005dc0e0c01180000150041c18022809b6010706008ca711008020e0c01028e000100430c902051800db00838300405b00044020083830106
  | 7, 0, 7 => 0x8020e0c15c08c00010041c18160558000000838300b262800000301038300c50000006010706016a026d8041c1802055c00020083830100a30000401070102a14600008020e0c01144cda43008020e0c011c04010732c30040a3800000200838201556908804010706008e000100430040a851800020083996040ab00802c40706008157
  | 7, 0, 8 => 0x8020e0c01194c0011009a601070118008e00838300405b1cc04010706050047000091c010706014c030134c020e0c011c0401148383021023800000107060080b5010041ccb0c011ace0301004520e0c011c000200a6430040a339c04016203830047000780401070102ac00010041ce20c0118048e00838305702380004dc0083830046
  | 7, 0, 9 => 0xc0401070602ac020083830280202dc04d3008383028023800e60200860081460000044010708408a7301005880e0c011c04011483830280238000401070619204601004528f0706008e00013d8021802051804fb0083830280238000401198600814674809b6010706008e0200bd5880e0c011c00023e0041c040ab0000401070b008156
  | 7, 0, 10 => 0x21804010c01028c8601005880e0c011c000200860081405b00004d300860081460134c02c40706008e000134c020e0c0bd80002008a430040a3088040107060500470100452c40706008e000100430040a2618000007060080c05a8000401028380815600000040e0c02818a00000041c180502d50c02008383028023800000200ae81c185
  | 7, 0, 11 => 0x1808020e0c01028e860136c020e0c011c04df470041c18023801c203010041c18600008020e108102ac0011008020e0c0d5800220100430040a300004df008383004643008020e0c11408e0001808020e020558440200b101c180238091c0107060081570136c02290706008e0001005ba0e0c011800d3180041c1802300004010706008156
  | 7, 0, 12 => 0x43008020e0c01064e000103830040a8318000107060081505b001c2020083830046000000401071f430a00010041c1805055800020083830280830000401070a00815600008020e0c2e408c02008a41c1802109c04010732c3028023801d203010041c18611009b6010706008e007380c040107061804010706042040a380004010706008e56
  | 7, 0, 13 => 0x9b601070102ac00013d8020e0c0118000200bd41c18023009b60107330300470011804010706008c0000838300405b95800000100430100a2800040107060081960000004010205428a0001005880e020558000200b2c30040a3000000200838306b5003a404010706008c0073808020e0c0118000200839321802300044020e83830046
  | 7, 0, 14 => 0x20404010c01028c026d8041c1821811c048e008a41c18023800040114838300460000046020083830a006d99c020e0c0118000200839fa180230004403010041c18600008020e0c01130c00013ec020e0c01180000010041c2c0aa809b60107060081470021806020083830c0001809a60107061800020083830043030000602008a41c186
  | 7, 0, 15 => 0x68008020e0c0a008e0001808020e6586180002008a41c18053009a6010738830047000080229070a008c020083830040a201c4402470041c18023809b8d3008383004711008020e0c01144e0001004520e0c02180022010041c1802300004011486050046001cc04010706014c8601238020e0c011c00860083866180230010c020083830046
  | 7, 1, 0 => 0x88040e0c01018c00110041c180202d80022010041c18053008020e0c0102a1970000c04010706028c0200838302114011c0000010041c180da8010c0207060080c600218020e0c01016c03010041c1814011c0086010041c18053001a60107060080b6000000602008382aa000134c020e0c02980002148383004063000022907060080b6
  | 7, 1, 1 => 0x8020e3506008c02470041c1802051c04dc0083996180238000401070600814639808020e0c0102ae0001238020e0c04180002470041c040ab00004010c084081460000c04010c01028c02470041ccb0c011c0000010041c040aa808020e1986008157010041c18020546ce00010041c1802401800020083a161802300004010733030046
  | 7, 1, 2 => 0x40e0205418a000f008020e0c0118000000838081505aa18040107060081570137c02290706008e0000008020e0505540002008383004673008020e0c0102a0b7000081ccb0c01018c02698041c1802055c00010732c300405b000040107060860460000802181401028c02008a41c1802055c00020083830047a300000670083830045
  | 7, 1, 3 => 0x401070605804600008020e0c011acc0040808020e0c01180002070600814063000020e0c010280b60000802c40c01028c22010041c1802055c000200838300a0a3009b60107060500470034804010706008c026fb4c020e0c011c0000010383010062800000107060200b5
  | 8, 0, 0 => 0x1004520e0c0118e6020083830046010041c330c011804010706008156000081c18020314000107060080b500008020e0c0294048e008383004600008020e0c01140003010041c1850136c020e0c01180002008600814501005880e0c011804010706050046010041c1810811806020083830046
  | 8, 0, 1 => 0x10041c180205180002008383010500008020e02055404010732c3004611008020e0c01190c020083830046010041c180202d804d30083830046
  | 9, 0, 0 => 0x20083830045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff00200001ff883fff9fefd5c0390cfff07219ffe00400003ff107fff3fdf
  | 0, 1 => 0xffc5ff81c0743f001f87fff801df000ffdff50000400000601054000100
  | 0, 2 => 0xffdfff803fcbc0fc1f0781f8fe2fabf07e1fff00fc3eae01f87aa3fc6f3
  | 0, 3 => 0xf81e1ffe0fc3c003e0100007fef0540f81e0a81f1bc000000007e07c1f0
  | 0, 4 => 0xfff07201ffe00773ffc1c87fff8010ffff00201ffff07c3f0000800007fe20
  | 0, 5 => 0xa8007201f8000402a00008055f83f0fa8007201f8000403f03e0f87e0701d0
  | 0, 6 => 0xf804007e00002ae000807ff80100fc0002000003f8bc003ff787e000100
  | 0, 7 => 0xfff00200a81f1bc0003ff7e7ff801d0000ffde15700e430003e3780007feff
  | 0, 8 => 0xff041ffff07c3f0380e854003f00a80f824007e0f83d503e07855f8390f
  | 0, 9 => 0x547f8de1fffcff7ea0000800000380cabf002015700e432afc1c867fc0390c
  | 0, 10 => 0xfc0f83e1ffe0fc3fffc0087d5c0390cab807219ffe0043fffc1c87fff8010f
  | 0, 11 => 0xfff0020757e0fc3eae000807ff801dffff003a157e0e43c00060107fc0390c
  | 0, 12 => 0xab80020157e0043ffffe0f855c0390c00007c1f57e0e4300fc000001f8fe2f
  | 0, 13 => 0xfff07218001ff883ffc1c800007fe23000f8de7f81c07400007f1055f83f0f
  | 0, 14 => 0xffc41f800e403f001c802a3fc0f0fffffe40001ffbc2afc1c87d5c03f0c
  | 0, 15 => 0x3f07c1ff8000403fe01c8601fffe2f540f8de1ffe0074ea001f8001c0380c
  | 1, 0 => 0xfff07e1ffffc0743ffc00e801f83e0ffff07e1fffff1fc3ffc7f9781f80000
  | 1, 1 => 0xfc000201f81fffc0003800055f80100ab80721fffe0e433fe01c867e000100
  | 1, 2 => 0x7000001ff8b3f0000807fc00100abf0021e001ffbc2afc1c867ff80100
  | 1, 3 => 0xfff002075700e43fffc00807ff80703ab807200a81f1bc3fffffff8000c020
  | 1, 4 => 0xa8007e1e0700f8300001c000007fefc000f80400000f83ff03e0f82a0700d0
  | 1, 5 => 0xfff0021fffe30483fe0008055f8390f0001fc415700fc3d503e0780007fef0
  | 1, 6 => 0xa80002000000f800003ff17ffffc7f0000f8de1ffe0e432a001c8055c03900
  | 1, 7 => 0x547f8de15000e400003e07855f83f0ffff07219ff00e433f0380e87ff80100
  | 1, 8 => 0xfc00020157e0fc3ea0000807fc739dcab807219ffff07c151fe0782a3fc6f3
  | 1, 9 => 0xc0600e3188ffe3fffe54070100ff8ff3f8a8e0034eafc7f97fff8390c
  | 1, 10 => 0x1804000e0180ff039fef80003e0ffc0fffe1ffffffc15fc1f6fffff01d0
  | 1, 11 => 0xfc0fffe0001f0083f0380e87fc7fffcab8ffe59ffffffc3fff80807e07fff0
  | 1, 12 => 0xfffe73b800000000003e07801f8000f000ffc41f81c0743ffffcfe0007fe2f
  | 1, 13 => 0xfffffe5ff81f07c3fe3fcfe7ff83f0ffc0e0201f8000403fffff9655ffff2f
  | 1, 14 => 0x1fc4007fff8bffe3fcfe000700d00001fc5e07e30083f00609000380003
  | 1, 15 => 0xa80f824000000003fe39cee01f8000ffc0fffe0a8000342ae07c967e0701d0
  | 2, 0 => 0xfc0ff3e1f81fffc00006311fe3f07d3fff07e1f5703fcbffe3fffe01f8000f
  | 2, 1 => 0xfffffffffffffff3ffffff87ff8ff2ffc0e03a007e3f8bff1fe0f9fe0701d0
  | 2, 2 => 0xffff83e00000003ff03e0f87fffc12003f1fc5e0703f8b00e07c167fff39dc
  | 2, 3 => 0xffffffe1fffc074001c0001d5c7010000000001f81fffc3fff9fef8007c0f0
  | 2, 4 => 0xfc7e03a7ff1ce773fe380e87fffc1f0fffe03a1f81f07c001c0301800700d0
  | 2, 5 => 0xa8018241f81ffffc000006981f8000ffc0f83e1f81c0743fe3fffe01fffe2f
  | 2, 6 => 0xfc0fffe007e0f83ffff80effe07c120540ffde1f81f07c3fffe0ff8000000f
  | 2, 7 => 0xfc0f83e000fff88eae3e0907ffffffcfffe03a1fffc0743ffffcfe7e07c1f0
  | 2, 8 => 0x60107e07c1f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffb6c95e6dff92bcdb9be555c2798cfffdfb19fff29003093ff0061262580
  | 0, 1 => 0xc24ffc95e25c4f2b326c9251ed801ff0006b7ff11092610f6ced3fd4c2598c
  | 0, 2 => 0x4936be25120d4cd89b250768ec35abc4fb19df3fef3aae1bde72a3d8673
  | 0, 3 => 0x63fff6d92b09376006127ff8044190062a0d61908c488925664ec9b5
  | 0, 4 => 0xfffdfb087b6006f7fff7ee77ffca44afffddb09fffbb6d7326400079b7fe00
  | 0, 5 => 0x8a84f309fb7b6632e69ade75df37fcea304f311e6d29003f6fedffe0060180
  | 0, 6 => 0xc24ffc0066c09002ae134c2676ca400f1280000000120d7093ffe5676ca400
  | 0, 7 => 0xfffdfb1888b618c4001adde9ed801b50006b76b4609e620000812118935bff
  | 0, 8 => 0xc24df801ffffffff32740c059b37fcac88d93080480900150ec139dfda79ff
  | 0, 9 => 0x547b0c63f7ddff3ac4989e50002598cfbe94801774def3aef9bfe77dd77bce
  | 0, 10 => 0xc00d9301ffffff38f6c001ad7ca79bd8a84d309fff291fffff7edefffca435
  | 0, 11 => 0xfff948857fedfffeae13cc6064801b53db003ff5f29e6f709276007fdef98c
  | 0, 12 => 0xebc948017349273bffe5218ddd2798c0006b79d5fabf630cd89b251ff9fe7f
  | 0, 13 => 0xffffff9d849bb003fff7ec46127fe42000204e7e25806030937e0059b37fca
  | 0, 14 => 0xcedffc019dbbf613cdb7ec42a3c8431fffffc00000d6f2aee93ce75df37fce
  | 0, 15 => 0x3ff26cff993b2613be77cc679b7fe4a547b0ce7fff291ce2b1bfc21991324a
  | 1, 0 => 0xfbeeff9dfffedf2bffe521899b37fcefffdfb19fff698c7ffe761a8768a400
  | 1, 1 => 0xfdb90001e6dfff2bc4b89255df02400ab84f37bdfbbf633ae33cc67ffca400
  | 1, 2 => 0x4b310000d6e33092520077eca4008c94936a000d6ffeef93ec67ffca435
  | 1, 3 => 0xfff948635709e73bcda52007ffda642ab84f308809618033b776da8648c835
  | 1, 4 => 0x8886b79c4684d8200012cc200035bcec24948000004492bd4fc9fda0040000
  | 1, 5 => 0xfff94801fff3b0d7efa520055c2798cc249d8015709e631002400000035b80
  | 1, 6 => 0x8004930066c4d92b093ff007ffda64200020463f7d9f6320813cc055c27988
  | 1, 7 => 0x547b0c855709e6300008139c5626d84cedddb09f759e63322324c279b42400
  | 1, 8 => 0xf12a2495578dff3a32524dafdd77bceaf95f319fff699cd51ec339a22c8431
  | 1, 9 => 0x2048408a210c7efbffe770871388ef9df37a286001cebf57edefffeed84
  | 1, 10 => 0x906a20c4190bc4b89e500000000cedfff6bfffffed4ddc9b3dfffea580
  | 1, 11 => 0xffffffff993b20d7f6fc9e577efffbdebcfff19ffffff2bfffdbc471a7ff88
  | 1, 12 => 0xffffff9c192000d400124da86480035cedffc6b801c4e03fff7edee127fe35
  | 1, 13 => 0xfffffc95fb7b26d7ae37cc67ffca400f12e271180100003fffffc67df7ffce
  | 1, 14 => 0xed1d86b9dbff8d7feffdff800313ca0002b4fe1da3b0d7326641a82080031
  | 1, 15 => 0xe98fb71862400003ae33cc61ed8007fc24fff00082000c6be57cdef8961188
  | 2, 0 => 0xe30df311959ffe100000018f8b717caf36a6c955709e6f7fffffff9890004a
  | 2, 1 => 0xf36fff95ffffff3bffffffffffefdbde10c23100481b0d772f64fbe64ec984
  | 2, 2 => 0xcedddb6a0000012bc4badfffffeed843362fcfe1583b0103a4741afffefd8c
  | 2, 3 => 0xffffff01fffbb610408002175e7b7880c9100019dbffe03fffdbe500035bff
  | 2, 4 => 0xf53e27f7df3be633be758c47ffeed80f36e6f95f35f6f38010020000020180
  | 2, 5 => 0x8c95936b993b26d4000003980000000c88d93099dbede03af3ffc66127fe00
  | 2, 6 => 0xf36fff000484d92bc4b89e5664ec984c65ffc63993f6fff32764da80000035
  | 2, 7 => 0xcc9d9301a4dff90baf376c27fffffbdfffd6b11fffede03ffffffff6cfdbbd
  | 2, 8 => 0x1044018f9b6ed80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 322 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 322 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 322 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 322 then wireAt i else 0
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
  | 4 => 16
  | 5 => 877
  | 6 => 2196
  | 7 => 483
  | 8 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd42a88acc774bc82c2eef7dda481ecc175578c927534694560684fb45c3fe7d55a9969ad37a699ec30268ab82f8de0812adec03425f67d670a22b7e5087c39bd
  | 5, 0 => 0xfe383630f7a3afe0ed930c50ed509850ed1063d0ecc7df40ec889d90e9283190e8f1b8b0e692e8c0e4944db0e1f84460ddd4f680ddd1b2d0cf6c0330cd23b310cca0ab90c30efce0c101f070c06ee0b0be518f20bdff6500b840ba80b5fd2d20ab53d950a9be8cf0a56e04c09f82f94098448750955c10108aa3f84087bc7fc086f0f4a084672df083c7b0507ddca4d074e31bf070a257f06a6e77f067a38a30670da81064d117a064ac4e10649eb1e06015aa505cd12a105009fc204e1c782049caf3104837752046bbe17045629b903d2251203bb55f7030e5c4902f5b99d024bdfa8023d937e018eb78101621f02011831a000535bdb004942e1002a2286
  | 5, 1 => 0x241f8ac12407a09723b78a9922ff0ab72296a76122790c99227224f321fe24e521af97e621a748a621412ed020bb71d520a88afe205cc11d1fc3e31a1f0ed10d1e7545571e6974511e3de26a1dfaa2761df112531d57039e1d28babf1c67022d1c4daaf61c345d871bde04401bbe1e6d1b53de3b1aeff0af19d0d35019a15f8e197222981935f08818fa00641892cb5d183664e11807c82d17da11ff17261c6c1671c000155c33f914e80c0914a9d39d147c5e31137f7e851363c5731331747813207e7d12af04df12a77ffd12a71738121bf803120450361185eead115b131b1135ddcc11071db710d7da0210c8f01410bda77610881821100b9f2410059e01
  | 5, 2 => 0x35fc7a9c35c72fed35adad73358e915634edc1be3460d00a3426683c340be865340aea5333d0ca4531ed082a31a4710f3171420d3165e92e3159427d3151a5e831513d2330eb50cf30ead9672fd9db862fc606682faabefb2f349eed2ef80b722ede08e22eddd8e62ed2432c2ec839012eaa78e82e6efb7d2e4bc8302e10fc122dcb0eb42da292fc2d8e20c52d75a4bc2d1f18962d0a6ad92ce1d8d52ccd44382c9529bb2c28df332baa31592b36d04e2ae8076b2a8122b729dbf89529c908ba2965dade294fba6a2942961528d9c77f28af0f222890714e27a57818272536e92692c3d4260e119126059f8c25f86f7625c6158325a9ce3525974e292510a618
  | 5, 3 => 0x4543a2d744fb0bbc44f09c4a449c5b044441741443fcc96e43e2c35c43d7672043bd7cf0429af5ec4294d34c426b12b74267f269425315ca41e89c7341b0659941a262dd416c2bad412e2df0410dffdd410b485a40f31a5e40a1b48b408c49cd40745a174051d3953feddc143fb7063e3f9c3fef3f2279103f04a4ab3ea26ebd3e56758d3e1131013d64dd603d52501e3d038ea23cd3e28a3cc63cbf3cb24d3f3c8d718a3c39563c3bbf4f193b1ae6b839e95e8139d87d81398aadc9396f392d3958bb7038fd898138ede8d6389edeab388f381e387022373858249c376bc66c374509cd371a1ff237178779370e2546370b076836af748e3653434c3615a24f
  | 5, 4 => 0x58795632586c238758532f0857a7c71f57395e09566b470e565188b35630dd9055ddde2a55b8b06e5592dfe1556f75145562fcac550cc99c54a80f49545bfd135444efd1542f4e37541b2f3c53f8792e53db647453bda56d53ae18aa536c440c5331920e5301fbf052e7ca935291ae1d524699ac522bc7f452059abe51a06e095192efb851723601505cc75550442788503375fa4f0e78164d9089e04d6f3bbf4d5bd7454ce148764cd067764ca2c8e04c5f78f54be5d2cb4bc6115b4b3660154a51d4af4a2b3b3249f2048949cf551949a3d00b490d8c44490bfad248bd9e13474373d74712da5747010a0446cbe45146c8b43a4685c31445bb06d845609a83
  | 5, 5 => 0x6facbf156f97dad16f75ce4c6f6675296f27327d6ebb047f6dd63c3a6d78f8ae6d3977476cdac68f6c7cfd846c5002f76abc47e56a4b5ff56a242e316a13d5ed69c58d7f69962b4267feea3b6785e8e4673cd9c66727382c6706dd12659a98fb653667d86507abc564092b4b63fe7eae63bbdabf63a6ba46639ac235634399e3632da745625f42146219c079620381ba6200915c61f4440d61c1332d61b83dd560dc120b608313c660746da45f2826b05e7c693c5e6821715e5da6995e0e0d845dfca2905d9b48db5d2d29085ca33d335c76a6fd5b4b0f1e5ade52455acdd4fc5a8750c55a69750459e2dc9a59d1a19b5971662d58cf995558c2f6dc58ba4436
  | 5, 6 => 0x80e5e27c80d9b7c77f9381397f8637f67f178d9b7f0a35157ef74ad87e6b37797de9d7737ddfb9ce7dab303e7c74ad8b7c13b2397bb8ddfe7bac59127b2045b37aecab4a7acc9cfe7a94e18179a55d8e797e8688796d5d507968ea3179194a2f791560a078e51c08787f72b678652141782e51cd781109a077e7c8e577d17cbf77925cf477910e297755195b7754868b76fd462976e6845d76b86519769ea43b768edd1375f8736575501f3474ffa19a74b91d227458e2c673e5785473cb0851739e3df2736c579973253df372f29d6b72ce7c9372964c3571e4189e719b5939716ca02d71413e7e70f1e38870d8fffb7096a8cc709332d0708bb60f6fe9af1e
  | 5, 7 => 0x9581879395772c57947dc9ce944e6aa1943ad8a893f81db193354079927bba2c9279d87b924831019164fe8091581409911fda7890eecba490c5ee4e90ae60da90a31a33905c82ec901d07fd9003ac318ff62d8b8f545f6e8ed2df368ebfc34a8ea82ff28e2a43758e296fab8d6e08d28d5155838c91df148c17da6d8badb3538b84ec7a8b19f2f48ae9bb698adc3f998ab8a4368a88f81e8a3d1f0a8a32567389fd544289de6e5288be5f7b887adca88847d009883ff29086f4a5c3860488cb859b406684cfcb5684c33ada84b020f384a50aa2848fb5f984648a22843ed55783f5c5a583eaae97837c458182e864798282d34d825e5f1e8231246f8185dfd9
  | 5, 8 => 0xac125eaeabdc9c9aabb6c12baa620a96a9c4903ea9966d2ba94b300ba92d57aaa8d91eefa8b9f24fa7954fb6a6d238f9a5b82e9ea59ecbaea4c58cd9a4aeaeb6a48d0013a48c2794a4205ca2a3e6b599a3e65a3da3e36942a3a64acfa3944943a35a46dea308308ea2ce1bf2a29ee829a1c4871fa1b3c8b6a18ddbb7a13ca848a12159a0a09d158ba07c99a2a05229d79fd369909f34cc329f1ccb9a9ed91cf39e9d4b659e11dce99d70e4719d047e5f9c8611d09be5708f9bd177559ba5ff949b6b200a9b49b8c99b36948d9b15b5e99a7a08449a69739a998ea00699533a369923594798ecce6e98ce43a3982cc33197c7b54b97b4bcfe96946ff6959aa146
  | 5, 9 => 0xbafa1b18baa306eaba379e77b90ec94bb8a1b8a9b88676ccb863494bb82a2ef3b817fd0db8049893b7e54a1ab7c7d3f2b76e9528b75cf8cab74b8a2eb74b40d6b72d2784b70f8ca4b6ee8fb4b65d2d9db623a95fb606d300b5e8bb0cb596d21eb59698edb540a409b5254638b51b21ccb4d8a491b4d5f979b49c88d9b444dee4b42bbd95b3d9a1edb3ba6276b3b4bc20b3ad096eb3a51514b34f2463b3482101b29659adb2667325b2602c05b214b58fb0ee7713b05f40aab04d67eaafb8974eaf852ff0af7648c1af5dc2e1af589e78ae91279fae7b382eae56697bae41a2beae215edbade69b2fadc56263ad48f903ad151ac7aca9d4e3ac619327ac4b242b
  | 5, 10 => 0xc977f077c97106d8c93f55b9c8e0a501c8b9e994c8b2b385c8866719c8823c06c87be0e5c82a972dc81d302dc77cb7b0c72272e4c6dfa4ffc6be2b3ec6b12cdcc5fe5da1c59e49b1c57c5ee4c4f26a69c4b770ebc46d7aadc394b339c380c838c3572a9fc322c46ec2f3be63c2a25890c296fdaac2799750c274fe1cc26e32b6c250886dc240d00fc20df85ac1d6c31bc18db7b5c1167097c10e7a89c0f68211c09a51e7c0942f47c073c887c04e4028c02839d4c0068600bf495402bf302a35bf0432a7bef65412be35a9edbe2e1417be0cb496bdbfab01bd002801bca1cab8bc8a8809bc505d61bc431a00bbe9caebbbd3da09bba714c6bb9136a6bb5db78c
  | 5, 11 => 0xe142f5dee1091f2ce0dd4d4de0b9e5e9e07990c7e030cfc0e02eee0fdf931cd7df0d09c4defb0ebdded4f00cde63766edd195575dd01f557dcbb6dfddc8811eadc1ff2ecdc16001adb7e510edb720a32dad03d5ada7ce6dfd99f7cc1d8ddae40d801e423d7e23895d7bf311bd79467dfd725bed2d71c1b5cd64a5910d5cb98c9d5697587d5492c18d4182c9bd4063ec3d38c193cd3226b3cd2dbb369d22b213cd1fb7aa3d076fd49d037e8e1d01c1e13cfe91c8fcfb88ecbcf53a206cf402b8dcecf96e2ce7b45b3cdcde70fcd3b4d8acd33025dcd120c10cd080362cccca32fcca66536cc65c935cbaf148ecb94cf62cb849c45cb49f64fc9d12874c97eff05
  | 5, 12 => 0xf4cf2098f4c983f4f4bf56f8f4a61590f4874e8df3f35203f3e97817f370a8acf28b06ccf2521190f24cd3dbf1cca8daf15b6063f1462a12f1403c53f0cf80c8eed85bf6eec6f043ee9ccceeee82e9fbee69f427ee30414eed7c0d52ecf64ec6eced471aec3448edec30d88bebd59835eb38d342eada228aeabb0ca3eab13e68eaa30f08ea34497dea239a17ea1d7d1bea148cd2e98ff439e8f980e6e8c382bee8476508e83f0945e800dee5e7cc1ffae7772971e7084fcae6fe28b8e6e25298e6835937e678c525e60ab486e5bdf211e5b65b48e579df94e54837e5e5130d8fe4accf94e458013ee39c9054e335c3d3e251cdc1e1f37078e19f0543e1687550
  | 5, 13 => 0xffe05dd3ffbf5be2ffbf36b3ff7b6ce3ff2c32e2ff28c280ff1cbc2bfe30bd37fe0235c3fde0f510fd687eebfd60e213fd215d64fd0db40cfcea3aaafc6336fbfc3cee26fc2fbbadfc2a86c4fb590deafb56e53efaed4d01facbd074facb5853fa5eea77fa0039bff970af1af96bd6bff963c95df93905d9f8b249aff86c20b4f8604e9ff75ac06cf71871dff700459ff6b9c127f68c5e80f66f07e3f65986cbf62dadc8f5772555f55a08faf5185040f4e5e058
  | 6, 0 => 0x656c54a0655091205fff64a05e3f4b205cb66b605a6a92d05933f290582fa72055b65f40547ce5905406aff05387f650531d83605304ddc05282ac1050f1fe605044a5004fcb53c04e366e104c36f20049cbf21048377520471626c043cc70f04321c75042cf214041496a10411d7ce04002b05040000e903fa344103d33b3103be6a8203b5e5e903b3271603aa99d2039fa8e2036e20e2033b4164031b255302d7b68402d4283202c0097f026e18790246ebb00224a6da01fcf09001e9167001c6c19b018aaa500186dbfb0165ceae014f715e012c27c5012abd690106f9380106f64c00ec6a2800d6fe3b007378bc006bdb7e0062d6df0001b54d00006513
  | 6, 1 => 0x10e6cc7210e4591710c8d35210c1e94010bb6602108a632110250a9f10148b420ffa7feb0feef3230fbe106d0f7852890f73d1ac0f2e2bdc0ef334200eefe14a0e9fcc080e75550c0e6aa20b0e52730f0e4b342b0defae890dce31f90da15a480d9898af0d6f81410d64d7280d34d23d0d335d4b0d2907280d204a350d0366bb0cf3b7460c6f88b80c5f4e270c5825150c2763e50c2464460c009d6f0bcad4a00ba6e7190afefb050aeae65d0a88bc0c0a301ddf0a05a31009dd9771099bf9d20966c7ec0962e8c90957035d0955c1010928ea72090a2d6508fadac108f8b39008b46d51082e0513080fbbaa07fefdf5073833cd0734909406eea20206b0c4f8
  | 6, 2 => 0x181a09cd17ceed3517c75c4117b57ff61797c5f91756a91c170c809616fb3861169a42f21675c5e816738ba5166d6905164e478d1643cc1c162990ae15f9788015ef8e4915cfa29315c8db8a15ad606d157b115d1566026e1556df3a15538b3d14f4da8514e144fd14d4b14a14a62b88148ece6b14829445147ffd38147c5e31147a7c801468faea145db8a31440a87c140a4a3213f9ea5413c4b3a813ac7d511395f3d3139148db136346e81356ffc01344b83113207e7d12d5171f12ba96b612af04df1292c649128ee29c1242871b122ec2f5122c2687121598db1204503611b8742511acc79d118671401145219e11173681111676801110c90610e8f32d
  | 6, 3 => 0x20d6758820a350a52021a2ef2020f11d1fefcf3b1fd668481fc942531f8b2de01f7255431f2fef891ea66d3f1e82f8591e5678731e48fa021e21e6bd1df6e4fa1ddcec521dcf86501dbf16e21dbce6a31d95d35e1d6fa7dd1d65dfe01d61377d1cfd437f1cd5241e1caf178a1c9f5b061c765fc01c754f6c1c7077b01c6806ef1c4f4e3d1c47f0511bf2c4b61bf09d851bedf62b1be6ac791bb4ed7c1bab66d01b53de3b1b2f29a61b2407d71b1d00451b028c6d1af01f9f1acee7a81acbddc71a849a341a81b71a1a5642f71a1532651a098082198f768e195f951a195a01f61944d73e1929336c1921bd3718d360d118c9a49a18ba632d1862019b18472636
  | 6, 4 => 0x274269482728f1c62725ae9e270ebf3a2702161c26fae38426c0626926b9e195268126bf265b30dd264ce4fe26460bbe262efc5b261f2f65261b6be3260dd52825bbc8ca25aebe3c25a6eed42594ed482581b441255aeae3255627f5252fb56b25267a2624fbeb1824ead49124a359f2249e4b47248b1797246dcaf12460471f244b4d692445fc4c24393d13241d2fd823e1637023b7f5d723b46cbb2378e5042374e48f2371f3be2358b0d5234597ea2329fa632313430622ceed3622bd782c22bcc5c822b46f1f227d91a8224393512227ee1621ed435d21eb1e1521e4aba021d4889f21cbefb921b11fbe2197575a217fc2c0217ad6db21232dd12100ebab
  | 6, 5 => 0x2f4f95c72f3fda462ec86fcd2eaebc8d2eaad29f2eaa78e82e9e63142e74fdf92e6913092e4d3d292e4bc8302df2fef72dec950d2dd851c72db765302db5b2dd2dab4eb12d79a10f2d3836de2cb60edd2c6872da2c575e252c4504f72c31d39f2c31c2a22c1dab4c2c19f4872c0724b12c05adb12c00dc7b2bacaf8a2ba0fe232b9f7d8f2b93e28d2b7ed27e2b4bd4102b3f102b2b10927c2ad412d02aba96542ab5803b2aad0c422a948fab2a60e2bc2a5fe1a72a5bd9fa2a37050e29ddfa7a29dd19b329dca44d299090692984e2502983b6c429828c3c29475fe829365b90290f975a28d2dcfe285d9db127f8b3f827ee8e2027d5eb7427b4535027546866
  | 6, 6 => 0x364d22af36487f0136204b2836160fa335da45f235cd4c5d35be075c35b80bd935b5602535adad7335ac59143599c8e6355028483548c50634edaf9d34e41ba734d6177a34cf4cd834b9690f34b940093489776f3479c87e347764e43472c0d034578658343d686b341b17c6340c7ccd33f8d5a033bb15bc33b6c05a33ad81e7338b31d0337ede0f33783d9c33720f1b332976b232ffb61d32b10830327c7d04327939dc32624a78322c839b321be4eb31a0703c3159427d3154037631300bb1312a945330ce9ad13096c46230939fb7307a05643076190f30643156305fd654304ef4653040ff02302c93c72ff1d6852ff04dcb2fd654342f9ed8a72f8f2932
  | 6, 7 => 0x3ea26ebd3ea21b4e3e9725ae3e4b8e703e43be053e356db83e2b4c813e209ec63e1052973deba0da3deab8103de1b5003d5e5b913cb983e73cb5faea3c9257c93c894c0e3c75048f3c20859d3c03b1ee3bfb07063bb9d1de3b83c23e3b3a30733aaae9283a989feb3a783c113a63ed503a18a1123a053c9839cd876839bf395939bf3683399ca66b395badf3394c2e3339432896392575ec390efd9138e83da238a1b82a3889fbdc3868db9b382efd94382a00413811a64f37fe927237f6284337eb375337bbfe183794aa803778f7403773ca853759eaba3749e0533741480e373de641373387e93732628f371519cd370e908436f308cd36afdfcc368a7cf5
  | 6, 8 => 0x4501f51444f70ae944d9933744bcd04044b195b444985a3144512c72444e756c44417414442c998944295661441266fd44099ede43c0c2ee43bc545e43a8922843a73b7243a1fa3c439799af437d8b7f4379ba4d43508cc143487132433f0ae243303bb6430ce00343008fa742a4eb80429af5ec4296c29c4294d34c42871327426b12b742535b0a421f0a7a41e0e8b341dd90fb41d05fc541ca2d2141c059c241b7c93d41aed1f341a1f30a414ef52c4149bbcb41485fc641120d0040b35c4840a3b38640944661408ed18b408d10134004f0533ffa4b3b3ff9c0943fe0ace73fd294f93fc98de63f9d85133f935be03f4de4a53f40a2ee3ee689ae3ee3e92a
  | 6, 9 => 0x4b29f2c94b16c63b4b1298c54b1221474b04e9f94acf94b04abf1a164ab3e80d4aa922f14a97dab44a8f5a8d4a818e944a70c76f4a5ba75d4a57f6184a459d724a2b3b324a1cc5e749ff8d3249de66a549a79fe4498a808e494068f64927a602490949cd488e9346483ab654482b45f948219e1547ce016f47940318477d02e94779459b474b657b4722b72846f30e6e4694382c468633ff467afffc465de313465be7e8465831f24637ada746311eac462160a74607a2dd45fb4db545e7625045d684c145cfd48945b8d22945a9e8d845a8f2254590b00f45816c3d457466f9457123d14560f962455a346d453a68a2452cbeca45236873452036164502f49d
  | 6, 10 => 0x5507004654a84f8e5495e0645489a33d545cd50b543b5dac54372fac5400a2af53fd8fde53fa4e3353d83d4953c3340953a37cf2539b9d7b53807c4a537ed69b535af89e531d45d152d884c652d39e025289d0275282c4d3527bf2575262c91f5204fa0351ed8b8e51b16e51513da3025123367650b2909e50a617c3507c9830506b030a50668ef7504c6b9950105b7e4ff1ba344fa482f14f8a1fd64f6cee844f186f924f0d1d9e4f08a7674ee877534edc6dbc4ecd458b4e60c0d64e2ffb6d4dfb0d224dcda6e44dcd1b464d74c1dd4d72898d4d60855b4d4b5b834d32e71d4d2ab7824d0dd1664c9d5bc64c06e7864b9eac244b9e31014b6c17214b3ffb6c
  | 6, 11 => 0x5bda3d7f5bd261ac5b9ff6d75b7480375b4da48d5b094c6b5ade52455a7ba82e5a6ae4cd59e2dc9a59cb6e3e59c69e04599f95b9599de54c5973550959720897595dcf5f594e1069594ac70859414839592f979c5926c223592662d758f6c4d058c9d1fa58b4109958add89e588a56635883d4f258684bb2585e2c545842d63c582cf1e15821c53f581f1d515805f67257a75aee579ca9095760398b574216ff573df851571502565712ef0b56e33db356d4262c56b603a056aff05556adc92456572a545638d1ce5631d7bf56044b0855e2e5cb55c338d155bdaeac55a1cd22559dace9559928b055985ce5558cbd41556f7ca2556c70e35561144c552da804
  | 6, 12 => 0x63ecaf4e63a6ba466384b8276352d6ca634563e6634399e363404b2962bc2c9962ba89ee62a98c3162a01de26278253f6223e038620abc3061f27ae861ee216d61c52f8061c1332d61a94713617212896160dece60e2fd7460c765b660a30d8060909368607d621060746da4603b5257602ad1126005bb5b5feb0c005fe017f25fc1d4295f5d82335f542ded5f3b86d45f0a77245eba83c45e8116495e707b965e62866d5e540abd5e3f78b55e21dcbe5e1119a45df3c0175dce1aad5db7040b5dad165a5da408b75d9b48db5d92ee595d5391525d356b9e5cb0fdbf5cabebcc5ca835075ca5851a5c9703a35c71ae835c5dc26e5c4ce0575c253ba45bef9f6e
  | 6, 13 => 0x6b4ae8f26b4a802d6b43e6cd6b217a496b041d1e6ab4ca2a6aa9890a6aa024d86a9840066a8a39b26a818e966a65515f6a642d1e6a48090d6a0de4bf694e883869250a256921ecbf691012f5690b87f868f34ca868efc35d68eaae2268afe7656888f6dc687f392567c3cc0d67b36fb867accab4677ff35b6754bf0067353f246711cf2a66c80b7566ad7399669a7452669628e766928c8d66833761663154296621603a660cf190660a40e465f1efe465ec1daf65ac7140659d34596579abe6656a3197653667d865181343650bbeb0650808fe65024caf64fbb52164ddabc264d4be2f64a95846648c8d73646ea942641b058c63fdcfd163f8690063f6b631
  | 6, 14 => 0x7128cb3e7110b7c07110536871044a7270fddbb070db7dda70db53be70d8fffb70c604a270c15e5770bddc98709330d3708c064b7085eca770739d4b704f405f702d55937028496d70235e05701691ec700427426ff642116fda18806fc13b4e6fb1d3d96f766de26f765c076f67dfd76f6675296f660d616f5035256f496b4e6efd8ad46ed843656eba991c6e97e0cc6e6c6a2c6e66862c6e5044ef6e326bd56e12fa816dd63c3a6dd46a746d537d9a6d3977476d281fbe6cdac68f6cbbb0a86cb430156ca6b3576ca3b30d6c8f9ce26c69f28c6c6881536c3ea6896c3399cb6c2ff4356be6d2586be3f0286bcb97766babfa8e6b90983e6b7378616b71fc37
  | 6, 15 => 0x7a1720767a0fd0de79deb99079d6ee7079cf0a1b79bff56a79b673ec79a92cdd7985f713796c6bcd7952a631794bf3f3793c2eea793c2abb78dbc2d478d5dad7788d02857876f34778595144782e51cd78211d61780a740b77837f737738cc587728a7ed7722710d76ea747c76e6845d76bd8a8c76ade48576836d8276355df47622bab57565e26d754ab5b07534df8b753368ee7524db5474de4ea074dac43274ae2f4074a3baee748740dc747577fd746a5acf7445d9ac73dde6657341a6ad7332181f73186ed672f6cc8b72e4caff72e2f5f572aac89a7298d9a37236b8c97213d23a7205363c71ec126471d8081171cf1c0a71c17a4d71794eaa715e0efd
  | 6, 16 => 0x81357f02812cd6e78102e7c180fce22f807ffab48040800a8031d9de8031613c802e4f70800f1d787ffc4c8b7fd20e557fb532537fac54017fa9b1527fa5cc577f81ee867f6599de7f652aa97f346c797ebebec37ebbd0217e9531eb7e881a727e842d1a7e1953137dffc10e7dfec5fe7dfc07137dd33d507dd12a2e7dc9b4b07dbfabec7db40f0d7da426277d5789437d42e22e7d33988d7d1812c87cedf1067c8fd8bb7c63dea67c41d1a27c198fe07c14e9957c07e8ec7bf065337ba8df207b938ce87b80e0d17b55e1427b4c98757b1eaa0f7b16af547b110f677adeb5127ad1c2707acb015e7a7ece4d7a7cad1d7a46dc267a3eedff7a1d886e7a1b39a9
  | 6, 17 => 0x885e010a88343d62882cc980882b52e3881fa4aa8801feaa87e861bd87e244fd87cc12aa879c7459876e1d31876d61f287687ec987377be88728cec68704ee5586da8b8086d81e77869c0bea8621599685f5f63185df15d58584ee99857113ac856ec4e7854bad308502866184d28a838495373c848fb5f9847646b7847377638472e288844b04f983f78bf583d2b43b83ca7e8583c089578379f8b2836dc3d6834ede7a834e9af383472a548331b2ce832fa9d783053ddc82c74f5282bbf9d2827b89de825e5f1e825c595882415543822ede1281ff5ce481d88c8681d37a8a81d02d5a81c683ad81bd20d981ac13cc8196e9f481836f0a817678f681719c19
  | 6, 18 => 0x8ec82f4d8ebdf3c88ea226318e9c39338e756e3a8e58c91a8e355f3f8e2007ce8e1ab50c8dfb956e8df59f778dcd4bc98dc9ac658dc1aa858d9baa588d8fae0e8d8503ae8d84afad8d7ea37a8d77ae848d7250948d3112d08d2df2888d2297208d11e9cc8cff9f0a8cf2901b8ccdbc7c8ca9bac58c98febe8c83f5018c7de1088c661abb8c4f0d268bfaa5e48bcd6bac8ba1c52c8b86f96b8b84ec7a8b7011ef8b3613988b169fe48afb7ec68af957958adb12158aafd3d38a7c6c018a6e833a8a59aebe8a0c804589e4f75389de6e5289d59b3189d3a35a899344a5898a6a5f8983291888f6ddfe88d3b8a988a78b84889da8d2887af40c887adca88865eb94
  | 6, 19 => 0x9686448496639a3e963fd27e963a5ec396369fde96035f1195ac3348959f736c9578794795753c579554482e94c9e0f594a3fdc194a05cf5948c19af947b58ff9469ff6a9462b80e944837449442ec25942ba6639412f8a793f36aa093f1341093cf18f293bb9d0693992d639384ea1d93823ce593304e36932662789326396593124cf092e927fd92e59b8792e1d45e92b3efa792b18d5a9271e5d49268f5b9925d149e924831019234cfd691de6bf591875581918579e291609d8291565bbb914c92ba914819a19132a1139107802190ca05ac90b5a53b908fbf90906471f0903403aa8fddbf328f6b84428f4b17338f0cd38a8f09deba8ed77b7e8ed2df36
  | 6, 20 => 0x9ef5177b9ee3ce779edbc1f79ea963a59ea3d6339e4ff2429e026e559e01812d9df368bb9df1418a9dc571129dbc80f79d94053f9d8f59869d6d7b309d6060569d39dc259d24abdc9d0f7f629cd905209cce32699ccd85269c853e399c3073a59c208eb89bd177559bbe72dd9b8e83d39b72c69d9b6f0eea9b5e14179b22a5689ad404d69ac2e6fa9abd71d39a8ed0599a272de599e6087499db6f6899987e42996eb13b99533a3699492ab5990d267498fddf4f98cb39c298c7ae5998c15e149892e2fd9868fda1986693fd9854b03f983fa8e498383dbf9816f00697e650a697b4a2c6975ed02b97443339971ee16c971257e396d5554f96b2a2e6969c3eb1
  | 6, 21 => 0xa5e25b97a5d6dad3a5b82e9ea582f11ba560dfaea551e758a54631d5a53a4606a513bca6a50cae9ea50aa9c1a502e1eaa4ee3447a4e5e5c5a4d17b18a4893bc0a48210dfa4447cafa43b23aba4353d8fa4263c0ea40c3fe8a3c0589fa3bfadaea372c440a3491945a30692f0a2fd9138a2e2bd98a2a89f32a2a212baa25f9f20a235de8ba1fef82fa1f3a9ada1c674a6a1c64a8aa1b751d2a1b2a572a1af63c7a19872e6a18a0fb5a17b316da150b30fa0ffbe86a0f0d67ca0ebadcca0c8151fa0aa5d88a081e824a07d58d5a02f7e99a02177849ffda9b59ff788ff9fd432069f9a0f379f7f98bf9f6683e59f384a329f34f6dc9f2dfc389f2a71269f0047a6
  | 6, 22 => 0xacdd1c3baccb4d93acc7cbc8acade7ceac909b40ac778967ac5c9811ac58ed2bac4461baac401ebaac21d46fac179c01ac13528eac092051ac07d508abe385f9abdc9c9aabc323b7abb94809abaa187eab86ccdaab6d8ab3ab5846e0ab5134f3ab3792d9ab26e145aaf972f6aaf0cd61aada6b84aa7b5647aa70c84eaa54cce7aa3c1d2ea9fceee3a9f08a16a9a36cb1a959f9bea957650aa9550c6ba94b300ba931a825a92652a3a9188130a913f03da90abda2a8fb4906a8f9c62da8f44fbea8c1066ea84d8903a7e202c5a7b37b96a7a4673aa7624535a749d23ba747cebda7158fe6a6e0c42ea6ddaff2a6c87843a6a865e3a65c5559a637a0d5a612a4b4
  | 6, 23 => 0xb36186d4b3375494b3059859b2f593aab2f2f20fb2e88c22b2d57375b2bd1e92b2b76243b2b5749db2b1d796b2afdb0bb2a3dd27b27ac599b25e6ddab2223b24b2116580b1f0f1d0b1d34426b1c03a4ab1b4e60cb1a7a584b16da72db14693e8b13ce325b128d2adb1131ba4b107ec5eb104a936b0edb9d2b0b46aecb0b0642bb0ae9157b0a7b53db085e4a8b07bd8ffb061a673b05f40aab04413dab02bdf96afc7daadaf7c8e5aaf7c70bbaf7648c1af6c9d7caf44af26af3dff24af2a4383aefa2951ae9bcc08ae95cdc0ae7d45dfae6916dfae5892aeae3266a7ae2a4801ae227ce1adf067ebadbad0efad9e34a2ad8e852dad86ba4ead6e4037ad47753f
  | 6, 24 => 0xba3e1ea2ba2aa446b9f3bc1db9e8af5fb9cfb58cb9bca21db9aeb543b9ada86eb97f7b00b97c19d7b97a64ebb94e14d2b90ec94bb8f8fc61b8e075f5b8da458cb8be70f9b8b932b2b8b62dc1b8b01893b89e6100b89b007db88902a8b8553a6cb820ef2db81b03c2b81a66f3b817d9e5b81417c9b80761e7b792781cb785fd33b7686052b712ddc3b70e598cb6c09d8cb6b54bc9b6a8623cb67a6c83b630f265b625b744b6210cb8b61bbbcbb6007ed7b5ea934eb5d16e4ab5810d73b55cad32b5254638b4f935cab4e69fc1b4bc7021b4b383e4b4a93a75b479dde1b46d9073b46a751db4565933b447dafcb3f7a87bb3d882d1b3a11441b379d219b36f8b01
  | 6, 25 => 0xc2e0a862c29a51a8c2923671c27d1ff7c274fe1cc2648771c256c1abc24acf77c247c3b8c2456a57c21f7063c216273ec208fad9c208d707c1ea0bffc1bebc18c1a15637c19ce3f4c17980f9c1713339c14af831c13e1e8cc122ec71c1128281c0da6008c0c2442ac05b1a54c0590ca7bffce247bf6964e8bf47bbc1bf425877bf3ea1b2bf3808afbf2c0e0fbf16ad12bed4868fbecd5d57bea9eb32be4c4b61be491ee8be2129a2be0455f3bdcba780bdb93cd6bd858fe7bd243e34bd19efbcbd015178bcf4d8d8bca98f7bbca9122bbc7ced50bc726d83bc6faeb0bc58b30fbc4cf660bc17a11bbc0d0cf8bbb9aba2bbb8f063bb989a3cbb7e415fbb2619f1
  | 6, 26 => 0xc9725678c9629271c9008e79c8d7a820c8c9583fc8be7611c8866719c88154bfc8747b1ac84df7d9c8447acec83ef911c7f8b3dec7ac3e4dc7a5af52c79e75a9c7902569c788d32fc7678797c756fb03c73fc4f1c73129f8c71a783cc7044f5fc6f7aeeec6cae7a4c6c0fe04c6bd7445c6b376ffc6a7f0c5c698fe36c696bc46c68c0872c68af06bc6830cb6c6603c2fc62c08dbc61601c0c5dc3347c5c6d979c5c58859c5ba9f02c57fe8afc57e2f84c56afaadc55130c6c53ba9b8c530dfbbc5117cbfc50133acc5005d91c49ae229c468966ec40b0599c406a1b9c3ecaf6ec3bc6993c3b86d42c39f9f32c38f0f9dc36b6523c33e9083c331b6dec2f20ec0
  | 6, 27 => 0xd21a5b9ed1df93b0d1dc4b9ed1856a96d17f9419d1191397d0d20906d085de35d066651fd04c12afcfe91c8fcfaf4dbccfae3cd5cf9a9e72cf509d04cf402b8dcecede06ce19a895cda1080ecd9d87ffcd8165d0cd813ef3cd7bc5d5cd735c46cd64e096cd631c67cd58b4e5cd37041acd1a403dcd0c7999cd04431bccee59c2ccde716eccd038b5ccc6d1ccccbb6ac7cca59263cc9e836fcc916180cc389c07cc15e8accc0a7e71cbd8f61dcbb11ca7cbaa7f86cb93e03ecb71e588cb583ad6cb4d2461cb31ee58cafe3157cae8ae21cab0ccb0caaaa8a5caa766faca9256e0ca6e8d7eca64f439c9f928a4c9cbba6ac9c2bac8c9a57ac7c99fd69fc97a82c9
  | 6, 28 => 0xd9b55e3ad9809513d973dc32d96b7b26d95c5ad2d955cbd7d94d0088d941b5d6d8dd7f54d8d4ca31d8b98fc5d86beb13d81c5dd1d80b3c1fd7f91da1d7dfd7b4d7be52b1d7b95473d7a88813d7716492d758cdc7d740a434d73f7ff3d72e4c09d6ee445ed6e86b1ed6ce90c0d6b36c94d6b15031d6671eeed614e71ed5a9b448d5908256d56ce811d55f71b4d53e57d1d5323613d4fec2a3d4e86e98d4ad251fd4a192ded49b026ad4881d89d46e68f6d442e226d4360881d429d94cd4063ec3d3fc0a2ad3dc7724d3b8f38cd3b21256d3a5d3ccd3798aa9d3299d7ed313f41cd2ee3b11d2e84465d2bfff95d2827921d2715deed26527e7d25d6b5ad2589f5f
  | 6, 29 => 0xe2dcb610e2c9301ce2c4efd0e29fdcd8e23bf65ce2065f60e1f2e32ae1ba67ace054aec2e02f146ae0122a32e0087f11dff51e1cdfda4cefdfc3c5d3dfb8a0bfdf980eb8df966d64df931cd7df5d4845df56cbe4def81b2cdec3594fdea7f1c0de79a4bdde725288de64a897de4e9ff4de2e4a3dddea67fbdddf9d47dda997fadd914628dd78e61bdd5389e8dd3073b1dd07c639dd03adcfdd0116eddcf6714cdcdf7a17dcce7901dccba810dcc57bf1dcc53a95dc8d030adc638221dc5d1190dc10759fdbcfcaa0dbcd76a8dbb521c5db720a32db4ff324db3a1942db2cc418db176449db12aef6db02d8fadafec81ddaa42842da226944da140ef2d9b83d9b
  | 6, 30 => 0xea3e354eea07eadeea00999be9bbde2be93df339e909e6e0e8f61dd8e8f48324e8ec85b1e8c2a454e8865fd0e849c656e845a87ce834d7a2e8004a91e7f90d79e7ecc1b4e7ae5068e7ad1545e75126cae73e8080e7389a09e72101e6e7084fcae7058c6ee6fc5926e6b9721be6a9fc4be68852d7e6879a98e6847fb2e6804f56e650bdace636c59ae622531ce60bc8bbe5f86c53e5f4be78e5dce5efe57f4f56e5700c35e56a70b6e5679a30e5362e5de52e71ffe529a72ee513e5bfe4f948cde4c76770e46fae44e45c47f4e45a81cde43b5a18e42f8eaee40425bfe3c1d732e38fb035e37907e1e3546673e3409d6be319853de316675fe311aa77e2e0b292
  | 6, 31 => 0xf18ea2a4f182d052f15e3fc4f1522293f14689e9f1231f1cf10a9984f1066bb3f0bdfbf4f0bb3d21f0b75f98f09bc323f09884d1f07636edf066fb45f0028f8fefffbef8efe2f83fefe1e712efc1e4ebef6c6766ef45a989eefe61a3eedaafb9eeaecd5feea7f1b1ee9adc24ee578769ee1b43fdedfac2efedd744ededb5283ced741c66ed50e68eed2e4cb7ed1a5339ecfe3b71ecf01b69ece44b6fece054e2ecd79f60ecb9d53fecb55d3aeca0c8ddec9c0a16ec889059ec5b77f6ec5444c7ec30d88bec24d236ec02a4bbebdda1e5ebd285c9ebae919aeb4fb84eeb3a1e25eb177396eb0c9446eaf0b31deab3c607eab08b6aea84e6b6ea84bc13ea66c42a
  | 6, 32 => 0xf811666df7f132c2f7bf5165f7b5cfe7f785530ef74cdf80f7014457f700459ff6b9c127f6a96552f69df8b4f68c5e80f67783f5f66e977af6371f12f602f2b3f5e2841bf5a49585f5772555f55cfa0df53953dff533e051f51912dbf5175ac9f4fba4a7f4f9e1faf4e5e058f4bf56f8f4aabfaaf4a91fdaf499ce99f41b4a31f3ee5227f3ec12e1f3e0b154f3b91edef34da316f34cb99bf34c98b7f34c419cf341e283f310f76df30b6077f2ed0811f2ec4f5bf2d14906f2bf7865f2b66d21f2b2e1e0f27ba824f274d3f8f268e663f256cf10f25395a7f24fe464f2372673f21b7f61f20b3972f1ff73b9f1fa7d4df1f769b5f1df30eff1a5c374f1a0c301
  | 6, 33 => 0xfe16bc07fe0415f2fdebdaa2fdc24390fda52852fd3c3506fd20e9b8fcf9e8fdfcc1f08dfc838915fbf9cff3fbf13dc3fbe90c5ffbdcfa7dfbb203d7fba843d1fba38222fb99469dfb8d8194fb6e0155fb534a36fb439ac1fb2012a3fb19ee34fabcf2b0faa4ff3afa7ce15cfa77974cfa6b00e3fa619031fa3e68e3fa367c55fa18ebdbfa0096f8f9fadaa9f9fa9a8ff9ea6636f9ea6467f9e72863f9e65ef9f9deed84f9d6ea03f9d220c4f9c5e7f4f9aacda1f9a79597f978394bf967373cf95dd056f93905d9f92b0486f908b37af902ff5cf8eca86df8d11e6bf8ca5d59f8b9091ef8a31c5ef87b8530f8625aabf857a422f84b64c4f84a3846f8306bdb
  | 6, 34 => 0xfffcab18ffe05dd3ffcb6082ffc0ee5cffbc9011ffadfce3ffab6fc7ff98b2d2ff75a1eeff5ddf59ff4c6bb8ff4c5157ff18b6cdfedde841feb9becafe7f2996fe6b3c8cfe6579bffe6482abfe4a8b5a
  | 7, 0 => 0x2100ebab20a3a60d202c3c241f4d06a41eb71bda1e68f14e1e4218c01e1e6ccb1d3015511c5d81641c3278921be1f9781bb39d141b53de3b1ad67adb1acbddc71aaf9f311a404ce91a0469c919876df1195f74301944d73e18d4033b1886e889172a91d01717584a16efb456163e719b14c1a58d145db8a31444a9b511e7cd94104f9702101b59110f85a7b30f7852890f58b4be0ef334200d9783eb0d269c4a0d0dde120bf45c850b8b0e640afefb050a8bed6d0a2114ba0900182608f8b390081de5f405cb81d605cb228a0599a84b044e6677036b99820367beeb02ee9daa0205d3ff01fcf0900182928b0165ceae0112603d00abb66f00a1405b005bada7
  | 7, 1 => 0x3b801f053b287f753b1a2ded3aa0a12e399b0e05390efd9138d1056b37eb375337c9d5d936487f013627e8cb3537f89934d6177a33f9da02337cde2a337a6745332976b233054d3b32b10830327c7d0432624a783226d5213159427d3139f6ef3120cccf2fa6a07b2f9ed8a72f9824cb2f8f29322f563d172ed2432c2ec86fcd2e496aee2e2278742dc3c7bc2d3836de2ce64b1b2ce410e52c7bfa4c2c3cc1332c10fe662bb164252baa31592b4bd4102af4f3c32a3149d12a0c73222962e93a28384c9b27f405f927d7af5b270d52a32682b4e42673c9ce25a9ce352548fb58251a2e00241d2fd823b7f5d722f5885f22ec1f37226f235f2124bdb421232dd1
  | 7, 2 => 0x5b9ff6d75b7480375b4da48d5ade524559f0cafd59e07bb95972089758eee86358bee1c658b947c558b41099582358b85791265b575860645732413c57020a4e569534755636ac865610e49555fcae2f54eedf1651b16e515105c3a04ed059404ecd458b4e0f42f04dff09a44dab238b4d8eedbf4d4c88cf4c65983e4b98d5004abf1a164a751f1f4a19f4e5499f19ae494068f648cb8ba947dcd74c4691519545f44f8345325ae34508b67344b1ccd144460e5c44099ede43bf601d433ec291429514f94294d34c41cac51741b06599413f45b7410e0e7040a3b386409c766e4090f4b5401671513de862883dc29e753d6b66b03cfa3ba43c618c953be43ee6
  | 7, 3 => 0x80acf2d57f4135bb7ed29f3b7d41b43c7c198fe07bdf91897bbaadb37b13a5737ad1c2707aa3c0637a96a99b7a88149579ce14df79bff56a798c9eea7985f713794d8385788d0285787827fa7839cd7a77e3282076fc678f76e6845d76b2c6f1761bee36758981c7747577fd7276daf27192843a704f405f6f6675296f52180c6ed843656dcb11836da1da9f6d7c93306cb46a0c6c7434ef6b3e973e6a1a9a796a0f53d06a00ee9669393e0e6921a5eb6888f6dc68884d4767f9105866c80b75653667d8651a294264c593d5649c40aa643375bc620f626c61ad965a60f092d460d834c35feb0c005fe3e2c85f5fa4595f542ded5ee01e1c5dce1aad5d14cb61
  | 7, 4 => 0xa2e90667a0ffbe86a0c6a72a9ff788ff9fbd8aa89f9677639f6683e59ed5c8239eb03ec29eafbb8f9e0ad3b09db09a989d51c5ee9b320d2a9a91924999574d219956c53d98d9c96598be557698459a6297d0469897c4fcd69775679497204d55969046ad967ced4496134ad595ea24b1951bcd1e94c1b63c94631e2893d0639a93871545933610cb92bc0a07928b07269282389a91ef972891af0a4290522e0e8fea2f118fd6f0de8e58c91a8d9537d68cff9f0a8cfd18e58c5054668afb7ec68af957958aceb9468aa3ee9d894788458852739a87cc0abb87c081bc862dcc4c861f6ee9858bf50a856ec4e783b3fb71828924df8233f95e81ac13cc817645f3
  | 7, 5 => 0xc771c7d6c72d62cfc70fd321c6bd7445c6a98a84c692d749c68eba89c629fa66c5f6e68fc57e2f84c50133acc44ff00ec2a4578bc1ca31ebc13e1e8cc0e48d2fc0c3c02ebeff6a1fbe5d097bbe2129a2bda7e030bd0f3121bb5360b3bb4e45babb2619f1ba2aa446b9d991f0b9bca21db99876f9b94d193eb8651bf4b7cc6ce5b79a6cebb750cc4db67a6c83b61bbbcbb60b817eb479dde1b447dafcb42d447bb3a11441b2eed09fb2df212ab1793095b166c5ebae6916dfae1a988cab845ac9aaad701caaa6de28a99603b6a9550c6ba92652a3a8c1066ea7f95c36a78aa80fa7305970a67660daa5b49906a3d4c07da3a04b14a3868a3da323d1d6a3098e65
  | 7, 6 => 0xebddf4f0eb0c2bfdeaf3f0adea8783a3ea56ee67ea18036de822043fe7ad1545e72101e6e708ad03e702f0b4e6a9fc4be66f4d47e5537acfe5249f21e4c76770e43fecd5e3c1d732e39d9898e23bf65ce2108f91e2065f60e1e6525fe185d94fe14111c7e0f329e0e0632a72e054aec2dea8d90cdda09adcdc431513da226944d8d4ca31d8b6a7a5d857ce59d7be52b1d72e4c09d704a15ad5fe33e3d5faf238d59c4180d3b21256d2bea29ed24d0f9ed210ff83d1df93b0d177937fd1191397d089c182cf0e756bceda4d2dce30270ccd133ccaccb48c12cc003137cb977c60c9696d97c93de1eac8ec71bfc8d0be88c890f98ec85e8718c853c2b0c7d0788e
  | 7, 7 => 0xfffcab18ff343c92fe0448a3fdf10938fb534a36fad67edcfa77974cf8d43880f7aa0c1bf75822e7f74d31f7f66afed4f467baa1f26747dff24fe464f21735f1f204cb47f0f81934f0bb3d21f09ecd18f09884d1f043348fef75757feea47380ee5ebb01ee3f4a8eee343dd0ed4766b6ed448ad2ed1d6cf7ed04c123ecca6adeeca0c8ddec719de3ec65f564
  | 8, 0 => 0xdda09adcd3b21256c2a4578ba323d1d68cff9f0a6921a5eb66c80b75433ec29136487f01
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x180a206000180e206000180e204000000000400320022060031402204000080a206000080e2060030406204002400e206000000000300310402040000006101000000210600420c1206000280e20400324802040031440204001000a204001000e204000000000600000000000004406204d524002304000000a103000000610000000000020000000001d5048c1304000000000500000061030000002100
  | 1 => 0x400e2040000008100002400e2040010402206001400e20400104402060004406206000000a10000204802060024002204002100e20400410c120400210402040031006204003100a20400310852040021484204003440220400000851000014002204003140620400048c12040032402204003140a20400028062040032406204002140220400100062040021406204000440a204002000a2040040085204
  | 2 => 0x400c52040021480204003200220400000401030032006204000080a20400420c1204000180a20400124482040032440204001040e2060034440204003448020400344062040032080206000000610400304042040030402206003440a204000280e20600214022060032006206003040a2040040049204003200a204003208520400100412060020006204000000a1010000806206003240a204004100a204
  | 3 => 0x400c92040004006204100280e304001440a2040034085206001040a206d5140023040034402206002140e20400214402040032080204060400e304000000a1040030406206002140620600000c9101003048520400204022060021002204002100620400214c8204000080e204002140a2040024006204003100220400300062040010406206100180e30400400842040032084204003440a2060000806204
  | 4 => 0x84104002040e20400000c4104000000410400000851060034081206000000e106000000a106000000e10400304412040000080106003040e206000004010600000c0104002040e206000000610600000c91040032041206003048420400320402040a0400e304002140e206003040a2060021484206003200a20600340852040020406206003040220400140022060021080204002000e204003000a204
  | 5 => 0x1000a206001000e206000004110600404c82040024406204002440620600000c8106000000810400000c9106000004110400000c510600304c520400000c810400000c11060000081104000000e101001040e204001400e2060000080104001440220600404c420400324c820400000401010000002104000004010400304c0206000008510400314c4204000008110600000c5104000000210100000c1104
  | 6 => 0x340062040031006206002040a204003240620600424c1204000004c101002100a204003400a2040031402206001000220600414c12040010406204000400e20600340022060004006206001400a20400310022060020406204003040e2040032402206002440220600000041010000084106000004910400314c420600324c4204003140e20400000021030030006206003140a206003140e2060000048104
  | 7 => 0xc010600000c4106003240e204003000220600314062060010006206003048120400000c11010034406206001040a20400304c92040034006206
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1060005000408070605050403020100
  | 5, 0 => 0x151a19180b0517001605151413060612050a11100f0e0d070a0c06070b040a09
  | 5, 1 => 0x62d0a2c0a2b2a1c002928270d260a000c0a25240a05232221201f1e1d1c111b
  | 5, 2 => 0x130902063a0b383938370136042e35310b340713330405321f00310a302f2e06
  | 5, 3 => 0x3f0700340a162d3e3e3d071f3a1e3c110b0a06130a0a0506150a02040b00013b
  | 5, 4 => 0x15074542222b050a44420b001a4300043e424101150005021e3a380a401c0604
  | 5, 5 => 0x492b040a0a09310a0218150048070b47010a1e200b002f4702460b2a1906183e
  | 5, 6 => 0xa38181a4b002b0506061305070a1e1c2f38490b434a070b0d09170138131a0b
  | 5, 7 => 0x3d01431310531052511e1c5000074f0b4c4d1c38054e094d000b0a0518020a4c
  | 5, 8 => 0x132f184357560a384c070a38040704420c040a0452551f540013310b184b0554
  | 5, 9 => 0x4c45153810600f4a5f581e281d1c4d491102245e095d5c005b22005a47595806
  | 5, 10 => 0x1f04181e06182c001c1206130a2c0a43120a020a4f0b1706010b611200005c
  | 5, 11 => 0x502150b0a061e652a04382a600b42520a644c073e4305430b42382f631c0762
  | 5, 12 => 0x61062f0b3e0b0115070e1642186805193e18670500150115066619041a182f5a
  | 5, 13 => 0x524204666e026d6c1c1b0a0705020a01150a6b6a0217691d500a5f521e285424
  | 5, 14 => 0x101e5f0a71064c0a094c1104060a0443702d0713010443360a5f285400556f1e
  | 5, 15 => 0x13061e617173430118040a43007043000a34061315160a0a721306051e09523e
  | 5, 16 => 0x60b77113e760b0a021e4d0a002c38750e150905213a70120b0a74432d201234
  | 5, 17 => 0x72a000a0b38180652000b0104150a074d0a5a70380200580106022d0b00560b
  | 5, 18 => 0x15007042010479130511090a0a0b051e0a1e1c00062202150a05780416191318
  | 5, 19 => 0xd150a380605193a0018581c7e0a007d6a0a0738157c062d7b01127a3d0a435f
  | 5, 20 => 0x587c52814702604201433124052c4d0b80145f0e2844193e0a18297f0e6126
  | 5, 21 => 0xe8307432e490b0a1913180649823b092f00320143070a190a320b0922040b1e
  | 5, 22 => 0x4433e73013405383a0e062c0a0a880a06872f80860b42858449024a04281643
  | 5, 23 => 0x5b0a17003e071e0b0252060638540b054c048a0b0a5f3a1804003805005c8938
  | 5, 24 => 0x10415003e240a381738054d3a42108c8b0b49050d05044d60045b18053a0a1c
  | 5, 25 => 0x40b0409070720000a20065f06040538003661040a4a62610401501817131b10
  | 5, 26 => 0x720a0a000b0601195b0a0a1f1e0a06000a11028e4c4c1e4c1d061c1d1c028d18
  | 5, 27 => 0x51020a1f011d1e011524540402
  | 6, 0 => 0x1c049405491d2c0a0502930a0a029002048f92040a9104900a908f151c0a0a50
  | 6, 1 => 0x90040402129c9b15981d0a9a0b1c019952999890970a0a0a961c158995246a15
  | 6, 2 => 0x90a3a2421ca115020450a0989b041c9f0a9e151c1c0413120404159d90060204
  | 6, 3 => 0x47a7120200500aa6900006040743739813a5900a10123805a40a900aa00b040d
  | 6, 4 => 0x9998043499aba215aa068f500a0b0a700a0a04159d971204a9a9120602a80b99
  | 6, 5 => 0x73150a040200150a3450901c02067392aa12990b1c0a151f1e8fac1c0a150204
  | 6, 6 => 0x190a1318050415040ba01204a59f3f045043a0020b9390980b903812040a1504
  | 6, 7 => 0xa0d73ae4d122f0aa5a29b6aa0a80a1d9fa50950012f42a81250240a0243ad1c
  | 6, 8 => 0x4915b104020b0a730b987b070b99b08fa91caf1c0b02109993a573060204120b
  | 6, 9 => 0xb49136f430a428f9d151302a2b3aaa9a8730a7305150250490a0a900402b28f
  | 6, 10 => 0x643970b0493020a0a0290b79bb2a7b60ab50405324922970204021ca7b4b042
  | 6, 11 => 0xa0a0b0b1c989b3b1c0a991c43070a05044399980199ba0612b912040404b89d
  | 6, 12 => 0x40473bd1c500b73131c0a54130b99b1bc06b6024905040bb3730404bb121c0b
  | 6, 13 => 0xb0b12980a0a0a9d90043b1212049004730a04c0b3190b04bf731805be2a1573
  | 6, 14 => 0xb9f900404130b0b97047399139da593a0501c9d15a70515150a0b04c206c104
  | 6, 15 => 0x980a15989904101c04040b051c98a020041513580b0a9002050b34980499aaa3
  | 6, 16 => 0x50ad7a73b7c30a5550990a0dbd09a00a12b94c029302ad0a38600438029b9012
  | 6, 17 => 0x47010e000a130a0b730d0076999f9b022f0973130400150b09b3500590101c99
  | 6, 18 => 0x1c0a04040a0d0412381fb505c598021c0a01c4a599049810130a7773019d1c9b
  | 6, 19 => 0xb202500a15090b01a08f0ac6041c0a15040412b91202991c0498150ab710739d
  | 6, 20 => 0xa1151200c7a1a215131c900a0404029092040b0b044907150713a399a8b9500a
  | 6, 21 => 0x989998a8041c99045019b304b11890040a120b0a05a40b9305041250100a0405
  | 6, 22 => 0x26c0a1c029838a8990ab1a8015043425002b3040a0b13a604b304155c9b1200
  | 6, 23 => 0x9f9b12a004730b5cb50b3a041204a2a0980a040b0a020a040a736dc8150a4d95
  | 6, 24 => 0x50970490bd93c9060112730a0ba5a0993b06121c3da01cb912a04c010204a79d
  | 6, 25 => 0x21c906005b3b6980a0b050b150bca150412b5a1a0a329990b0a122615130a90
  | 6, 26 => 0x9095a8b9b315bcad500a0a02cb60b312730b0206191217b7a0181c120702b50a
  | 6, 27 => 0x713cc02130439130273a8120d1c97b9b7901c4b12b3b2091c157315a709040a
  | 6, 28 => 0x5904e18cd9f1ca093991c9ba0b504b9020504a0cd0b326ea099731510a75073
  | 6, 29 => 0x150a00a90b956004cd151593a0050450151ca3121215b70b0b02023f0b02980a
  | 6, 30 => 0x40406040b0aa043a5931290ce9f8f389050ca730ab01c989ab29099153f0a0a
  | 6, 31 => 0xab35ad090970ba71c04583a1c04bdcf1c001c9705a91c310404040bbd020b0a
  | 6, 32 => 0xa8041298055012b39800c997a2021215b7971c9da33fb90298121505021207cd
  | 6, 33 => 0x7315b50bc7b3a015431342b70a97020b120b131c041c38a11c1c500213990ab5
  | 6, 34 => 0x2050a0a00abb61c900a1da5509043b2900ab20a1f2404a31e0a9fa015153d0a
  | 6, 35 => 0x55004d38f040b151fc0021e04a0155243a304a40543d273970ad190bd048f04
  | 6, 36 => 0xbca30a15730a970ca7a3040b9704b9c73abc2a99430ba760b50abd1c15a40404
  | 6, 37 => 0x12980a95b290040a128fa00a0cb54ca7d41c5a130204050aa2c958b34d900a97
  | 6, 38 => 0xaa10507b2040604130415060ad5bd500a0a430a2f730a987b1ca20a15aa970a
  | 6, 39 => 0x50020a0ab704043f15a602a8cd027315a0133a049090029d0a074307a01c0a43
  | 6, 40 => 0xb43b70a0b13990b0412a006c91373b2020704121802a5159012120ca80b9004
  | 6, 41 => 0xb0215159019a9900418060443900b1c02120a1c1c4350a00a15090404a40a98
  | 6, 42 => 0x5002a79c1cd7731f1cb3a31e04159ab699a0541c040a978fa74390bda202add6
  | 6, 43 => 0xb2d90497040a3812041215049dd89307500aa7a8b573900243930a04060a9a1c
  | 6, 44 => 0xa20bab150490129f04b2a5150473120b04040ac712ab9d0450980b98049038
  | 6, 45 => 0x9f0b3c389a0b1ca41c0401070a9004020a130a0290a595b51898020a1500b504
  | 6, 46 => 0x3d0aa758230bbc002ab9a0900a0ada020590ad0aa015125a1c414358120a2a0a
  | 6, 47 => 0x5a12900a0204581f90970a0ab9b11e05b31ca87c1a0ca70a1c2b155a00250412
  | 6, 48 => 0xa50412710a909802040a9904170b73041293bd040a0504020a151204a0040a0a
  | 6, 49 => 0x5043185021c04a000a22c0b15dca70a02439904020ab943120490db7b1cb204
  | 6, 50 => 0x1204a0bd0a0a0a040a04589090b79a95b5150593b00272041e1f04021eb20b99
  | 6, 51 => 0xb0b93a60b0a9bc49b12dd0400b99f01090b939804500499057b9004c09f09b9
  | 6, 52 => 0x4de9954060200b3040b1c04b60a0a09041c90730a15540a0b1c0a151c045b99
  | 6, 53 => 0x4c0ba87399120b155073ca02150402190bbddfc4180592b91501040a01b104bd
  | 6, 54 => 0x209909015040ab91c999b43120a000a43040b737ba098990550c9a30a900402
  | 6, 55 => 0xb040a0202040ac79f040a150aa2040a8d111502abb0e0b30aa00a904368a0bd
  | 6, 56 => 0x10a9204b3b60a421505a8bd041d02735099b90b2a029302240a9f0b041c9990
  | 6, 57 => 0xa38170bb505130a5c9712a87b02975004733a1773125a9912e10a58a3a2a599
  | 6, 58 => 0xa0a13730a2c041512a00250e30a930a789017980b0ae2439d0b8fbd041c38a0
  | 6, 59 => 0x4a9171c1c9973150b93439ba2a79c0b04040b2c9899a74398040ab20500a105
  | 6, 60 => 0x1c050a1c501e0a093a0438b09d05909050b0b11573aa990ba9120ae400c7040b
  | 6, 61 => 0x54a71c9d002f9799050402041504120a0ba7980b0212509004179f99500aa843
  | 6, 62 => 0x50900235023a041c4205e604040a930a5090a01c33979704e5a504501c380ba7
  | 6, 63 => 0x1c92739f0aa20200040b3404991d05b149040592e7a78f60a302150a02150215
  | 6, 64 => 0x1556a005990299b8920aa61593055005c90a42050b8f1c73921c98020a93c999
  | 6, 65 => 0xa8061d83505b349099909f5024a8150b50041cb005e95090041c120404049de8
  | 6, 66 => 0x1d4c990b041c0b2f5007a7982c044399040a0ba2041e241204190a049b6a0b06
  | 6, 67 => 0x698a990a120b04a699520a02a5730b05129813a07390a1970a6a650aa8020490
  | 6, 68 => 0x97b90505980a17040199bd5f1228060a0b900a98
  | 7, 0 => 0x730b1c040a73b1040a12a850b20b0412b6020ab59f990ba312900b040bbd0b15
  | 7, 1 => 0xb50bd0a9d040b15a09d1504150ba004040b041c0b0ba01cb71c041c040415ea
  | 7, 2 => 0x215049904ea0a0a90eb0b0b0b9fb20bb7049f0b1c901c15b5040bea99a31512
  | 7, 3 => 0x4bdb21c9b0b02a0020bb50b7399a3b11c0a0b731cb70bbdb1041c0a0b040b0b
  | 7, 4 => 0xb1cea9899150a1c90b3b28f0b0a151c9d1cb70b0ba0120a04b5990ba31c1c04
  | 7, 5 => 0x12a0040b0a1ca00b0beb73b215b10b900497151ca712040b049fa30b15041c04
  | 7, 6 => 0x900a050b1c1c0a1c040b0b1c1c041c1c0b0a1c12930204901c0a0a0a040ba00a
  | 7, 7 => 0xa020a04971c0a04a79815990297041c1c1ca7eb1c0b0b0b0b02901c50500b04
  | 7, 8 => 0xbeb041cb3040b1ca50a901c1c0bbd040bb7b6eb0a0b0bb50aea97930504a004
  | 7, 9 => 0x1504a5971c04901c93a70bb2159fa20a0a1cb5150b1c5004990ba30a50930bbd
  | 7, 10 => 0xb0b9899b304120b0473050b0b150b9d0ba20290040b0b0b1c9b8f9d04970b1c
  | 7, 11 => 0x415970aa51c730a9b041ca50ba8500bb105b6041c1c501c04040a1c9012b315
  | 7, 12 => 0x151c1c040a9b1c98990b970b0a041204a20404a21c150b8f978f1c15b30b1c15
  | 7, 13 => 0xeb0b0ba50b731ca850980b990ba80a50b60b0b1c9304b61c159b150b0b0bb31c
  | 7, 14 => 0xb730b0a9db793a01ca2ea1c0b0b120b0599048f0a9b1c0b970b0b041c04730b
  | 7, 15 => 0x41c04
  | 8, 0 => 0xb0b0b0b1c1c1c1c0b
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_28 roots_28 5 s ws hint
  | 1 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 2 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 3 => checkCutEntry dom_13 roots_13 5 s ws hint
  | 4 => checkCutEntry dom_45 roots_45 7 s ws hint
  | 5 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 6 => checkCutEntry dom_60 roots_60 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_28 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_13 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5_512 : ∀ i, 512 ≤ i → i < 526 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 512 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 526 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512))))))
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
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1105 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1104 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1105 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256))))) (range_split (range_split (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400)))) (range_split (range_split (range_split z6_416 z6_432) (range_split z6_448 z6_464)) (range_split (range_split z6_480 z6_496) (range_split z6_512 (range_split z6_528 z6_544)))))) (range_split (range_split (range_split (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672))) (range_split (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)) (range_split (range_split z6_752 z6_768) (range_split z6_784 (range_split z6_800 z6_816))))) (range_split (range_split (range_split (range_split z6_832 z6_848) (range_split z6_864 z6_880)) (range_split (range_split z6_896 z6_912) (range_split z6_928 (range_split z6_944 z6_960)))) (range_split (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024)) (range_split (range_split z6_1040 z6_1056) (range_split z6_1072 (range_split z6_1088 z6_1104)))))))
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
private theorem z7_304 : ∀ i, 304 ≤ i → i < 317 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 304 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 317 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 24 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 24 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 8, 10)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (18446466930939309040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.or, [1, 2]⟩, ⟨.not, [5]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [12, 13]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129259__k11_aux

theorem PEqualNP.Outside.V_meta_129259__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466930939309040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466930939309040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129259__k11_aux.upper, PEqualNP.Outside.V_meta_129259__k11_aux.lower⟩
