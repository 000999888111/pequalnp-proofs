import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132816__k11_aux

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
def goal_7 : Nat := 0xc2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2c2
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0x42424242c2c2c2c242424242c2c2c2c242424242c2c2c2c242424242c2c2c2c2
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xea42ea42c2c2c2c2ea42ea42c2c2c2c2ea42ea42c2c2c2c2ea42ea42c2c2c2c2
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xff42ea42ffc2c2c2ff42ea42ffc2c2c2ff42ea42ffc2c2c2ff42ea42ffc2c2c2
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (2, 6), (3, 7), (4, 6), (5, 7)]
def r1sG : List Nat := [0, 3, 5, 2, 3, 4, 5]
def r2sG : List Nat := [1, 1, 1, 6, 7, 6, 7]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470182657]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944b9c4280c26eff1f41283130f
  | 4, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55f0eeccaa0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x889c54e346883
  | 4, 0, 0 => 0x1113
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x14e4bc6ab1b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1478ffe2b87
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_7 == dom_7) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (2, 6), (3, 7), (4, 6), (5, 7), (39, 7), (32, 33), (35, 33), (37, 33), (34, 38), (36, 38), (39, 38)]
def r1sG : List Nat := [0, 3, 5, 2, 3, 4, 5, 39, 32, 35, 37, 34, 36, 39]
def r2sG : List Nat := [1, 1, 1, 6, 7, 6, 7, 7, 33, 33, 33, 38, 38, 38]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 2
  | 4 => 9
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x219e10d1175e495f
  | 4, 0 => 0xe7213d63cb872bd7c7fb9dde87ebf7b47cde2aef6d592d15586896512ffd691d2bf21732
  | 5, 0 => 0xc4a547d2ba6e77cea71197399b5b93198ac538fc661cc8033bfcf2ea195b4b5b
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000e0000000e0aa000000aaaa000000223300000033f0000000f0cc000000ccaa0000000a
  | 0, 1 => 0xf0000000fff0000000f5500000055fc000000fcc0000000c0ff00000055ee000000ee8800000088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x24332103
  | 4, 0, 0 => 0x753f472d34e15f4e2154a21d47cb54a21547298476154
  | 5, 0, 0 => 0x721b557c21550725340721d47215d5721535729155721585
  | 6, 0, 0 => 0x72154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe024c49b5a6c455974e4aa6a692
  | 0, 1 => 0x2c6ff9b64a7efe8203fa9bb7a292
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc038f81f5c7071c1f8f8e3e0707
  | 0, 1 => 0x1c1ff07e0a38f8e3e3f28fffc0d0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 13
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa1a9fbda99c59cf695f3f7ba8bc539667be12bfa76e5fe7b7379ba59702b27da6ec2c0b3630cbc93472bb1a82ffabb1e1e5b4ca9
  | 5, 0 => 0x76e5fe7b717e631c708f56695e2627a44bb5933c3e9727f5385d57c42b6625b42b3eec7d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa1000c20008402088000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30a3013440
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (3, 1), (5, 1), (2, 6), (3, 7), (4, 6), (5, 7), (39, 7), (8, 9), (11, 9), (13, 9), (10, 14), (11, 15), (11, 43), (12, 14), (13, 15), (13, 45), (32, 33), (35, 33), (37, 33), (34, 38), (35, 43), (36, 38), (37, 45), (39, 38), (39, 47), (40, 41), (42, 43), (42, 46), (44, 45), (44, 46)]
def r1sG : List Nat := [0, 3, 5, 2, 3, 4, 5, 39, 8, 11, 13, 10, 11, 11, 12, 13, 13, 32, 35, 37, 34, 35, 36, 37, 39, 39, 40, 42, 42, 44, 44]
def r2sG : List Nat := [1, 1, 1, 6, 7, 6, 7, 7, 9, 9, 9, 14, 15, 43, 14, 15, 45, 33, 33, 33, 38, 43, 38, 45, 38, 47, 41, 43, 46, 45, 46]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 3 => 3
  | 4 => 111
  | 5 => 1380
  | 6 => 1724
  | 7 => 346
  | 8 => 22
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd024f236b35de95812d8c957
  | 4, 0 => 0x6730f1f064669995643f468562a8f1a75ea0c15e5ccc27f859b5f79a596217675794730b56e6424d569ec525525e8cf25203297b50ead9ab50e74fba4ef7fea14a7049464a14e5cf48ce362e4547254144b8775e40564bed3fc89ef23eb075143dacb9e63bbb4a7b3af3a5213a7509ea3a4f6d73387ed55e36f9698036a6ddb83678c1753549c8f832c23a893066b0262fc3b0d22d6f66fb2952899925d675152560f7362055026c1e7ed60b1c3c13281b71e99a1b1b65b01a1beaaf1791faeb1757568c16f75cf914a31c8e142f3695115c02621049e681102a61630e66ac7f0cd120e10a8c57fc094f7640087efd7e07474c9c02f36616024648070029742d
  | 4, 1 => 0xf00eeb01e81fd06cdfe466a3dd1afe50dc7435a4da8ad792d837e57ecdb378e7c87c697bc3f4b420c39950a9bfba999cbe363d3fb94a6e62b4404de7b3666e76b1de88d5ac89cc4fac520a3baa1690f9a966e2a9a50a73dda394d4bfa15021b3a0e61b939dbe32de97e97ac19674497f91a832e3915d3ee88cc465038cb18cde896efb3c8758110b7e78c3d37afc39237aa46827766db173754d9aa1744afeb96fc0c5936eefe60e6b4807086a6830b36a0ccd3c68da67176786e302
  | 5, 0 => 0x6f2b5e4068e21d20670f6bc066ee75b065c03090647f773063c24d30631bf700631958a0624ec68061dfc9705d6321305b67d3b052f3b770529ddef051f0b4c04afadea04544a73043d00ba0432f78e0407bc5e0406715e03f1f68703f0f666038f8be0037eff7c0374c1c703664ac20350807f034a1d9303127a1902e717e702df8ba502bdabaa02aeb3ff029614100291de3d0269776f0243d8e0023a23f00215b14e01f68b8e01dd2b9f01d5a5d701aeb12501aa0a1501a99541018dddea0178fc120170b88e015d2845015077d6014ea69e0141d396011d70df0118e7920112ccae00e5ed3d00961d49008d889f008925d20037bfef002044b80012f3a3
  | 5, 1 => 0xd9b501f0d7133af0d627fae0d61097f0d4f09520d1b23130d1906760d1520d30d0870d20cf7a48f0cdbc6b00cd5ba060cd556730cb423380c8971860c48375c0c16f0e10bf65e8c0bbd0ceb0bacef850baa76280b46ae390b1382ad0b1146ca0b0eb43e0af3f8cb0ae59d170ac724260ab94ae50aa7ee770a893b390a892bec0a7ef5670a7b19d20a27a7cf0a20c1870a1c01eb09f9552c09ef494009e91a7209b2ed12097daf3e09784941095c96ac09469fc80937634509310e03092ea49608d4f39508b683790864cbe60854dfdd0854115508421281083ba51a0837dadd08148bbd0813ed8607f8adde0794242c0779d1eb0752b528073f59b00722b65f
  | 5, 2 => 0x14bf28ca14b8f6dd14aaa9ea14979c611470a26d144d7f4b143587cd14295d1f1412602913eeb1b013d83f2613a25e30139df8e71378ef8d13640cee13159bae1315227712eb57ac12cdd98812c5cffb128e3d4c1285a258127a3609122b05ed12212723121b76f41212552311ee7a3611c5401d11c1b62c11a65031119aefda119693d1115c02621153d36a113e04ea1113196611117d9810b876d4104ef724104da54e1049e681102a61630ff1cd100fa8ef620f98be3e0f7b9eec0f6d377e0f582c220f49110e0efbd07d0ee9d37c0edb32ea0ea8337a0e9605e40e79e7900e56ce0d0e4cbcac0e44e3c10e0202b80de9804a0de640490dcfa23f0dbf3497
  | 5, 3 => 0x1bac52081ba745ff1b85c99d1b628d2c1b4f75031b1d52e21b03a2cb1af614c31af04b131aa6f51a1a8e38d41a8decfd1a7bf9501a6894871a3d77f91a2e5a801a10c38b19d4d86519c1b17b19b969c519a50bc1195bcfec1945e1d1193edb1c18ff1cfb18fb220f18ea7e5a18e4447018bacbe418af17bb181b0db517bb2f6117b971b7179babe6176160fc1758ce461757f64b174b5abb172cc2031727dfb116f572eb16bd096316ba75ee16a9689716993800168afc8216416704163312ce161a6230161164ae15f1a1ad15eb922a15dfa52215b193c01599ab7e1595499f15939ace1561a4d6152a0458152788f1151356cd1510fed21509d3da14e0977c
  | 5, 4 => 0x223b85a62233900e21ce4e9121aaaa01214ad379214590ad20ef4a8c20e0159c20d3183c20d1b13120907bd620652953204e71112045849420168e4c201240f62008ff5020006bb41ff78d981fdc47971fadaefb1f9c9feb1f90ead11f8e77a71f8d9edd1f6ccb481f6ac25d1f3319b91f1791021f15fa291ef72a831eed853b1e93c84e1e86c6ba1e78a1af1e5f9d811e3f81531e2478a41e04b44a1dfd293d1dfcceaa1dcd972c1dca182c1dc15abe1d6da7011d5eed8f1d312ec51ceac9db1ccd95871cbddb521c9c8a891c94475b1c91977d1c7b59251c71cf551c668a9d1c62f69f1c6277db1c4895b21c483d071c0785331bf1fa811be510a31be43296
  | 5, 5 => 0x2a37ffb32a1f622f2a1deb982a0617332a05c55e29ffd89329db428f29d5515d29bdb21d29799fbf296f77972928f57029236d43291e0133291913ce28b0f4ec28960ed5284a1ea6282155ec280f61fa28058c0c27a898da2781d9af277167dc2761f14026d7c722267bc607261c234825d6751525bd6e7125b7955125b428272577a32c2572411325662fd6255dcc9024f9775724f1469024eba1db24c9b7252493cb20248e506a2471e629246dfa88243386d52421675d241c41a523faa9d423df6a5c23ba159f2398101f2371b724236e0b4b235dfe57234f2b3e230353b722dc33a322dab2da229a77f422929657227f9a62227e0568226efb10226b3e34
  | 5, 6 => 0x3212d2643205991d3201d06531e125ac3180c698317acda031622102315aa50e310b11c530f6d5b730cc5e3d30c9e4cb30904cf5301910452fffa6692ff1a9912feb7fd12fa43b872f9f757d2f6f1a1a2f52becf2f4ddf9f2f38649c2f32efc82f13ed722f1282542ee930052eb889fb2ea01bea2e6e6c192e5efb6b2e484a942e0378422de89d292dc3cc222d8b1d092d8ac1ad2d755fbf2d6f66fb2d6e5c2a2d4d0f9c2d4662062d3831c02d2fb9922d06b42d2cef93482cde7efc2cd0ff542ccc452c2c1477fc2c0b38ef2beda05d2bb017d32ba25c102b7698232b0a8fcc2b0367d12aa4fb9f2a77332b2a7437c82a72665a2a69097d2a5affe22a51cb4a
  | 5, 7 => 0x397e216c3976aee739666faf39565ecd38ab2e2f389be31a38667db0385d9e243846fea2381193d037dd4bf3379d2feb377cf8cb377872483747fb803724b259371896cc370a847a36e8b1ef36e4e93736c69a6c36ad77513671769d366f6b5e365da75d362bef013608800b35f533d335f2c8eb35da079035d9ee89359cf99e35906ec5357850bc356578fc3551a9ae354d569d35458ecb3525cd1c34f1cb5a34d3842834d221ab346e4836342829bf33f0919833e053dd33bed1ae33b83a6533b76f7933a438c1339ba2cd332efc8033271255330e88e732f4c40f32b092ed32922a10328fc8533282cf1f3279ebed3260fc94324bcc6b322fe9ff32276ba8
  | 5, 8 => 0x40ad272b40a8bc0b409be903409a8d9a40978b3440903425405f1c2d40547b684050b6003ff8e5043fc0df403fb6d3543fa597093f8e43e03f8ab51f3f6a5a7c3efc63e63ee9ff313e73e5a63e65479f3e4a4d1c3e47d47b3e45c13f3e2c55fa3e25e6853e14f3e63daa33703d8976b43d5b14c93d113fc73cf89d823ced0d443cebff273cc788333cbad57b3c71a8673c4ec0cb3c2e994f3c2b14523c02b6773bd335d83bd2536f3baee2a53ba29c493b8cd3333b7d00ee3b64f01f3b42107f3af6c58b3af041bf3aeb98dd3ad0c9433ac208133a84beef3a78730d3a7509ea3a66f38d3a3b46bd3a2313c83a12f3b439eee04739cdfb723990ccd439822ecd
  | 5, 9 => 0x496fee82494079a149195dd2490d027f48f0815748d8123348b22ff1488ddbbb48896f914826673d47f2900147bad1f347b6044a477e26cb476ea12a47563ad54752c34b4742554e46f88a7846c3540c4662ae544653979d4617139e45f6d75745c0504145bf42a245b9572445aa913a45a4e71b45652bae454f2dc34534c192453047804502908644b15d90448eeb97447e4622445da160443fd47443e3236343cf171f43c98ccc43b72c9f43ae5fe043a029654344dae3432893934317b17b42fd258d42bcb364429ce0874250fb9a41e1853d415bb0ae413ea60f41317d3a4101cdbe40f0c01640ea047b40e7f35740d63e5240bc7d1740bb848240b64eaa
  | 5, 10 => 0x545a678254272795533d3b405323a32552f57cae52e6c85852d258c252864e6e527a5498520c43a1517afd6e51590609514d53b1510c4ba750fc5d1050cb1bbb50b32555504a63be50301e9b500fc8dd500d447f500ada184fd84d9f4fb1a4e84fada7394f88ce744f3760744f262b444f1d3c464eae5c584eabce844ea6fab64e8931f14e4338e74e3160f54e2f638c4e26f9b34e00a66d4df4d3604dd3f6054d88787e4d59560e4d3b52714d292acf4c5caebe4c2ad8614c067c424bfc22cd4bc488064b8e2b134b41700b4b3027b44b2a2bad4b214cd84aafb27a4a830fe54a7049ab4a68c9ab4a32469549f0e73349d8ea5f49c7a13a49c270d6499f85d3
  | 5, 11 => 0x5e72e17e5e71a66f5e5a9f295e3c84565e0c30665de547e35dbde80f5d3fa12b5d3891b35cfd1d7d5cad0d0b5c553c0f5be382915bd365a65bc5859a5bbc8d485b6bd0e45b2e24535b1ed1f95ab8a4435a5d08b45a25e8a959eee36559cdf40759cb51fd59c233e8598fc8ac59847b0b5976230b595f9a33595db4f6592917945927af0758a9a9e258a23cee585e92595823c33b5820de575812880557df2584575a5b96573a1a68572b5a7e572276a7571c8a6857138724570e514256e716ac56e2d63c56ba420756a1e0ad568f45b05688449b565805ea562cb36755aa214955982e0b55943a1d55482fc9550591d154df1b16549c3f3b548dbe9d545f6e5f
  | 5, 12 => 0x68632992682f94406813567f680949bc67dffeaf67c4d84767bf33d967774c2d675219cc66eaf36d66bb3fe2669dd9546699904266916edf6644240665ec530a6593966c65891f1b651569b365028c0a645aef4f64365e7563f5c6cc63cb025663b26ab0638bcb0a638b56366379a3e463524bc1634a8f5f63470b17630534a16304ccae62f0cea162ef96d26294335b6290bfd0627f9e6f627e1a6362633e126207da9b61d2c303617af20760b7091560b67e7860902e89608422d6606ceffb606c85b35fba48f25fb266ab5fa7689a5f9de47a5f8ed2f45f6c2e605f637b0a5f4988c85f1821365f13ff005ec6ff6a5ec2a31d5e9d06005e90d6ed5e7b3375
  | 5, 13 => 0x7402e81873b44df6737854c67357f267733f78ec732bdb48731804e272ed401b727c8ae3726561db720d90df71c4c81b71bd05dc7182d48f71687b49715fae8a70afb34270563df570388f02702e7da16fad16566f4440a36ee2635f6eb0357e6e6b327b6e1ae7476e129f686def90ba6de18fe46dc182a46d4d9fa36d4ba3356d09652b6cd585f36ca7f1196c89ceff6c4ac6dd6c3f140f6c22bfce6bfde95d6bf0117e6bcc9a706bbfcdea6b9510316b80bcbe6b5189346b0d18df6ae2c0696a8cf9d66a51b0296a4a89e86a35d24a69cd1cac69a7ddf1696d0cb569602ca069153bb968fdec8f68c3edda68c312bd68bc4e236887653c6868e1b568688a63
  | 5, 14 => 0x817db50a8154b56e80d7f48680c6ecbd8080238a806cdcfe8037d3bf80044adb7fdba5527fbd664a7f68c0de7f5772217f0d5d677edabce57ecffd6e7ea7e1c77dedf1517d8e12fd7cd243dd7c8e3a557c8759b47c4a96577c277b607be8c6677b9586cf7b86ccb67b6e832e7b6baec17b3dc01e79fdde2079f69623799ec527796b46aa7964736e78dc443a78843d78782d4be277da9ef277d058ed77a90f5177a45cc177a440e2779fc60577937d8c776659587744628e7725fb8277227df876f7f5d87684072b7681bace762428d7757dbc17756295787558e6807533d0d17521af9674e6a7d774daa429748ca9b074783600745f7e0d7444d76f741145db
  | 5, 15 => 0x8f92dc118f8d94698f6cddfe8f57de958f2822fb8f09cdb38e7133f68df00e668dcedd008d6613338ce3ddf78cbeb1298c8c0cfb8c83403c8b21ff418a84411a8a792bc18a56e7628a5548b18a4e6ac38a0c35ec89f1bb9a89c6d3c189ab32398966127b89639aa4891c92d5891bf98b88ebc42e88e2bc4c8848fffe883d338387ea0db086db470f866c1628862d47bd861240a38611edd28608600085e1c82f8579d11485514986853c440585388cc98502e27284e0bbcd8478c93a8450bc058400ef5683ff396b83f8eb0983f0763983eadeb9833dbaf583292c8c8317347a82a212b5828b2fed828717f78268b4768213f0998209f9ff81f82e3d81c070b6
  | 5, 16 => 0x9d5727a89d27c25a9d02ae579cd238e79cc9ea239c6958e89c04a6be9bf2d9049bd459339bd26dd69bc02d7a9bbf53399bbe51fe9b4830a49b2d7b139aac0e8d9a70f1649a61eab899c06ffd99a8006d9942031b99412df898e9de1998e14fa498d402959890c26098832d01984234c8980e873397e6d151978b64f997722fba976bc015976ad8bb9713dfbf96c6979a96441c7b9642b70496151d8e95fc684895bef56a9528877394de24bb94b559f29442bd89943930839432586a93ac0ee6939e0dbe937d66ff932b6e6192f1b3f392154d0692022ca791e3be77917484d3914a927790fbde0990f5ae6790cab29d90a5896c90473e3c9038d4218fed72bd
  | 5, 17 => 0xad675019acf22b67aced8596acebd891ac9a5a6bac7740b7ac520a3bac2041c3ac1f6fbbab8c7559ab7f26feab26afddab15413ea9c4cedaa9a13de6a97bd80aa9273219a859e0b9a84414f7a82ebd4ca7c29fd0a79bee49a77d3599a71eedb4a6fdaba9a6d0f6a0a69aef04a67a8be9a6654f45a5ed0177a5957949a5588cb2a53d8231a537e952a4e01856a4a9ed73a451b03aa41ba233a412856fa3bab473a3951b53a34d7977a1ee48c8a18757fea161f008a12f8702a1174947a0f3b4eca087e64ba079b4eea054d080a04a7eb3a033f0599ffcff849f6cba809f506d3f9f12eb899f0836fb9e9255d09e6da5a79e3081c09e1554cf9ddd67e49dcb8d89
  | 5, 18 => 0xbda2a9d5bda16bd6bd6a612bbc4b0027bc01c452bbcfea14bbaed1ffbb663c00bb415b28bb1a0bc8bae71ab9badd659fb9955c07b9927865b983be67b9595399b9400a16b935cc1bb8eb5254b8d90734b77a0ef7b767e755b73c12c2b7323898b71eab80b71c3f82b7011a40b6fe564fb69ed70bb69e77fbb66dc713b5d5fba2b543135cb51efc35b51210aeb4404de7b41cdbefb3f5ee62b3d4e721b3666e76b33ab874b2f65f7fb2806d85b24ee3c8b2475588b13338d5b0e86dc0b0ae46c7b09ba221b0987514b00cb941afe3f8d8afb3090eaf86334caf664f3baee206c4aeb12c28ae7afdd8ae78b1deae70e9aeae3a2cbcade2f186add307e3ad6bcaf6
  | 5, 19 => 0xd3bb295cd2cb2947d2917437d28583ced2741b06d2431a9ed21456d5d1ab100ed196c956d0f6b390cfd22c2bcfb4281ecefdb6e3ceee6e48ceb187a2ce7576a6ce1de574ce09bedccdae5b65cd334a29cc971423cc7299dccc4e273acc2490b0cc0ba68fcaa5aecfca7ce406ca749077ca17eaadca01fcb3c96e86f5c956ddbcc8fc4f7cc8d55993c89736a2c822400ec7fd3de3c7d9dc8fc70661fbc66deec0c6473e07c59f0ba7c59b4053c53c9beac4f87cecc4d530ecc4778142c444ff07c4264bddc413b2e8c3f358f4c34c6083c3371e0dc317b662c307a580c2aef3b6c29077a3c26cbe21c20061f3bf8e5dd5be108a12be08489ebde1a687bdcbdae4
  | 5, 20 => 0xec25570beacc7218ea6f1e51ea3ead70ea1f8a52ea04c449e9e81e9fe9cbcea5e99c7135e9755b2ae96b8fa5e9362310e8fe7ebae8cb9e82e89a77e3e8653708e80be5dce75751f6e65e53bee64471cfe604f6afe5d44355e5ce87f9e4c6aec0e3dd81ade39a91f7e3821e36e37f3abae3619fa2e3531b91e2743924e25383a1e1f3a54de1e7cbd7e1385e8ce0eb6f27e0c6d3f5e0c0f49ee0985d5fe037b308dfd73ff5df8c58eedf5714f1df0ea980decb6636de7fe4dfde7002bfde4ad615dddf1e4bdd5e9908dcda5c77dca9160ddc10ec5eda876d10da0c4f25d9e1654ed98b5b4bd98186fad9716641d7a6b7c4d740e6bed698b338d6413f02d61265e0
  | 5, 21 => 0xff8a1f9afe853154fe71518afe3fe84ffdf0b051fdb42ecbfd5a9ca6fcc83e3ffc16a88efb5de036fb1dd552fa6b1b15f94af840f7edd12df6c1fcc2f602b22af58dcfdbf5885014f57e91fef56892cdf54e5a72f53d365ff3f62809f31e5368f238abeff04f2007eff56ab9ef20ddadef02a324eec6adb9eeb2dc68eea9a09ceda70d7fed1f8c9becc5e063ec73fb92
  | 6, 0 => 0x4bfbf8804b0da3b04a9ba69046b55f70462d478045c731904407216043f57a2041136050407bc5e03fe8cfa03f01e2703dc8df203b7968403b4c4da0391a4f70379658e037575a50352c6040352024a02f700fd02e92d5f02a1645a0291f4ec028140a0025be0c9025a0a1d023c9c4d023a23f00215b14e020f77d0020b6cf901fea6a601eab39f01c7735d01b7983601967819018b3ef60185e31f0180eee40171f03a01675cc80130bd51011436ec00ea59d800e903b900e448e400dfb8f100d8f6eb00d4817500d27c2100c7e50e00b85f2a00b10e5c008d273800844ac6007ae8710072984b0062d542005880d6004340da003840720031c3c10012f3a3
  | 6, 1 => 0xaec0c210ae4f7400adf02e80abf0dfd0aa2fc740a90a8aa0a70208c0a6f6a620a5425c50a325a5e0a19ebbe0a1406eb0a0ea0700a0831df09dfeacd09d09c0609bdccd609bd6021098dab74097b227809727e5c0941a120092d1693092674080923517c091d939f08fee58c08bdd69e08950e49088e27220880b3610854dfdd08054bf807d4066807baffa207b89eda07a6a24307a4266d07a136580772879507380fa506e1bf7806df8fc106c32a4b06a6168f069e79d90692cc3b068ca26d067b7430066da5f00633712f062f2ed10628cfec05ab9345058fe465057e6b8d057b9d400576dc48057104a1054a962f053891a105361b0c0514ee4f0514dc93
  | 6, 2 => 0x110977d61100b5f310e50aa510cd377610bf218c109c424010752dd7105f4338105a510c103e350610211242101459470ffa72b80ffa37c10fc9c8450fb695700fb15de10fa8ef620f8615460f777f4c0f73c17c0f64cd930f49110e0f30d7020f2a314a0f1834e20f0fbf240f00858d0ef71fbd0ef6904d0edfc4430edd2cae0ed7d2390eb364620e5e6d6f0e0401b90e0202b80deb8f130de2e4dc0dd38b700dbaa2400d22f88e0d0870d20cd226d50cbc667e0cb8ef060cb272550c9d23ff0c8240e80c5d8b8f0c41349c0c1b28770c1405810c0247240bf0396e0bde243f0bde11390bbbcef60ba6c83b0ba270d40b504e090b432dcd0b382fbc0b05fbea
  | 6, 3 => 0x1747ef93173d961e173c536c1735155d172dceea1725d753171f57161711573e170c9fe716d582e016afde9316a8010416934367168c57eb166de8e6163312ce161164ae15c8237715ba31e915ac595815810085155ab9b11510fed214ef6d5d14de6d0414bc681a146fba0b146569f9146257c1145d22a514566b4f1415100213d66b1e13aa43b213942d751371a24d136930db134ab733131f95dd130e81c812f6657512e1a01512b3b873127bf8c7123608d9122f7e741210df1811f3255f11ed40cb11e5f15511c266e811b2ba9c11958b271176efe111759e301165a455115fceec115be935115886ef1140a46111245d8e110e195e110ad0fb110a812c
  | 6, 4 => 0x1d312ec51d27567b1cecacf41ca1db361c4d4cd51c42c22c1c3a42fc1c2c9dca1c1f2c001c139a9b1c0fb4e41c07cc911bf470101bd883b61bb837241bb76bd81bb4516d1b5f9adc1b24eacc1b130ee71b0c39401aee171a1ae6a9b31ad032d31ab7ab701aae3e671aa6f51a1a8b1d581a787dd21a6a4a2b1a6894871a62c4691a4d739c1a3ee06a1a2bff041a2ad3771a1222ad1a04038119fcdcbd19ed20b919e066be19caa54219a50bc1197f6a84196b3a75195bcfec1949a84a192fbe8e191063d418fc9915188b5af6187af59c186912ff18557fb618537a68184a1d881829c0f018227aa9181b0db5181a962117f2685e179e220f178ca3f4176b1a41
  | 6, 5 => 0x22c95e0622c34ba822a4b1e52288bcfa22761c7f224a02d2222a145e221c62272202185b21f6eb2a21e353fe21b8d82e21b05b8f2168edd52141adfe212e498e210d230521074a2320faef9920c8034720aee545209b4ff620976a3f2034f6f52034cc3420125633200b068d2008ff501ff92f211fed9efe1fe04fd21fdbeb931fc3b6761fb93f411fb9090f1f9e12291f9ac4421f903c181f7033c91f612e861f3319b91f15fa291f1140df1eeef0571ebe96981e78d96c1e2cc11c1e1cfc8a1e1b95bf1e1a2fba1e09a7b41dc24d771dc199131db345ac1da25f031d8a50a51d6bb86f1d6aac491d6753d01d66ea001d508b571d46fb8c1d43eef41d366718
  | 6, 6 => 0x2a8d5f2d2a7baee52a77332b2a1704bd2a05c55e29f57db929ea8bf929c39fc3299a482c299459a82976bc8a295b839b294187fd291274e628f9de4e28a75bab2876bd56285a1bb328524eca27fac73b27db42b227c7f5ed279f0646274709eb2744da21272f113027175e8c2702391726efd9e426e19bf9264c9fa62616aa1b25dae08a2565c534256128de255da87e2542f1e22536d1dd251e7d0d251cb63825157a3825013f4b24c565e924a6d430249a1512247ab415246658272445cec324424416243386d523ee2ced23edfdc723e4002023cd840723c3306623941d5b236e979323625ab62334049f2328d0b8231d206c23058d57230353b72301f354
  | 6, 7 => 0x312e8564311dcebd30e710b830dadd0230b5a7a730a95f28309ce17b3084cbab3050d727304bcee53042cb2d303c473e2ff2b32c2feb7fd12f9f757d2f7931982f7077ff2f4aba9d2f45ac242f273d412f1dce212eff09292ed7125f2ed5e64b2ecd3e5b2ec06b532ea01bea2e8b00b22e7966cd2e6b92512e1ffddf2e0965e12df0b4552dbd3bfb2d99e1242d631f822d532f8b2d4c41cd2d20e6362d0f4e8c2cdeb0ac2cdde00d2cc6706a2ca0dbd52c304d382c2ba6c32c2393a52bf6e8582becb94b2be9e0e92be1142a2bd1d9282bbb15d22ba0e59d2b93b4be2b907ffc2b7765592b6c4aae2b5fb25b2b4d31872b389eb12b0a27692ae8c2a42adf57cb
  | 6, 8 => 0x3763c8813752c90a374878f837397a4e373184cf371896cc36c63be936bd335536b25e0b36ad77513689a1433623a790362219d2361c1ed23602a4dc35f894c035a2d593359cf99e3593237a3585e625358321713549d9743544dd9d3537c003353688363527df7d34f9426a34d8fc9434d0ccde34cc12b634b92bc334b5abac34b01af634a85e03349e05c73434db8e3400e6f333ec86d533d0a50a33ccde0933ada9fd338ab390337bb8df33524686333332af33214405332042ca331424d13306409432ff9e0732f6d14832acd74432828d3e327bce6b32596b61325198d432510655324cf3f33205e4bd31d6c71d3198f3ba31813570314573c93143d5c5
  | 6, 9 => 0x3e74c32f3e6f38e83e4cf7f93e2c55fa3e084d953dd50fb43dc740113dc4c75f3dbf6d523d9ce2a63d8289b63d79ac3d3d6e2c573d6029fa3d0ebc513d06e3c43d06448d3c88efb73c7490ce3c5b1d4e3c46bd563c356c403c19bdd03bf267513bde59633ba6b5dd3ba04c273b731d593b502d9f3b388eb53b133f053afda5203af491993ad429363aa7ade93aa47c063a9c9a683a3f46a13a20c8943a1ad8d53a159d693a0852713a07fc2a3a019def39d79fc639cc30af39b8682739aca5cc399bf6f5396f66ea39592f0b3934cb3438f6a34138a8db4a38901a7f388d4bfb3848cab438355f58382c1e1237ed8b3037c545f537b6025237ac6f7f37a4360f
  | 6, 10 => 0x451e82c244f6190744f15e3244b15d9044a084e0447aee76446ab86344475a30441626ba43daf33c43d9318343c98ccc438880b24386f19643816087432b8e1f4328939342e5b4334299dca0429692e54277320a425cc50f423deff4420b5468420694b941e1853d41de3a0f41d06c1e41cac38b41c612a041ab3142419a24c541909a5e4181fc57417deef6417aee894170ff044169fae8415bb0ae4158bc13410db20140e7ee4e40ad272b4050b600401bafd94000f4103fcfbbf33fbda6c43fbbd1853f84ea353f687b893f63e6a53f6310d93f47c90a3f1659a53f08832e3ef4a0a73ef24c833eeadb903ee7f30e3ec9b5d93eb6543d3eb21e463e96d609
  | 6, 11 => 0x4b791dd44b71628d4b4df22b4aeed4c64aedfda24adae0e14a9409a14a6f9d344a671a064a448f5a4a21e74b4a1e3b314a1439bd4a007e6e49fd11e149f357ec49eabe1749bc95e449753e8e496e1c58493063fe48dd25c248d60bdc48c9f5c248a92a29489758be489628e5484382db482dd17c4829ebc548103793480ea6f14807ec6247fd92ed47f2900147e8534847d1540d47c8cd0547b6044a47707c16474a5773473cbb66472d45c846ea479546e157ef46cf07ba46afff2546a0b1c846922512468e4a144669161746671f6b465417d64617139e460bbbf445e89c5645d2da7a45c70ab445c40d0c45bf42a2459c1d884590cb5a455aceef45380974
  | 6, 12 => 0x529ced27529999725264149d5260549a5255fb25523f566b520a4c4051e2eae151e293755188f9895184b1585166051e515b7e6651277911511fe0d85115db1150ec74e050e90fe250d3c35450bb446550b5a12e5097bce7504e37ed50438364503fa74250301e9b4ff25d8b4fefb5604fde66644fb8063b4fb1a4e84f96ee5d4f4a8af24f4222d84f3a16a34f0665304ef7528f4eb8e0a84eb610b04e8931f14e25db444e11a79c4e10109f4dbfe9434d80fbcb4d4387ab4d1f9ab04cf47dc54cef03354cb46cdf4c9a35324c9628bf4c7768a74c5caebe4c4f03154c1f97ab4c0c87c24c067c424bfc22cd4bcee4a94bc470c14bb3b7914b9b78614b8a6aaa
  | 6, 13 => 0x593940c4592498da58f816ee58c5430658b946d658a3bdb758272b34582439a558118ce657d76ba957d54cb357c8d62e57a8c74d57a6cc6357945add578813f15784aef057739fe057436d6c5742e591573913f75702f98556f5181f56f48d2756da3b5856d3635a56a1e0ad56896a925677ffe3566b6cab565a867056430671562f3116562cb3675626c73d5601bdda55ff22f955fa053855d9e04755cbafb455a7d9e655a65a6355a375a755659c3d554397535528f859551a2cc854ef339c549adc59547061935414fe1c54070b6753fc88fd53f579935389d78b537675045376142e5355dc6e532edde4532e74145329f93752f4c46552f452d752b15e9c
  | 6, 14 => 0x618f96366174691e6173da806161de6e615f54986133d4c26132b21060f5012860e1a5e860cfa8bd60805e5a606c85b3605e4048604338f9601235f45ff763025f9de47a5f9bff8b5f8068225f7f8cde5f4ea8085f3bcd5b5f32d0da5f32001a5ef73f025ee58b475ecbf8cd5eb1f9355e6dba865e220fea5e09a81d5dae44a65d8f80015d34cc855d0143165cdee8a05cc0ff6d5cabef005c5a6db85c32f7ab5c0581cd5be894ac5be893575bb5adc85ba9b3515b7a9e785b74bffa5b69a3745b5b18b55b3481295b29b3015b0e66da5ae23bcb5ac11e7e5ac1016b5aae514f5aaca2c35a8973355a69964c5a5eae8b5a3a34c05a11c0dd597a62735965ddce
  | 6, 15 => 0x6ac63d136ab9c7c86a51b0296a35d24a6a2d1a1369f64cb269f4c80369e7749a69e2276169e0ebdb69c7776269a500b5698cf9bf69753411695725a068bd3f066845ee996833f4b1681479506813567f67d0f2636754dca867461a0f67341cf76732b5706728f696671193386700c68a66c4266566916edf6668c2ee664ca8b2663472cc66118f54660385956585101c657ecc5b653994e164e712da64c87b35647f185d6467c4b1643589ab641b4c9463edc54f63da263463d3333063cb0256639472fa6390df69638bcb0a638b5636636b9e6e634917dd631401e2631274f762fe4fc862bc853c62915d7861ff62d061e393d961d2c30361d226a761ad5a5b
  | 6, 16 => 0x72cd03d672cb513772ca5e1572b93c0872ac5bf37281564c727e0865727dc04b723fd76f7204dc4a71f5857771e1419571ccea36716e3ff1714daedc70cb5ef370bc1bad706ffb7c705edff66fc4a5d16fc353656f93bac36f559dba6f29e8a66f18113a6f0270236eef96c16ed965846ebbc7d96eb36d2e6e72b8436e6b327b6e0e88b66dfabc486df6530a6df3a8266dda5ec46db822146db7224b6db10bca6d9aef936d91828a6d828dc86d7d8c666d676eba6d5cbe9d6d1bb5fb6ccdcd166c8a615a6c73ff6c6c6afc2e6c5e2ff76c512b576c36f5726bf0117e6beb31a46b87e83f6b53e6116b4bdbc06b3fdad06b324b8f6b27fb7d6b18fcd36afe124a
  | 6, 17 => 0x7b67ecf27b6395e07b506fd77b1f274f7aed0da57ae1eb097adafec67a7f9b4f7a353b5d7a3242777a2360f279fcd36279f6962379ef8a7f79ddb0ce79d8852979ba3374796f9388794e7baa7914301178cea3c0789d51527828c4c177b46d7177a90f5177a440e277748f8c7761b51477398d44773930c17737bd0676dbe08576b18e8f76b0c82a7689d41576807d0e7634a67376244b0c75e6061675e12d5a75dcd57775cd8f6675b1eb3275a5952575630e0a7553144e7523b3c67491d570747e720d7446ee6574420e7974410c4a743c4d43740f5e8f73eb8aee73e60f4f73d4e65473cc67fa738842887372dd2a7342dc787342935e7312169672ff1813
  | 6, 18 => 0x8450bc05843e708684319e2983f4803583c28055838747d783838a138383750b833d8da883162b7f82ed4aff82953fa28285a38c823fc9a0823124e482279d50821bf4bb8204658181dcde9581d5c16d81817b1e817b0ff28154b56e8151f4be814a0f6b811fac7b8107320080cb1471808f1b5b800c196e7feb15de7fe2577f7faaf1c17fa40e6c7f8fb2677f69ed2f7f6626e27f62b4217f394d7f7ef7c3627e5114ff7e1781107df748e37dce9c877dba646d7d95eb8a7d73d1577d62a7a17d41a6ae7cf5af417cf4cfdc7ca7fd967c8759b47c511e387c3d560e7c382e607c0db15b7bf4fdf17bde9db27bbfbdee7b86ccb67b84d4597b7bd2df7b728460
  | 6, 19 => 0x8c95f8588c8dc84e8c433b9f8c373e308c322c8f8c2210848c1199e38c05080f8bff06f58bead2528be254e98bd521648bc6ad0d8b2d67068ad0cf538aa3a3718a37eba78a23defe8a1fdd498a09c7898a0649c28a05598489f7fbc789c8d21889c4131189b962cc896e4f2a89451ec2893dff188926020a88e34b9c889245b98864773b8841deac88162cbf87ffd5a087d1552287c2a25887b2df8687aa74f5872b697a870e606986cfcaf886c3e72486ba020786b8da3f86a7af51868500fe86710697866493f0862573568602c54d85d467c085b73f74859cb3c0857e06388579d114856f65578565d16185505888852a7c4784b345d98472cb398457dd74
  | 6, 20 => 0x960b4c0296093e8495f0f0f495c6ffa795b38dd7958f6af295887804957ac23e9559386695574dd195437004954294549522f05f95006fd094dfab4a9442bd89942e4754942e04ef9422bb7e93989ec4938d6135936f138992a390a892917b7992888981924e684491f3593491cd0be191b409b191b01d6b918396a79172e93c913563009128333090f5ae6790eb91b890e289d690a9c5df908f9956904fc08c900b01e58fc90d548fc817318fbdd8338f8672588f6cddfe8f6c6a408f4b52628f2822fb8ea3d6e38e89fa008e2041d98e120e2d8dcbe0b08dc446368db535b88d9cd6c78d2b3d198cea40e08cdb11388cd942da8cca83998cbd35948ca8917b
  | 6, 21 => 0xa2286fcba1dc6bf1a1c4a38da18757fea1704155a16c3686a13deaa7a114dddea11365d4a0ff66baa0ad4f9ba06bd7d8a05adb58a030addca01dd2159fff77e19ff7813b9fcd9ae59fbc9ef99fae21f39fa875ef9fa254ed9fa14ee39f48979b9f399f979f1eafb49ec576a39e0189459d8c625b9d4a5e299cf9531f9cf79f539cf768439c8bb0799c4036bc9c3b81269c304d029c1938909c04a6be9bbf53399b77b64a9b5023a29b2b3beb9b1999889af175289abe36119abbed729ab242159a5338359a3ce63a99abb96b99934348998977239910a1f19845a47797b7a7229799b0bb9774e46f9750f7ba9722eb9b96bb91d896610f8096450ceb9621ad30
  | 6, 22 => 0xad1f0b18ad0beca2acf73a6bacd85a90acd29ab8acb6d40aac8bf524ac808994ac515e29ac2041c3ac146f38ac054cbfabf98d2daba8b76eab8622a0ab044efcaaf71750aa7a3043aa771343aa0e7879a9fc634aa9f7799ea9a0ffd3a9464b5ba908725fa8db2695a8549e0aa7fccd0ea756cea1a750faada7402bfda6faaf0aa6f535a7a6b296d1a6953f8ca6670bf8a65f6e00a63606d4a62579b4a5f7f6b0a5c2d85ba5bf7563a589ca69a568b28ba522d89fa5021676a5010919a4e290b3a4d5ba21a4c2fa4ba47af742a44d6ddca4470ef7a438cdafa3ebab80a3eb63f2a3bffb04a3ae2370a37f62bba3343ba1a2f61766a273b5cfa26f7b2da239d2b7
  | 6, 23 => 0xbca4ed06bc60ce74bbf5bbecbbf1f28cbbcdf3e0bba30b7bbb663c00bb415b28bb15efcbba40534eb9d9b0bcb9902437b985009db8e56409b855fa5fb83c4765b7ffbc90b7e37ecfb7b061ddb744daa7b71c3f82b6fe564fb6e20719b6c57d07b68d9660b6522288b5f60faeb5da927bb5cbd4efb5bc7b5ab56b9880b559476bb5317743b51efc35b40686c5b38390f1b345a05bb24ee3c8b1ef0574b1ea97c3b1b5b38ab15f024bb14b1a57b11db908b11b5a91b0f29158b0d45261b08bc4eaaf81bd88af7a2840af664f3baf21df34af170be7aed0c42aae966fb7ae918baaae4b5bc5adf71576addad0dead9546d3ad94f6f2ad6bcaf6ad675019ad4ada1a
  | 6, 24 => 0xcd49a348cd334a29cce81bf5cc261967cbd69ce5cb716e96cb56f506cb160b1fcade8019cacaad48cab2ec54caa5aecfca46345cca01fcb3c96eed77c8bc95dac8ac770cc8303d1ac7bae348c70cf4f3c63a11c1c5cba86ec5a3ae04c565690ec4f5c2d7c4856fe9c444ff07c42bf3e8c3657247c29f2387c245eb66c216282fc1c05db1c1b25c66c19245efc18152fbc156f8efc12fd6dac12461f0c0db908bc0aa061ec0881400c085ecb8c06b2d85c00b4f31bfeb065ebf872fe7bf67b4dfbf677cd8bf3be04cbee9c7d4bec440dbbe108a12bdeb0f97bdddb6d3bdbc0ab5bdb0e0cfbda1d84bbd98df36bd91aaf4bd42e0e6bd3900e2bd330f5dbcbc36e3
  | 6, 25 => 0xe25383a1e1e7cbd7e1dbf94ce1cdcb3ce1ccd6d3e0cc0659e06ef34be017668cdf568353df0dcb2cded435eedeadc72dde9890adde5a7b44ddde831bdddb6fa5dd3498b0dce677c8dc53688cdc155b50dbb6a128d9e1654ed98186fad956cdc0d9437609d8fb6a49d8a89942d852b0e2d7ba3600d78115e9d732427ed6413f02d63c3e78d6032d7cd52d49c6d522a940d4b0e41dd4af6e71d42978ffd420e3e7d3e9b7d1d3cbb645d3c91359d3c58070d2917437d20dd1edd1fd94a8d199f7ead192e7add16d4c6ad0e50495d0d89fb3d0d157b6d0a61bdcd0504bdacffd0b6dcff923f1cf785167cf6655fecf1d0b4fce3e9c92ce09bedccdae5b65cd8a7836
  | 6, 26 => 0xffe5ed26ffc986c7ff36778bff1e67d0fd6ba89bfd1eece1fd162022fc6a82bbfbef980bfaaf9492f8df4076f87fd4adf87ced96f823fef6f812dd0cf7e59e44f7cee0c7f78ba577f6fef60ef67a1202f5744e06f56892cdf4b040a6f48bcaeff461457cf3f81f52f3b830a7f39cbbdbf38adcc3f27c1c4ef21f57dcf1b97ca0f0ffaf52effac9d4eff74a55efcd27d4ee3dcdf7edcc9347ed54e805ecc5e063ec66020fec19ac9cebc30154eb8409b6ea7406aeea31a50de94b1b05e8f40550e8eb3cb1e82d0c87e7a42e5be6995140e478ed26e456e83ce43e36b0e412e5d9e3be9f8ae363edfae2a070c5e261e47f
  | 7, 0 => 0x18c9ab1717e3da9316cbddfb167dd83815f49f2e158fceae14de6d0414bc681a14b23fdf140214ae137fdc2e12a2c9fe1255020711dce56411722359115886ef11517b4b0fdb77810fa8ef620f49110e0f37dd2f0f1082c50f0fbf240e7023560e0202b80d8a78630d2f80320cf9cc920ca19b180bf0396e0bde243f0ba2fd160b101f820af1ee9b0aea33540a53b1a809e86dfb09dfeacd09bd6021098d0a84097b2278094cab3006fa6a9606a6168f069c1e6a06779f470641460f062b20790628cfec0612cec705eddccc058fe46505616d1d053fdb7b0514ee4f04b0da3b0352024a0345a2390301517902a5109902a1645a023c9c4d0144182d00d48175
  | 7, 1 => 0x365ed8e43602a4dc35d42d9435ad773a33ec86d53321440532d8cb4c32acd74432320ccf321432e1315a125c312b9b1430e710b830dc03ee3059e93d30521c542ffa94c52feb7fd12fda8cfa2f9f757d2f60ded22f41e4922ece6e812eaeba5f2e6961b52deb890a2d532f8b2d1da0a42ca0dbd52c267a9e2ba0e59d2b3f99ab2a8e38012a888a8429ce8d8627f7ce2326e19bf926cd203e246710b723f7e92423941d5b237793bd214b93ca212ac2e4208b2880204879841ff92f211f7033c91f14d0521f1124c81e8492181d13697a1c8c6d131c5f9d8d1bd883b61bb76bd81af698e819fcdcbd19e066be19a17946198a91a419898e1c19756bba18e4d82f
  | 7, 2 => 0x5e6ee5bf5e3e476a5af420615ac8c95f5a60222459dec8c059b5b70158fb8eb355d9e0475580c95555659c3d54bf01675406ddd253e31fd3532edde452247391520a4c4051eabfb350ec74e050d3c354502e92735014fdb04ff25d8b4fd121974f36a8fa4caa10e14c7768a74c53e1ff4b8a6aaa4b5bf3624ae581bd4970cc8e494c888f48e71ff147e3055c47baaf734617139e45e89c5643c98ccc43aa6ef0428384d841596a6a4058deb63ff40e363fcfbbf33f84ea353eeadb903d6e2c573d1f024d3cb8f94d3c62f9e53b388eb53afda520399bc383396f66ea3940efa2384fac78380f406737ba67653752c90a374878f837397a4e36dbc100369b9063
  | 7, 3 => 0x9560f3aa9480ddad93e75aab935188d79001bed48fb2ad108ebfa1028d9cd6c78cca83998bf27ac28a37eba789dc883089bd03a789202c7384546d54843d2398837dbab682a57ae682168d29819395d98151f4be7fa40e6c7ec1478a7dd631057cf4cfdc7c1ba1ea7c1933297bde9db27b86ccb67b00d6f1794e7baa7946e4da78f318337738891876af7862752a9aed7436c2fc74126c6673774c1c70aa25dc6fe852a86f36f0fe6eef96c16e94334a6dfce96c6d6cc8776ccdcd166c7b909a6c512b576bca2ef06b4aab856b2fc32c697534116919d09a68f4ceb268cf3d3666e558d16631b1d6637a6c02624070e5610028c560e5074d60d0de43604338f9
  | 7, 4 => 0xd4683e24d0d157b6cf73437fcb56f506c9369d9dc5bbd83fc5acfdc7c532dce7c20ac5b3bd52b618bcb27791b9e02942b98a0a69b84d2da0b83c4765b7e37ecfb6929e85b656a56fb6522288b623ab40b587319eb56b9880b5317743b4d26842b4b73b2ab37fd439b1c4b535aee8949fae962dd4adee48b7ad1c22b5ad01e400ac515e29aa738359aa0e7879a9b31502a99c7068a873e607a835d8cba8076183a7a8cba9a79e3fb0a58c2fe5a568b28ba522d89fa4f920a9a3ae2370a37fac28a352bff9a32448b1a30461a0a16a22ab9fa9b1759dfb7ec59db35b619befbffb9b011ef59adb565a9a099c70995bfd0e97945ce79774e46f963188df958f6af2
  | 7, 5 => 0xffc986c7ff36778bfc9b85adfbc9b57df7ccf55ef72122fdec19ac9cebfaccd8e9fccae0e5543860e4de95fbe412e5d9e3be9f8ae2acd566e1ccd6d3df321008df1b7ab2de30f886dc466ec9d9e1654ed975ad84d9437609d7c2ee4fd7662388d70574bbd6825908
  | 8, 0 => 0xec19ac9ce9475e4dddfd62dfd975ad84d91a4a0dd0d157b6cb56f5068151f4be7f3856a27bde9db26f36f0fe6bca2ef067219c703c08d0233b576e792c66de4118745f7a14f99a1c14de6d040bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa5a50000a5a5c2c20000c2c2aaaa00000000ff000000ff00c3c30000c3c3ff030000ff03c0c00000c0c0aaaa00000202
  | 0, 1 => 0xe0e00000e0effff00000000aaaa0000aaaaaa000000aa003c3c00003c3cff0000000300f0f00000f0f0cccc0000cccc
  | 0, 2 => 0x999900009999cdcd0000cdcd0f0f00000f0f333300003333323200003232666600006666aaaa00001111ee000000ee00
  | 0, 3 => 0xff000000cc00b3b30000333355550000ddddffff00001111ff000000ff33cccc00003333ff0000000000aaaa00002222
  | 0, 4 => 0x55550000ffffff000000f000aaaa00000a0ae0e00000e0e000ff000000ffff000000c0c0f1f10000f1f1fc000000fc00
  | 0, 5 => 0xfcfc00000000ffff00000303fa000000fa005a5a00005a5aafaf00000f0faa00000000000a0a00000a0a55550000f5f5
  | 0, 6 => 0xfffff0f00000f1f1aa020000aa02aaaa00005555ff0500000505aa000000aa0af0f000000f0f555500005555
  | 0, 7 => 0x30300000303ff5500005555020200000202aa0000000200ff110000ff11c8c80000c8c8f5f50000f5f5afaf00000505
  | 0, 8 => 0xff050000ff05aaaa00002a2afcfc0000fcfccece0000cece0c0c00000c0caf050000050533330000323255550000fdfd
  | 0, 9 => 0xcccc0000c8c8eeee0000eeee888800008888ff0300000303fd550000fd55ff000000ff55fdfd0000fdfdeeee00000000
  | 0, 10 => 0xa8a800000000bb000000bb0000ee000000eeffaa00000000ff550000ff55fff50000555500000000fafaffff0000dddd
  | 0, 11 => 0xaaaaffff0000ff55ff5500000000dddd0000dddd444400004444fafa0000fafaa0a00000a0a0ffff0000eeee
  | 0, 12 => 0x222200002222ffff0000222200ff0000000f151500001515ec000000ec00ffff00000050ff500000ff50ff000000ffff
  | 0, 13 => 0xffff00004444ffff0000f0f0a0a000000000ffff00000c0c00a8000000a800000000eeeebbbb00003333bbbb00000000
  | 0, 14 => 0xffff0000151500000000fffa00ff00000055aaaa0000fafaff0000002200ffff00005555ee0000000000ffff00000707
  | 0, 15 => 0xffcc00000000ffff000000331f1f00001f1fecec0000ecec00000000fff0ff0000005500cccc00004444f0f000000000
  | 1, 0 => 0xffff0000050550500000fafaccc80000ccc8fefe0000fefeaa000000aaa0aaaf0000000ff8f80000f8f83f3f00003f3f
  | 1, 1 => 0xffff00001010cccc00000000aaba0000aabaeaea0000eaeaf3f30000f3f3303000003030fe000000fe00fd000000fd00
  | 1, 2 => 0xff4400000000e0e00000c0c0fa500000fa50ffff00003333333300000000aa0a0000aa0a00aa000000a0f0f00000a0a0
  | 1, 3 => 0xa8a80000a8a800000000fcfc00bb000000bbffff00000a0af2f20000f2f255550000111155ff00005555ff000000ee00
  | 1, 4 => 0xaaa000000000ecec0000ccccfca80000fca8fdfd0000555500aa000000aaffff00005454fff50000fff5f0500000f050
  | 1, 5 => 0xffff00000f0faa000000aaaaffa0000000000505000005058a8a00008a8a000000003333aaaa0000fefef0f000005050
  | 1, 6 => 0xffff0000005fff000000ff11f8f80000f0f0fff000000000ff000000f0f000000000f0f0afaf00000000aaaa0000eaea
  | 1, 7 => 0xffff00005050ffff00005544eaea00000000ffff0000aaaabbbb0000bbbbff440000ff44ff000000fa00eeee0000eaea
  | 1, 8 => 0x575700005757ff330000ff33777700007777ff000000a000fafa00000000ff0000004400cccc0000ddddf3f300003333
  | 1, 9 => 0xea000000ea0000000000ffaafafa0000f0f0ff000000aa005f5f00005f5f2a2a00002a2aff000000fff0c0c000000000
  | 1, 10 => 0xf5f500000000af000000af00aa0000000a00fefe00000000ff550000cc44888800000000ffff0000fcfcf0f00000c0c0
  | 1, 11 => 0xbaba0000000000fa000000faf0f00000e0e00f0f00000a0aff0000000f00eeee0000ccccffee00000000f0e00000f0e0
  | 1, 12 => 0xffbb00000000000000005555ff550000ff5f505000005050ff000000ffaa373700003737ff440000444400af000000af
  | 1, 13 => 0xff550000ff00ff000000ffa0aa0000008800cccc0000fcfc00000000cccceeee00004444ff100000ff10aaaa00008888
  | 1, 14 => 0xcfcf00000000555000005550ecec00000000fa0000000000fffc00000000ff000000ff0aaaaa0000a2a205050000ffff
  | 1, 15 => 0xffff00003030ff000000ffcc333300003737ff000000ff88ff0000003000111100001111ff000000ffeeff0000008800
  | 2, 0 => 0xffff0000575700ff000000c0ffff0000fafaf8000000f800f0f000003030f8f800000000ff070000ff07ffff00000003
  | 2, 1 => 0xffcc00ff00000000ffff00000005cccc00000c0caeae0000aeaefc000000fcfcaaaa0000eeeecccd0000cccd
  | 2, 2 => 0xffff0000c0c0ffff0000ccccff000000f500ffdd00000000afaf0000afaf00ff000000cc555500000000f5f500005555
  | 2, 3 => 0xffff00005550ae000000ae00aa8a0000aa8a00ff000000f0eeee0000e0e0ffff0000a0a0ff540000ff54333700003337
  | 2, 4 => 0xff000000ff0fff000000ff3fff0000003333ffff0000c8c8c8c800000000aaa20000aaa2fbfb00000000aa880000aa88
  | 2, 5 => 0xbaba0000baba00000000ffc0ff000000fc00fcfc0000ecec44440000ffff07070000070700000000fffc00fc000000fc
  | 2, 6 => 0xff000000ff03a8a80000a0a000000000aa88ffff0000e0e0ee000000eeeef0a00000f0a050500000ffffffff00003f3f
  | 2, 7 => 0xffff0000557711110000ffff00ec000000ecff000000e000fcfc0000cccca2a20000a2a2ffff00005f5ffcfc0000a8a8
  | 2, 8 => 0xfffa00000000ffff00000055abab00000303aa880000000000000000222200000000c0c0cccc0000c0c0bbbb00001111
  | 2, 9 => 0xececaaaa0000aa2200ff000000a0a8000000a800ffcc00005544aaaa0000aeaeff0000001100ff550000ff44
  | 2, 10 => 0xafafff000000c000aa000000bb33aa000000aa22ff500000ff00fc0000000000f0f00000fafa00000000a0a0
  | 2, 11 => 0xaaaa0000a0a0aaaa0000aa0aaa000000ff5555550000050500ff000000fcfafa0000eaeaff0000003300ff000000fffc
  | 2, 12 => 0xaaaa00008a8aff000000ff0cfafa0000505000ff000000aa03030000ffff808000008080fcf80000fcf8ffff0000eaea
  | 2, 13 => 0xab030000ab03bb0000000000ff400000ff40ffc00000000044440000eeeeff0000005000aaaa0000000aff8800000000
  | 2, 14 => 0xffdd0000555500000000bbbbffdd0000ffddcc440000cc44ff550000f55500000000fefeff000000ff50ff030000ff0f
  | 2, 15 => 0xff000000f300ff050000ff55ffcc0000ffccff5000005050cccc0000cdcdaaff00000055ff000000ff5ffff300000000
  | 3, 0 => 0xfa000000fafaff010000ff01fcfc00005454ff000000ffc000fe000000fefb000000fb0000000000ffa0555500005050
  | 3, 1 => 0xea000000eaff000000af00ffff00000022eaea0000c0c0ee440000ee44c8c80000c0c0ffff0000003000ff000000ee
  | 3, 2 => 0xffff00004040fdfd00000000ffe000000000ffff00000202ffff0000f5f5000000008888f0f00000f0e0faea0000faea
  | 3, 3 => 0xffff00000101ff020000ff02ff0000005555cfcf00000f0fff050000ff0ffc540000fc5400000000a8a8000000000f0f
  | 3, 4 => 0xa0000000a0010100000101eeea0000eeeacfcf0000cfcfff570000ff57ff150000ff1500000000eaeaffff0000003f
  | 3, 5 => 0xffff0000fefe333200003332000000000505ff000000aaaae8e80000e8e8bb110000bb11d5d50000d5d5f0fa0000f0fa
  | 3, 6 => 0x8800000088404000004040dcdc0000dcdcffaa0000ffaaccc00000ccc0eeee0000aaaaccee0000ccee54540000fcfc
  | 3, 7 => 0xff220000ff22ffea0000ffeaff0f0000ff0fcccc00008888fffc0000fffcffee0000ffeeffff00008888554400005544
  | 3, 8 => 0xbfbf0000bfbff0c00000f0c0ff880000ff88000000005f5fffff0000f8f8003300000033fffa0000fffa8c8c00008c8c
  | 3, 9 => 0xaaaa00008080fac80000fac8332200003322ffc00000ffc00f0c00000f0c545400005454111100003333101000001010
  | 3, 10 => 0x50500005555ffcf0000ffcffff00000ccc0000f0000000f8f8f00008f8fffcc0000ff88ffec0000ffecfff00000fff0
  | 3, 11 => 0xf0f00000000000000004444fcfc0000f0f0cccc0000ccc0ffff0000ff00f7f70000f7f7333300003f3fffff0000fff0
  | 3, 12 => 0xff0c0000ff0cffe00000ffe0222200000000ff3f0000ff3fcccf0000cccf333300007777ffa00000ffa0f4f40000f4f4
  | 3, 13 => 0x333000003330fefe0000fcfcffff0000ffccffff0000ff33005000000050fbfb0000fbfbc8c800008888aabb0000aabb
  | 3, 14 => 0x5500000055aaaa0000bbbb333f0000333faaaa0000a8a8ffff0000000ff0300000f030ffff00008080cc880000cc88
  | 3, 15 => 0xffff0000ffaaffff0000fffcdddd0000cccc000000000303aaa00000aaa0f0f00000f3f3ffaa0000ffa0ffff0000aa88
  | 4, 0 => 0x80800000808eeec0000eeecf8f800008888cc0c0000cc0c0f0f00000c0cd0d00000d0d0ff5f0000ff5fff0a0000ff0a
  | 4, 1 => 0xc0c000008080fafa0000aaaa00000000000f000000000c0c555500007777ffff0000ff880f5f00000f5f030300003333
  | 4, 2 => 0xaa000000a000ff300000ff30000000000a0affff0000ffeeffff0000afaf000000000055efef0000efef333300003030
  | 4, 3 => 0xfefe0000eeeeaaa80000aaa8ffff0000cfcfffcc0000ffc0ffff0000f0a0f0f00000fcfc000000003f3fafaf0000aaaa
  | 4, 4 => 0xfafa0000f8f8000300000003f0800000f080aa220000aa22333300002222fffe0000fffe000a0000000affff0000ffc0
  | 4, 5 => 0xf0f50000f0f5003f0000003fffaa0000f0a0ffff000000aaffff0000a8a8ff800000ff80888800008080ffaf0000ffaf
  | 4, 6 => 0xf0f00000f0a0888000008880ffff0000f3f3505000000000ffa80000ffa8007700000077cccc00008080ffcc0000aa88
  | 4, 7 => 0xaaaa0000aaa0202000002020c0800000c080abab0000ababffff0000bbbbffbb0000ffbbf3f30000f0f0707000007070
  | 4, 8 => 0x7f7f00007f7faa800000aa80000c0000000c555f0000555f000500000005ffff0000ff0fffff0000f0c0a8a800008888
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x401805301003000c02004003
  | 4, 0, 0 => 0x64090780d4064090741440700402417406c090680d4064090601440380402417401009058054010000501540380401c144024050301340100901412401009020114040080140f40380d0300b40280902000401008014074
  | 4, 0, 1 => 0x202b0a82940840801423406409020284064210200540100809c0f40100901413409808094154038040340b4038040901740200503c234088090200d408410020054064080140f40382000c0d407c09020184024080000c4
  | 4, 0, 2 => 0x10080b0374038190202c4010360200540240801435401021020274010080d0154024080942a40cc0902005402408014324010310203040102f00c0d401009020004024160142a4038040580740b80400c0d40382d0202c4
  | 4, 0, 3 => 0x10010003f40f8090141440640806015400809020004010010143d4024080003c40100d0140b40ec21020054024050a8134038030342340382d020074010030343740381900c0d4010390e805401039020384038080b0234
  | 4, 0, 4 => 0x38200340b4038080302c4064250501540380400c3040100900014401045004004010440144340240810805401009014414084080140c40380801c234010090204040100801c3740381902007403804048154038040180d4
  | 4, 0, 5 => 0x6409020254010490040540102f0340b4038040202c4064080ac29403808030074010091201240101601415408009020004038040e82c4024180a8144038470200740b8020040d406409020464038030340c40101a034154
  | 4, 0, 6 => 0x38040c00b40100303405401009120174024080002340380200c0d40384c0040d40640902000412c090200540380d02c2340100d02c374038190340b40103a014294010050500f4128090203440380400c0d4
  | 5, 0, 0 => 0x180080341517d4040240d15c1451785d024080c140e1683a030595038190245c16d41916808014595160040200505540411401034575024560340505140e024080c055515053024080c1452010090200d5064090200d145450010090200550380913c0d0314040244e0144d5
  | 5, 0, 1 => 0x10091a01419d46601009020055038080341519540e14c090e8305038040244d19140e18c080341550384e1341508d4041142f0040d50383b02408035462010090200d5150040341405540e184080c015501049024080154040245c16c375008090200d0dd4190243a034055
  | 5, 0, 2 => 0x10240344d0dd40e064240344d51c8040243a0354090200d1d45f503804024081d1472024080a8305038730240d0514720105a0205950244e12071135470010090200d51bc040240d05146e0105a0206d51b0190240803540e024080346b502408034231a940e010091a4675
  | 5, 0, 3 => 0x138100200505543e024780200d50243a0340508d41c0ec090200d51dc04024080354091200803455501009138081a140e0245c16c235010010343f0dd45a02005164235120710200d05540e064010343f5010090200d00140e010160c0155010090200d1d940e114100040d5
  | 5, 0, 4 => 0x1fc53024080c14040245c0202751f804024080c1404024080142950107c0040d0dd4721e80903414514c090200d17d40e040080347d5064091384d0dd46e010780e80d5038191f0010354091380503014501008034151ed47a024081e40d5038600203005540e084080340c5
  | 5, 0, 5 => 0x3888024080c14870105a020595010090200d219404024850340551fc040341405540e024080c0755038040905c0c141c01009020305064840240801540e02408034835038040240801d404024082080d514c5a0240801540e0900d13423503804168080b140e01081034805
  | 5, 0, 6 => 0x38042404f03548f010090200d5038092300c13540e01009034415064452380103540e010090208d514c0803405055454010092300851c8190203005540e224090e80d50380422c30229487010090e80d5038010343f08d40e2245a02059508009020300dd404024300505f5
  | 5, 0, 7 => 0x3897024080c14041149603405502408034650dd40401430050155038041383a16540e254090200d501039020010154940100d24c155038090e80d0314091384d08c3750387c0040d08d404020052481550383b024300514040240806005518409020300dd40e02408034915
  | 5, 0, 8 => 0x38a12800803540e0100d050155038041380127d404024080c09e5038090341427549c06408034155210090200508d40426c09020055010090209a0dd4090200d2643750105a164140dd40e14c09020305038191685905141009008034055038041100d10d40e260091384d5
  | 5, 0, 9 => 0x1009020a90dd400064090601441e8092a0080c140416809020a75038042982403540e010a50040d5024050a81419d404290090200d5038980200d055400038040241740000402416015072020300542351c8040240803540913808014a35038041384d1f54a201009020305
  | 5, 0, 10 => 0x10440200505540e2d8090200d5038042d4080c14b414c090200d52cc090200d2c9404024082c429503804024082c14af064090203050240d2b8140dd4ad0105a020595064080342505540e12809020305010090e8052b1404024080e0ac503808030ab05540402408060aa5
  | 5, 0, 11 => 0x2fc04020300554be010090200d50108c2f4081654bc01045004055010092ec6819d419168090206d50200c0c0150dd4ba024080143051c8090200d1d540e2e409020305024081a40d0a9404024b80200552dc040240803540e0104900430514c09120080354040248e0c0aa5
  | 5, 0, 12 => 0x64080346d05540e2e8090200d5038c2024080c140416824020055010090e80d09d404024480c0145038092ec5619d404024c10200550105a0205909d404024bd0341450104e09005135419300090341452d0040243005140e010080340f5010452f401035404090080345f5
  | 5, 0, 13 => 0x64090143005140e11c08164ac5064083200d05540e01001034c751fcc60240803540e0105a13c5950383b09008035494010090609350381f0243a03540e01009230c55038c40200d05540e07c5a020595080090340505140430c090e8305114200040d015487010090200d5
  | 5, 0, 14 => 0x1c804114010c14040040d27c5750385a0b40832d40402408014ca5010450040d0dd40e010090601450108c020590dd40e098080c0155038042403a035419024780e80d5038192300816540e0f8080c0155038c90200d055419168780205951c8530240803540e14c0d050155
  | 5, 0, 15 => 0x1800d050150dd40e024cf034145038d3024080c1419024083483050384533c0103541913808014155344043408e0354040bc010349f50388c33c0816540e010240203051c8cc0240803540e040240341450100902030339472010090c0145010cd0e40801540e3300d050155
  | 5, 1, 0 => 0x70090200d0314040200d1f4375024050c01408d404350090e80d5038db02025055404024da014675364043600803541935c0902030503809020d60c140e064080347d503809020253554043505a0205951c84a0240803546e14c780200d51b8042a0080354af0640d050155
  | 5, 1, 1 => 0x1682d0200505540e384090200d5168090140c05140e024080c0e051b8041e030051404024df034145010840240809d40e0200d054de5038dd0400803540e230081642350388b0340c22940402005054dc50240d0301417d4091a05603414501009020052b140e0b43a034595
  | 5, 1, 2 => 0x10480900803544e020050542352fc61024080354e7010090341450102f0203005540402005054e65160040244813540e394090200d5168090e8050a94040e408014e452d004090080354e3024080345f52fc19024080c140e01009034e25038040241d05140402068034155
  | 5, 1, 3 => 0x1c8ef024080354540105a020595024080340c2794ee024080345f503809034ed05140e0200d1f4235038530248c021404024ec034eb5010093a80803540e3a4090200d51bc040203005540e06c09020305010090200519140d0140c050155038081580d055404024083a05f5
  | 5, 1, 4 => 0x3e024080150040243a034f050f809020300dd40e010080140f50105a020593c144730c090200d50382d0203005540e0100913c0d5038450040c0c147214c090c014530c2d0240d05140e040080c0155150040243a0354040240806093514c09034140dd40e17408034155
  | 5, 1, 5 => 0x36404024080c14090200d28c5f50244e120101354721e8080c0155038e3024080c1404168f50205950b820024080354f30100903414521c04024080154c33d0090e80d53cc041140103540e3c8090200d5038041683a1654040247802018503804024f10514bf024080c0235
  | 5, 1, 6 => 0x24480340c05140803405054a3503804024173e940e3ec090341450105a020050a540e02410134fa53e4090200d0dd40e3e0091384d501009020b12b148701008164ac51c8530240801540e3580d0501550000e0100d02d0193dc08034155038040348002d40e14c09020f65
  | 5, 1, 7 => 0x244e0142a1354041144e004055038fe0200d0554190bc09020305038040840803540e3e008034155038040240d3f54fc0240803437514c090200d09d409230080140c530c090e80d03140e0105a020075168c30200c1654190208e0c015503808030592b14090200d378375
  | 5, 1, 8 => 0x64092a00803540e010393901450100909c3005140e02025030155010c303414055404205020040d5010090207414540e404090200d54000402408035404024080c06a501009138050514af098090200d51fc041680816545330c090203050384c024080354ff06409034145
  | 5, 1, 9 => 0x10090e8050c140e3300913c0d503802024080c14041680832c3751c85d024080c14bc010dd020055000040240504d00e024080350651c8090340c051409040080c03750104e020051f540e0645a020cb5414040244f0154040e40801415503904024080c1419025030200d5
  | 5, 1, 10 => 0x38040243a03540e0200d35415503804168081654041380809c155010090210917d40e12c090203050104e1204d05540e010094200d501024034140dd47238c090200d50bc090203008d40e06424034145038040248c135505010900200550700408408035507010090200d5
  | 5, 1, 11 => 0x385a020cb08d40e064010349f50645a0200505540e0b4090580d5038450800d20140e0104d3e8155038b90244f0354040240505013543404024080354190200d0545f50380400c0d0fd40e01024134305064084300d05540e0100842c2950390a0240803547201009020e85
  | 5, 1, 12 => 0x100844c050a540e0200d055125038240341408d4190240d050b251c8040211105540e080091384d506510024080c14040200d0550f50bc080340c055472024080350e5010dd0200d0dd409020050a8295010010349f0dd40e010010c03f50380d0501543940e064dd0200d5
  | 5, 1, 13 => 0x10081d0150dd40e024080c11c50107846c0803547202408034a3546804168081b540e46409020305038040240d46140e03414054a3545c600240803541b0240d050375038041f0010c1516010090201850387a0240d051472454090203050245c0200503151414c090200d5
  | 5, 1, 14 => 0x10080c0150dd40e37408034235038010349f08d45a02005054235010091a40519d40e0240803455547c04024080c1419024080c0eb51505302408035404120240344d5064c30240d05143b02408034055038084780d05540e010084741550200d0542317d40e08008034155
  | 5, 1, 15 => 0x6478090080354040200519c15538c09034140dd4090400d014145150040243005140e14c09021205038040840801540e14c090e80d5180090203017d40e14c5a0205951c8040245c16d40e18408034155038020341405540e07c240200d5064390240801545e174090200d5
  | 5, 2, 0 => 0x38040580d0555240100948c0d530c090341408d40e330090e80d503804024080a140e3305a020595038600244e1354000100902000403809020990c140e01009021225011210240d05142d0240d014145414040243a015472024080342a5064091384813541902005054295
  | 5, 2, 1 => 0x24481c4080c14040240842c0550384e0304d05540402408035295180090e80d0dd4040244d3e83750e4090200508d46016808164375038190244d3e942f02408035285039270200d0554040244e0205751b8040c40803540430c09034e25039260240803540e494090200d5
  | 5, 2, 2 => 0x38094bc0c051404024080352e50244e1204d08d408014150a4235038b90243a035404024080c07b5038ba0245c16d47e010090200d5038092300828d51614c092383050392d0200d0554090200d0306a5038044b00103540e010d803414501009020304ad40e010010352a5
  | 5, 2, 3 => 0x380422c0d22940e0245c0305b5168080140c165404168c30e85954c0190240803540e0103a164ac50380444c140a540440808034155010090341417d404114010345f5038090200d1d540e010241700d50240d050a30dd4041382401414514c080c0150dd40430c0913c0d5
  | 5, 2, 4 => 0x10dd13808015472184090203050383b0240d0514610240803437514c09020050c140416809014145038094cc080354040208e094155038044c8850354040248c0e80551fc04024300514090e80d0140c51c8190200d05547208009020305010080353105540e0244d3e8235
  | 5, 2, 5 => 0x38010340c0fd40e010240e80d5010090200d27940e010091d014503804168084d9404024080353550380411403035494010090c0935064090200519d40e14c090200d5038042302413540e0900d0304d501009020b10c1466010090141450100d01414055534010780200d5
  | 5, 2, 6 => 0x387c0040d031539064090200d521089024080154040244e1a014549c090200d0dd4041680809c155038040243005140e011380040d5010f50900803540e010450043051c8080341508d40402416034375039370240803540904008014fa503819024160354a2010090200d5
  | 5, 2, 7 => 0x393c0900803540e010490040d5038044ec24035484024080140c5010080340503d40e010080c07d5024080146708d40e024080313a503808034154a1472180090203052bc190240803540e0104e3141550384a0240803540e11c090341450244e0304d0dd409020050a8ac5
  | 5, 2, 8 => 0x38240200d155404024085000d51fc040900803553f010090200d50640d050150dd404114480040d5010080353e0554b4010450040d507004024300514720200c0c0155038090580d08d4ba0240803405501009020a70c140e024080353d5324090200d17d40e36c09034145
  | 5, 2, 9 => 0x3853024300514190240803542503853114010c141902408320305064090202b03540e32409020745038042054103540402027054295038c4024080c14042c40d050155010090600505141911401034055010092300801540e010081642c50105a30c0816540e01008164ac5
  | 5, 2, 10 => 0x71490240803540e520090203051c8040240d05145a02408014de503414054230dd547010080341551c80411401035546010090200d5010090214503540e3240902030501008014fa05540e0b4090341350105a0240851140e01024034c550383e0200d05540402408015435
  | 5, 2, 11 => 0x160040248e3a140e02408034e0502408035280dd40e010090214a501009034053894040bc091384d5038090e80d43940e168081650e5180090c0140dd4450040d0142350b8040200d0554041142f034805038d30240803540e1e8080c0155038cc024300514200244e020055
  | 5, 2, 12 => 0x100913c0d01548701009034145010091700801540e224450040d50382d0244e13546f010080341550381b0240803540e024080354d5038040341403d40e0243a034a350385a0205928d40e114010354c52fc1902408035409138050a814552c04024080c14091a40d0a8145
  | 5, 2, 13 => 0x10090200d53d40e3bc090c01451c8530240d05142d0243a03437551853024080354040240809c6751682d020590dd47f31809034145010090e80d14540e410090e80d545804024790c140e010090214e5038040e80d0a54090140c0c01450105a0205914540e22409034145
  | 5, 2, 14 => 0x2bc190202505540e010240c014503953024080c1404114785040d503804020e40a547209809020305010090214001542f548090341451c83e024080c14bf0240803423506409020053e9404024080943751142f5480103543e02408034375011510200d54140e06409020255
  | 5, 2, 15 => 0x2408014fa08d4bf024080303052b4040240d05140e0115a020595038090202508d40408408034055039590240806140e560090200d5038ee024080354040200d055575039560240d05140e558450040d5038090200d55542e064090200d5038090200d55140e0200d0307d5
  | 5, 3, 0 => 0x10090200d1a94e30240d0505f5458041688e165404168780215f5038041384d05540e45409020305038040215e05540e024080355d5038040215c055409020050c0a3514c091700801540e024080355b502448040080c140e010dd0203051c8040240505140e0100127c305
  | 5, 3, 1 => 0x38040240d02d42e0100902000501009034130dd40e064090341350381f114010354040248c0144d5010c302430051404024bb19c37503819024bb19d4040240d09c145010450040d09d40454408034b250b8090200d08d40412024034145010840243a01556001009020055
  | 5, 3, 2 => 0x38041687c58940e011610040d50384b0240803540e010030040d53f809021090dd4d10102f0040d532409034140dd4040243a03405506c092380d2a940e010091705b50380202408035472024100203051c85d0240803540e010840904d50385a18c0816540402418050935
  | 5, 3, 3 => 0x10c3020592b1404350450040d5038040040d0fd404594090203051bcba024080c1419024080c05f52bc080342a05540e0240d04c2352fc040e40839140e024bb19c235038db0203005540e0240d051645560090200d27940e010240344d5010090341458d40411401035635
  | 5, 3, 4 => 0x2408034051554040244e134375038040240859d40e0107c0040d5064091a00d051472454090200d50bc200240d05142f024080303051142f0800103540e024300510e501045034800dd40e598090200d506510024080354043500903414501008014ab05540e06445034805
  | 5, 3, 5 => 0x105a0241601540430c240200d5024080c02317d40e16808030cb55a0040240d05140e01008060155038040200716540e14c091705b501084024080154190243a034375038090c01428d40416932020055168090142a0514091580d050375039190240803540e138100904d5
  | 5, 3, 6 => 0x243a034230dd4d9010240200d5038040240826940e0240803499538c090200d33940e024080346552fd6a024080c14091a00d05023503861024080c1454010450040d5038240340c0514040240803569501009020273e940e0040d27d4c5034050a81405540e1140d200235
  | 5, 3, 7 => 0x3809034ae05140e2e8080c015503804024082a540e024085bc0d5024685b80d05140e11c090580d51b80402025055419024480203050396d024080c156c010090341455b0041140103540e0100905830501009138085ad400010310200d4038042300127d40e0040d0309f5
  | 5, 3, 8 => 0x645a020591b5472080090200d50248c020050a940e0800d05015530c2d0200d0554c30240d0301453f809034140dd49407c09034145010090200d5c940e5c4090200d5038040245c2ed40422c0d0148a50392d024080c1404024850343750b4091380801540e5c0090200d5
  | 5, 3, 9 => 0x10090200524940e5d4095d030502005030150a5472184090200d5010090200d0d143e02408238305024480203008d4530240803405503804020030354720640902030501030050150dd40e010080342c5064090e92303540e0643005015503973024080c140440809020305
  | 5, 3, 10 => 0x1c8600240803540e1800d05015501009020a9279404024080743751c8090203008d57701009020305038300501508d40402001014295128090200d01540e010450040d50381f37408035404024080c176527019024080354040141419c155010090143005140411401014305
  | 5, 3, 11 => 0x1009020304f94bf0100902030508009034140dd409170080142a5114200040d0dd46e49c780200d5070040240d05140e07c080c015501008014592b145a0b4090e80550104e0904d0dd40e024080c1285038191382413540e16808164de5250190200d05541902408034255
  | 5, 3, 12 => 0x38041683a32d41902408094155038531140103540e13824134235010091384831540e01132230085024080140c19d40e5e4090200d5010090148a19d43b02408014fa55e0040240d051453024050c01451e8090203017d4191e0080c0155064090c0140dd40e0100d164e25
  | 5, 3, 13 => 0x180450040d0dd4090c01408c375038cc1140103540e01009314fa506408034152c940e520090200d50397d025740c142e028090200d50383e024080c140e5f009020305038040257b0354040240d0509e5010090217a035404114010349e50382d0243a0c140e14c09034145
  | 5, 3, 14 => 0x3959024080c140402408014dc552c04024080354041680901413506c090200d01540e5fc090341452fc53024080c1409138100144d501009058052b140e3e4090200d5038042d40d05140e5f8090200d5064c30200d055494064090201850b804024080c140e12809034145
  | 5, 3, 15 => 0x1c83e0240803540e0980d050155038041680832d40e0102505015503809040080c140e010090c0135038ef0240d0514090e80d0142a530c080341508d40e010d81384d5010092300505140e01021134fa501045230010154450040d0140c501009020570c140d03014054375
  | 5, 4, 0 => 0x38090200d60d404138051341550645a0243a01540e0ec091384d5039820240d05142e0100d050155010090200d60547201009021805038042305913540e010840049f5038040900d0514040240d050ce5010091384d17d40e008010343f5518040240d051472098090200d5
  | 5, 4, 1 => 0x3809158300514020240803405503804024c504940e080090e80d501185024080c1404024680c014521009020050a94040bc0d050155010094bc05051404024080d0e6503804114302014530bc09020305038040040d27d4bf024080340c5039590341405558402408034375
  | 5, 4, 2 => 0x102403405135587024080343750385d0243005140e010090204650398602408035472024100200d5024080140c3e940e0400d050155038040240804944a02408014e6503809020250314040243a0c0375168090e80508d40e064090e8305038040200d01d40e010081d0155
  | 5, 4, 3 => 0x380962c080c140e010456280d5624040240803540e02408035885038090e83008d40402109054375010091380809d4040040d0143f50380416816165409020ae0c037506409021093ad404020050542950105a0248501540e38c090341450b8090200d03140e011320e80d5
  | 5, 4, 4 => 0x21c2d0240803540e010092143050642f0240d051420024080143050ec090200d0dd4191142f0040d50648e03414055404024080153a5010092f4080c140e63808034155634040240803540e114010350e5038600243a0354041f0010340550387c18c0103540e010456300d5
  | 5, 4, 5 => 0x2d0040248503542f0240d0502351142f0040d08d4bf5a8090200d50b409034140dd4090142a0c0145038020240d05140e008450040d502410034140dd4040240d050515038090340c04d40e0240d050a35038092ec0c19d40e11401034a35038090200d63d4040240d0506a5
  | 5, 4, 6 => 0x24680340c0514bc010050501550396d0240803547214c09021115038450340c2014090200d20c3750105a0243a09d4090200c0c05f5038f40200d0554190240803592545c04114c803540e011910200d5011900240801540e0104e1340f52bc190203005540e024cf020305
  | 5, 4, 7 => 0x100d050150dd40e080090c014503973024080354000100902034403845080010c1404210090141450000e010080b1053024080c03750108411401015420024080349e565004024080354090e80d03037501009170053e9593010a8020305120100900803540e2e808034155
  | 5, 4, 8 => 0x1008014152b1404024082c037512809020300dd40e0985a02059503808094d505540e02463034145010450040d01540465809020305010090c4080354f3010090203053e4090200d1a9404024080143d51600402405051595010240200d51c8040c014055472064090200d5
  | 5, 4, 9 => 0x64091e04e13540e02408035285010090200d6654000380400c0d4010310200d661487064090200d565c04024080c140006409020254024481c40d051460024080349e503804034e205547202408034235024480200c0c14040240803576551c041680816543b0244e020055
  | 5, 4, 10 => 0x399b02408035404168390200550399a024080c14870240803423501009060140dd4191140103437506409020790c140e0100d2003f503819024180514bf010090200d501009020000fd472024080303050102f0243a03540e030300501550380413c0d05540e010450340b5
  | 5, 4, 11 => 0x10840240815d5a0010090200d5038980240d0514450040d08c375038090601408d40e5f4095d00d5038042305905140e010090202550383e0240803559f010090200d50399e02408035404024080140f50399d024080354190259c0200d5038090403a03543e02408014305
  | 5, 4, 12 => 0x6445004c80354043d408034155010c30241603540416808014cb5064090346d0514e3024080c037502410020050c14480900803423501008034153c140e01045231625010090200d6854bf14c090200d50b804024080354c9024080347b50104e01414055419120240200d5
  | 5, 4, 13 => 0x2f0040243a015454010092140d5039a80200d69d4040040d0149f5064091a40d05140402408015a651fc040244e13540e010096944d5010091380850140e0108b6900d5039a30240803540e688090200d522409138080154040900d014145458043748e03540e010092ec675
  | 5, 4, 14 => 0x428090200d0dd4040243a034375038190243a03540e0245603414501078034146614041142f0043050383b024080c1404360480200d5011850240803540e0104503480514c2f02408035404114090200050380803415155404024080c05f5010092f43a0354090203028c375
  | 5, 4, 15 => 0x100d0501517d48408009020055038090e80d08d45a0243a0140c514c090203017d40e011ab0040d5038040348a10d4041158c0340551f8040200d05540e024086a80d5010210240801540e024cf0e80d503853025a902140e080010343f5180090200d1a9472010090e8305
  | 5, 5, 0 => 0x2408034750dd4bc010090203452f0530240801540e0240803435501009020056b54042900902030501039024050514720100902030511401034050a940e01030050155038042d44e1355ac024080345f5038090e80c0c140e010010340b5038040248503540e0cc090200d5
  | 5, 5, 1 => 0x38530c01405545302408034375010c30240d04d419034050501552f04a0240801540e0240d05112503889024080c140e010090200056bc0402408015593010a80200d51142f0040d03140e024085303050108b0348a0dd40e01009035ae50381922c0d229472024080c0755
  | 5, 5, 2 => 0x2b404024080c14090200d08c9e503956024080c142e008090200d5038090210b03144a02408034375034050501508d4723300902030501045004300dd4720100d05015503819114010c142f54809020305038040349f20140e22c0d228235064090200d27947214c09020305
  | 5, 5, 3 => 0x248c33c0801542e010010343f50392d114010354020bc090200d50640923008015409040080346a50105a2400801540e180450040d565c0402408035517024080350e538c090203017d40e1381013415502408034054a140e49c09034145010c30244e13540e114010c0235
  | 5, 5, 4 => 0x38450040d4a14040342705015514c09020270c142f08009020305010d4024080c140e024080c1645010090203058d43e024080340550248c0200508d4040bc010343f50399a024080354d90100803415532409020300dd59b024080340551c8090200d0314723bc09020305
  | 5, 5, 5 => 0x45053024080c140e024082b8305010090200d6c1472024080c10e55b004024080c155802408034375038200040d27d404025a90200551c8e3024080c14090200d2b85f5114010340c0dd40e010010343d503984024080354840241002005545004024080c1404168090e8055
  | 5, 5, 6 => 0x1c8090203028d4041140d014805010092300809d42e010450040d5
  | 6, 0, 0 => 0x38090200d164a360000416809020055038096c408034a360000e564090341451c804024780200d6038090200d030e660105a024080c0376038040243a0341565f404024080345f6038040240d57c1460007f01009020305038041e00d05015603826024085040d603804168081641560381916809020306000040244e0144d5
  | 6, 0, 1 => 0x38190200d0c015645804168090200560100913808014fa603804025b3034146038260244e0200d603804021130c01565f404168090200564680e0100902030603804024d0020306038450200d05423603804090080040d65f47f010090203060381f02408034aa603804025b2020306458040248e03430645804024080345f6
  | 6, 0, 2 => 0x1b80402408014306038090200d28db765f4040200d01415603804210090200d603804169320200d60380969008034236000040200d014155000040bc0903414503804024080c1b6603804025b50200d6010080343005437603804024010344d6000041142f0040d50000e0ec090200d50397514c09020306039b4010092140d6
  | 6, 0, 3 => 0x105a02408014146010090200d0143066ecb4010090200d603804168090580d66e804024080340566e40e3e0090200d603804024080c1b8603809240080342360380422c080348a60000e01009020745038090200d3a00c60380422c08034596010091a40d014146458040200d014156010090200d0505f6038530e409020306
  | 6, 0, 4 => 0x3860168090200d6038a1010090200d60000e0b40903414503804024080346a603804024086f00d61c9b4010090203060000e01009020305038040e4090205963446e010780200d60000e0241003414503804024080c08065a004024080344d61c8040e4090200d6038040240832c3061600e010090200d60385a024080c0236
  | 6, 0, 5 => 0x102f0244e0200d6038041140903480603804024c50c0146038040205905429603804024080c06761b8af01008034156038040200d054eb615004024080344d6064450240803437603808034300542360385302408034e461fc04024080341564580e01009020306038040341405443603804021130345960100803405050156
  | 6, 0, 6 => 0x38090040d03014603804024080c05b6038040243a03405603804024080c0146038040243a0344d60380416808014596038040243039014603804168081644d603804114080043061c804024a80200d600004024084243750385a0200d03015603804368080341566f4040200d054376010c3024080040d60000402408014295
  | 6, 0, 7 => 0x105a024081643766f40402408034056038040200d700156039bf01009034146000190200d05437503819168090205963440e024080340c645c04024080343762f07201009020306039be010090200d62f00e3300803415645c0e064090200d6038041f00103459601009020050c015603804204090200d6038046900d134156
  | 6, 0, 8 => 0x1600e010096f00d6038190200d164156010090208e034aa6114090200d08c376038040244e2ec146000190248e0341450380402408034156038041140903414670c0e010090200d6038c602408035c260382d0244e0200d614c04024080143061b00e010090200d6458040248e034596010091e0080355f670547010090200d6
  | 6, 0, 9 => 0x380918c080345960397d14c09020306038040258c0200d603839024080340c60000e14c090203050381f02408034e8601009020300dc5f61b80e14c090200d603804024086280d614c090200d0143060000e0243a0340c500004020b10341550000e168080305950100803459054376064090200d0c03760105a0240d014146
  | 6, 0, 10 => 0x1fc04024080344d600072010090200d5000080341508c37571404024080340560385a024081642364146e010090200560000e0100d050155010090200d0148a603804034800501564580e14c09020306010090200d01459603809020010350e645c0e024080342360380402408035c46038a114c090200d60100912008034146
  | 6, 0, 11 => 0x2500e0240d0301460380411401034306064090200d014146038040240803492645872010090200d641404024080340560000e330090203054580e0100d0501561c97d010090200d6038080340c0542961b80e010090c0146038040244e1343760397d0100d0501561600e330090200d6038090200d030436010c3024080e80d6
  | 6, 0, 12 => 0x3853024080c0146038040240871c0d60380902001034a360380421009020056024080343008c3760384a010090200d606409138082380d6038040244e021116038040341419c156038040200d055986038040240d0c01460380803459054236038040247c035626038cc024086f00d6039bb011c60200d6039ba01009034146
  | 6, 0, 13 => 0x1c804024080345b6038041148e0040d61c80402408034146168090200d030376038040214103415603804020010342962f00e024080303061c80e010080c0156010090200513430603804024080c1ca6010090200d015c9603804024085d03060380402030054ac603853024080c05b60380402408035c8600060024080c0375
  | 6, 0, 14 => 0xe2e8090200d502408034050502366d0040244e0200560108b0240d014146039cc010080341560380402408035cb60000e010080340f5000bc0100901414503804024080344d603804138080341560380844c0d0301564680e024080340c603853024080341563440e07c090200d603809340080340c600009138080142a5
  | 6, 0, 15 => 0x105a30c08034596038040200d164ac62bc040200d01415603809040240200d645c04024083200d6010094c8080340560385a0b4090e80d6064090200d16437603804024440200d6038cc0240803415603804024300501562700e0100803415603804738090200d600009020050303050380402408035cd600087010090200d5
  | 6, 1, 0 => 0x1b80e0980803415603804020011643062bc190240803415603826168090200d603804210240200d6038090200d030806180090200d05437603853010090c01460380402408035cf60000e3bc090203050007214c090200d5038090200d030cb6010090200d0149f60100923008034056039bd010090341461b8041e008034146
  | 6, 1, 1 => 0x39d0010080c0156038ba024080345b61600e010240200d62bc0e01009020306038040200d094156038040240d228676000040240d0503750383b02408034fa60380402408034aa6038530240d0c0146000041140103437551c04168090200d603804025a40343f60000e010090601450000e064450040d503809138100204d6
  | 6, 1, 2 => 0x38190240803598603804114010345960100913848020306458040240d05037603804024082ec30603853024085d03061b8040247802030603804168390203064580e064090341465f4040240d0503760000e01024020305038090200d0306761b80e010240200d6038046900803443600072010090c01452f0040244e020056
  | 6, 1, 3 => 0x402408014ac503804300090341460240803405030156038090200d0305b603804168090206d6010450bc09020306039d1010090200d6458040248e0040d6039c501009034146010090341419c376010090200d0dd98603845020010340c6024080345908c376038040240d0508a6038190240d050676038040240d164146
  | 6, 1, 4 => 0x3804025c6020306038040200d1b415600072010090200551c804024080c037603819024085040d62bc0e36c090200d6010080040d054376038040200d74c1560385302408034056039d2010090200d603804024080c0fa61c80e0640902030603853024080344d603819020010341564140e010090341460397d318090200d6
  | 6, 1, 5 => 0x38cc024080344d603804024050c01460108430c090200d6038040244d0c01464580e0240d05023603845080090040d6010091380803437603804020c8034156000e3024080345f50000e01009034e25740b4010080341561b80402408034b2603820024080343f6038040244e0904d60000e114010342350100902141034376
  | 6, 1, 6 => 0x3809138100344d6038040900803415603804024780e80d60380402416034ac60380416878020596038090341419c236038090200d08d986038041683a03415673004024080343760380402408588306038040240103443600004120240200d501009020010340560381b010090200d6038040244d0c05b61c8040244e020306
  | 6, 1, 7 => 0x100912008034fa603809020d60341560380902141034236064090200d1646d601151024080343761c80e024080c0236038080040d054236038042d4080344d6039d06f4080341560000430c0902030501009170080340560380402408034dc6038041680903413603804024080c1d46180090200d1343766e40402408034d26
  | 6, 1, 8 => 0x3804114010349f60000e0105a0e85956d05401009020306038041148c0040d62bc0e0100d050156038040253203414601009138da0200560380402408034e66000c90240803437503804024083483060000e0240c0c0145038c40240803459603804138080141561b80e0240d0301460000e0100913c0d50380413808134156
  | 6, 1, 9 => 0x2408034050304d67600e010090341461fc0402408035c261600e01009020e860380402408035d76010090200d09c146039d6010080341562f00e010090215f6039d5010090200d674004024080c0376038042ec0d050156039c1010092140d6038040240d27c1460385d024080343060380435c09020306038040248c034146
  | 6, 1, 10 => 0xe024080c10e50645a024082380d6064091e008034146064090200103437670404024080343761787201009020306038046900d054436038040251b0200d62500402408034056010090203a0340562fc0e010090203060380402408035d96038040245c0205b60380402408034e860381f024080341460000e02408035645
  | 6, 1, 11 => 0x3819168090e80d603804025a4020306000040244e014145038040200d4441560000e010210200d503804090080344d603804774080040d603804024087700d601009340082380d6038090340c05015676c0e010450040d6114090200d0142a603804768090200d603804168091384d603804114080c01560380913808030306
  | 6, 1, 12 => 0x94064090341450380423008004596038080040d0305960380402490020306010090900803437603804168080341566d004024080345f64680e0105a02059603804020010343f6038531740902030603819024240200d60380402408035de60000e024080c0a351b80e02408034a360105a0243a034376038041380d134156
  | 6, 1, 13 => 0x3809020bb0340c6038043dc08034156038041f0080040d61f80402408035c263440e010090200d603802010090200d6038040252f0341462bc0e024080340c603804114096900d6024080040d08c37600008034050a8155038040240103414601008034150dcb262500402408034aa60380478009020306000af01008035df5
  | 6, 1, 14 => 0x385a0243a034236010090200d0152060380416808164cb61142f024080340c603819024bb0341460103902408014306038090200d0550e602408034050a8306038040245c0345b60105a0200d0145960000e010092304d5038040245c034146038cc02408034e666d0040200d01415678404024080343760244e120080340c6
  | 6, 1, 15 => 0x3881410090200d6038040208e0c0156038040e4090200d6010090200d014c564580e0105a02059603804025e30200d60397d010090e80d60380402408035e260397d0105a020596038090200d030fa603809090080342362f004024080345f60384a02408034e660000e010090e80d50000e0105a020595010092ec0d050376
  | 6, 2, 0 => 0x380913808030596038040248c021626038090200d0316260380402408034436038090340c134146039e701008034156039e6010090200d63fc0e01009034146038040240d051e56010090200d014e46038040bc090203061500402408034146038090200d054a3603861024080c0e46010c3024080344d6039e4010090200d6
  | 6, 2, 1 => 0x380422c08034156039bd010080c0156038041148b034146038046900d050156038092ec0d0502362500e01009034146038040240831467603804024087a00d601045024080c037603804168081641460000e02408034ae503819114090203060385302408034a36038040200d05429603804168092140d62f0040200d014156
  | 6, 2, 2 => 0x116010092383050000e08008034155010091380d134376038041680902113603804024300509361b80e024080351c603804024087a40d6038190244e0344d61c804024080c111616116010092380d64d00e010090200d603853024780200d603804025030200d603804024a80200d606409020013200d60381b02408034aa6
  | 6, 2, 3 => 0x7b00e0100903414603804021130341564680e010090200d603804024d00200d6010840240803405600004020300543750380402408035eb60000e064080c015503804024080353a60000e0240803455545c0e01009020306140720100902030603804024084240d6010090040d0144d62f00e01009020306038047a8090200d6
  | 6, 2, 4 => 0x3860114090200d60000402408014305038530e4090200d602408034050a8596038040200d0545f6010090200d3ac5f6038040210c0341561c8040200d0c01560380402408035b6603845024080c02360386101009020306038044ec09034146038090200d1350e61c80e1e80902030603820024080343067b40e01009034146
  | 6, 2, 5 => 0x380444009020306038040240d051df60105a024da020056038040244e0215f60b804024080343f60392d114090200d65f40402408014306038091380d1342361fc040240803414601009021bc0340560380402408035b860380416808014156038047b8090200d6039b414c0902030603804024d80200d60386102408034306
  | 6, 2, 6 => 0x38040240844c2966e40e01008034156010da0200d01415603804025f20200d67c40e010090200d6010091382402005601009021f0034376038040240d480146038450200d030156038040e4090c01460000e020300542351c9b4010090200d6038040240d051ef60380402408034806039b40100d0501560380402408034cb6
  | 6, 2, 7 => 0x2f00e14c0902030603804024080c0eb67cdd0010090200d60007e010090200d50380430c09034146010090200d0a437603804640090200d6038040240d3145b6010810240803405601009020050c05b6038040240d3141460381902408034296038040240803467603809690080340c625004024080349360000e18008034155
  | 6, 2, 8 => 0x2f00e0100d05015603804024080345b6010450bc090040d60108b0240803437603804024da020306038040e40902005603860024080343060381922c090200d6038040240d390146168c30b4090200d603804114080040d60382d02408034ac60244e0400803405603809240080340c625004024780200d60102f024080343f6
  | 6, 2, 9 => 0x38040244e1204d60380402005054296038041e0240200d603804024087d80d600019024080c037514c04024080340560000416809014145038080340c0c01560380402408035f562f00e330090203060000e0108b0348a5000040240d0505f52f072010090200d60380402408035f46010090200d014156010450240d014146
  | 6, 2, 10 => 0x4034050501551c81902408034306038047e8090200d6039f9010090200d6038040245c034fa6038090200d0a4236010096300803405603820024080345960100902113034376000530240801430501009021090dceb67e00e010090200d61500402408035f7603804114093680d6038190240844c0d6010090218a034056
  | 6, 2, 11 => 0x38450240803528603804025b20204d6458040248e0344d600004024080349e5038c902408034b260397d14c090200d62fc04024080c0e46039b4010092300861c804024080c05f64580e010096f00d603804210090341460000e14c090200d5038040240d7ec14601009020590c037603804210450040d60381902408164306
  | 6, 2, 12 => 0x114090200d03037603809021130342360380423008034596010080344d054376000090203008c3750000e010090c0145038190200d1341561b80e0100903414603804024080343d66d0040240d05037601009138080345f60000e010450043051600e010090341461b80e010450040d6001050100902005501009034050c0146
  | 6, 2, 13 => 0x105a30c08034156038040200d054ac6000af064090200d50380402408035fc6064090200d0543761c8090200d0c02360000e128090200d5039e6010240200d6010090200d7eca766e404024080343764580e010090c014676c0e010080c01566e40e064090200d60105a0244e02005603804025bc0341461600e260090200d6
  | 6, 2, 14 => 0x385a0240803059603804020010c0156038600240803459645c0e024080340c64900e010090e80d6000040248e034aa51c80e0100803415601151024080345f60380402408035ca64c00e010090200d603804025fd02030603804024085d00d6038040243005067603804024080c19860383b0244e0200d603809020590c0236
  | 6, 2, 15 => 0x4024480341450380913810034146038040200d0543f6038080344d05423603820024080349f6000b4010090341457f80e010090200d62f0040240d0503760380420409034146038040243016c1460380416808165626024080040d0142a62f00e0640903414601009020b1034156000080340c054375458040248e034aa6
  | 6, 3, 0 => 0x10090200d0dd926024080341508c37603804114095040d62fc0402408034306038040240d050156000040248c020055039cc010090203060380411401034156024080340c0c037600004168c30205950000e01008164ac503804024080146766e40e02408034236038040240813467603826114090200d6038040244e020306
  | 6, 3, 1 => 0x3a01010090200d64e40e010090200d670404168090200560000e098080341552f00e0240d05023645894010090200d61fc04025c60200d60000e14c090c01450380844cd603415603853010090341460b804114090200d6010090200d014aa6000190240d01414503a00010090200d645c0e558090200d67fc0e01008034156
  | 6, 3, 2 => 0x1009138480200d6010450240803457603804024082ec0d60383e0240803430603853024085d00d603804168390200d62d0040244e0200d60000402408034ce5038040200d05603600072010090341452bc0e010090200d603804026020203061b80e0980902030601009034050508a600146010090200d50100903405164146
  | 6, 3, 3 => 0x3804024080c180603804814090200d600009034050502350645a30c090200d60381902408034ac603804024080340f6010450bc090200d603853024080c0376038040240844cac603804168090215f64580e010240200d60380402204034156038040240d13480603804024ec0200d60397d010240200d60382602408034306
  | 6, 3, 4 => 0x3804021b303415601009020010c037603819024080043060006e01078034145038530244e020306039c1010090203061c804024080343761780e010090203062f00e0100913c0d6038040200d57c1560380402408034fa61c80e064090200d6038040341405437603820024080040d60640913808034056010090200d2b0376
  | 6, 3, 5 => 0x3804024083203060000e06c090200d503804024080ac0d6010090200d0fc376038190245c020306038040203a03459603804024080356260000e0244e0404d5038040240d1345b603819024080343f61c8040244e0200d6038040240d134146038041380d050156038041140103405603804026060200d603845024100200d6
  | 6, 3, 6 => 0x102f02408034306010090200d014e66168c3024080342364580e06c090200d6038090200d2b023603804168090e8306038040240d051cd6458040248e034e86038044c8080040d60104502401034376000040245c0200552f00e0240803564603819114090040d6024080340c16437601009170080c03760380402408035426
  | 6, 3, 7 => 0xe17409020305038040240803608603809020010c0236038040200d056076704b4010090200d60000e114010340c51b8041e0085040d6010091f0080343761c80e024080342360244e0200d0142360380402424020306038190247c0200d60385302408035f7603804020010349f6039d0010092140d60700402408034fa6
  | 6, 3, 8 => 0x3845024010342361c9d0010090203068280e010090200d6038090200d03198603809170080c0236010090200d3a00560000e38c090200d50380416808034cb6318040240d014146038090200d0fc236038090400803430603860024080040d6039e1010090203064580e0240d0301461b8041e04e0200d60380402408036096
  | 6, 3, 9 => 0x17872010090200d61c87a024080343064140e098090200d62fc0e010090200d61c80e02408030306038091f008034236038890244e0200d603804114091384d603804025a902030603804334080345961780e14c09020306039b4010090e80d6010c30240803414606445024082380d60382602408034596039b40105a020596
  | 6, 3, 10 => 0xe0104e134155038190244e0341460105a0200d01415603804024080360d601009021b30343760380402408035a6603804024080360c601009138480204d603804024080360b6000190208e034155038040244e0209f645c04024082380d6010090200d015c261600e010dd0200d6010090200d57c37603819024080355f6
  | 6, 3, 11 => 0x380402408014fa60380402408134fa6038040240883c0d603804168090e8596039ba010091384d603853174090200d63440402408034056064090208e03430603804294090200d60380483809034146010090040d01414600004024080346a52f00e010090e80d603804025a40200d62f00e0105a020596010091380d050376
  | 6, 3, 12 => 0x9020050a83055180402408035f760000e010091705b50000e008090200d52bc0e01008094156038041240902030638c090200d0dc5f60385a0b40903414601009020300dcb267cc0e010090200d6038090200d57c23603804024080361060102f02408034596000040240d09c1451400e01009020306038040244e134306
  | 6, 3, 13 => 0x38040240803612611420024080340560104e120240200d60382d0240803459603804844080341566d00402408014306038040040d1644d60380904008034596038091380d0502362f00411409020056010080341510c376038040240d050e66039ba01008034156038190200d0544360b80e010090200d6000040243a034055
  | 6, 3, 14 => 0x380409008034fa603804024087c03068500e010090200d60000e010010343f50105a024480200d6024080040d030376010091380803427603804084090200d62d004168090200d60380402408034c764140e0b4090200d6010080340505429601009020303903760000e010240344d503819024080c0e4684c0e01008034156
  | 6, 3, 15 => 0x102f024080349f603809090080340c6000040244e1343750000e0107c0040d503884080090200d60000e064091384d502408034050a81560385a0243a0340c62f004024080143061c804114090203060380402408036156010090200d27c5766ec0402408034056010450240803437603853024080c1116038080341510c236
  | 6, 4, 0 => 0x380420408034596039c5010091384d60000e0800902030503826024080040d645c0e010090200d60001902408034eb5000042100902005514072010090200d603a16010090200d6064090208e03459603809020303902360000e024080351c50100844c0d014156468040240803405601009340080340561c80402408035116
  | 6, 4, 1 => 0x60024080345f5010d40244e0200d6458040200d05437603861010090200d63440e010090341461b804024080c0376011ee024080340563f8090200d0dceb64580e064080341565f4040200d0543763440e010450040d61c80e1e8090200d601009020740343761b80e06409020306038090200d57e1760380416809020596
  | 6, 4, 2 => 0x3804440090200d6038190200d0501561b804168780200d603804024080c05f6039ba010097c00d6039b414c090200d6458040248e034146038040240d200436010090200d014806039c501008034156010090200d0c03760000e0244e134235038040200d228156038040e40800430600054010090341450000e18409020305
  | 6, 4, 3 => 0x102f024080040d60382002408034156010450200103405603845080090341460384502408030306038040204d0c01564580e0200d054236784ad010090200d61b80e024080c02361c804024082383060380402218034156039b4010090c01460380402468034146038040e409034146010090200d0146760100803414054376
  | 6, 4, 4 => 0x76d17010090200d601009020300543763cc04114090200d62f004024080145962f00e14c090200d600004024080347b503819024080c0156150040244e0200d60000e18009020305038040243a03437600009138100200550380402408035ad6010090200d17d926010093680801430621c04168090200d60380402408036196
  | 6, 4, 5 => 0x7f01009034145038044c8080341562f00e010090c01460381916809034146039bb01009034146038040244e021206038040244e0e80d614c04024080c0376039bb010450040d6414bc0100902005603809040080040d601045024da0340560100844cb103415603808034140542366f40402408034376038091380d0304d6
  | 6, 4, 6 => 0x1c80402408164306010090200d228376010090200d16437603819024080348a603809020300542367316c010090200d62f00e128090200d6038040244e020c56000530240803405500072064090203050380402408035c0614c090200d0c0376038040240d4e81466bc0e010090200d603804025b20341460105a0240d050376
  | 6, 4, 7 => 0x3804114010348060385a0240d0502368740e0100803415603a1c010090200d6038040244802030686c0e010090200d641404024080343764140e064090200d603860024080341562fc0402408034e4676c0e010091384d6038044ec091380d600004024050c0145010450244e0200561c804024080345f60121a02408034376
  | 6, 4, 8 => 0x1009230bd0200d6038040244e0044d64580e01009034146038091380803455600072024080c023570454010090200d6064090208e0040d60397d010450040d66d00402408034ce60380416809034e260000e01009034145038040240d2001460000e010450040d5038040240d32c146519b4010090200d601081408090200d6
  | 6, 4, 9 => 0x8800e010090200d61c80e010090203060381922c090341460100913808014306038040243a48c0d64140e02408034236250040247803414603804168081646d6039c1010090e80d6038040245c021116038090200d2282360380487c090200d6038040244e021fb6250040240d05093603804204080040d603804024080361e6
  | 6, 4, 10 => 0x3804024080c03f60380402408036216010092300803437603819024080349f6038190248c0200d62bc040200d054376000bf01009020305038040244e0200d603804168900200d62bc0e06408034156038040e4080c0e46000090200c0c03750380477409020306038040240d16c1460108b0240d050376038041680913c0d6
  | 6, 4, 11 => 0xe14c09034145038040247c02030601009034140dc5f6740040200d0141567fc0e0100902030603809230cf0200d6038040240d890146038040240d0522362700e010090200d6010090200d015f7603a22010090200d646804024780200d6038090200c1643061c8090200d030306010090200d27c3767400416809020056
  | 6, 4, 12 => 0x1102024080344d60380923008034236039c101009021fb62bc0e0200d0542360000e0980902030503804026020200d6010092f4080040d603804114080344360000e0f80902030503804026250200d6038080340c1341560000e324090200d52f0040240800405601009020bb0340560388b0240d05023603804544090200d6
  | 6, 4, 13 => 0x380402408035806000600240d0503751c80e14c090203060380489c090200d676c72010090203060100971808034056000190244e0200550385302408034376024080340c054376010090200d014fa62500e010080341560000e33009034145038040203a034156038090200d27c23603804024080342560380402408036266
  | 6, 4, 14 => 0x100902001034376038040240857c3060380402408035d36038041e0080c0156010090202b034056010840bc090200d603804024300503760100913808014596038530244e0200d6010090200d0156262f00e0240d03014601009034051341461780e010090200d603a28010080341560387a02408034306010090200d0dc9e6
  | 6, 4, 15 => 0x9138080142351c8040245c020306000040bc09020305038cc0244e0200d60000402408014e650100917008034376038040244e0c01460105a02408034f06038040240809415601009020300dce660380933c080040d603804034140543f6038190245c0200d60380402408036296038044ec080341561c80402408004306
  | 6, 5, 0 => 0xe024100203050380422c090040d6038040e4080c015603a2a010090200d6038040200d054b2603804114096cc0d6010090200d2c8eb6180091380803437603804024240200d6038044b0090200d603884024100200d60000903405030145168c33d0090200d603804168090e80d603804024080352a60380433408034156
  | 6, 5, 1 => 0x1b804024780341462500e064090200d60000e010240341450380430c080341562500e01009020186038091700803423615004024087c00d603804020300544360380416809020e4601045024080345f6010cd0200d014596038040240d051f7603804024bb0346760000e0105a020cb5038040040d0508a6038040040d164146
  | 6, 5, 2 => 0x3440e080090200d603804210091384d601009690080340568ac0e010090200d61c804024081e430603809020010303060102f02408034156010450bc090341461c80e024080340c60244e0200d0140c6000721e80902030503804025a90200d6039d6010090200d61780e14c090200d625004024080343762f00e02408034a36
  | 6, 5, 3 => 0x2500e0240803423603804114010356261600e010091384d6038044e0090200d60001902408238305038041140902030603809040080341564580e010dd0200d60380917008030306038040200d164436010090200d0c05f68b00e02408034a3603826024080344d6038090200d0303f6000090200d014a350000e010010349f5
  | 6, 5, 4 => 0x2d004114090200d66d054010090341460397d010080c015603804021bc034156010090200d48037603804124090200d60000430c09034145038040240d051d461400e010090200d6038040244e0344d603a2d010090200d6038091f0080340c61b80e010810200d6038040240d5881460382d0240803415603804025410344d6
  | 6, 5, 5 => 0x1c804024080c0e46010090200d39037603804024088c40d63440e4b4090200d60381902408034e4603a30010090200d6000040244e0202750000402005054295038048bc090200d603804024080362e603804168090e8056010090200d31437601045024480200d60381902408034c5603804204091384d60100913808004056
  | 6, 5, 6 => 0x5f404024080350f62d00402408034306000720100902111503a33010090200d61c804114090200d6010090200d1645f6038090200d314236038041140d0501562f004024086f005603853024080351160000e0240d0510e5038531140902030600019024080345f5038042040803415606445024080340560380402408036326
  | 6, 5, 7 => 0x3809020bb1580d6114090200d01423603804024080c23460000e0240d050a3501084024080343760380402430444146039bd0100902030603819210090200d6038090200d39023601009020bb1a00d60105a024080145960100912008034306010090040d13437645c04024080340566e804024480200d603819024010344d6
  | 6, 5, 8 => 0x3845024080354c60380403430050156038040e4080040d6010090200d0dc6a601009021bc03437603809138080350e603819024086f00d61b872010090203060380402408424eb600004024080c03751b804114780200d6038080340c05443603804168090c0146064090200d014306000090200d08c5f54140416809020056
  | 6, 5, 9 => 0x4140e010090203060380402408036366038b9168090200d601009138080346a603889114090200d68d40e010090200d603853024082383060388402408034236038090200c0c0e4601008034150dceb603804024080c08a603804024081643061c80402408034306064090208e0344d62f00402408014156038090040d134236
  | 6, 5, 10 => 0x39bd0100d0501561c804024080c01560380411008034156010090200d054376010450240d050376010090200505067603819114090341461142f548090200d60244e040080343760380416808164ac6038040bc09034146038041142f0040d602408034050c0236039b4010450040d603804026370200d60380913808034a36
  | 6, 5, 11 => 0x38048e4090341460000e0640d05015503804024c10200d645c0e01009034146064090200d0145961b80e0240803030603804138240344d645c0e010450040d62f00e0100903414600053024080c03751c853010090203060380422c090c01462f00e010450040d614c0402408034376038040240803638603804024b80200d6
  | 6, 5, 12 => 0x1c8040240803459601008034150dd986000041140103405503804034590501567600e0100902030603804024080359263440e010095040d60380402001034cb6038040240827c306038040248c02030603853024081643062bc0e010080c01561c8530240803430600072064090200d50000403414054375038040200d054aa6
  | 6, 5, 13 => 0x1009138080340560000e02408035285344040bc090200d61c80402408014306038090200c0c015600072024080342350000e03414054235010840244e020056024080340516423603a3a010090200d601045024080342762bc0e36c080341560380402408034ca6039d00105a020596458040240d01414601009020010345f6
  | 6, 5, 14 => 0x10d4114090200d603804024080343f603804024080346468ec0e010090200d6000bf010090200d500072024080303054580e07c08034156010090200d09c3060380471808034596038040240800430673004024080340560385a0240d0301460000e07c0803415501045024080356361c80e010090200d603804584090200d6
  | 6, 5, 15 => 0x2f00402408014e666ec040bc090200d621c0e010090200d676c0e14c0902030603804024080347d603804024080363e60000e010090202550000e0f8090200d52d004024080040d60000e0b4090e80d54140e024080340c603804024088f40d603804024088f00d61142f080090200d6038040248c020596038040245c020306
  | 6, 6, 0 => 0x38041680803429603804024081e43060388b0240d03014603853024080043060002e010090200d515004114090200d61c80e14c090200d606409020010340564580e010095040d60000e1e80902030576c72010090200d6038090200d27d4c603804024781384d676c0e0100d050156064091380803437603804024080363f6
  | 6, 6, 1 => 0x380402408036406010090200d0dce66038040259c0200d6038041144e0040d60381902408034e66038090200d0309f6010090200d16427603809230080340c60105a0243a034056010cd0200d01415603804025410341461c804024080040d6038040040d05015603804114090e80d603826024080341460380411401034376
  | 6, 6, 2 => 0x10090200d70837603804024bb050676000721e8090200d500009138080140c5038090200d08ce6603804120240200d60380402408480306038040243a034306038e3024080345f603804024080c1df60000e010092ec67503959024080341461500402408034306024080040d014236039cc010450040d60244e0200d08c376
  | 6, 6, 3 => 0x4580e010091384d60000e0245603414503956024080040d603804114013200d60383b010090200d6344040240803437603804114090200d63440e064090200d61b804168090200569040e010090200d64680e010080341560000e010450348055f47f0100803415600004024080c05f50104502408014306038040240d050136
  | 6, 6, 4 => 0x3804024dd0200d60105a0240801415603804090080347d6038040200d19c1560380402408034306038a101009020306114200240803437603804024690341463440e024080342366d004024080c0376064090208e034146038041f0240200d60380403414055df6000040243a0343750000e064090e80d50380421009020306
  | 6, 6, 5 => 0x38cc114090200d61fc040240803459603804240080040d6038091381002030601045024080349e616004024480200d6038040240842c0d62f004024080c03769080e010090200d66ec040240803437603853114090200d62f00e064090203060000e0243a03423501009020010342762d00402408035fb6000090200d2b8375
  | 6, 6, 6 => 0x180090200d0c0376000090200d0305f5114090200d0140c600009020050c0235038cc0240803430600072010090203050000e01030050155010090200d200376038530240803430603819024080348062f00e024080c0236038040248c0e80d61804502408034376038040240803643600019024080143050000e010092140d5
  | 6, 6, 7 => 0x7214c0902030500053024080343751c853010090200d602408034050303060380422c0903414603804210090209f603884024080340c603802024080343f60244e0200d0142a603804024080364460380402408035c9615004024080040d66ecf3010090200d603884224090200d6038090200d20023676c0e010090e80d6
  | 6, 6, 8 => 0x3804024080349e601009020010143061c8040240803405638c04024080345f60380403405050156038200244e0200d60385302408014306038040200d3e815601009120080344d60104e1200803415603804020bb03415603804024080349f6038040248c0200d6038ef024080343065b004024080040d60000e114200040d5
  | 6, 6, 9 => 0x3802114090200d60380402408036466038040248c02005676c0e14c090200d60384502408034a3601084350090200d60380402408036456064450bc090200d603845024080350e603804024080c0e66010090200d7dc37600072024080340c50000e0340c05015503804024080040d6010090200d0143f6000040240809c305
  | 6, 6, 10 => 0x1800902001034376000540100902030503804114010343f61c80402408034e665800e010090200d63440e01009020306038cc024080040d6038090200d0c0a365180e010090200d600004168090e80551142f0240803423603853024080040d6010090200d0dd426010090200d588376038090200d0c10e60381902408035626
  | 6, 6, 11 => 0x39bb0100902030600004024080345f50104502408034056000090200d28c37503853024080c0a360100923008004056024080040d0140c6038450800902030601084114090200560380402408036476000e302408034375038090200d588236
  | 7, 0, 0 => 0xe01009021bc03586e0397d010090200d703804024780200d135c000000e010090203050006e03804024080358006d00402408034376000580380402408035800010090200d0143060000e010840240803580e010090200d0544370000e010090200d7ed80e740040244e0200d700000010080340505540003804024010344d62f00e010090200d0c1c000000416809020055
  | 7, 0, 1 => 0x39c17400402408035c0000004024480200d50000e0244e04008035800000b4010090200d5000bc010090200d0dd80003804204090200d60000e010090203016d8002f00e064090200d60000e010090203005186e0380402408034147039b4010090200d165c004580e0100902030603804024080040d589c6e4580e010090200d70000e5f404024080c18584580e010090200d7
  | 7, 0, 2 => 0x38041140913808035c0e010090200d050157000001c804024080354000000e0100d05015503804114090200d0ddc0e6d004025320200d70000402408034051658002f00e024080342360000003853024080c140003853010090200d6414bc0380402408035c0000019024080340550397d010090200d055c0003804024080341560000e010450240d0518bc0380402408034597
  | 7, 0, 3 => 0x3804024080344d051c0e6d004024080040d7038040244e0200d0c1c0e6e8040244e0200d74580e010090200d135c0e5f404024080344d70000e010090200d13580003804138080341560380402408034300ddc00038040248e034146000001b8041e008035400038040200d0543760000402408034373ad800000090200d01423503804168090200d2b1c00038040240d0c0146
  | 7, 0, 4 => 0xe064091380803580e010090200d16437700000038090341408d51703804024080040d72f00e0100902001035c00038090200d0301460000e0100903414229800038040240d1641464580e010090200d2a9c00000040240d0503750000e010090200d2a98000000e0640903414500116038090200d03180e74004168090200d7038040244e0208e035c0e010090200d014147
  | 7, 0, 5 => 0xe010090200d70980e010090200d1646d7001db038040240d0519160380402408034e870000e010090200d3a1800038c60100903414600000064091e00803540003809138080342360000e010090200d3998004580e07c090200d600000010090200d09d40e01009138080345972bc0e010090200d055c0003804838090200d600004024080040d0158000100913808034376
  | 7, 0, 6 => 0x3804024080040d0ddc000000e010090e80d5039e1010090200d165c000000e0105a02059503804024080344d589ddb038040244e0200d700116010090208e03580e010090200d050937345160380402408035c0000054010090200d5000d10380402408035800010cd024080340560000e010090040d05180e010090200d0c11170000e0105a0200d05580e5f40402408035c27
  | 7, 0, 7 => 0x39bb5f40402408035c002f00e010090203061b8bc0380402408035c00039bb010090200d600094038040240d051800038040200d054296039cc0100902001035c0003804024080344360000e114200240803580e01009138080040d70000e6d004024080c186e039b4010090200d70000e010390240803580e010096900803415703804168090208e035c0e010091e008034147
  | 7, 0, 8 => 0x4580e5f40402408035c0e01009020013200d72f00e010090200d055c0003804024080348060000e010090200d32d90503804168090200d70000001009020050c14001b804024080340564580e0100934008035c0e0105a02408034597039b4010090200d055c0003804021130341560011a038040240803580003804024d00200d60017d1fc04024080358bc03804024086f00d7
  | 7, 0, 9 => 0x38042100913808035c002f00e024080340c603804114090200d0fdc0000060024080343750000003804024300514001b80e01009034146000000385302408035400010090200d0dc5f6039d001009021b3035c0e010090200d0506774580e010090200d051c0e5f4040240803414700004024080340505580003804024080345b60000e01045020010358000380402408034676
  | 7, 0, 10 => 0x41142f0240803580e0100913808034157000040244e1200803580003804024082ec0d603804168090203a035c00039d001008034156000af038040240803580e010090200d0543770000e010090200d7dd80e74004114090200d70000e0100903414055800000090200d0140c50000e01009138080c186e038040244e0200d71c80e010090200d0c1c0003804024080c0376
  | 7, 0, 11 => 0xe0244e0200d0318000000e024080350e5038040244e0200d015c00740040240803437603804168c302408035c0e010091f008034597001b415004024080358000000e0240d0301450000e010090200d589800038040240d0141460000e010090344d05180e01009020bb0341472f00e010090200d399c0003804025c60200d60000e010090200d3e980e7400402408034307
  | 7, 0, 12 => 0x11703804024080358002f00e010090200d60000e010090341424d80e010450240803459700004114090200d0dd80003819114090200d603804024082380d0c1c0e0105a024080341570000e010082380d0559d8039d0010090200d703804114090208e035c6e03804168090200d700000038090200d28d40003804024080c111603804114090200d0c1c0003804025a40200d6
  | 7, 0, 13 => 0xe064090200d1658000001902408034375000bc038cc0240803580003804024da0200d60000e010090200d3ad80e01045024080349f70000e024080343008d80e010090200d1643070017d010090200d01580000004024080340550000402408034300dd80003819024080343060000e114090200d08d80e74004024080040d70000e0105a024081658bc0397d010090200d7
  | 7, 0, 14 => 0x38040245c0200d0c1db903804024080344d70000e730040240803580e01009020010343070000e01009138080358001c80e0100902030676c0e010090200d0c1c00038090200d16423600116038040240d051800000090200d08c375038041140902001035c000000e0100903414500000038041140103540e6d00402408035f770000402408034590dd9db03804114090200d7
  | 7, 0, 15 => 0x1b80e0104502408035c0e01009230080040d7038040240803430391c0e01084114090200d70000e7840402408035800038040244e0200560000e024080040d08d80003804024240200d60000e0105a0243a03580e010090200103459700004024080040d0dd80003819024080040d60000e70404024080359db0380402408034597039d0010090200d7edc0e010090208e0040d7
  | 7, 1, 0 => 0x3819024080c14001b80e064090200d603853010090200d0c1c0e010090200d0c0157000bc010090200d01580003804024087c00d60000e010090208e0c180e0104502408034157001b4010090200d01586e038040240803430776c0e0100902001035c00000090200d0142a52f00e6d00402408035c00038040244e0344d6039d0010090200d135c000380411409020306
  | 7, 1, 1 => 0xbc038040240d05180e010090200d0143070000402408034150dd800038190240803415600000038600240803540003845024080340c600000038090203008d4001b80e024080342360000e6d0040240d05180e6f404024080341570000e010090200d17d800038040240816430600072010090200d0c180e01045024080340570000001009020300dd4001b80402408034376
  | 7, 1, 2 => 0x24080340c0dd40003804774090200d60000e01009020010c186e03804024080040d7039c16d00402408035c001c80e010090200d6000040244e0200d01580e010090200d014597038040240803459135c0076c0e010090203062f00e0100913808035dd81b80e010090200d70000e024080341508d800038090200d030306039b40100913808035c0e010090208e0344d7
  | 7, 1, 3 => 0x2f0040240801540003804024080343060000e5f4040200d05580003804114090200d60000e024080040d03180e0100902001034057039bb0104502408035c0e0100913808034377000000102f024080354d103804114090200d703804024080040d055ddb0380402408034157001ff0380402408035800038090200d0305960000e01009170080c180003804024080343f6
  | 7, 1, 4 => 0x1d8038040240803580003804024080349f60000e01009230080358000000e024080303050000e0108b0240d0518000380402408014306038040240803459051c0e0105a0244e0200d74580e010090200d165c00000720100902030500000010090200d0dd40003853024080343060000e14c04024080c180e010090208e0341470000e6f4040240803580e010090200d134c57
  | 7, 1, 5 => 0x10090200d17d4000104502408034056039b4010090200d0c1cbc03804114090200d7038041142f02408035c0e6d004114090200d70000e010090200103580e01009020010348077fcbc0380402408035dff039b4010090200d7
  | 8, 0, 0 => 0x3804114090200d6038040244e0200d603804024080343760000e0100903414500004024080340552f00e010090200d6039b4010090200d60397d010090200d60000e010090200d503804024780200d60000e024080340c5038040240803405603804024080344d603804024080341560000e010090203051b80e010090200d6
  | 8, 0, 1 => 0x3804024080040d676c0e010090200d60000e0240803423500004024080343750000e064090200d50380402408034306
  | 9, 0, 0 => 0xe010090200d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 34
  | 4 => 44
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f371b9a0c0002001d600407c01ff000e040303f00ffc04180004003ac0080
  | 0, 1 => 0x30687435fff802001d6db6b0001b600f1fbfcfdf00004031e4e2721b343a9a
  | 0, 2 => 0xcecce7667cd8ee6ce1b1d8de4cbc565c19388c8626631301d620d09801be00
  | 0, 3 => 0xf80074019f2f1797e293d9dfffe41a1f803feca6cd71797e00000003ad84c4
  | 0, 4 => 0xf8a7fefff00710001d61949038984c407fc01fff00000033e5e2f2f801fe00
  | 0, 5 => 0xf7f80101fff80607000fb00606472323f7c77360000000001219097c53cd6d
  | 0, 6 => 0x3feff8f271794000db0003ac49a9f82412120006d84b1e41dcdfc524929
  | 0, 7 => 0x8040203f14924a4000000000000000f887fe420c90ca4bfede6f69fbe0989
  | 0, 8 => 0xf827fe120eb6db5bdfeff7f1b343a9a3068743470482427265e2327c53ff7f
  | 0, 9 => 0x366865246ef6fb7819219497c020101f8a7fe53f007fca7fffffff9bbc0080
  | 0, 10 => 0x75801019007dc001de006f7fac0080f8a7fe53ff6926a4000fb3b7ffe7bbb
  | 0, 11 => 0x36cadfffffea7e2900007f767bbb302010118fb7dbd81c4c2627fffbede
  | 0, 12 => 0x1130889fffe13101ff004dfc52492930037c01fff80283e20ff907c01ff7f
  | 0, 13 => 0xfffc1111ffff13901c400407ffe3a9a075801ac0006f97b3f7e2f2e7ee0080
  | 0, 14 => 0xfffc93520007fdd81ff005483adf6f6f8030801fff926a4c0000007ffe0989
  | 0, 15 => 0xfe680101fff80397e3b3d9d9bbdbede0003fec9f0012400d9a044463c80080
  | 1, 0 => 0xfffc13138107d9d8d921d497bfdfefe00036c880ef8026f1f6fb7b7cffff7f
  | 1, 1 => 0xfffc81406cd002001f6db7b03adb6d6cf978bcb83271193c00ff007c01ff00
  | 1, 2 => 0xf82000000e200203020fb107fffc5e5c99400000096d8481d6006263c984c4
  | 1, 3 => 0x75b6dac0007f9f81f7007bfffe3292c79389c9f1490487fff24d4fc01be00
  | 1, 4 => 0x71001006ef0ea6bdd6ff6b7ffe49a9075801adfff922a3fedfff6e041c420
  | 1, 5 => 0xfffc77360006d95bfc400401c12090906486524000715941d6ff7f63c840a0
  | 1, 6 => 0xfffc0177f007fc871f6e2727fc80080f80388c800071190fdf004003adb6d6
  | 1, 7 => 0xfffc8141fff926201d600407fffb6d6cfdfefeff047fc23e00fb001bbdb6d6
  | 1, 8 => 0xf8a49253f32ffd97e6de6b6fc018400c7d80101f0002000d9a3ddde7cbc5e5
  | 1, 9 => 0x36c000007fd5b1f6e2727c01b600f8ecf67602b6d95be00ffb203000080
  | 1, 10 => 0xffb401007006fc0000019007bfc0080f8a474100c900203fffff7f63c80080
  | 1, 11 => 0xc7d801000fb003db1e4c2621c363212f80076006ef0ea6bfde00406389c4c4
  | 1, 12 => 0xffdc0100000124a7e29ff9de0404020f803feadf36f35b7e08040403be00df
  | 1, 13 => 0xf8a7fe01f007fd1000019001b35fefe000074346ef02223e20ff9003ac3292
  | 1, 14 => 0x3e6c0101f1012480dde004060000000fff80101f007fc481d6c2621c13ff7f
  | 1, 15 => 0xffff89c9f007fc6b265e6b6fc01ff12f803880191090487e00ffaf7c003200
  | 2, 0 => 0xfffc93520ff80203ffffb7b6001f600c79389c98fb00203e09ff84fffe0081
  | 2, 1 => 0x3fe340ff80203fff00449b343a9a377b7dbde007f9f81d6df6f1b363a9b
  | 2, 2 => 0xfffc0101fff8ea6be00e6807f7600803f7f7fbe0ff8026be2900007fda49a9
  | 2, 3 => 0xfffc93406006f800192db4903fe00e4377b0989fffe1313e28ff9464dbc56d
  | 2, 4 => 0xf803fe37f007fdffe00e2b2fffe3292064801000e26db133f700400325b692
  | 2, 5 => 0xc7dbedec0007fc03e00ff007bfdbede3023fefe70482424000ffbf03fc00fe
  | 2, 6 => 0xf803fe020eb61310000db097fff84c430037cbd8e271313020ffbfffffffff
  | 2, 7 => 0xfffc93db910ffdfc1de006f7c018400f7f875340e261313fff3dddfbfdb6d6
  | 2, 8 => 0xffd80101fff802a43d700c0832400800003088800000000d9a004067ee41a1
  | 2, 9 => 0x37cbc0eb6db101ff00620001b600fe6893100eb6fb7be0020807c53ff08
  | 2, 10 => 0x37ebff0000000000fbb28001b644f883fe01e00000031e4fb7b00018444
  | 2, 11 => 0x75b09880eb6da48000ff94fc52090907fc01fd8fb6db5be00e2807c01ff7e
  | 2, 12 => 0x7586525f007fc6b1f6205003fe00d60807fefe0c000203df6ff7b7fffb6d6
  | 2, 13 => 0x8076e0390000003e00ff807f00008030237cbdf00100001d600497f240080
  | 2, 14 => 0xfeec93520007dddffbbffdd98103a08f8a79a520007f9fbe00ff907c03ff1b
  | 2, 15 => 0xf8038a01f04ffca7f9affcd7c404020366877360ff802a7e00ff9dffca0080
  | 3, 0 => 0xc003ecedf00ffc07dfe24547c01ff0007f801fd9007dc00000ffa27c524020
  | 3, 1 => 0x75801adf006fc03fff006203ac008030237c100c900203fff007203fe00de
  | 3, 2 => 0xfffc0101fff80203fc400407ffe0080ffff9bda0000c84b1e4e26263adf6d6
  | 3, 3 => 0xfffc0303f007fc03e0024949f363b9bf827fe37e147f8a0000db2b00003b1b
  | 3, 4 => 0x710018810080404dd6df6b1f363b9bf8a7fe53f14ffca4000db2b7ffe00ff
  | 3, 5 => 0xfffffdfd932715900000484fc01b656075b6dad910fdc87fa924d4e3edc4f6
  | 3, 6 => 0x648012400000003dba3d5d7fadffd6360075006ef6db58dde1d6f7851fe7e
  | 3, 7 => 0xf913fe89feb7ff5be1bff8d9b343292fffbfffdfef7ff7bfff19497c104908
  | 3, 8 => 0xffffffff8c071203f92ffc900007b3bffffedec03280197ff6fffb1b343a9a
  | 3, 9 => 0x75801018c97da4b244e2a27f01ff8038687635e14120a3221e2b2e0404020
  | 3, 10 => 0x38249253fcdffe6ffe41d400036001b3e6c7737fcd7fe4bfdeffef7fc9ffe4
  | 3, 11 => 0x386c000000002023dfee2721b343a80ffffff01ff6f37b7265ffbfffffffe4
  | 3, 12 => 0xf86bfe35fe27ff1004400007cffff7f366c7537932f35b7fc4ffe27bd9ccec
  | 3, 13 => 0xc9938ac9eff7fbfbfffffcd7fffffe5008000419fbfdfdc192194903efb6f7
  | 3, 14 => 0xa400520eb7dfdf27fe2bf83adb6d6fffc013783271193fff00401b243a92
  | 3, 15 => 0xffffffadfffffffbfbb1d4d0000010107136d898f271797fd6ffe27fffb692
  | 4, 0 => 0x4864246ef6fb7b1f6194918343a1a386c74358d010283e3bff9dfc25ff12
  | 4, 1 => 0x60001018fb6db58000000d80003a1af8a79adbfffffe48e3b1d9d8403c565
  | 4, 2 => 0x30801f327fd9000019097fffffdeffff7fbe000000a4fdfdfefe4cbc464
  | 4, 3 => 0xf7fb7dbc0eb6db5bfff1dcdff35ff80ffff89898f27fbf8000ffbf9fbfb6d6
  | 4, 4 => 0xc7dbedec00080007180e2400089b644c9970889fff7fff801200097fffff80
  | 4, 5 => 0xc7b789da03f801fffd6e2627ffe00d6ffff6dadfc07fe0019200407fbfffdf
  | 4, 6 => 0xc79389880c00ca03fffe2f2e0400000ff5bffac036801b4d9a00407f35b692
  | 4, 7 => 0x75b6d8802261110180004007afb7d7ffffefefffbfffdf3e5e27260c9c464
  | 4, 8 => 0xf9fffefe0c06da0001a000d7c76493b00240013fffffe6ffffe24003ac3292
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x450321a15d7b7ffd75790007ea1ff00aebdbffffabffc1e9a86c7c2eaf2707
  | 0, 1 => 0x185c4e0ffffc8001757dbebaea1b70051424001fa849c039e8ec7c5b70f8f8
  | 0, 2 => 0x144161a16dc3e3e06171383a48f0707491e0e0fd77d3cbd75790007ea1ff00
  | 0, 3 => 0xfd43f0009a3c1c1e8a86c7c7fff2000fd43fe0f6dc09c1ff5090002eaf2707
  | 0, 4 => 0xa2a1bffffa87e0017579383f3d1d8f802bc01fffa87e3e39e8ec7c7aa1f800
  | 0, 5 => 0xf7e24001fffc9c1ff50ff805d7e6f2f5d5e4e0eba8480006171383d150d8f8
  | 0, 6 => 0x1bfffcf4763e1757db83aeaf6828fd424000ba86dc1f9e88383d1504828
  | 0, 7 => 0x81c0e0fffc5a0a02070383aea12700fd43fe016dc3e3e39e8ec7c2eaf2000
  | 0, 8 => 0xfd43fe00babc9c1fdf8fc7c5f7effff10404000ba8480012478383d150d8f8
  | 0, 9 => 0xb6e1f1f1fffffffc51058687eaf2707f7e3f051fa87fca3df8fc7c7fff2000
  | 0, 10 => 0x55424000ba86dc000af007ffeaf2000ffe3fe51ffc5a0a00006ffffffff8f8
  | 0, 11 => 0x12faffffffca3ff890005b70f8f8a2a09051fffffffd140c8687fffffff
  | 0, 12 => 0x491e0e0ffffc9c1c0af000380000000f543f001fffc80a3ff8ff947ea1ffff
  | 0, 13 => 0xfffed051ffffe3e114080007fff2000000001a000037ffd7579383aeaf2000
  | 0, 14 => 0xfffe400000037ffc0af00142eaffffffd424e01fffda0a3f5090007fff2707
  | 0, 15 => 0xffe24001fffc801c6171383fbf1f8f80001bff1fa85a002db8341473d10000
  | 1, 0 => 0xfffe400145437ffedb87c7c7fffffff5d436fa0babc801fdf8fc7c2caf2707
  | 1, 1 => 0xfffe40016dc08001757dbebffffffffefbfbffe82040003f50ff807aa1f800
  | 1, 2 => 0xffe24001cf4763e3ff8ff947fff2707491e0000babedc1c007006873d190d0
  | 1, 3 => 0x554361a0000363e0007006bffff2707efbfbfff454000028af24147ea1ff00
  | 1, 4 => 0x5d424001efc7e3e3d50fc687bf16828001c01affffda0a3ff8fffc73d1d828
  | 1, 5 => 0xfffe4e0eba86df5ff509000000000001c5d6fae00001c1d757fffff3d14828
  | 1, 6 => 0xfffe405ffa87fc03df8fc7c7ff12000fd43f1f0000363e175790002eafffff
  | 1, 7 => 0xfffed051fffda0a3fff90007fffb7d75d5f6fafffc7fca3f50ff807fffffff
  | 1, 8 => 0xaabc9e5ffabffc1faefa797fea1b000fffe4001fa85a002db87c7c77df0707
  | 1, 9 => 0xfd43fe0000037f5fffffc7c7ea1b700bafcde5eb2bc9c1ff50fffc53500000
  | 1, 10 => 0xe7a20000ba86dc0175093807fff2000ffe3f05028808003ffffc7c73d1d8f8
  | 1, 11 => 0x5d5e4000057803ff9e8ec7c0c2e2707fd424e01ffffe3e3fff900073d1d8f8
  | 1, 12 => 0xfd5e4000000120a3ff8ff97d1504828fd43ffae923c1c1fff8b414000e00d7
  | 1, 13 => 0xffe3fe01fa87ff41750d8005b70f8f80001b1f1fffda0a3f50ff802eafb0d0
  | 1, 14 => 0xbefc4001454120a3df890007ea12000ffe24001fa87fc1d757dbeb8000dfff
  | 1, 15 => 0xfffe4001fa87ffe12478383fea1ffd0fd42400000000003f50fffffea1b000
  | 2, 0 => 0xfffede5e057803e3ffffffffaa1f800e7a20001efc48003f57ff83ffff2007
  | 2, 1 => 0x1bff005780003fff90005b7020005d5f6fafea87e3e1757ffffdb70f8f8
  | 2, 2 => 0xfffff1f1ffffe3e3f50fc007ff120005d5f6fae057803e28a8000073d14828
  | 2, 3 => 0xfffed050ba86dc01757dbeb815e00f8fffff1f1fffec343ff8ff94248f0707
  | 2, 4 => 0xfd43fe0ffa87fc1ff509383fffff8f8b6e04000babedf5ffff90002ea1b7d0
  | 2, 5 => 0x5d5f6fae00037fe3f50fc007bf1f8f8a2a1bffe10381c1c0006ffc015000f8
  | 2, 6 => 0xfd43fe0eaa86c3400004be87ffff8f8fd43ffffca0763428a86fffffff2707
  | 2, 7 => 0xfffed05e00037ffc0a8007c7ea1f800f7e3f1f09a3e5f5ffffb797fbf1b0d0
  | 2, 8 => 0xfffe4001fffc80a17579383aea1200000000e0e000363e2db87c7c2eaf2000
  | 2, 9 => 0x1b1f0babedc1c0af00682aa1b000ffe2d050babedf5ff5090007ff1ff28
  | 2, 10 => 0x12faffa87e001750db83aea1b707ffe3fe01ea8480039e8efff800090d0
  | 2, 11 => 0x5d5f61a0babedc1d750ff945150000002bc01f1fffffffff5093807ea1fff8
  | 2, 12 => 0x5d5f6faffa87fc03fffb414015e00d7081dbffe08024343df8fc7c7fffffff
  | 2, 13 => 0x5d5f6e0eba848003ff8ff947ff12000a2a1bffffa85a0017579003fea12000
  | 2, 14 => 0xffe2d05000025f5fff8fffc5b70f828ffe3f05000037ffff50ff947eafff07
  | 2, 15 => 0xfd43fe01fa87fca3ff8fffc7ff16828b6e1f1f0bffc80a3f50ff97ffff2000
  | 3, 0 => 0xfd43fffffa87fc03df8b4147ea1fff802bc01fffa87fc000006fe851504828
  | 3, 1 => 0x2bc01fffa86dc03fff9003fffff8f8ffe3fe516dc3e3e3fff9000015e00ff
  | 3, 2 => 0xfffed051efc48003ff890007fff2707fffff1f0000243439e8ec7c7fffffff
  | 3, 3 => 0xfffe4001fabffc1ff50b4145f7e2707fd43fe0fefc7e0a0000486800000707
  | 3, 4 => 0x1a000000003fffffffdf7efffffffffe5ffa87fc000006fffffff2007
  | 3, 5 => 0xfffffffe923c1c1c00000007ea1b7d7f7e3f1f0ba86dc029a86c7c73dfd8ff
  | 3, 6 => 0x1a1454120a2db87c7c7eafffd7b6e1f1f1fffedf5edbf7c7fd150d8f8
  | 3, 7 => 0xfd5ffe0ffffffffff57ff83db70b0d0ffe3fff1fffffffffffd86851504828
  | 3, 8 => 0x5d5f6fafcf4763e3f50ffe800004f2ffffff1f00038001ffffffff8a20b0d0
  | 3, 9 => 0x5d5f61a1ffc7ffe12478383fff1fff818404e01454120a0000038380000000
  | 3, 10 => 0x9051ffffffffff8fc7c000e00071c5d6fafffc7ff43ff8fffc7ff1fff8
  | 3, 11 => 0x185c4000000120a3df8fc7c5b70f8f8fffffe01df7f7ffd2478383fffffff8
  | 3, 12 => 0xfd43fe01ffc7ffe124780007eafff07b6fdf1fe923d3cbff50ffe873d1d8f8
  | 3, 13 => 0x49020e01ffffe3e3ffffffc7fffff0702a00051fffffffedb858682eafb7d7
  | 3, 14 => 0x2a00050babedf5d2478383aeafb0d0fffe400fca076003fffd8685a20f8d0
  | 3, 15 => 0xffffffafffffffe2db87c7c000007075d436fa1cf477ffff57ffe87fffb7d0
  | 4, 0 => 0x10404001ffc7ffe3df8d8685a20f800185c40014d4363e3fffff97feafff07
  | 4, 1 => 0xa6a121a1fffedf5c000000380000000a2a09e5fffffff406bf1397840e0707
  | 4, 2 => 0x5d436001fa87fc000000383ffffffffffff6fae000000a3fffffffa48f0000
  | 4, 3 => 0xfffffffeba86df43ffffffffff1fff8fffff1a1cf4763e00000383aeafb7d7
  | 4, 4 => 0xfffff1f00038001f940ec682eafb707491e0e0ffffffffc0070003fffffff8
  | 4, 5 => 0xe7a3b1f00038001ff57fc687fff20d7ffff61a1fa87ff4051058687eafffd7
  | 4, 6 => 0xe7a3b1a02882c343fffffffd1500000fd43ffa0057800bedb858687ff1b7d0
  | 4, 7 => 0x5d5f6fa0820400029006c682eafb7d7ffff6faffabfff5fbefec7c71d14828
  | 4, 8 => 0xfbfede5eba86df400000000515e482f00000001fffffc1fffffc7c2aa1b0d0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 584 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 584 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 584 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 584 then wireAt i else 0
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
  | 4 => 23
  | 5 => 877
  | 6 => 1348
  | 7 => 251
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe1c9b520e063e4c1d8cc8cd5d5f40d28b7d12203a733e7848a08c9927fcb0e6a64e1bae158d086e8576c60d65323cb9e503827224f91ccf74f22a91d4e9fc5904e2e6adf2f843b6f23df6a5c22336b3b184957af158b94ca1428c8f5
  | 5, 0 => 0xcd6dce30cd226d50cbc667e0c5468450c3593d70c0247240be7264e0bb9cae70bb717060b9dce800b9dc39f0b8d7c7f0b75d9170b4f64710b196d8c0b151dae0b0a5c540af1ee9b0aaed0390a78a5e60a53b1a8099f7e66095e19db0918569a0913d95908fee58c08ee9ef508a38215082749a507db3f5107931949076f4184075c8d3006591013064eeaf80633712f062a48090603537a05fc1aab05f4062b05b3959805958d14058fe4650576dc480532cc47051d270404fc43b90478b769039ccd3f0328ac960308aefd02a1645a0291f4ec018e8e1c0186753b013a6ae701154d8a0106cfd700d4817500c7e50e00c6111e00c4481b0017de53000a9f7f
  | 5, 1 => 0x18745f7a18265bce18227aa917c5620317b2090817a808b1176d890b175482801753040d172a8f0d17149fe416b552f5168c57eb165fe773163e522815f4019d15d7380d15bb320f15a915c61522dfeb14ef6d5d14d6d59714d6339414d27ead14cb746414a326c514746a231415100213e6eaa913e3fa7c137fdc2e13475057130ae7cf12bfc69412a72bfc1270b44311ff3f0311f3255f11dce5641118aca910d6956e10c8231c1091cd6910752dd7106afd581058f1e91029517c0ff673d40f8615460f334ec00f2d5db60f121f500f10f2630eff994b0ece47a40ea5326a0e86abb00e2a3f190dc6308d0d86adcc0d869ae70d83f9eb0cf9cc920cf263e3
  | 5, 2 => 0x23f2a6cb236e97932334049f2313d586230f21f722d187e322c18fbc22b05fb822af921b2277bff0226161932215be5321f6eb2a21dea97921b4f3302176ef00216e419d21585d7f214b93ca20795a042020a1ec1ff3df801fd4b6cf1fc7a04f1f65f6131f1a15011eb4b3e21ea6c7041e8492181e76174c1e2cc11c1e1376f51e09a7b41e0322261d97a4211d7e43581d36d3e01cacc8ad1c821f781c50fc141c50a1dd1c25ddd21c0da7df1c0762c71b8af34b1b4946fb1b4295471b0170fd1ad5f1001a720e0c1a3c7ed019fcdcbd19ea1ad419e7544c19a17946195b82d6195782f51949a84a1946c4ce193b959e1920d99218cf6efa18c8976f18c1b7b8
  | 5, 3 => 0x3123fc68311a967530f3174e30b1ac9f30a93f8c309aa8e7304fc7a23002a3922ffa3f122fdde1392fdb8b362fb4f0752f91a0ac2f63faf72f2604472f0602762ed820f52eb5d9502e84b5f02e5c9fe42deb890a2dd8c78c2d93d20b2d6074652d1f09e32cce95e92cc6706a2bf6e8582becb94b2ba1319f2b4e73b82b461c122b389eb12aca59fb2a7bd46429f5082329ee92d729d6594629d2c07e290eea9b28ece43128e5dd7c28e51c6a28cc4bd128bcc5ee28ba3aa62876bd562800360327f7d1e227c4a11e2748e4e426631afb2616aa1b25fde0f025fa16c325c0717425bcf4cd259ce55425883d4b24e2262f249d3c1c246710b7245324882425f093
  | 5, 4 => 0x40d1e6684050c54d4047100140467f7b3fc1350e3f14796d3eefb4043eea7a0b3ec868583eb629093eaa9b243ea560d23e7b164a3e46cf5b3d7f7a8d3d6f326e3d32c4573d06e3c43cf7d91f3ce3b5ae3c9c920c3c9b65bf3c16750c3bf7ecc13ba8d16c3ba04c273b7e62753b576e793b4355ed3b1f6be53ad4ee0a3aa109013a1c51cd39c7825239c5af17396f66ea396e1d1e3928967a38d5db6e3879e34d3846f04538312f9e37e73ee33791cd4d3758a6ef3747558b36d6bcd736bd335536837c7536140b2935c2d00235a2d5933596046134a767933458ddcd33d4820c33be1a05337bb8df336e065532da0e9832c6ee3832b9105d3282a49d3243a049
  | 5, 5 => 0x4d4e9b094d21c2204d072c984ceebcb54cb866b34c7db2144c59ef484c53e1ff4c14abb84c01fd2e4ba304494b9a0ea24b8fa9444b791dd44b76a77a4b550abf4b1d9fb54ad802844aace3a04a53e64c4a3f69f849fd11e149b63bc4496722204967097948dd25c248b5b6194898256e4895639c485dff1f48383e57482eb3c447fd978247baaf7347a471924772bad2476fe7b74711769546f53a3946f44e16465417d6463cb7eb45693373455aceef4517c25f44efa28144cbefcf445e38c54454b05c4451fc7b4433b48f4421e8cd4368488543641bd84362da33431baac94262935f424f490e421d670141dc713141a227024137482440e0f7a040dd7db4
  | 5, 6 => 0x59c4818d59648c8c5957ea3a59569e335954b597593940c458fb8eb358a3bdb758771c2f58455ab0583505e157ce92df57baf84757a2886456eea47c56911df75684a47a5640e41855cbafb45582b672555d62cd55495eaa54d76fd054bcf09d543da16054070b6753ea13fa53ce7f9053b99c3a53a6413b5389e1405376cbaa53457898533c481452d56557529559af5278e2ba5264149d522e14b1522a80b3521780fa51dc704851b19e92518e1dcd512c4f90512a174050ea1f2b508e51ec5065e16f50644f7a5043836450401861500560574f994e894f8ffc724f6a75d04f0665304efa6ef14eb16e524e5190914e2285104dea04bd4d82597e4d79931c
  | 5, 7 => 0x6f2fd6d86f29d8336ed965846ecd3e056e5fcfdd6e0e88b66df8b9b26d912b786d517f056c6afc2e6c3ac7186c36f5726b3fdad06a34874d69f64cb2694f1d90675b3b646757ae4666a49e90665fa33c65c5bfcc657c7a89657646a96531969b6450d52663c74da8639472fa638f7dbb630dec1a630c959f62a60910629244576166877a611226aa610028c560be2cd06096127f60435e785fed254c5f9fd0845f9a4e615f7ee22d5f6c53175edffef75eac64e95e918ebb5e5ef4e05e5dd72a5e537d9c5e3e476a5e007cba5d8cec155ccbe3805cbd65745c563fdb5c1222845bc017565b041cce5ac1016b5abcb7b25a108be159f62ca059e8840059c90ba5
  | 5, 8 => 0x819f07688175910b816198b6815915a1813e318e811904d080cb1471805e4680800e0a22800c92c97fec20777fa074737f60044d7f42ec6a7f09fdc37ee1e34b7e5faf827e0418e87d95be497d275a0d7cd98ffa7cafe6587c4141777c1ba1ea7bde9db27b7b2dae7b048d4e7a5af3f779805c3f7967b379793e55d17936f08a792ba5ec792197bf790d8a7278fd1a2078e7336877e4f11577c7ba8e77806a037738891877321bfa7581a987756c5d19754918da74bf9c6b74b7c69a74a31dea748031cf740f5e8f74041a9673d4e6547388428872c02796729d5131724f03287223936871cd0664712ec971707ae844703c1fae7023048d6f7fdaff6f36f0fe
  | 5, 9 => 0x93ebf03e9300442092dd40f692b5d9a69261473f9252fb159238e16191f359349193fc0b9187a16a91573ff5903ac5b38fdd365e8f9095b98f00cad88edb4dcc8ead8a6c8ea083f08e2c9be88e29fe1c8de92f0b8d57508f8d18c3498cdb11388cb62e908c980c968c95f8588c86aeb08c433b9f8c3e76c88c322c8f8bf7cf138bf3afb68baabfd18b6331878ab1bb618961c55d8946e54a88f6331588e688b888e5838a88bf6d908841deac8826ab93882157de87b2df86876963c586c3e724868e0434867ce0f0860a033885d467c085c18cff8550588884f43b7283f6eda083ea0f2483d52f2883b1e6948350029282e5e7b582d2480082682dc982020795
  | 5, 10 => 0xaa3fc014a99c7068a93e83aaa8eaab38a835d8cba7c4bda8a7b468d9a65a0fcda62c9a86a5b15854a5abd8c6a5a1c4a2a4fd0ce9a48f6c3aa3ae2370a39a2fd2a352bff9a2ecdc51a26f7b2da2328642a19955e3a17ac769a01952369fc6204a9fbc9ef99f1f5d559ec576a39e87f9809e2e12c09e273f6c9e067a569dd4afab9d92a99a9d8c625b9d181ac49d133ead9c97ae979c272d509c19c8139c147bb19b8d49e09b898ace9ac9f35c9a684e70995ddb44995bfd0e98cbe0d19845a477972e118e9717760196858b959601ee2c95e6da8a9561d87595565d089546c21894f5805194f54f5394f1a92f94dfab4a94c6a0d394a88525948a2d319425613e
  | 5, 11 => 0xc4efad0fc48634bdc434e926c3f18830c3237253c2e04d5dc2db43a8c20ac5b3c124a6a7c0e98955c0af9c1ac03ee1e5c024f234bfadfabebf2779c6bf18c568bf0e6f5ebde0fa24bda1d84bbd84351ebbcc8348bb8af95cbb73e9bdbac1d81fba8d8e0bba441cddba40534eb9a93256b94e58ecb92fdb0db92c785db9145eb8b8144f52b7db7aadb783c7a0b7794e06b72f8517b6a09b49b6929e85b657389fb640b9b4b60b6c3eb5cbd4efb57e0cf8b5393358b4e58fd4b47e267eb46faa19b35e3003b2f4729fb24f353db1f7669eb1ef0574b1a91895b1987499ae936ce2ae4e82cfad0beca2ac1863eaabe4bdaeab7c5ab8ab10a2eeaafc1a2caae3d260
  | 5, 12 => 0xe3c91b9de307e4e6e2acd566e261e47fe143e4cce0e40678e0c3a440de868e92de1fbc7ede1f4299dd9d496bdce677c8dcc18cdfdc46a062dc155b50db5a576cdb2016c6dae8136ad9d68b4cd9cdbaafd975ad84d949684fd91a4a0dd8b46665d802f899d732427ed72ad9cfd6ac259ed61b9b9ad61208c7d5dba21bd540eff7d4f5bd83d4da759dd4683e24d44b8ec2d3a5a2cfd2c2cbd1d199f7ead1647c31d1212e6ad064c8a8d01e4a80cfafa26ccf80e868cf27640cce9a17f7cdd32f80cd865384ccf00f25cce7bd61cbe9ea47caa62a69ca474afac9a2137ac8a0fab7c7bae348c70cf4f3c7028165c694fc61c672f019c629b2cec5cf1f01c5c31197
  | 5, 13 => 0xffc986c7ff3065b5ff1e67d0fe6884cbfc7c1635fb96a915fb2698b5fa4dbed1fa10f870f9b7d079f8df4076f8cf2f94f7577fcff6bac62df4fd4e41f4e04f7cf4807128f3d9a89ff3b776fcf3a88438f369625ff2e977caf257994ef25240faf1815ad0f0432384efdc7434eedbe8cced74807cecddf0ebec66020feb8409b6eb47bbc3eb0e9565eaadce76e98f793be7b37fffe7566e7ce66cabbbe500e6e1e4f19ea4e4a990d8e436c7c4e4160ce3e3e5df7e
  | 6, 0 => 0x931a3dd092d3b3b091e813c0918569a090d871908fca0ad08d095380858f6a40832c3ab07e477a207e06d4d07c27a4307ab290207956c21078db4ad075c8d3007239e37070adbcb06eb7e8706e8b87e06c7cf5b06922bef064b0def0641460f06237f9e05ebaddc05c51afb05c2e5b805ae651205904a65058d4978058847cc05616d1d056137be055548af05427a1e053fdb7b05353e5e050397dc04e60a0004a8346503ea113f03d375ba03c1368503a0403d039ab994038afbb3037884e903713f35035ff1370301517902ccca4001a36c1901487c4001468b47012b00940101d65e00f3904e00edfc5c00dfc439007e1eec005b38a900345dfa00326c1b
  | 6, 1 => 0x1111d7a310dda1f61047ecf11046b68f1042f0a010193c0d1015036d0ffda3820ffd50880feba7040fa4accf0f7c6e260f3319780f121f500e9f36a90e77035d0e7023560e3b6a980e2a3f190e28fd9a0e10540d0e0ffebc0e08960d0dfa661f0df09feb0dee37fb0dbb5ba00d955a9e0d8a78630d8770ed0d15dc7d0cf263e30ca0a5620c678d7c0c0820c50beb5f820bdc0e820bc014940ba350450b31ea9b0b2c56a00b087a0b0b0513520af1ee9b0aea33540ac39f640aba589b0aa1e3370a9cd0440a7363370a3a91a50a11b0e40a07ecbd09e86dfb09cc2b73099fe570098d0a84098b4d370975abfc0968ea900965a39309581bc209571c180946548c
  | 6, 2 => 0x189dbdf118745f7a184d085e17fa5bd417edc2d617d08f5317b9864b1741e7621720d1bf171b592b16f9767916dcb76216c52f601673e043165fe773165de0a3163eb8ac1614cd96160b3ea715da11fe15d8619b15a524e4156609b414fb590614f99a1c14d6339414d49efd14cdb76d14abc54614960e581435616114313dd81411d724140214ae13f8b20113e581fa13cd7ece13c03a6813bdfd781393384d137fdc2e1377275b1375a6a11348d9f81347505712f3178e12ef9c7112ed768112ca683b12a2c9fe128e470e1255020712483c3f12423cfb1239cace120e2a7611f99e9011e61ef211dce56411c4ae1711b37b98117b9b0a112d08c511203793
  | 6, 3 => 0x20ec007520c75ff12073daab2060a37a204879842001cfaf1fd968bd1fc4ee9d1fb5a0b31facb8561fab08251f8c9b4b1f6d56951f65f6131f57c60f1f452f7f1f35f3c21f2a5c971f17085a1f14d0521ee177821ed4e0061ea6f7c61e8492181e0a5f821dd36ff01d92e6271d8fa3e31d244a2a1d07fd211cfb32361cd0dba81cad18551c7437ad1c5f9d8d1c353e581c25ddd21c2500341c1a649c1bfd02731bf181331beb6c4a1bdb2b091b8af34b1b7d091a1ad010b41aaf18e91a9f58811a74ad3d1a720e0c1a52daf019a17946198a91a4196f1ee619530258194aeba61946c4ce1925c12418dd5d5318d5e84618cf6efa18c750c718be188018a94f3d
  | 6, 4 => 0x28bd821a28b930c128a676de287297f22848460e2846b1d62842b0512800360327f6552627cfefe4277fdf3b276b19102760e40427421708273d0dfa272ff8042723449526cd203e26b5e28d268dbd8f26631afb2630d4c925bcf4cd25a959a1257d42e1256ed3c325631d912512cb7d24bc818f24a5dbd42481ed02247a0ca623f7e92423e9c98723c42f8323c08c0923a067942385a21d237b1c76237793bd2312c33d22fc448722fa2c5b22eca3b722d7a0e922c5225322bc7a4a2292f4212278b91d2264a94e2261c5f422616193223807c6221ec56d221b0c0221fcf57421ef4e9121e5d39421de4b0821cebffc21c3601121a500bd2185dc32214b93ca
  | 6, 5 => 0x2fb357da2faf5bb52f86792d2f64f1df2f5f66f32f2604472f01bb342ece6e812ea931d62e9ceab42e9caf902e871d562e71a5b02e4cc1e92e2c7c822e0a8cdc2e0487ca2dd0ec1b2dc49a682d7588a42d55b0c42d555e912d31eeb12d1da0a42d10e3bd2cced7b12ca2685e2c999f432c66f4a72c66de412c62f80d2c5399fb2c0ff9502c06f89e2be98e772bdc6b0e2bbcac362ba742a72b9653612b7c8cba2b699be02b45de7c2b206df12b13ed9b2ad312412acc42e32ac37c4c2ac1145c2ac07f482a7ed6b22a357e642a14fa3529e43aaa29d6594629ce8d8629bf584329b996be2988f4a6297804d0297347f92969a91728f4e8e628e5dd7c28cdfb69
  | 6, 6 => 0x3aad94143aa254683a55fd3e3a4cd64f39cf7df339cb3b13398708a73967ca51395285c73940efa2389a511b38840a5537e5ba6037e0730d37cf744d37916e363740918036dcd79e36dbc10036d2a80236bc1c9236a852593688b5703646d5cb3645a90036305869362be7c5361ddf9f3615457e35f7e10935ad773a355220483529230034db663f34cad06c346f6cf5346273fb344aa44c33cc69b733b7384932f67c0032a7b33a329dba5632731c7c3258a17632320ccf31f4d5ad31de32a231d28e083160a0e1315cb0ff315a125c3130f11e3126ef9b310010d430ae5e9a30a93f8c30748fec3073070530378bb42ffc32442ffa3f122ff352832fb4f075
  | 6, 7 => 0x440249d243f29ca543dd260743da722643bda8cf43aa6ef04391b9cc435de18e434f0b79430718c442f49d6e428e1724424fa5db424539e541c74fdc41bfe764418cae3441652c79414287bc40e0f7a040d1e66840cf1e2140a1732b40594fc74050c54d404c9c044039d9a63fd834593f4a0a253f155dd73ee302ef3ed68a613e72efb63e01f84e3df382973dce9c4f3da7135b3d95d1eb3d7f0f763d6c8d093d65245a3d62e2613d492e1f3d3043a23d09fca93ca7f3e73c7474d23c16750c3c08d0233bfd31913bd19a6c3bbe5a593ba1fd2f3b7636f53b74eea63b6bce423b64af123b576e793b28c1d23b26d2b43b034c3f3afcc8723ae9ce7c3ac6721f
  | 6, 8 => 0x4d15c1c14d10ee294d0543a94ce1865a4c53e1ff4c4079e34bd2f1294bb011d84b709fda4b0a01de4abc2d084a8c00084a64831c4a4ec00f4a2496634a1f04b649f61f1b49ea030f49b9948349b63bc44995e5154970cc8e48f62b1e48e71ff148cde50648b42182489433c0488750a8486c111d48679c86484051ee4832244b47e1973347baaf7347960377473ab3d7471816cf46ff5dd146ee199546ccf90646b0fd4046824c83467a4ee14648454b4642c8ea463cb7eb4634c66d4626e90c4625a08e460f770545dc8d8145cfb2b645c9a95745b7a609457f4817457e7093456d3939456ba73d44f4e7ca44ea5fd244e5385d44999cf1448ae4c94476ea9e
  | 6, 9 => 0x5640e4185625c89f55bb59ff559acc5e5580c95555729239556ff8b754dfc56454d9d12e5483fc3e5474e47a546e51185460e8b7545da6735427fc095419810353e31fd353d1407f535a8c1f52ecea2852d4220a52acb12a529ada1452928e33527452c1525ddb02524b0baa52478bee5232f525522a80b3520f988d5202ca4351f9b23f51ee7f8651be5441519e134451918ca95173cb1d5153b3fd5142afcd51356abd51307d8e512a17405113558c51018f0a50fc70ea5084eb6c5084d2bb502276165014fdb04f9553574f4db7324f3c820f4f11441f4f0039e94ee863a64ed2d6c44e77734d4e2b8f8a4daafabb4d79931c4d7352b24d42742e4d313981
  | 6, 10 => 0x5f22c40c5ef344915e81c4ba5e7d83e55e6ee5bf5e5e49815e4b18c85e3e476a5e1545ca5def90a85dcfb8f25dae100b5dab79635d942d315d82616f5d498c765d2c8bd25d13240b5cbe457c5cae4a125c625a425c5547a35c2ffecf5c2998af5bf3f2be5be879b25bb444cb5b8dd2f55b3f2d405b1ec03e5ad564ce5ac8c95f5a2e3caf5a2de23b5a0dbce45a07824059ba30df59b5b70159731f025942a0165929e4ca5924ed2a58fc99d558fb8eb358e90e9258d6ac0b58d4a76858c1b66f58b3d62458771c2f586fd6e857dd486757b66df357a8497457a065a557571642574ce5fd5747d8435742acb45741dd3b5724f7a1570560e0569bfccf5656e3ef
  | 6, 11 => 0x6b81a6656b5d8e756b4aab856b1e80bf6b15673a6a37bd9e6a2658506a1d3b966919d09a6913ac2b68e8a24b68759f9c67cd6ed167bbcfd8674d4df26741099567243b1367219c706717a20966e558d166dd645e66d9f4a866c37efb66ac3273668954d86643b58d66415376663088da65fe5af165c3bc586595a3c7652c7bf36523195664b0ba19649f6744641f28df63fff14163ffc1c263f7f19063d65d636365fbb2631ce8a5630dec1a62d82a1362a609106277460362657a41624a8f4a61dd126c6115fdcc611226aa610028c560e5074d60c3e4266070ebc7604334d86033e78f601f0c935fcda1475f8491825f74796e5f4edb585f4d2d325f337e2a
  | 6, 12 => 0x76ba91a576af7862769d883c75e2cadd75a6d2617585c9e37540f246753efa3075347fec752a9aed74c8504f7449beb87436c2fc7400abab73f1f0ea73c9826273bf5e9c73a66f0c73a5484873877c0d7384dd6a73779d9173774c1c733a260d732e8fd473114db672df9ce3722b19b8721937e57206e5e271f6c46271d778d3715e2f1b71471750714264e670be075c70723c156ffab5876fe852a86fc495596f577bd06f36f0fe6e94334a6e8d16996e5f70c66dfce96c6ddefcc36d6b90da6d68431e6d361f136d1eafd56d13ab906ccf9e116ca1fada6c84a0df6c3c84e66c3066c46c238bf96c1bc1516c10b1e66bf371d96bca2ef06b9134b16b8547cd
  | 6, 13 => 0x818a2f988180a3e881205ee9810252a180bf41e6809c9d2980924cd580538a1c7fe6bc2b7fb465787fa5d5657fa074737f8cc0867f3856a27f30382d7eea3cc17e7bab967e08b6677dd631057d8c8e937d504f137d108a3c7cf4eb9c7ce43f1e7ccd03947cc6a2767c7887547c1ba1ea7c0fcf5f7bd4b1e57baff10b7ba372d77b461abc7b34c34d7b186fc67b0c15be7ad04c627abdbfc77a9d1ebb7a73639c7a68e2b57a526a4c7a4ed0b27a4229387a2ae7427a28fc3b7a1c3a707a19868f79ab69217967b379795943e07904265878f31833785ab0c47855a138782d6fea781e0ff677fae6e47783a1ef7758ce98772cb68d770e328a76ccd83976c17a00
  | 6, 14 => 0x8eb107e18eb098a68e083f988dd188ba8db273c78d09674f8cdc54a18cb62e908c3b9f068c14c4578bf6bb2a8be4cc038bb10fc18b8055368b4a40868b23584a8af3e97b8ad2158a8a05310a8a01a16c89dc883089bd03a7895214be894e511589139c8c88e688b888036d4d87fe801e87a180d8879ddb5387848a618762c3e287095b37867ce0f08663bcba855cdd6b851030b484de057c84c5bcaa84b477f384013ee583f6eda083ea0f2483d75e8a839484ba837afb38835da4d3835abc0483500292834534f0833e9c0b82fcd50682cc691e82a920e682a1718f82867ae58249247e82168d2982137aee81d8046e81b5a09e819f81f981926faa818a7d40
  | 6, 15 => 0x9b5418ef9b011ef59af7248e9ae7e8629ac4db569a8bb4f89a65cb4a9a52c89f9a52690799de59ad999ddcd2995bfd0e992e13ac992db4d998f7f87198b09b0198aced7a986b39089812195e980fd5919807e41597ecfdc397dff3c6979f7eae976f46fc9738b7a09711ee6c96f6d4a696f435c096ac916196a6fb6a965f764d964434f095f9c17295ef3b00958270d5956f5035956846849561d87594dd9d5394c489d2948a2d3194246b8d9373967093451e31929bf57f92936d94927d8a18921dc9ef9209cee6917bcedf9146b2d490cde08a90baf7c9909cc53a9001bed48fb6409a8fb2ad108f3f80fb8f21860d8f00cad88ef9abb38ef2a4b28ebfa102
  | 6, 16 => 0xa8b4ca2fa892be35a873e607a835d8cba8168d3ca8076183a7e5cfe1a7ccee9ea7b173aba7ab498fa7a8cba9a6ded06ca6a7635fa655afe8a60ae89aa603a9c2a5d646e7a58c2fe5a5509041a51deef4a4e110eea4e1025da4977c21a426fadaa4123ea1a3b47d6ea3a686d7a3a417dea3969a43a37fac28a352bff9a32448b1a314574ea30555b2a2d3c2e6a26c4d20a2328642a21f2f93a0f32e159fd2f45e9faef6e69fa9b1759f2a2e0a9f27b6b49e9917779e91d8b29e723cc89e112c7e9dfb7ec59de6a8149db35b619d93b3d39d7260199cf2ee639cf1ea709cee429e9cdc76dc9c888f039c525fce9c272d509bc529e79bb13ee89bacf1569b65ac21
  | 6, 17 => 0xb7c991a9b7b5ce7db75b5db7b72e735fb7024b39b6929e85b686cbfab656a56fb626eda6b608b7d0b5029f87b4dfdf50b42265bcb3ece837b3dad92ab3cba2fcb37fd439b2f51681b2abc932b291ba06b250e494b1ef70dfb1e05bb8b1cfcb33b1852f25b1318e40b12632a9b11c7d80b104dc88b0b497b9b08e5520b05ee0eeb0306cc9af3e769eaef711e4aecbb06cae962dd4ae223ad8ae1be28dadee48b7adb9769bad97e301acf9a60eacdc9ca5accb3209ac903480ac8e6261ac7aa112ac6dc0fdac3523bdac22d016ac1e24faab8006afab7700ceab4d53f7ab1cdda1ab10a2eeaa8efae7aa848fd7aa3fc014a9b31502a99c7068a96fda97a90e732d
  | 6, 18 => 0xcdc2df21cd342c67cc914a15cbf19be3cbae649ecb36eb97cb02a0accaaffd9dca8c13e6c9cebd85c9c9d432c9369d9dc89f0529c8511395c84e35cbc83a2353c8297062c7f6e972c77fe302c70e3ce8c53bb67fc5263559c5262b05c4efad0fc46f53dbc3f18830c3cc50d2c3a8371ac396190ec38d12cec31f4212c2ee6deac2a02c0dc2901b2bc25ae2bdc20ac5b3c1fb86fcc0e98955c0679cb9c03ee1e5bfd63dafbf8389a6bf0e6f5ebef7a065becbe1cebead0d9ebe66b88fbe0b5518bdcaf761bdb4a206bd2a4df6bd226240bcb223febc4f0109bc24632fbc15134cbbf21843bbb4102cbb6be419b9e8d267b9d7b920b98a0a69b84d2da0b7f046b8
  | 6, 19 => 0xe2354b11e201bd5de1e36640e16d4a84e0dc44c2e0c3a440e04d4382e020d30adf4d8796df321008de971f2bde5a4849ddfd62dfddd5fb99dd7bf2eddc7240badbb410f6db9dd0fbdb414ac4db2016c6da36196eda0f30dfd9f4505dd975ad84d96bb26ad91a4a0dd8cbd31fd8b46665d897a095d8882919d8536ba0d80ab06ed7c2ee4fd7a0dbc0d72ad9cfd70574bbd6c95c69d692cd0dd691d8ddd61208c7d586210ed57680fad51050c9d4e2d07bd4da759dd4c965a2d4683e24d40006c2d37052ced2a546b9d17462e7d1510cb6d0e8162ed0a9a415d0917d70cfb36c8bcf8ec9accf73437fcf4cbd80cf1cedf0cef53eedcea8869ace4dd652cdfcb439
  | 6, 20 => 0xfc5c8675fc5bab67fbddde87fb0f75cefaf663c6faedbf6dfa1734bff975dc0cf91d0e8df8cf2f94f7789295f74a0779f72fb610f71cd78df57c0116f5626d86f5491830f4f98a48f390d144f369625ff2a6c913f27d862af1dc9d60f0fb1453f0b9db06efe1ec3aee519915edd4f3aaed7d5891ed698ceeed5f89aded2f832aecfd983fecf9848eec16c0f4eb313c31eac7447feaa76964e9e52e42e9475e4de926e1aae900220be866eccae7edacb3e7afc300e75f56bee733a822e7055efce6cc669ce6506356e6136e6be5e6c969e54bdee2e4de95fbe45af6f6e44287ece41ed0a4e4160ce3e3bf0397e3acf8bce30a93e1e307b065e2acd566e25ccc7c
  | 6, 21 => 0xff034658fea7e2e1fe8d4a34fe6884cb
  | 7, 0 => 0x312d15c83111e8b030d6ffe22f3d66202d7d106b2d2846762d183feb2ce461a12c66de412ac37c4c29af788e29116a51282fd1562616333a243e54b4242e517f241a322622bc7a4a2261619321de4b0821c36011208ece931facb8561ec7ac1f1db20a241d26e0d21cfb32361c13079919ba1ec419868dab1925c12418745f7a175bcd9e1614cd96160fcc4615aafbc615118c4414f99a1c12a80b88117b9b0a1157e94c112d08c50ffda3820dff79080cf263e30c5a572109c790d60983cf42097385df08df91c3084d2848075a67fa069e79f60639a976060909e4058847cc057ad9f905427a1e04e47804049d523e0447b54c03efbb6503eda5ec008b727d
  | 7, 1 => 0x638da07f638866ec631ce8a562674b945f507eba5ee478fb5ebc72fa5c5547a35b7628385a6d65e85929e4ca58da824558a11c4f58808c99583c4bcf58310c3855ae3e4a55729239539d73c750cb25784f66dc0f4eccc6904e7a1c6b4d81105f4b82ce114a9c291149ad0c0e49692ff549425546489a59ed47971c9c463cb7eb460f770545dc8d81456c5a93443e8d7142be05b742b403ca40f974af40c3c813407063f93fe1c5723f1ea62c3e8882fa3d3837b33c4a71d63c08d0233b576e793b28c1d23afeaca03aad94143988c0993967ca5138551ee13815205b37bdd5033645a90035fb0843348c761633e95c0132dabc3132cc106d316976a1315275c3
  | 7, 2 => 0xa892be35a7be4e76a426fadaa3a686d7a2db35a4a2328642a0b0688b9da04c4f9d0893a99bc5e5059b0231099812195e96ac91619587ce59953c038292f7893492ce85cf90253ae58eb098a68e7b60388d09674f8bf6bb2a8bed52b38a253087881295be87659d58870a39e1855cdd6b820e1937816ad54981607a1980538a1c7fec20777f3856a27e7bab967c7d61477bbf2c267b34c34d7a58c20d7a2ae74278fd1a207857196b7855a13877af344e7620d9db74b7e80b73d4318673740099735d5bff7234d19e71f6c46271c84d1a71992480713dc1096d13ab906ce534486bf371d96a9a7a2867d2fe1a67cd6ed16779fa3d67243b1367219c70657c7a89
  | 7, 3 => 0xff78601ffbf2f866fb710033faedbf6df2168b1df1ebed43efb05c7befae6121ed7d5891eb9f369fe96d180ee9475e4de8d5bbe9e6bc1dcde2354b11e14790c3df0f4657de5a4849ddfd62dfdb9dd0fbd91a4a0dd8310eedd6bab829d4ab1eebd491179fd3ae3228d3887c6dd34df61bcef53eedcea5639bcd6708c2cd0041b4caa52767c70e3ce8c6644f4ec4efad0fc48a553dc2e989f0bdcaf761bd5bebfebbd776b4b79f8e82b751b9acb73e4428b3d0407bb3515cf1b317d927b2ce1606b2bc75b0b0b497b9b0165ac6afab1719aed579faae223ad8adb9fa1cac6dc0fdac3f49b5ab087c5aab028499
  | 8, 0 => 0xe2354b11a7be4e76a2db35a4058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1080800c4100804006480440200214c020100000048800000a038804006000c402002140a201001900510080000014400000008220000024082010010203100800413008040062102402000080e2010008203100800411008040000000002003000a201001a20510080081200804004098040200140812010018001100800000184000000102201403440a3010000000000500d1018c040000004200000000a100
  | 1 => 0x10a0110080041038804006410240200304062010008205100800851208040060102402002140e201001a04090080050038804000500c4020020402201001920310080002028804006400c4020004406201001880110080010038804006201440200344062010020840900800000284040068804402000180e2010010a42100800d021480400640044020000806201001200710080081020804006200c4020041009201
  | 2 => 0x42880800002104040028804402000000e101000004008080000310404006810840200304022010018a05100800c5008804006280c40200018022010009224100800c0214804006808240200320412010000860100800093008040000180202003004120100092621008010003880400641004020032049201000820110080011028804006810040200000061010010a03100800c902880400480824020014002201
  | 3 => 0x1080110080050028804004201c40200100022010010805100800c13008040009180402000000410100000240808009000880400649904020000040101001920710080081028804006800c40200000081010018a60100800100288040028814402001000e2010000040880800c531080400001922020000049101001000510080006028804000000a20200000c5101000800510080000104404000019020200000c1101
  | 4 => 0x843008040068004402003040e2010009203100800c0100804006809240200144c0201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x706010101010104050204030301020003000101020100
  | 5, 0 => 0x31401130e120d110300100f0e030606030d030c060b080a0106090606030800
  | 5, 1 => 0x15000a0019060d0505030d0315180100070303001703030d00150116080a1615
  | 5, 2 => 0x1011d1c011919030e04011b1506151a05070303030803030303001600190d
  | 5, 3 => 0xd1701072403060003030d23010d120303060108060a0d220d032112201f031e
  | 5, 4 => 0x10606030d012e00060d032d1f2c03032b2a06282900280d212726062503030d
  | 5, 5 => 0x1032430010b030324050d2f01030c27032e0301000106151f0d0c0728292706
  | 5, 6 => 0x1f0334012e0300330c260d000132010331030303031806090315000606310d01
  | 5, 7 => 0x60d03380303030637010329002c0336010012351903032e03290c002c012403
  | 5, 8 => 0x231503073503030303291b00030d00323b253a0110060d033903102c03001503
  | 5, 9 => 0x7380c0d3b060632030315051a01012e0e0003060d0003030d32000d033d3c00
  | 5, 10 => 0x16030d0906233703100d09050d001b2e01011728031f030301033f03003e0d03
  | 5, 11 => 0x2927353527030d190601030119062901260d0303031a0d050a06034003030d01
  | 5, 12 => 0x70d2f310019030d1a1f120d230300010d0b031b030603074241060c01030d24
  | 5, 13 => 0xa0612062d012827441515012828010103030e07430608152906002105070d21
  | 5, 14 => 0x11f0d272b0d240b01460d3d03280301000d03063f4501240103030b08030301
  | 5, 15 => 0xd050e1501030d08473f2d3603150e01032d0301290d1b03030307033e000d00
  | 5, 16 => 0xd15030d2b0d2c031a25002910030b0308032b01150303250e034800240d050c
  | 5, 17 => 0x4a4903192905100103480d030d1b23030d07030401092a1a28010d0315030303
  | 5, 18 => 0x1a0d070103010303103306030615033c0103031d4c034b030d24030d00030301
  | 5, 19 => 0x500d03190c03032900034f030303030301034e012e2901194d03150c01090106
  | 5, 20 => 0x32e03030003030b29030703060c03060301030d070d0d0319450703523d5103
  | 5, 21 => 0xd0303121001012d061627080e15105510012e0d5400530d0103060d170d0303
  | 5, 22 => 0x27034c15030d1a0101065703350d03212b030103352503010135192829105603
  | 5, 23 => 0xd58030303030d030d0301030612032903290110011205232703081027032701
  | 5, 24 => 0x2e0303060327032e0103010500120d100303120b03000101291503011c152903
  | 5, 25 => 0x2e01102729350d010d03032e062501030d590d0d28010d0303011f03011c0807
  | 5, 26 => 0x30d29350329290d2e290d01292903290f35012d0303290303152e030303031f
  | 5, 27 => 0x2e100303010d010d0300030301
  | 6, 0 => 0x3325b035c5d00240044001f075c01035b035b0d030d4d030303064d325a0303
  | 6, 1 => 0xe035f0d065f034d2a5f031544064d035b0344030003031f12035e060303030d
  | 6, 2 => 0x642a03030d630310444d61036261030d0d0303382a03030360005b0603030144
  | 6, 3 => 0x624424030d05100d0d6867280603661f600303650303641f064444001f442a0d
  | 6, 4 => 0x6b065a1f03031a0d030d15035a035a035f004d036a69076103004d030b5c035c
  | 6, 5 => 0x440d610d030301190d5c00036d6c0d035e4d030303031f03030d01030d030603
  | 6, 6 => 0x2a06446a0d19032e6e0d441f2a004d412a2a4444641f2815030d035b03420361
  | 6, 7 => 0x7003000c036f5e5b03031f0e061f2a5a44030062240c05445c032a0003095c03
  | 6, 8 => 0x620d03036b0d73640d03015c721f445f7127030d444d3b03372a5c441f645f03
  | 6, 9 => 0x10d2d03035c2a036b036b705c62440303440001035c0303030303035e1f0344
  | 6, 10 => 0x3315a295e0d03355b035e5c1f03030d60011f030303445e031f2a69611f0303
  | 6, 11 => 0x750369015a030303034d03032661037406155b1503072a03033e035c0d036b1f
  | 6, 12 => 0x6103030303030d0e5c5b0644155f01030003011f0d4d7777035c2a067603031f
  | 6, 13 => 0xd030303030d034d03030e155c03030003035a4d030303032a283f612a36684d
  | 6, 14 => 0x2a0103444d0179036003124d030151030d32017803010603030d2a5c030d4403
  | 6, 15 => 0x37a0374031f030369037c030315037b29030d4d7a780103624d3203440d00
  | 6, 16 => 0x6035b2a030d0d03100003290d0d030003445c2e0653010324444d030d030344
  | 6, 17 => 0x30d4d444d7d0a0303002a1023441f4d6903030d2a0103600301610303060303
  | 6, 18 => 0x5c03014d12031f00000303607e2a3c0d2a1d036103036103030d0d4403032a
  | 6, 19 => 0x31f0369060d5c030303034d1f0103037700036203030303035a1f03030d0306
  | 6, 20 => 0x3034403034d740303440344470303031f44035a0d032a03600303015f031912
  | 6, 21 => 0xd5e2a4d6203510d030003060600061f0303030d445c602a740329030303085c
  | 6, 22 => 0x690303031f03035e034d03030d0006240d441f0d014d03620603030d2f06155e
  | 6, 23 => 0x35c065c440303035f03260303032e1f030d03005c6b0303620b0d062f0d0303
  | 6, 24 => 0x285f03366b034d19004d1f19015f10444d2a5b1f15410d032e2e035a0d034d5c
  | 6, 25 => 0x61604d03151f1f0d0d032a03030d37030303440303011f03030e0d032a0d1f61
  | 6, 26 => 0x7a44780d0103035a1f44015f030303032a030d1f5b7f0d034d0d77512903351f
  | 6, 27 => 0x1f285b6429032a5c750d060357034d174d1f5b4d010301295c03105c2903355a
  | 6, 28 => 0x303280d0303440d08030d440301440d0d44030306036977065e15014d0d1780
  | 6, 29 => 0x30d060379031f038103030d03034d065c03030d5e6b4d5a1a0301010d6a6929
  | 6, 30 => 0x344604d4d030d1f010303030d4d0d60035e290112031f5b0315030d0303035e
  | 6, 31 => 0xd4d0303000315034d44664d74100503000344037703151f081f030330036003
  | 6, 32 => 0x6203031f0d03071c010306037a030374740101032a035f00065f08032a03035c
  | 6, 33 => 0x31f5f1f61695c0d0d0344442e770d4407034d0b030d0003290d5c1903031f69
  | 6, 34 => 0x1f5c030d2a0d841f0303614d5b2a03831f8227031f621f035c030d0d2a03607a
  | 6, 35 => 0x3010303695c2903351f031f2a03034d1f03296979032a510361032a1f035f60
  | 6, 36 => 0x3124d0369035b0303030362035c0303035e0d6b03011f1f4d0d5e0115605b03
  | 6, 37 => 0x34403194d065c0d0303445e5e447a1579001f0303014d0d6003017503030d03
  | 6, 38 => 0x1f031f2a081f4d0303030303034d031f5f03035e4d754d03032a031f5c035a0d
  | 6, 39 => 0xd8601035c0d070d03010d0d0d120307014d850d5803035c030d280303745f03
  | 6, 40 => 0x1f1f014d1f1f010d1f010e274d0101031f03030d1f69030303031f0327261f5c
  | 6, 41 => 0x34d03101f030d074d034d03601f5f032e1f5c0d26031f0d0d03270303030303
  | 6, 42 => 0x1010303
  | 7, 0 => 0x34d03030d03600303030d0d0d0d0d03444d5e03640d030d0d030d6b030d0303
  | 7, 1 => 0x4d740d0d0303030d03032a0d625c030d03440d031f0d03030d03035b030d0d0d
  | 7, 2 => 0x445c030d0d5b5c03605a03031f030d0d2a5a0d0d4d1f035f2a60035a5f03030d
  | 7, 3 => 0x30d4d6b0d5e0d03440d0303645e0d030d0d5e0d6903030362030d5c03615b0d
  | 7, 4 => 0xd03034d03445a030d2a0d1f035c1f2a035f1f6903031f690d0d0d0303030d0d
  | 7, 5 => 0x1f0d035c0d0d03030d0d1f4403685a5e030d0d0d03030d030d030d0d5b034d5c
  | 7, 6 => 0x605c0d0d0d0d030d0d0303030d4d030d030d03032a03030303030d031f690d03
  | 7, 7 => 0x35f0303030d035a035c030d625c0d0d740d0d4d0d604d6203030d
  | 8, 0 => 0xd0d0d0d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 5 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 111 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 96 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 111 → Z 4 i = true := (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96)))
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
private theorem z5_1376 : ∀ i, 1376 ≤ i → i < 1380 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 4 1376 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1380 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320))))) (range_split (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 (range_split z5_384 z5_400))) (range_split (range_split z5_416 (range_split z5_432 z5_448)) (range_split z5_464 (range_split z5_480 z5_496)))) (range_split (range_split (range_split z5_512 z5_528) (range_split z5_544 (range_split z5_560 z5_576))) (range_split (range_split z5_592 (range_split z5_608 z5_624)) (range_split z5_640 (range_split z5_656 z5_672)))))) (range_split (range_split (range_split (range_split (range_split z5_688 z5_704) (range_split z5_720 (range_split z5_736 z5_752))) (range_split (range_split z5_768 (range_split z5_784 z5_800)) (range_split z5_816 (range_split z5_832 z5_848)))) (range_split (range_split (range_split z5_864 z5_880) (range_split z5_896 (range_split z5_912 z5_928))) (range_split (range_split z5_944 (range_split z5_960 z5_976)) (range_split z5_992 (range_split z5_1008 z5_1024))))) (range_split (range_split (range_split (range_split z5_1040 z5_1056) (range_split z5_1072 (range_split z5_1088 z5_1104))) (range_split (range_split z5_1120 (range_split z5_1136 z5_1152)) (range_split z5_1168 (range_split z5_1184 z5_1200)))) (range_split (range_split (range_split z5_1216 z5_1232) (range_split z5_1248 (range_split z5_1264 z5_1280))) (range_split (range_split z5_1296 (range_split z5_1312 z5_1328)) (range_split z5_1344 (range_split z5_1360 z5_1376)))))))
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
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1724 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1712 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1724 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)))) (range_split (range_split (range_split z6_208 (range_split z6_224 z6_240)) (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304))) (range_split (range_split z6_320 (range_split z6_336 z6_352)) (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416))))) (range_split (range_split (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512))) (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split (range_split z6_576 z6_592) (range_split z6_608 z6_624)))) (range_split (range_split (range_split z6_640 (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736))) (range_split (range_split z6_752 (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)))))) (range_split (range_split (range_split (range_split (range_split z6_864 (range_split z6_880 z6_896)) (range_split z6_912 (range_split z6_928 z6_944))) (range_split (range_split z6_960 (range_split z6_976 z6_992)) (range_split (range_split z6_1008 z6_1024) (range_split z6_1040 z6_1056)))) (range_split (range_split (range_split z6_1072 (range_split z6_1088 z6_1104)) (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168))) (range_split (range_split z6_1184 (range_split z6_1200 z6_1216)) (range_split (range_split z6_1232 z6_1248) (range_split z6_1264 z6_1280))))) (range_split (range_split (range_split (range_split z6_1296 (range_split z6_1312 z6_1328)) (range_split z6_1344 (range_split z6_1360 z6_1376))) (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488)))) (range_split (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600))) (range_split (range_split z6_1616 (range_split z6_1632 z6_1648)) (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712)))))))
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
private theorem z7_336 : ∀ i, 336 ≤ i → i < 346 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 336 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 346 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 22 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 22 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 10 := by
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

theorem low_47 : Lower dom_47 roots_47 goal_47 10 := S_47.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffff0000ffff0000, 8, 24)] (by decide +kernel) (by decide +kernel) low_47

def target (x : Fin 6 → Bool) : Bool := (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [2, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [10, 14]⟩, ⟨.or, [15, 12]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132816__k11_aux

theorem PEqualNP.Outside.V_meta_132816__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18393521401614222018 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132816__k11_aux.upper, PEqualNP.Outside.V_meta_132816__k11_aux.lower⟩
