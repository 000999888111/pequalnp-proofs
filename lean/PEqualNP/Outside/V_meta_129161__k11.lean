import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129161__k11_aux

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

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xff00fff000f00000ff00fff000f00000ff00fff000f00000ff00fff000f000
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xcc00f000cc00f000cc00f000cc00f000cc00f000cc00f000cc00f000cc00f000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x4477447700000000447744770000000044774477000000004477447700000000
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xccffccfff000f000ccffccfff000f000ccffccfff000f000ccffccfff000f000
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xccccccffcc000000ccccccffcc000000ccccccffcc000000ccccccffcc000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0000f000000000ff0000f000000000ff0000f000000000ff0000f000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x4444777700000000444477770000000044447777000000004444777700000000
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc477c477f000f000c477c477f000f000c477c477f000f000c477c477f000f000
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xcc444477cc000000cc444477cc000000cc444477cc000000cc444477cc000000
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xccccccffcc00f000ccccccffcc00f000ccccccffcc00f000ccccccffcc00f000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xcc44c477cc00f000cc44c477cc00f000cc44c477cc00f000cc44c477cc00f000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_44
def pairsG : List (Nat × Nat) := [(0, 32), (4, 12), (4, 36), (8, 12), (44, 12), (40, 32), (44, 36)]
def r1sG : List Nat := [0, 4, 4, 8, 44, 40, 44]
def r2sG : List Nat := [32, 12, 36, 12, 12, 32, 36]
def mpG : Nat := 0x7f
def pool6G : List Nat := [48568230486048]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xb1824cf2
  | 3, 0 => 0xd2ecd3e792534b4c85c1e5a461e03713376d40751135bd59
  | 4, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800008080000000044462000000220100000001000808000008080044000000462220000000110000001000
  | 0, 1 => 0x10100000101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x158371531533536315431323
  | 4, 0, 0 => 0x1533
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xec3fc50ac1f870
  | 0, 1 => 0x29
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe68d1abd9729a
  | 0, 1 => 0x21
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 5 := S_44.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(4, 12), (6, 14), (8, 12), (10, 14), (10, 26), (28, 12), (18, 26), (22, 30), (24, 26), (28, 30)]
def r1sG : List Nat := [4, 6, 8, 10, 10, 28, 18, 22, 24, 28]
def r2sG : List Nat := [12, 14, 12, 14, 26, 12, 26, 30, 26, 30]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [30906954550284]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa000154015402828282844444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf833ca8cda
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf43ffabfda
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_30 goal_30 := by
    have h0 : isConstB dom_30 goal_30 = false := by decide +kernel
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

end S_30

theorem low_30 : Lower dom_30 roots_30 goal_30 5 := S_30.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (10, 42), (40, 32), (35, 33), (41, 33), (35, 34), (40, 42), (43, 42)]
def r1sG : List Nat := [0, 1, 2, 10, 40, 35, 41, 35, 40, 43]
def r2sG : List Nat := [32, 33, 34, 42, 32, 33, 33, 34, 42, 42]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [47464407113760]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4ada1b7e6b8666dbda03d2abc0e117b5e0d94a04d45e48743cfa2973869959f36835fef2eb7e5eb
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x50500000505a0a00000000f0000000f0000f0000000ff0f00000000f0000000000c0c00000c0ca0a00000a0a
  | 0, 1 => 0xf0c00000f0cc0c000000003030000030300000000f0f80800000808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3c10435b04350a451094351843517435164351043104432104
  | 5, 0, 0 => 0x35104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x476e0d60a7fc350ab2e2
  | 0, 1 => 0x3fca815303ea0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe7462c20f7fff08e3062
  | 0, 1 => 0x38ce307300000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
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
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_43 goal_43 := by
    have h0 : isConstB dom_43 goal_43 = false := by decide +kernel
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

end S_43

theorem low_43 : Lower dom_43 roots_43 goal_43 6 := S_43.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x444400004444, 40, 42)] (by decide +kernel) (by decide +kernel) low_44

namespace S_58
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (10, 26), (10, 42), (18, 26), (18, 50), (24, 26), (40, 32), (48, 32), (40, 42), (48, 50), (56, 58)]
def r1sG : List Nat := [0, 2, 10, 10, 18, 18, 24, 40, 48, 40, 48, 56]
def r2sG : List Nat := [32, 34, 26, 42, 26, 50, 26, 32, 32, 42, 50, 58]
def mpG : Nat := 0xfff
def pool6G : List Nat := [61814110953504]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd2fd553f87ff54451bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x40404040404040682800002828000000000005050505a0a0a0a0000000140014001400140202020202020202000050500000505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x75147564a8c46884
  | 5, 0, 0 => 0x7514
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc1d7007ff80acc03e28f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x181c74054faba5ce7e38b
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_58 goal_58 := by
    have h0 : isConstB dom_58 goal_58 = false := by decide +kernel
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

end S_58

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1111000011110000, 12, 28)] (by decide +kernel) (by decide +kernel) low_44

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (8, 12), (9, 13), (10, 14), (10, 42), (11, 15), (44, 12), (45, 13), (40, 32), (35, 33), (41, 33), (35, 34), (44, 36), (39, 37), (45, 37), (39, 38), (39, 47), (40, 42), (43, 42), (43, 47), (44, 46), (45, 47)]
def r1sG : List Nat := [0, 1, 2, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 10, 11, 44, 45, 40, 35, 41, 35, 44, 39, 45, 39, 39, 40, 43, 43, 44, 45]
def r2sG : List Nat := [32, 33, 34, 12, 36, 13, 37, 14, 38, 15, 12, 13, 14, 42, 15, 12, 13, 32, 33, 33, 34, 36, 37, 37, 38, 47, 42, 42, 47, 46, 47]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [43049113624608]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 18
  | 5 => 208
  | 6 => 176
  | 7 => 22
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xffc76566fe55ece1f95f73c4f5557f86dab09ae0d4c5afcab9b74e0daf8d7571aa7bcd03a413db61a336aa009d2518bd8e1132b2892f2841891920eb4a39a399171159a70f02e670
  | 5, 0 => 0x5023f67e4e7e3d654cfa1b3249b63bc448bdf19b487265d748383e5747c3799b4666209f465417d646273e5d44363c4041de6b44419f89023fbf4cbb3e4dabe13cdf32003ba04c273b3797603adc33e9372a9f95371896cc36e4258f369ef22235385a853310b34930c2adf330b0a52a305541b32e7043922d4c81232a490e522a2de13a292aad2728bc1549282fbf5827a684322634fc9c25b0f9f024e5917422c627a521cebffc21b9835421b64110205ddc19202291231732911e172f4eda17206782171159a715aa106a152e39501485a1d313f7efef1265ac17121f9b280f8615460f421ec80c16e1300a350da90a0561d8091e23a4057dac7d043b0ad2
  | 5, 1 => 0x952f787694f2743e93df078392c834cc905b59f68d814a6b8d7e08278b059fda8a7c5a3c8a612d2485f3f76c85d467c0820452187fc88e8d7fad61757f8c05ca7f138eee7c5c965c7c1ba1ea7b40d9327b25ac1a79609ceb79456fd376397b3875d782a174ee791c74d8e79074bdba7874b2041f748c9cb8747d8419747a731c746257017344437f728d54bd71f1c94e6e4a127d6e1112766e059f626df8a2256c5cf20a6b3fdad069895d1b68938684688b6ab86351d3b35f40a30b5ed5916c5e495eb15ce9e2115c6f85395b71833f5b5ad3845b5791405b3fa66c5b3c64285af241d05ab8edb059ba30df586d9fca546b450551624abd50db0a0c503f2396
  | 5, 2 => 0xeb185a3deb1517f9eadb5605eab9b482e9932b91e7d5b861e7b08ef1e620cbece4845faae252ccf8e186cacce16dc6bfe14790c3e12349bcddfd62dfda756881d975ad84d82c6218d548dea0d4bd312dd33f39a5cee0ecfecc6a28b0c9fcaa26c9e17d0ec748ec32c5ed921ec5c4c33dc2fa7688c2c07ae9be8e4a66bd2303eabcd402c5bca2d123ba06950bb95abca0b8b4df1eb899b206b7b9d363b70a2e66b606f8e5b4d30745b3440bb2b220e48bb205b773b1ef0574b03dda33afbece11af63e34dad91504dad675019ab8713d2ab8006afaa5426ccaa3fc014a9a53a90a8446f49a6ff5e77a6a3fb00a3c02c399f2e9e979e9b53f69d68a551974fea27
  | 5, 3 => 0xfc23210dfac9e0cef95958b3f711396bf6f39cd5f461ef2cf2e6fb38f2898410f0a7be22efa84915ef9ccd54ef8d1bfdee438d4cedcfce24ece760cfeb40c924
  | 6, 0 => 0x6d13ab906ce020e06bf371d96affe4996975341167cd6ed1675f6d7267243b1366782f3e662cdfd1661ccbc75f8491825f507eba5e850c2e5ac8c95f573077e9546b450553f7bec44f45f8dd4f36a8fa4cfa1b324970cc8e45e89c5645dc8d8145812a0a41de6b4440f974af3b28c1d23adc66a73654b14c3645a90035ad773a34c0d03030d6ffe2302f8ce22fddb75e2d532f8b2a8e380129ce8d8627ff330123941d5b21de4b081facb8561e8492181db20a241be8560019fcdcbd19e066be176629e416bb06c914abc54613c2256f13a6f85712a2c9fe117b9b0a0ffda3820f49110e0e7023560c3ad85c09e86dfb09c790d608e11f6c05427a1e053fdb7b
  | 6, 1 => 0xcb0b42a6caf0158ecaa52767c970225dc90b51ddc066cd23bfbf85dbbeb3f465be06c66fbdcaf761bb9bf1d4b98a0a69b7e37ecfb751b9acb61f06c8b603d9b0b4931f91b37fd439b2bccb01b13bedf6b120c0deb0165ac6ae3515a6ab087c5aaa5426cca835d8cba8076183a7be4e76a3c02c39a3ae2370a38149f7a37fac28a2db35a49d19585598fa57c1984c2d2e9292661f9169f2768f6d2d8d8f21860d8d990ef48d7de1dc8bed52b38a2872cb89bd03a787659d58870a39e186e3004086a4ad4985a5f078855cdd6b7f3856a27df175d97dd7502b7cb1d1a97c7db6987c1ba1ea7b0c15be779a9dc67649e007735d5bff71f6c4627167d63b6dfce96c
  | 6, 2 => 0xff4a6646ff34a24cfd811e5cfd31b98dfae6c8c2fa8c0fccf8ccb0aaf8bf2ce7f7a8169ff78ce987f71d06d6f4241e2af2898410f1ebed43efb05c7bec5e1b31ec42ee19ec224d2aea4fba2ae9475e4de8457dafe7d665d6e7bb38bee7a11462e7827e65e4de95fbe36264dde14790c3df139509deaec489ddfd62dfdd229a27dd076d0fdcbcbfbbdbed0874da8bdfaeda270f2eda20d53fd975ad84d6baa885d69f7b6dd3ae3228d1e22b2ccfd813ffcf99e309cf73437fcef53eedcb6b1e10
  | 7, 0 => 0xe9475e4dddfd62dfd975ad84cec1e1d5cb56f506c859f033bcaa8a54a7be4e76a2db35a4983672417f3856a27bde9db26bca2ef067219c7049b826cb499cf9b33c6da0a33c08d0233b576e791016d69b058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf5550000f000ff000000ff00cccc0000ffffaaaa0000fffff0f00000f0f0cccc0000cccc88880000ffff00ff000000ff
  | 0, 1 => 0x80800000f0f0555500000000f0000000f000ccff0000ccff888800008888aaaa0000aaaa00ff0000ff00ffff00000000
  | 0, 2 => 0xff000000000000000000fffff3000000f000c0c00000f0f0333300000000a0a00000f0f00f0f00000f0fff00000000ff
  | 0, 3 => 0xf0ff0000f0f0bbbb0000aaaaaaaa000000aacccc0000cfcff0f30000f0f3aaaa0000aa00555500005555555500005500
  | 0, 4 => 0xfa000000fa00aaaa0000afafffcc0000ccccffff0000ff00333300003333cccc00000000f0ff0000f0fff0f00000f000
  | 0, 5 => 0xff000000ffffffff0000aaaaf5f50000f0f0aaaa000000000f0000000f0000ff0000ffffcccc0000ffccffaa0000ffaa
  | 0, 6 => 0xf0f00000f00ff000000fa0000ff00000fffaaaa0000ffaaf0a00000f0a0ff000000f000cccc0000c0c0ccdd0000ccdd
  | 0, 7 => 0xaaaa0000a0a033330000330000ff000000f0aabb0000aabbf0f50000f0f5cccc0000cc00f3f30000f0f088880000aaaa
  | 0, 8 => 0xff000000cc00ff000000fc00ff000000ff0fffcc00000000333300003030ffcc0000ffccf0000000f0f0aaaa0000bbbb
  | 0, 9 => 0xffff000000ff00ff00000000aaaa0000aaffcccc0000ccff5555000050500f0a00000f0af0c00000f0c0ffff0000cccc
  | 0, 10 => 0xf0f00000f0ffabab0000abab003300000033cccc0000dddd0000000000ffcccc000000cc0f0c00000f0cff000000aa00
  | 0, 11 => 0xfafa0000fafafffc0000fffcffff0000fcfc000000005555000000003333aaff0000aaffffff0000f0f000000000ff00
  | 0, 12 => 0xfc000000fc00fcfc0000fcfcfcfc00000000fff00000f0f0f0f00000fffffff00000fff0000f0000000f005500000055
  | 0, 13 => 0xffaa00000000ffff0000ffaa030300000303050500000505fff000000000ffaa0000aaaafffa0000fffa000000000f0f
  | 0, 14 => 0xfafa00000000ffff0000ffccffff0000fff0ffff0000fafa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc3410140c14a0440c0c21340c0c2814061420040c1421240c1421140c342844200c10a40c0808f40c0c28e4103460b406085094101838240c0c284406080804
  | 4, 0, 1 => 0xc08091410545134
  | 5, 0, 0 => 0x107c10a00a003030a11040604688a880c0cf135100c11d00a2030338294406360852880c0c101504288802ca2030d046943030a64b2880c0c1185100c51300a3410a00594303144cb2971a085165
  | 5, 0, 1 => 0x101810b56a2030344115203042952a42e0c11a510181a914a2142706094406060932880608d005109468214a90b83148d4421442802880c8110a50c0c11a2ca1829414594421046402880c801195
  | 5, 0, 2 => 0x10c81b114a201192201430d4428b2882e3510a5101828a22a181192259440606c052885e3410a5103411900a18184465944061a1452861a08c965105c68232ab83030a2944065a0872880c0962b5
  | 5, 0, 3 => 0xc0c28b2ca2030214dd4421042802886c0c10a510cc10a00a19082145944030429aa860609a165100c28a00a0c1190059442214440286660851650c0c28a2ca1910a2259440d442802881a3010a5
  | 5, 0, 4 => 0x1019d8214a2030d74294406148d5a880ce45135108412c00a2032004b14421042c02880c8010b50c0c2842ca181b1145959030428b2880c3410e5101818208a18185705941a21400b28606156165
  | 5, 0, 5 => 0x105c68216a2030314f944037428028604289165485c68214a201821c0143037428b2880c0c299500181820282018214f543030438b28806305805101818278a2033a14454403622802880c087115
  | 5, 0, 6 => 0x10190a214a1a082145941821400b28604b089650c085912ca206825801440d042c02880c0c1405485c1ba14a2190304fd430d04b0b2861a085965485c10a22a20321046544171a0962880c7c10a5
  | 5, 0, 7 => 0x6082002ca20303088d44064008d2860609f96510c81a214a2108a4601440640291a860410916506096002ca0c10b005943020844b288640c1195101829414a2012c22014402164402861a082165
  | 5, 0, 8 => 0x111c68214a2068214a9430a4644b2881a291805485c18232a2032104294446060852880c0c1345111418214a1868a465944171a291a880c0c28a5111068214a20303150d610d0428b2880609f805
  | 5, 0, 9 => 0x101818508a0c5230059430214acb28892085005101908258a20321042d43022828b2880c0854a5485c1a214a1a482145944060615c2880c0c2ac5101818516a20523220143030404b2c80c0c1045
  | 5, 0, 10 => 0xc0c10a2ca20302154543051444b2af1a085165114068214a1868514596783042a7288640c12c510c818216a181a20859440606305a8606a4516510181829aa203039829440214ac02880c0c14b5
  | 5, 0, 11 => 0x42085002ca190021459440642291a882e8010a510181d414a2030208454b83042a9a880c08cab506145002ca181850829440640e852880c341045485c18214a201d2140144030428028606141045
  | 5, 0, 12 => 0x10c818a46a2030a26455783042ac28806082005101ab8214a2030d144d52174008528606082165101910a56a90b8304b14420042802a42e0c10b51018182aca2068215554406041092881a0854e5
  | 6, 0, 0 => 0x110834904298406420850061018182b429ac880c0c12c6b220303042d8406042889665e1818214598406a00c10a6002030a46455708060850061018682145997060608516610a0182140180080c3452350c0c2821459940606085166
  | 6, 0, 1 => 0x101868214018406060855864820303046984062e3410a6ba2030304298406060855564820303148d8406060854e61018182157184030428016610181820829800806291805100c602140180080c0852b5001818a46594406060855b6
  | 6, 0, 2 => 0x2030304114406068851669e2030304298406060856060021082140144060608c966b220303148d830304280166105c18214018006061451650c5c1821459840604288806117c1821401835f060851661018b821445845e0c0c10a6
  | 6, 0, 3 => 0x1018b830465800604288965101b383042980081a0850050d9818214598406ca0c10a60020303144d4406061410a60018682145944640c0c10a60020b8d042944250c0c10a611881821401836306085166c4181821459840606085616
  | 6, 0, 4 => 0xb2203036229ac88640c10a610199030429840606085166101818215a192080c0dd0a648203021445840606885006000c10a00594406063010a61018b83442992080c3410a610bc303042984060608c806002010a2201446606085006
  | 6, 0, 5 => 0x1018b83042980080c3510a500203023245440606082166002030d046544620c0d10a610193830429846a0c0c10a6101818258598406060859664820182140184210608500611a430304299206060851664820b83042984620c0c1196
  | 6, 0, 6 => 0x101818215b192080c0c119600201a2140144062e0c12c61018b83042d846b0c0c10a600181a2145952062e0c10a60020321042940080608c805b220182140184060608500600203030a2940060608c965002032214456c8606085166
  | 6, 0, 7 => 0x118830304b184620c0c10b6100c10a0139a4080c3410a6110830d04298406c60c10a6101818a4659ac880c0c13f6482030344298303041051660021903042977080c0c10a6101818215b584030568500610181825801840606085806
  | 6, 0, 8 => 0x20302164578080c0c10a611103030429a4060608516684181821459ac880c0d10a60018182145940080c3412c5002030d042d446f0c0c10a610a03330429a4080c085116b220303046584420c0851160c0c10a2d6180080c0c10e5
  | 6, 0, 9 => 0x20182160144068e0c10a6101818214a992080c0c10a6101818a46018006060961650018182165944060614516610190830429b8880c0c10a61018b83148d80242e0c10a5902018214018442060850060020182140140080c096115
  | 6, 0, 10 => 0x2210d042957080c085116101b983042984620c0c52364820320042984280c0851165c2030d042984280d7c1826482030304b192080c0c10b6e420303042984280c3410a6001818208596788060850061018182154d800806096005
  | 7, 0, 0 => 0x118830304298406060850061018b8304298406be0c10a61018182145980080c0c52355c20303042984280c0c10a6002030304b140080c0c10b59020303042984420c0c10a60020303042940080c0d10a5002030304656c880c0c10a6
  | 7, 0, 1 => 0x482030304298008060850050018182145940080c085115101b303042980080c3410a5
  | 8, 0, 0 => 0x80c0c10a5
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xc9470001f2aff000daa3fffdbdd7fffc7c307f06d51ce10daa3fff835403ff
  | 0, 1 => 0x68007f0908a0003050c0001b5473ff36a884016f7529881aa3e007fff8000
  | 0, 2 => 0xf95700000001ffff255c000034003f8c95700010f040fe0e0f3e03fcab83ff
  | 0, 3 => 0xc7eb07f1ffff298adee81311b547f87c7c307f76f7520012115acea422b400
  | 0, 4 => 0xf15390016f75f99fffff9c27ffffc00c95718f66d5000031fac1ffe3e18000
  | 0, 5 => 0xf957ffffffff298b3f1c1fc5bdd00003814f8000d51fffcdaa3fc27ffffe62
  | 0, 6 => 0x383cf801f2af20001aa3fffdbdd7e62c7c304c1f2ae0000daa01c01b54739d
  | 0, 7 => 0xb7ba04c192ae30001aa01fc5bdd4a7bc7c307fa6d51c0033f5c1fc1b544a62
  | 0, 8 => 0xf957e001f2afc003e55fe03ffff8000c95700f1fffffe13050c1fc5bdd4e7b
  | 0, 9 => 0xffff07fe0d500002deea5ff9b5473ff484503307079f00b1f0c1c07ffff384
  | 0, 10 => 0xc7c307ff7f7d398c000003d9b54779d000007fe6d500e10e0f3e027cabc800
  | 0, 11 => 0xf7fb97f5fffffff3ffff9fe0000359d000018f76f752ffffffc1fc00007c00
  | 0, 12 => 0xf143e001efd7cff3dfac0007feb83f8c7c3ffffffafffe000a00038000019d
  | 0, 13 => 0xffff0001fffff988205060184023405ffd70001ffff298bffffffd00007c07
  | 0, 14 => 0xf7fb0001fffffe13ffffffc7fffcbfa
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe67ff7bf807faa3f88ffd652cddeeae7c3bff1fc41ce12900ef5401fe0157
  | 0, 1 => 0xa403bd50b4c88457900ef547ffe73d7a40084014b3529880ffeffffffe2157
  | 0, 2 => 0xfc00400000077aa3900ef547301dfa801dc00a74b077ba060f1003fe002000
  | 0, 3 => 0xe7ffbfff4bbd29ce96600217f107384e7dfbff74b3529896995acead32b59d
  | 0, 4 => 0xe403bd514b35298bf8839c27fffffff01df18f7fc4084139ffeffff3e1dff8
  | 0, 5 => 0xfc03fd51fffdaddfff9fffed2cc00421800400007ff7ffff88ffd67ecdfeea
  | 0, 6 => 0x183c400ff807faa00ff00abd2cddeeae583bdd1f807faa3f8839c27f327395
  | 0, 7 => 0xa59a94c403be31ec0ff00abd2ef4a73e7e7bffbfc41ce139f7effdd2014a20
  | 0, 8 => 0xfc00e501f807faa3f00ff547f10210401df18f7fc47feb3900ef5452cdce6a
  | 0, 9 => 0xfffc42ae07f8055e966a5317f1073845a656b3a3030800b980efd47ffe73d7
  | 0, 10 => 0xe7c3bff14b3d298c0770029ff10f78c00000001fc40841060810027e016a20
  | 0, 11 => 0xe7dbbff5ffc7fff3fffffff80009488000318514ffd2ddffffffff8001dea8
  | 0, 12 => 0xfc03fd51ffc7fff3ff810aa7fe1fff8e7c3bff1ff87ffe000f000381320115
  | 0, 13 => 0xfd984085fffffffc00700018c122005ffc042a1fb35a98bff6fffd00000000
  | 0, 14 => 0xe7d802a5fffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 116 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 116 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 116 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 116 then wireAt i else 0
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
  | 4 => 6
  | 5 => 252
  | 6 => 291
  | 7 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd530a9fec52c5edcace421436c5cf20a411c5a2c27b3e7b0
  | 5, 0 => 0x408aa5903fd1957f3e7d55563e7659703b576e7937b58dac36dcd79e35d6d9e1353124fa3197e35e308e65df2f6ee83f2f2fd85e2ce54a6a2cca1d522c06b084296e75f4285d950f284267f726bea71c261c0d41230353b721e0948021c567682152e4d51e8492181e4668611e2cc11c1e0a5f821da9c9601d8e9c481be856001b951b0b1aeaf3331a720e0c1a401eaf19fcdcbd19a50bc1199b945818dd5d5318874a971741d7be1726aaa6171b592b16e96b4a16cf8eec12f3181e1261b5ef11fb318c1016d69b0e10540d0dab1e980d8ff1800c678d7c0c11e55d0bf24d490b871e8807adea4005ff9bda058fe465054dce01032c12190145f89e00c618a6
  | 5, 1 => 0x7ee12b0b7d3d64517cf540ed7bde9db278b5aef6786d8b92770e328a75ed35ed75c025c474bf80bf742d5f5c7357f0e971dfad6d7167d63b6f7d0a036f130c416e01e3476dc56dba6db9bfe36ce020e06c3500626affe4996a11d4646935906968bf73a26813567f67d2b1806799f1a5675f6d726751ce4166782f3e665f90e9661ccbc7650dd30e64b1df326437be47616abfde611226aa60df8e6f5fbd5d715fa230595e81c4ba5983f2985819d31856ff053054ab889954070b67531c00f6515ca51f501518f64f0665304cf6d8ee4bfc22cd4adb4df24a24966349b826cb499cf9b348dd25c2489e738e467e5fd045e3f0954557fea745125aeb409c3b02
  | 5, 2 => 0xc9695de3c859f033c5245a88c3943823c2c6cc47c11d8353c102563bc0734fb0bfebf3b5bebc68e6bd2c4681bc95cdf8bc7aa0e0bc5c9e7bbb9bf1d4bb7766eeb99cb93cb6efb193b625d094b44752ddb2bccb01b233de23b2213450b1e20249b1c6d531ae3515a6adac28c8ad50c551ad1f1e24acf24c17ab7a10a7ab5ee38faac41488a88f50f4a835d8cba674ab1fa50bd1d3a3ae2370a02a86329ea3e0319e72bdfd9cc5f8c49b6abf229a1fd64399eb08a2993065029800e19c9620fa1794c31c5a93c45f8991e3d4588f373cf38e4cd8c98e31abb18c322c8f8c0fe4ea88cf4b51884d1b32884ac78a86d32491843d42458368e066828b6803823f9d0e
  | 5, 3 => 0xff4a6646fed4d303fe461d0efbccc997f9be67b3f8ef0d5df88f178bf86ce161f6124cf7f41cbc94f4029985f20f84cbf17ac392efaa5b55ef7ae42aef1f80b3ef0a9c04ec5e1b31ec42ee19ea2e1e06e8f98cfde8bd0804e8a2aa62e83f4450e7d665d6e7bb38bee6a76165e56ab578e44d51dfe43552a9e3bda8dce1974ddfe0e3001de0c2ec00de4818a9de3e5751de2ceb91ddb8521ad98186fad6413f02d62f346ed5db7fd0d45fdb92d409ce68d3d38a43d3199558d2cfb92dd24569e3cfe76057cfd82637cfc742cccec1e1d5ce4803d2cdbdb488ccd26376cc8d745bcb6b1e10cafb66f7cae039dfc982dc32
  | 6, 0 => 0x31b9e72c315a125c30db26713029c4c72f9f757d2f3d66202ece6e812de94cec2c66de412ba0e59d2ac1145c26e19bf926cd203e2538f3fb23f7e92422bc7a4a21c360111f7033c91e778eed1e5c61d51bd883b61bb76bd81b8d7e721a50f1c01a35c4a818d17288182576071720d1bf16b4c83a14f99a1c14de6d0414bc681a13e9001e13cdd306137fdc2e1255020711a15e77115886ef112d08c510c838451016d69b0f8de9bd0e5476780bf0396e0bde243f0b6ff5ef0b40e5b709bd6021097b2278094bde38093cbb2d079ed67106a6168f06619de20641460f0628cfec058fe465058847cc05616d1d0514ee4f04c33b850352024a0301517901264663
  | 6, 1 => 0x6a6fe817680be3aa678a9d1c676f700467219c7066e558d165eba27765d0755f643bcb12641f6b8162a7d99b626ee82d6199633c60e5074d60b6234c607d672f5ec168625dd3d9705cb65ad25ba028a858fce163585976c0578aea255580c95553e31fd3515ca51f50ae33c75014fdb04da364de4d8837c64d81105f4cf6d8ee4c7768a74ace58f54ab32bdd4a6988754a4e5b5d49b826cb49ad0c0e499cf9b3489c088c4617139e460f7705443e8d7143aa6ef042c4c11242be05b7408997123f42ac8c3eeadb903d9e1e723c78bddf3c6da0a33c08d0233be104923b576e793b24bc923ac796933aac697b3752c90a37397a4e3602a4dc33ec86d533214405
  | 6, 2 => 0x9fa9b1759dfb7ec59db35b619d0893a99bc5e505991074b098cbe07998c5d9dc98367241958f6af294d83cf5934b6f319263eed7915af28d8ebfa1028e7b60388de871798db76d598b160d918a3f56048a37eba78a2530878a2428ec869b2c7284db3f77838b533f823f9d0e8151f4be80538a1c7ffebd7f7fec20777fa40e6c7df55b907dd631057cf4cfdc7c8fff5c7bde9db27b86ccb67b34c34d7a2ae7427a0fba2a794e7baa78fd1a2078f553a778e662fc78824b1f7620d9db759fbe6d758254c2756727aa744376e47436c2fc73774c1c733781897199248070854d276f37cccb6eef96c16cf5da636cee0d7a6ccdcd166bca2ef06b6a5fa76b4aab85
  | 6, 3 => 0xda4f4c87da47afeed9b7ad58d99c8040d8bda17ad7c2ee4fd628af5ad56ef53ad4683e24d37ae575d2ad1fe8d0d157b6d08351f3cfe76057cfc0bdb8cf0cd2a7cec1e1d5cd6708c2cc452e46cb56f506cb17515eca851d4cc8a5e75ac859f033c71db7fcc6197f3cc6174aa0c13068fdbfeb6912bd1a7810bcaa8a54bc9aaea5b9c6c625b942854cb8b5244fb83c4765b79f8e82b784616ab7640795b6f4b333b6522288b317d927b2fcac0fafefa4c1ae962dd4ac515e29aa0e7879a8d0f915a892be35a8640d78a848e060a82e3c32a7a8cba9a6972a93a67bfd7ba617fd35a590bfd8a58c2fe5a3a686d7a34b2360a26c6685a1fc1bd6a1e0eebea0165d28
  | 6, 4 => 0xfbccc997fb6b3818fb1f86a4fae0e8cefaa79ad1fa7a64eefa629f43fa5f37d6fa30de8bf69f542df5a92930f4a9f5c1f3adac55f34f8eabec8120f5ec19ac9ceb7fc965eaf55d81e9dd8801e9b9023ee48d6bdfe412e5d9e35cd0e7e34654cee2354b11e1e8a0f2e1db9dc7e1ccd6d3e1c070afe0c2ec00e0afa190dd60eb97db303c9fdacf5d0eda976feb
  | 7, 0 => 0xec19ac9ce2354b11db303c9fd37ae575d0d157b68151f4be578aea253f42ac8c2c66de4114f99a1c14de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18a202003004040001080800061020010a204000284040064081000c4102001802040010040a106290080002102000142040003840800000010000e1010000c202000000000001080000841010000c2000010040000000008000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2000000
  | 5, 0 => 0x611640292830848198203186211cc61148118040
  | 5, 1 => 0x8c20a40531a4288c6888006819ee38dab514a9
  | 5, 2 => 0x898c02492f714a2342824d229385810823340871
  | 5, 3 => 0xc6600246304b10ae32288aa32d201d0e230946
  | 5, 4 => 0x59a423a0c49282643c20846877b90a24d0618d21
  | 5, 5 => 0x324e530c740904002e23181721ac252815120c42
  | 5, 6 => 0x80081018c9330a6286424887232049021e2098c2
  | 5, 7 => 0x9946104c2228966089512ca4e00c50420c3
  | 6, 0 => 0x7b9200d4c6324493182131881318c60a52649830
  | 6, 1 => 0x84c1084d64a42132475300c6a552f7042948425
  | 6, 2 => 0xa18c63052149a814182632433318c14bdc9484c7
  | 6, 3 => 0x4dc21094c6384c148602490c10a4d54a52931829
  | 6, 4 => 0xac8c6324c10a02932467084c691806220d4084c6
  | 6, 5 => 0x98c33052a098c6499660a4c6524c19042141921
  | 6, 6 => 0x5a52194836621165994609ceb30429b055131086
  | 6, 7 => 0x340c630581098a13198b4c84932829319260a526
  | 6, 8 => 0xa5e670d800a4c94a4a1b082948466318d000526
  | 6, 9 => 0x421
  | 7, 0 => 0x9084c1318c908529
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 5 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
private theorem z5 : ∀ i, 0 ≤ i → i < 208 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 176 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 22 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 22 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (10, 26), (10, 42), (11, 27), (18, 26), (18, 50), (19, 27), (24, 26), (25, 27), (40, 32), (48, 32), (35, 33), (41, 33), (49, 33), (35, 34), (40, 42), (43, 42), (43, 59), (48, 50), (51, 50), (51, 59), (56, 58), (57, 59)]
def r1sG : List Nat := [0, 1, 2, 10, 10, 11, 18, 18, 19, 24, 25, 40, 48, 35, 41, 49, 35, 40, 43, 43, 48, 51, 51, 56, 57]
def r2sG : List Nat := [32, 33, 34, 26, 42, 27, 26, 50, 27, 26, 27, 32, 32, 33, 33, 33, 34, 42, 42, 59, 50, 50, 59, 58, 59]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [47464407113760]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 7
  | 5 => 123
  | 6 => 132
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe336cc8989a57ffd87647fc0821d93e24cb95b2b047e58ce000c0f59
  | 5, 0 => 0x5b69c416599dcdbd572e594e56c697f556a769c455a5bc8750d5e782501bbd644fd31e984f4e51d14c7765ce4acf28f3493f84eb46c5bcb44681cc06462b7d4e44f886f043a8503143a7a7e9438e0c003e30e43e3d8a7e9e38c9eb1637426aa23699a45930720a492d6585362b14e2872892b296278d028727882bf8256e09c6255e597821ecebb921316efc1e682a6a1bfb56be187107f616e7a7f514dac1cf1429459f1421002e13ea86e00fb50d6c0ec24c770db4d2390d8c48d30c7ece950a2688900a21b2010a194c23092c45a6083faebb0683b140067edab1064a7b96061686e20544cb87053ff4f803cba63e0325d2c602fcea350190d498000c0f59
  | 5, 1 => 0xf94aa6f9f945d06af6fa5c17f4d2d17af32e79dff0526fdbf009d10fea8e91b8ea0025f7e55c07f1de6796b5de27e1b1d7791d19d3c98033c6d5942dc69075ecc2239e30bba08cb3bb78fa15ba553c17ba506588b9bd1fd8b3b99276acee45f9abc33ca6ab4b065ba5cc42e6a3dba520a35c853d9e41ecf89e3d1669999b26b29785be61954c75c48d16bbcd8ade3010879b0b0a878fee59863a20398469bcaa7ea3bda27bf9b5f87bf4df69765a73877625c621721b5598718b494d704288986f2cf4196b87bbeb653f181264b71dab63f1e9396183fb3460791b3e5d955ab35d660d1c5c10f2625bafac8c
  | 6, 0 => 0x5bafac8c5a1c09195777458f54a8fd25519c681a5194a126518fca974bc13e3c4b7aca9c4a5987c14638bc034602f55d44c40fa44370c8e13e30e43e3d5622633983e33f38c9eb16385ec8e5372e3fdf34996d14348885fd3483af6e31a80ded2f4c6a262f4793972c72e1272b7939922b1ad85f2b11d46e2adb6a2a293946c127a96b3424bd8a78240c3dc12407673222b211b61f67255c1f65d2121eda70191c311d641c30686f1c2b91e01bc5544f1a7060ed159df1fe1589951915862d3b15502880134e83c41227ae881036f8d60fd568ce0e6d31dd0e5af45c0a8b09b90931029206b977e606b4a15706a72c5f0620e99a04289bb0029e0a3401ce54f0
  | 6, 1 => 0xfb19a5faf33df63bf1520cb4f009d10fef6113a7ea01995be9763762e7ec2142e662237be021f484de6796b5dceac13fdc3b20a1d50c53cbd3ff46d9d3d117a3d1b046e6cb4886e5cb1cad39c60e5da7c4261685c354cf67c0b515ecbb78fa15b8ac1506b038cdb0aea3e454ac3238f6ac2d6267aa1a58f5a6812e0da60b8ae6a35c853da30732c0a15648f79d544d899d1f6fec98b6b74b92e607d592590b09903d756d8f97c61e8f8041d08b8e71108747e981809e43987ebb14a7797807e97738fc967493c4e07216ab466ecbae436d380ad06b7825c169e870ec69e39a5d68cd9077670c46a4638b81de5edd3ff35dd5096c5dd032dd5d6d0d235d38c300
  | 6, 2 => 0xfdd6de46fdd207b7fd1d9b12fc923919
  | 7, 0 => 0xcf831c9dcf7e460ea967b5099d544d899cc8eb909374a8b29113e5437d6da2187407ca1a6ecbae43638b81de5bafac8c4638bc033d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30303030c0c0c0c00f000f000f000f303030303030303a0a08080f0f0f0ff0f00000f0f0000f000f000f000f00c0c0c0c0c0c0c0c80808080f0f0f0f
  | 0, 1 => 0x80808080a0a0a0a00000000f0f0f0ff0f0f0f00000000c0c0c0c0c0f0c0fc0c0c0c03030303c0c0c0c0f0f0f0f80808080c0c0c0ca0a0a0a0a0a0a0a
  | 0, 2 => 0xc0c0c0c0c000c005050505000000005050505050500008080808080808085050505050505050000f0f00000f0fa0a0a0a0a000a00b0b0b0b0b0b0b0b
  | 0, 3 => 0xc0c0c0c00000000f000f000c000c00a0a0a0a08080808f0f00000c0c0000b0b0b0b00000000404040400000000f0f0f0f0f0f0000a0a0a0a0f0f0f0f
  | 0, 4 => 0x303030303030f0ff0f00000f0f0f0f505040405050404a0a0a0a0b0b0b0bb0b0b0b0f0f0f0f808080800000000c0c0c080c0c0c08f0f0f0f0c0c0c0c
  | 0, 5 => 0xf000f000f000000a0a0a0a0a0a0f0fc0c0c0c0c080c08f0f00000f0f000fb0b0b0b0a0a0a0af0300000f030000c0c0c0c0c0c0000808080808080000
  | 0, 6 => 0xb0b0b0b03030303c0c0c0c0c0c0c00404040404040404a0a0a0a0e0e0e0e30303030303000030303030f0f0f0fa0a0a0a00000000a0a0a0a0a0a0000
  | 0, 7 => 0x50505050404040400000000c0c0c0cf0f00000f0f0303f0f0f0f0f000f000000f0f00000f00c0c0c000c0c0c00a080a080a080a0800f000f000c000c
  | 0, 8 => 0xf0c0f0c0f0c0f0cf0f0f000f0f0f00c0c0c0c08080808f0f0f0f03030303303030300000000a0a0a0a02020202000000003030303a0a0b0b0a0a0b0b
  | 0, 9 => 0xf0f0f0f0f0a0f0af0f0f0f0a0a0a0ac080c080c080c08f0e0f0e0f0e0f0ea0a08080a0a0808f0f0c0c0f0f0c0cf0f0f0c0f0f0f0cf0f0c0c00000000
  | 0, 10 => 0xf0ff0a0f0a0f0a0f0af000f000f0f0f0ff030f030f030f03f0f0f0f0f0f0f00000000f0000000fe0e0e0e00000000f0f0f0f0f0f0c0c
  | 0, 11 => 0xf0f0f0f0e0e0e0e000030300000303005000500050005f0f0a0a0f0f0a0af0f0f0a0f0f0f0ae0e0e0e0a0a0a0ae0e0e0e0e0e0e0ef0f0c0c0f0f0000
  | 0, 12 => 0x5050505f0f0f0000000000f0f0a0a00000000101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6085884060850940608407406040064060800540608084406080804
  | 5, 0, 0 => 0x1a7010128a34e02024d46830404da8d060809a5320c10130a341822e514683045c9a830404b0e51a0c1012aa08094243941012648728d0608885506080901ca0c1011e3946830430428006080804
  | 5, 0, 1 => 0x1a0c1084ea0c101123953030404c28d387808851a08b8824a34182029541820244728d06080a450404c121ca34182028d46830288328d060908854008f8824a341013a4950033c7c428d067809d5
  | 5, 0, 2 => 0x1a0c12d10a356020221468304ac2a833c0440e506080981ca0c4050c395003047c4283040400e51aa81080aa3419e1015468304a5428d0608c0551a0c0960ca340940c4946812618928d06048065
  | 5, 0, 3 => 0x1a0c08870a0d781103946830405ba8d0608d8551a0cf1f10a341826c21468304d42a830405a0e506088051ca3418210cd50030421928d06bd488506098851ca341af02c146835e202a8d06080ae5
  | 5, 0, 4 => 0x1a0c1017ea0c10a10f946832014328d06780b151af410110a0c10172394683621432bc060948851a0808876a0c1016a395003047cea8d0604c0651a0c13a28a801820259468304e42a8d06084055
  | 5, 0, 5 => 0x1a0c1370aa34182024146832814328d064c28651a0c10180a0c1013a3950030404c28d040489250608c051ca341af02c541821404c28d0605a8651a0c11d0aa0c0b10c39418228147283044c28e5
  | 5, 0, 6 => 0x1a0c1420aa3418202014683045d8a81101890e5400c11f62a3418202255003047d1283042028e51a0d78128a341af024d469e0220928d101431251a0c12960af0182025941823e220a83045c40e5
  | 5, 0, 7 => 0x801823e515003047c9a8d06080ab51a0588624a341822c1546830405a28d06088055400c14510b10182110d468202e4928d06080985
  | 6, 0, 0 => 0x1a0c1018a218682022029261a0c1019a21900d0608f8861a0c10111058182022073e61a0e602022186ca06080cb6940c101103986830404a0e61a0c101263986c9060808861b201820221800d06080b551a0e382101586c606080b16
  | 6, 0, 1 => 0x1a0c1012e218683054408861a0c1013e5186830404f93678341822e21a80d0608088640341811019800d060588651a080882439800d0608a05500341822615678d06080886400c1013e2186830404c0e632f01820221a70d06044066
  | 6, 0, 2 => 0x1a0809f104980200608f8857834182101586ca06080b161a0ea02101586c6060809461b18182024d800d04202925000c10128394003040498e5a634182022186ca06044066403418202c58182026040e61a0c101114986a606080886
  | 6, 0, 3 => 0x3418210154683056440561b601820221a20d060808861a0c101115d800d0604a065003418126194683ac084056780c1011039904e060808861a0c1011039800d0608b8850008088243941d5040440e6000c1013039468304044056
  | 6, 0, 4 => 0x1a0c10110c986db06080886403419e02218003040440e5060ac8110398683056808861b28182025186ca06080936780c1013e21800d022031251a0c1013e2181d6040440e640341820251900d060809361a0c101110d8c8d06080b06
  | 6, 0, 5 => 0x3418202416f8d0608088688341821015900d0608088606080880a399e4e060808861a0c1080a398c8d060440661a0c10120218683042808861a0ec8110198683040445e61a0c101117586dc075810161a0c10174219e0d06080b16
  | 6, 0, 6 => 0x1a0c101201586830404c0861a0c1016215900d060809d61b8818202218182027c40e61b1818210158003042028e51b8418202218683047c40561a0c10110f99e0d060809467834182024d868304202c3600341820259468304044606
  | 6, 0, 7 => 0x32341af0221a703040440e61a0c1013ec5800d0608805506085011039900d06084056003418262154683a80808861a0c1013e89a70d06084056003418202614683044040561a0c101118d86d6040441261a0c1016239a303040440e6
  | 6, 0, 8 => 0x1a0c1012815868304049856400c10110398003040588e5
  | 7, 0, 0 => 0x34182024d46ca0608088640341820221800d06080b159c341820221800d060440651b70182022186c606080886000c101103946830404f886003418210154683040440e61a0c10110158c8d0608088600341820221468305640886
  | 7, 0, 1 => 0xd06080945
  | 8, 0, 0 => 0xd06080885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc96cfe1c6c71f25bc076da7fff84be063938e0da43f86d27ff
  | 0, 1 => 0x3692910001ffffff0006d21ff3693019b49ffcda43f96de522
  | 0, 2 => 0x36901c24860012435806d2120490d6e83da0fedbc841ffff23
  | 0, 3 => 0x36900063920e2dbc241f091c0fffc000000003ffff816de7ff
  | 0, 4 => 0xc96f1ffc25ffd2025b96de723ffffff9b48000da43f1fff9fc
  | 0, 5 => 0xc727005b794fcda4271f097c7fffe916425800da43806d2100
  | 0, 6 => 0xffff019b487e00001b96de5fec96f0064b7ffedbc0016de500
  | 0, 7 => 0x490c6e00007f3e12f87fffe3807b41c1b007e2daca4071b1c4
  | 0, 8 => 0xf7b7fe7fb7fe0da4241fffe03c96c005b79008000c076fed23
  | 0, 9 => 0xffff9d7fff488da4271efeffeb6d2907f6dff3fffff9fdb000
  | 0, 10 => 0x1ffbfbceb1c9fff9ede3bfffffc004801edbc001fffffc
  | 0, 11 => 0xfffeff009200c20218bfdf7e2fffffd5b7948adbcbfdfdb7c0
  | 0, 12 => 0x16effb6003fbe000921a01
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7fb58c7e21c01f007480768fc03f47381de3fe0ff9480768
  | 0, 1 => 0xa402900001da3fff12fff07fcff804a7fc1ff2900ed148e522
  | 0, 2 => 0xff83fe2dc62556e35bb4805205b8d6e81fe05e91ca4548fd23
  | 0, 3 => 0xff804a7381de291ca45f807e8a47c01adc0253ffffff48e76a
  | 0, 4 => 0x7c01fe01fa16e05b948e522a47fb5d200003fc0ff1ffffff
  | 0, 5 => 0xe703bc523948bfe0ff9f807e8a47e91f201da3fe0ff9480520
  | 0, 6 => 0xa47c01ffc1ff16e05b948e76a007c01803fdae91c00548e522
  | 0, 7 => 0x5b8d6e8001da3f00fd1ffffff03fc0bff81fe2900a4031f887
  | 0, 8 => 0xff83fe7f81fe3fe0b69fff897007c01d23800800000148fd23
  | 0, 9 => 0xffffffffff6df9c0ef1ffe7fea402907fc1ff3fe0ff9ff0094
  | 0, 10 => 0x73b9deb9c0ef1ceff7bffffff807e01fffc12dffffff
  | 0, 11 => 0xffffff803e00c62310bf8e7eaff73fd7ff96dbffcffdff07fc
  | 0, 12 => 0x1247f80243f1c104001801
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 100 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 100 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 100 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 100 then wireAt i else 0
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
  | 4 => 1
  | 5 => 98
  | 6 => 138
  | 7 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x90dcdf6f
  | 5, 0 => 0x85c5f5b484e5d0f281a203fb80dbd25b7731055c6f17bb796ecbae436e8221c56e5a87dc68a9946f68a4bde06738dc02670125ba64e49397623e14e260c3122b5034b3544c39eac54c170be74c1250dc4ba1a2d749a5ccad4602f55d44c40fa43b6008cb3a87fc2539d34ed939ce784a391de90e3858689d37bc70d835f56ada35ef636235ecb0c03545ed8c338b3e75338667e63281d0f831a80ded30c6c19f2f4c6a262f4793972a3a5d1529de22a228a5e313253c66e62061a4831fc687291c30686f1c2b91e01917d1cb164e919915597f9812b852010f350b180f0260ba0970e87a08f8d77207191dcc0658de2f05fbd01405a9e4d704289bb000d10d68
  | 5, 1 => 0xfd1d9841fc923919f1a24fe0efef908cec709d3ce9763762e778ff23e4c1ab10e23171bae20fa79ede864e29d3c0077ed2d3d01bd15eb9eccf831c9dcf7e460ec328cefdbfb7ce64b94e8442b0153d82ae877c75ad6dbb6caba36134a6f5d577a6812e0da3339caca07b4c549cc8eb90967b719a92949db791d90257917a95df9113e5438e9d8001
  | 6, 0 => 0x49ce25c849a5ccad48d48d6a46fc9e734446364143cbfcf342ab7d4b42ab3da93f6af7753f6479383f3aae6a3e7591563e70bac73dffed743dee5dfb3de9876c3d45a29b3cfbeaba3aa69dd83aa3cb873a9ef4f8380242eb37bc70d83793c208378eeb7936af15f8363a273634c550772e16c95f2d33982b2d2ec19c2c48778129dfe90325991dde249d610821c98ad1214ab403213b33881c69f4651c2d5a561c2883c71afd6b9b19c45e5416d7f0e014ecd21f104786800fb6f6d10f63a6900f0260ba0e310d2b0d6ebd470c807d5d0bbb60490b342cee0a625f7c0911589f090c821008d0a1a707e99a7a07e169e406b7b4f004d990fb0387678202ba013b
  | 6, 1 => 0xd0b1d339cf831c9dcf7e460ecdef792acdeaa29bcc7c29d1c3c051f7be255e50bc640ccdbc5f363eb960281ab94e8442b3e83135b1857134b0704c6fa967b509a5a38837a3f04d9fa0b47c79a01be792a01711039cc8eb909b35481d9374a8b292cc13e391d902579113e5438feb42498a001e7389a9dbc087dd5a2f81729c497f95e64c7eb9f2877d6da2187a230fa4795292f6771306257407ca1a730a829271f4eae16dc3019c6daaec266d61b6856cb2dc486718184266b03055641c84cb61acb0385f90f1ee5d06a59a5bf39d3a5b25c0045af908cd58f63c6558f1d00356fd873c541ee3ac53f5649553f08e0653de03915366037950fd74fb4a002b7b
  | 6, 2 => 0xec709d3cec490353e9732949e4f7b1d9df9b2bafdc502ae6d929f383d6dc53aed6572792d2dbdfc6
  | 7, 0 => 0xdf9b2bafbc640ccdbc5f363e89a9dbc07a230fa4771306256cb2dc4843cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20e1024010202102c4102401010210106100061020a1020a101000010a1000e100c8101c410106101c01020e1010210085101c010100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x280f183dc44a5ac58c0a18d2838000300a418801
  | 5, 1 => 0xd2bb0eaf7d267b2c0f32529b58f579e931a412
  | 5, 2 => 0x48003181761809100106011490b000700690016b
  | 5, 3 => 0x69
  | 6, 0 => 0x1d816582c94d542ad9e000000781631802e2856c
  | 6, 1 => 0x5800b02cc5d40f780006a6d182c11800009460e
  | 6, 2 => 0xb000bb2d6b5ad655800068000b596b5800005816
  | 6, 3 => 0xb0000010c0000c048016358149800000176b0003
  | 6, 4 => 0x482d601060
  | 7, 0 => 0xb00005ad60
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 123 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 123 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 132 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 132 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 9 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 9 := S_59.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 32), (2, 34), (4, 12), (4, 36), (6, 14), (6, 38), (8, 12), (10, 14), (10, 26), (10, 42), (28, 12), (44, 12), (18, 26), (18, 50), (22, 30), (22, 54), (24, 26), (28, 30), (40, 32), (48, 32), (44, 36), (52, 36), (40, 42), (44, 46), (48, 50), (52, 54), (56, 58), (60, 62)]
def r1sG : List Nat := [0, 2, 4, 4, 6, 6, 8, 10, 10, 10, 28, 44, 18, 18, 22, 22, 24, 28, 40, 48, 44, 52, 40, 44, 48, 52, 56, 60]
def r2sG : List Nat := [32, 34, 12, 36, 14, 38, 12, 14, 26, 42, 12, 12, 26, 50, 30, 54, 26, 30, 32, 32, 36, 36, 42, 46, 50, 54, 58, 62]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [66229404442656]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 5 => 6
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff015bc5eb4356ebc9075f87c6330426439e009f35f97a18
  | 6, 0 => 0xf15cd53eb88e7d9fb0c2758f616ad6cd1a3d9d91
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a0000000015555555402a802a802a802ad555555500000000aaaa0000aaaa0001540154015401540282aa82aa82aa82ac444444444444444
  | 0, 1 => 0xaaaaaaaaaa00aa015555555541414142a802a80280028000000000005050505
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xa43055432905432085370565431055432105
  | 6, 0, 0 => 0xa432050327065b43270643270560437055
  | 7, 0, 0 => 0x432705
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xab2cc3c003f7ff328f03fffc0800f2bf400cd70fc0bbafc3f000f3b2
  | 0, 1 => 0xfff0fc0ffecc3ccd60c0000133c3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xab2ccfc0035dd433ca02bffca22bf03f100cc35fd4bbeecfffc3f3b2
  | 0, 1 => 0xfffffffffeeeffcc24ed40011100
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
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
  | 5 => 20
  | 6 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf4275665f424b3c6b6cffbabb563c73fadd811b0ac1fffb2a90d1b349d523bd39c6f473893787a54915cd8778a42ac83833f375f6a97b2015520dbb94a70dfc031c95a621712e7310f8731a20c99170a
  | 6, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754e96adfead1229a47c872f5e8b9f5ec8ea92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd8159b5297d2307bf5f32b75e4a8681084a759e843ee011902957f7c720b8053b1a38d81412ad22850c99170a096e60aa02274ca801faf53b01e2ab1b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1000000610200003c1102c51010e1000e1020e1010a1010610000002
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xba135958628076543210
  | 6, 0 => 0xa00ab0aa8b00bbba0b008aa0ba0a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 2 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 6 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 32), (1, 33), (2, 34), (4, 12), (4, 36), (5, 13), (5, 37), (6, 14), (6, 38), (7, 15), (8, 12), (9, 13), (10, 14), (10, 26), (10, 42), (11, 15), (11, 27), (28, 12), (44, 12), (29, 13), (45, 13), (18, 26), (18, 50), (19, 27), (22, 30), (22, 54), (23, 31), (24, 26), (25, 27), (28, 30), (29, 31), (40, 32), (48, 32), (35, 33), (41, 33), (49, 33), (35, 34), (44, 36), (52, 36), (39, 37), (45, 37), (53, 37), (39, 38), (39, 47), (40, 42), (43, 42), (43, 47), (43, 59), (44, 46), (45, 47), (48, 50), (51, 50), (51, 59), (52, 54), (55, 54), (55, 63), (56, 58), (57, 59), (60, 62), (61, 63)]
def r1sG : List Nat := [0, 1, 2, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 10, 10, 11, 11, 28, 44, 29, 45, 18, 18, 19, 22, 22, 23, 24, 25, 28, 29, 40, 48, 35, 41, 49, 35, 44, 52, 39, 45, 53, 39, 39, 40, 43, 43, 43, 44, 45, 48, 51, 51, 52, 55, 55, 56, 57, 60, 61]
def r2sG : List Nat := [32, 33, 34, 12, 36, 13, 37, 14, 38, 15, 12, 13, 14, 26, 42, 15, 27, 12, 12, 13, 13, 26, 50, 27, 30, 54, 31, 26, 27, 30, 31, 32, 32, 33, 33, 33, 34, 36, 36, 37, 37, 37, 38, 47, 42, 42, 47, 59, 46, 47, 50, 50, 59, 54, 54, 63, 58, 59, 62, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [60710287581216]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 23
  | 6 => 323
  | 7 => 441
  | 8 => 155
  | 9 => 18
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf6fa0d0fe4bdc16be3683fb2d9ca2124cff43bf6c3bdee61c262c991bbfec185bbf1f845ba184285abe9b9bf9532af4a8ef611026eb321426ca21f0035dcce792baf86b41dadc2371c4c88b91839e635109b5fc707ede7d106bd1e51
  | 6, 0 => 0x3a5c3ff73a3c85f8381aa4aa379a7acf379525d7377c4b0136df71663643f4b236223eb232dbf56032a284ca31f52a0930f1e9653034456c3007566a2fa7f1e52e3ad9292cf2bbbd2b533c942b436f4a2ad870cc2a30e72229bafdef2901464328d3b4d428bace1a28003a5427cd3602268e9990248d6b56242c1f3020d0304020a75a51209fa9bc208b3b461ff2102c1f2e08f81b9b9bdc1a29af2119af9bb419504bf5189c2528172a84641698fe33164836b1154a6cbc14d1e6ea1495b98d140a689f12faf3b4123931b21060ff8e0fa8b30d0f21e3bf0c06e40b0bee38290b000d2f0a058a50085d7afa0756736a04ab5bb5044c50f7015b005a00cc3594
  | 6, 1 => 0x689526596740d20166324421662eca8e65f0242d65b25ae864e1e03364cf33c9645624306401bcf262bcac5261ed9e3761da81d361cdb8935fa1b2065f00d60a5e2b45fa5dec9f995bfe385e5bd662ec5b79b1325b6750885b45a6f85b2987ed5a1567d955970e1f550ff9ab54b9ed8b548e238c51c4484d50d08d404f66faa14f4e42f44e1829544d0c75174c2717ee4b8c9fbe4b74f8a94b748be24b1441af4a4de9fd4a4246a049dd534b468652ba456b3530455e1175448e9c8344727d78436e40de42f27567429fdbda4274edd641c8fd723fc7ea8e3fbcc4993f98aa6b3ed07acf3e6d92c83dd719173bd7e49a3bd2c6a83bbf824e3b1ea6523af3b84e
  | 6, 2 => 0x9419aea493fd8f9992ddc5cc924822c4923349c591c8bf839127c71f8fe38d8a8fc68da18f98b5978e4705ed8de53b038de0fb728d622b388c0ca97f8bd8e9ee8b369f248989ed488815c638880fbe7587997d8385cf06d3858313cc854eac18829be8a78251adda81beea3e8157ede581544802805c0b0b7f6b119d7eab6fa67e7a12177d11b6d27aa459717a8bf72579eb1b2979407f3178a3aa1d770e588876a7eb127690dad175e0048b75b1263a72887291727ec2cc706869f56f17fc5e6e70cfc76dc27aa56daed7776dada1a66d8f5b266d50b4c56d3f05ed6ceb2ef56c62582e6c59a8c46c4e18946bb4edee6afa513a6ae0a8856a0d4c9968db5e16
  | 6, 3 => 0xc4923249c2c7ab7fc2600d0bc10ee1edbfa11cd6bf47170abf287fe2be15a683bd4d8cc6bd2d5801bd2750a1bc4c1ab8bbe99ff6bacc42f9bac0d441ba346190b978b6d5b93fc994b8a03c6cb7c96a62b75e6be4b724fb4eb543025ab48de601b341ef76b312af53b1aca52fb092519eae085c90add644dfad40f3b4ad3d449ead2d5569a9d8fc9da9c359c0a99c439aa8ae95b4a655fa48a63e9e1aa529d0d5a5222040a462b0b4a3cc9e87a20111cea1975ef19f9e76dc9efccac39e66d40c9e3212389de49d719da33b759d13f6189d07c9359c3b77659bbda4999b1b74b79af59aba9a6688a69a36ce5999d8861599545d6e980b52779807703e979c3a2b
  | 6, 4 => 0xfa1ae605f9c50105f78f88def56909c3f4e65599f40f8089f40bd775f2385600f2033e58f167db4bf0dc1f48ef2c32a8ee05fc0dede9dd02edc7421bed1a65d3ec0852e1ebc34885ea80acdbea0adfb9e9ee5943e9ed97c2e95a0973e7cba210e412afd5e3834c8ee22d262ae1d334e5e06533dddfd3adacdfc81d7cdcfae02bdc008c2ed9afbb96d8752833d6d9003bd6d3e515d5c944b6d59e56b2d567a31fd55303c4d1dbd377d12f78e9d114979bd0ffbe9cd0df5a23cff43bf6cf89d86acf117426ced57ba7ced06081cec39741ce6ab9d2ce48d835cc7028e0c9111307c8457d66c836279bc7a4a16ac790e67bc6f2155ec689107ac650e25ec5c87976
  | 6, 5 => 0xfe6d91adfb8fcb20fb6c680d
  | 7, 0 => 0x22f2c6a322b0f35f2118d8ca20b7498620a75a5120814bc4202b40b21fd610481facd7a31f4a28031eff32671ec106fc1e4be8b81df400891de210981dda8a961cb3562419bfab7f196939d2194d1ac718e03e2118917f941867aefa17f8d4a717e17fa417cd36ca17b900e117b522ee17919cb61746a36f1635ced615e3d4b9157b16b6154ef37814a63cdc135a76ff10c9a576108dfb000fcf05c80fb57c4d0e82fdc10e41de8b0de050250d4b6ee40cce62560c5be1980c1b94cd0b4a5c000b1e92010a9cd305095e84ee089bc02107cb81340756736a0700674a06a471e505deb16905b329cf05aa94bf057f58270330158a02a36d9d01a4b0240188bf72
  | 7, 1 => 0x47edb25c478a6e5d4702e8f44697f60b4555d85f448e9c83447e12ba4479c38444637b7c441fad5c43fb9b2c43f8662a43f299ad43b3b117436e40de4366279842e48510429d17f442134c4341eec1fc407124fb3fea2dc83f7552453f64b0643e209aba3e1c72803d10b9f73bb02c833b1ea6523a99cd023a8e316439cae74639bb472c3947e50c393c29eb38de45a83889bf72386da06737dc1a36374100aa36509cd1363e5dbd35bf0488352d7e5733a2254732a284ca328aacd030c08bd6309c69a12f3d7c162e5969022da3a6b82caaf0f52a71ab6e29bfe79b292ec3ba292d555f27fe120a26aab89b2565128124fd1f6c241fc99b23fdfadc23e1233a
  | 7, 2 => 0x6e41a8da6e09f0ed6d074e006b1e54766affe7c36ac103f169c1222869548d2468832f4967f8cf396742a7d36722c01366ae51336699c4626594f47a658869356558c71d6326e6f962d8cb5d62b0a60761bd9d946088d7de5fae7b465f4dc09b5e917e035e7bfcba5cc01deb5be2bd595b45a6f85827cd665778d0be574a3c07573423d1565e118d56468bb9562ee55155ca8454558d393855172d92550243ad545cd27953f6003c53ddd8b0539837aa50e99bcb4f968dac4f961a4d4f700cec4f5a6fd74e5a8cf94e2e2ce84dd324e24d595cf34d19e5974d0e53624cad02654cacc4fc4c7d48184bfbeabe4b59e9114b3060ba4a5305234a4de9fd4a16d0d7
  | 7, 3 => 0x96f4423d95a7389d954c1bfa9476bea79419aea49400e2b0935015309270e190923924e7911fadd990d96db88f0596a88ef0bda98ead3fb68e6302838e46ca478e29d7d78da3b4098c120b3589fb74e689c23b9989bf6807891c2945880fbe7587997d8387846d87864345b384fb284784224d3683db04768394a9d4834bdbd48342e145824c8c68816d22cc80c3c81d809d3ff57f714abf7d7f8f387d197eef7a8096417a7ca15a79eb1b29796641d978c0438977f91bf4774c34fe771e1c417579e84873b111937293407a71e7969571d3a0287162bd457155f405700d359370065eca6fd038096f987e2f6f29ed786f1a97ad6eca46f16e9f0d0f6e89117c
  | 7, 4 => 0xbf06a4a6beee90cabe4929dbbd575833bd4686eebcf03cf9bcc92f26bc5e90babb9f5d81bb3a4e15b9aff4dbb8cc0d4fb8750d6ab645a547b556e661b4840d22b312af53b1fcd682b1e9f931b1498684b0c888bbb0c810ccb0bf5608ad4fc582acb62ed3abbb8f22ab94a992ab4af440ab387fada9b862a5a9208db7a89c906ba82101fba78974f5a73ab329a73369e3a683dfdba655fa48a5ef34eaa5bca11da5ae4bb6a47ecfbfa46bee4da3f6f2dea381a8eba20c5869a17ec228a028cb9c9e99c5e79e1c6a839e08b2919debb0569ca75a479c87a5cf9c34d3029c14133a9ba8ca2e9ab8455a995814129944d26b991ca95b98dcf24c98b0bfec97fcb4ff
  | 7, 5 => 0xe0600fa7def54073de90a8c9dd580b4fdd2587bbdd1f0805dce8df5adc515254dbfb4742dbf60804dbea424fdaa45531da0f077fd984ba31d8df48fdd7f5b952d77bc1dad73c146ed6827ea1d65e32c6d5a9ffeed5220327d4d44b3ed41890d1d3d3e2c2d361a346d343337ed2c7c583d2aba678d2829fc5d2559b66d23889ebd2098388d1c41535ced1b316ce5aae32cd9de1f5cc06253ecb76f68ecb71db68cb5012d4caa8f2f0c9d81675c9bbf76ac900893ec88bdcdec889fe93c85246a6c71fc81ac70a293ac5cde024c55adcc7c5477277c50fba8ac4f3c18dc47ed87dc31ce7fcc2a56e5cc29ee904c298d698c1a1f633c08a7c9fbfa11cd6bf7924a8
  | 7, 6 => 0xff52eed6fef61445fe6d91adfd5abb6efd03f230fbfba3a5fbf469bdfbc1bc8dfbbcb1d0fa11d0d1f964d1c6f9008fb6f8dbc959f6da13f8f68f2ba7f669d392f538ef26f488d54ef46a7c83f467878cf367d1f7f34cbd75f311073af30b8800f225748ef20e644df15d8e07f0faafcef0e80b01f0ccf46df07522b8ee2ae944ee1e5e59ee05fc0ded652011ed105b43ece046c1ecc427b6eb0d82a6e9840b59e96b5b5ee868b871e854581de6e4ee01e6c4b3e1e67d713fe66a462de58fee2be54da510e50cd6afe2c0314fe21911f7e19d28aae183f5d5e167d6cae0d65099e08152e8
  | 8, 0 => 0x6f36b6b86ee55b736e04382c668b0c2263e033f7608a602b5ce560465bfedc64563d6c9d53fb90b353ebb6ee526f455b509f8ca35062e4424cfebf194b8b4c2a49d837ae479295b946cd9c5046bd3866452bb7f643cfd022408d44063ff1a89f3eca17bc3c05e1c63bcc4b8e3a842e223a4a87f93889bf72386dc67535db239335895b04352b3a5933833edf31c32ec32f1583e82d7c3bfb2d6782ad2cc710002c8995d12c4612372b384c952900b4f726b609292563fe19248349f2241a19e722b3913a1d3ebfa81b9b06e3196939d218ed5c0817c0281514c25be70db6ae630c56f7340a6e472509213d8504be9b5d0499b2c1020fff7e01dd076b01c0cf2f
  | 8, 1 => 0xd0926277d03a22d3cf7791e2cad7f953caae28b9c9d81675c87c4895c82a4e78c7fd48dcc6ecb69bc638f60bc3101f35c2d474bfc2157f87c0d361dbc088584ac026c9e4c02126d4bf75efa6be620e8cbd90d5bfbd4946fdbcc844cbbb67b744bae239e0ba7a062eba11faf3b72db5ffb6e02c80b6b375dab3eb29e3b13c8e04ae08364cad1f9a1cac584a90aabb0592aa70fe3da7787976a4c9dd979df24a1a9bca851897941ecf9790a9e09492ddb292c42ceb9150519690761323902d5b0c8ea1b5b78c0b847c895dd9a188c8f8608899f1fd861b4d85861a5c8183490ab0801c3ae380067e947d57e2b57ad078527a98c0657a076bf2773a3b4c71e79695
  | 8, 2 => 0xff9fd6b2ff123350fd76da79f87f3071f79c521ef5fa2ad6f43dcd05ef2e9b0fedf6a642ed652011ece046c1eb5881baea982129e9877a69e8f3ed30e8a9e5dbe884d77ce72b167be183f5d5de2570bcdd3b2710db2c04c2dabcacbbd35f5289d2c7c583d271ba71d1c37e0e
  | 9, 0 => 0xf61649e1ee12c54deab44034c708d5a6c0a94172ba47a138b749d50ab40748eeb158ad0fa0e187957319db9a69742fbe62a89ff75d017f5146d957713e51fe3b3ba45360358f846f
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000ff00ff0000ff00ff3333333333333333ffff0000ffff00ffff00ff0000000000f0f0f0f0f0f0f0f0cccccccccc00cc00aaaaaaaaaaaaaaaa
  | 0, 1 => 0xccccccccffffffff88888888cccccccc00ff00ff00ff00ffffffffff00000000cc33cc33cc33cc33aabbaabbaabbaabbccccccccccccccccaaaaaaaaaa00aa00
  | 0, 2 => 0xccccccccccffccfff0f0f0f0f0fff0ff5555555555555555f0fff0fff0fff0ffff00ff00ff00ff00cccccccc33333333aaaaaaaabbbbbbbb88888888ffffffff
  | 0, 3 => 0xffff00ccffff00ccaaaaaaaaaaffaaffff55ff55ff00ff00f500f500f000f000aaaaaaaa0000000000000000fffffffff0f3f0f3f0f3f0f38888888888888888
  | 0, 4 => 0xcccccccc00000000bbbbbbbbaaaaaaaaaaaaaaaa00ff00ff88888888aaaaaaaa55555555444444445555555500000000ffffffffff00ff003333333333223322
  | 0, 5 => 0xaaaaaaaaffeeffeebbbbbbbb00000000bbbbbbbbbb00bb00aaaaaaaaeeeeeeeeaaaaaaaaffffffffffff0000ffff0055aa88aa88aa88aa88ffffffffcccccccc
  | 0, 6 => 0xaaaaaaaa88888888aaaaaaaabbffbbfff0fff0fff0f0f0f000000000ff00ff00aa88aa88ffccffcc33333333330033005555555500550055bbbbbbbbbbbbbbbb
  | 0, 7 => 0xcccccccc0000000000ff00ff555555555500550088aa88aa88888888f3f3f3f3f0f0f0f033333333000000004444444444444444f0f1f0f1f0f1f0f1
  | 0, 8 => 0x88888888bbbbbbbbffffffffffccffccbbbbbbbbbbaabbaa0000000033333333bbaabbaabbaabbaaf5f5f5f5f0f0f0f08888888888ff88fff0f0f0f0f0f5f0f5
  | 0, 9 => 0xcccccccccc88cc8888888888cc88cc88ffaaffaaffaaffaaaa00aa00ff00ff00ff00ff00ffffffffffffffffcc00cc00aaaaaaaaffaaffaaffffffff33003300
  | 0, 10 => 0xaaaaaaaaff00ff000f030f030f030f03f0fff0fff0fcf0fc0f000f000f0f0f0f0033003300330033ffccffccffccffcccc00cc00cc00cc003333333333ff33ff
  | 0, 11 => 0x4455445544554455f0fcf0fcf0fcf0fcaaaaaaaaaa88aa88ffff0000ffff0033bbaabbaa00000000fffff0f0fffff0ff88008800ff00ff0088888888ff88ff88
  | 0, 12 => 0xaabbaabbbbbbbbbbaabbaabbaaffaafff0f5f0f5f0f5f0f5f0fff0fff0faf0faf0f3f0f3f0fff0ff88888888880088000c0c0c0c0f0f0f0f00000000ffaaffaa
  | 0, 13 => 0x88bb88bb88bb88bb5544554444444444ccccccccccddccddffccffcc000000004444444455555555aaaaaaaaaabbaabbaaaaaaaa33333333ff00ff00cc00cc00
  | 0, 14 => 0x44444444ffffffff8888888888aa88aaf0f0f0f0f0f3f0f3aabbaabb0033003355445544554455440a0a0a0a0f0f0f0ff300f300f000f0005555555555445544
  | 0, 15 => 0x55005500550055ffffffffaaaaaaaa00cc00cc00cc00ccffeeffeeeeeeeeeeddddddddccccccccffccffccccccccccff33ff33ff00ff003300330033003300
  | 1, 0 => 0xffaaffaa00000000ff00ff00aa00aa00eeeeeeeeeeeeeeee00ff00ff00cc00ccaa88aa888888888800ff00ff00000000ffffffffffaaffaaffffffffffeeffee
  | 1, 1 => 0xffccffcc0000000011111111ccffccffccccccccff00ff00ffccffccff00ff00ff33ff330000000055555555000000000033003300ff00ff00aa00aa
  | 1, 2 => 0x33003300ff00ff0000000033ff33ffffffffff00550055ffffffff00cc00ccccddccddccddccddffaaffaacc88cc88ffaaffaaaaaaaaaaffeeffeecccccccc
  | 1, 3 => 0xccccccccffccffccffffffffeeeeeeeeffeeffeeffeeffeeffffffff00330033ffccffccff00ff000000000000550055cc00cc00ff00ff00aaffaaffaaaaaaaa
  | 1, 4 => 0x110011001100110033003333333333cc00cc00cccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x7020b001a50c07190b00507060209185070602170050706160900507060209155070212000d5071302011050713140910507130212115070210050d507020f0e0d50c07020b0a5070602090850706020005504030201005
  | 5, 0, 1 => 0x70602091e504060209005070602010050c071d1c095070209100d5070602091b5071409100d5
  | 6, 0, 0 => 0xc070226050d60c070602090060c2a1302090060c070209230d60c0713190929628071427000d607130226051a60c071302092560c071415050d6070209240d1a607130209231a60c070209220d621070602090060c071302002061f130209001a60c07130211056
  | 6, 0, 1 => 0xc071302003260c040209000d60c0713021832621070302150560c070201180d607130209311a6070230050d1a60c071302092f60c0713160915604130209001a607130201181a60c071302012b60c0702092e0d60c0713022d0560c0702092c0d6280702092b0d6
  | 6, 0, 2 => 0x7131400051a60c071314093960c071338090060c07131409376071302091e1a60c0713021b3260c07130209366073509000d1a60c0702011b0d60c070209100d62104030209006071302091034621070302011860c07020a050d60c07130209336071302011b1a6
  | 6, 0, 3 => 0xc071409300d621070302091e607020f000d3f607030209153e607130209111a6000c07020b00528071302091060c071316170060c071418050d60c0702091e0d60c071302093d60c0702093c0d60c073b09000d621070302011b60c071302171560713022b053a6
  | 6, 0, 4 => 0x71302091050c071342220560713022b054460713021200446071409150d1a60c07141b050d607130243051a60c070209110d60c071d13420960c0713020941607031609003e60713020f2b0560c071340090060c071319000560c0713022b0560c07130212006
  | 6, 0, 5 => 0x21070302093060c071316091b607130222051a607022b050d1a6070209390d1a60c07131c092260702090e0d1a621070302180560c071302090a60c07130209476070209370d1a6071302271144646070302010060c071302453260c071316090060c07131609186
  | 6, 0, 6 => 0x7130200501a60713024f001a60713022e051a60c071302013d6071302094e1a6074d02094c1a60c071302170060c07130217186074b020005346071609000d1a60c070222050d6210703021b05607030217003e64a071302092b60c0713024905648071302003a6
  | 6, 0, 7 => 0x7130209581a60c071302095760c070900560d60c070200500d60c07024f000d60c071335000560c071355090060c071302171b6071314092b1a60c07022e050d607030209183e60c070900540d607025100531a60c071951005360c075219510060c075202512b6
  | 6, 0, 8 => 0x7130210051a60c071316010060c5c13020900607130201081a62107030200506210703024f0060c07131409226071409180d1a6070302091b3e60c0714092b0d6070217000d1a60c0713025b0560c5a041309006071302091059607060209003e60c04130209156
  | 6, 0, 9 => 0xc07131415056210703020108607020f092b0d60c071909000d60c0702092b0d60c073509150d60c0713025f0560c0713020832607133b00051a60714091b0d1a6075e09000d1a60c070201080d607131909001a60c071302303260c0702095d0d60c04131609006
  | 6, 0, 10 => 0x7130209100d6070227000d4460c071430050d628071302092b607130209491a60c041302170060c070209240d607130211051a6280713142700607130209224460c074209220d60c071309006160c071316091e60c0713023d056071302092b6060c073b00050d6
  | 6, 0, 11 => 0xc041302090060c041302091860c076409000d60c0713160005607130208051a60c0713630900600071302100552807134209226000713020f0e507130201621a60c0713020945621071302091061f0209000d1a604030209003e607030201003e6070209220d1a6
  | 6, 0, 12 => 0x71302092f1a60c071302096760c041302091b6070215050d1a62107030230056070209290d1a60c07130209666071302012b1a60c071316090860c071365000560c070208050d60713020f512b60702092c0d1a60c071302171e60c0713020a0560c070201620d6
  | 6, 0, 13 => 0xc070200320d60c0713026b0560c071302096a60c0713141805607130209331a60c071302091e60c0713020969607130200321a6040209000d1a60c073509180d6070201000d1a628070209220d62107030208056070302091e3e621070302016262107680227006
  | 6, 0, 14 => 0xc071409390d607030209083e60c0752020b0060c071409370d60702091e0d1a6071302093d1a607131409151a621070302003260c0713141b0560c071302091160c0713021708607030200053e60c0735091b0d60c0713140930646076c0251006070209100d1a6
  | 6, 0, 15 => 0x7521302091060c071319091560c07133b260560c071302097060713022b051a60c071302096f60c0702093d0d60c0702510a5360c041302010060c071302096e646076802270060c0713026d0060c075202510a60c07020b00536071400050d1a60007060209005
  | 6, 1, 0 => 0xc0713000561607130209731a6071302090a1a60c071319090a621070302093960c07130922726070209300d1a607131609001a60c071900050d6070218050d1a60c07022b050d60c071302092d60c0702090e0d621070302093d60c070209260d60c07137100056
  | 6, 1, 1 => 0xc07130245056280713022711621070316090060c070209730d60c0702090a0d6280713022b05628071302120060c0713090054607130249051a607021b050d1a607136509001a60c071609000d6070209080d1a60c041302091e600070209100d50c071302011e6
  | 6, 1, 2 => 0x7130201151a607130209571a60c04130209086071314091b1a60c071302100560c0713750900607135e09001a60c070217000d60c07130209586075202512b1a600071302120050c0413020005607131409181a60c071314092b607130217001a60c07130209746
  | 6, 1, 3 => 0xc077902007860c071409220d60c071319091b60c07130215326071302092b4460c0713021e0560c070201150d60c073500050d607130209431a60c075509000d60714092b0d1a621070302170060c071319090060c071319091860c071302770560c07130217766
  | 6, 1, 4 => 0x702092b0d1a60c071314300562107030201156
  | 7, 0, 0 => 0xc07130217003e707130209150d1a7000c1f0209000d60c0713021b050d77e07130200051a7000c070209220d60021070302091b60c0713021709007210c0713020930707130209007d1a70c077c1302090070c0713027b092270c07130209300d7280713680227007210c071302180570c077a130209157
  | 7, 0, 1 => 0x2807130209226210c070209150d70c07130302180570c07130209114470c0713020f000570007130215051a67e0c070200050d70007130209291a60c0713020929537074b130200051a7074d130200051a72107130209151a700071302092c1a600074b0209003460c07130200057f7210c0713021b057
  | 7, 0, 2 => 0x28070227000d60c07130200053270c07130209003e70c07130209183e70c0713030209307000c070215050d60c0713022b051a7000c07133509006800c071302090070c07130209391a7000c070209290d60c071302090e1a70c07130200054470007130201001a60c0713022b000570c074d0200050d7
  | 7, 0, 3 => 0xc071302091b3e70c07130209153470c070200050d1a70007130209101a6000c07130200326460c0713020005707130200051a3470c07140927000d707130209004c1a7000c070201000d60c071302092b4c70c074d1365090070c071303021b0570c07526c0251007810c0713024f007071302092b0e1a7
  | 7, 0, 4 => 0xc074b0209003e72807130200051a7210c071302095d70c0702091b0d8270c077a130209187070209000d1a3e70c0713680200057460c071302090870c070209000d8477e0c071314090070021070302010060c071302090a0070c077a130209837210c071302005070c070209180d827210c0713024f007
  | 7, 0, 5 => 0xc07138602000570c07131409001a70c07148509000d70c076c0209000d72107130209001a72107130209181a7210c071302092b7280c070200050d70c077a1302091b7000c071400050d607130209180d1a70c071302092b0d7210c07130201087000c071302093d68107130209001a7000c07131409156
  | 7, 0, 6 => 0x7130209007f1a70c07130201003e721071302091b1a7812107030209007210c070209180d70007130209301a60c07133b00053a7071302091b0d1a78107871302090070c07130285092b77e07130209004470007130218051a6000c0713022b0560c0713020005537810c070209000d7000c07130209266
  | 7, 0, 7 => 0xc070209300d60c070209000d88728076c1302090077e070209000d1a7000713021b051a6000c071316090060c07130209512b70007130209081a6460c07520251007210787130209007074d1302092b1a70752130209151a70c04130209003e7000c070218050d60000071302091050c070209003a0d7
  | 7, 0, 8 => 0x70209150d1a607130209001a4472107030285090070c0713020918347000c07021b050d6460c071302095d7074b0209000d1a7000c07136509006074d0209000d1a7000c070209080d60c07520209150d70c0713020900897002107030200056000c07130209736000c071302090a6210c0702091b0d7
  | 7, 0, 9 => 0xc0702092b0d1a70c070209000d447071302092b1a3470c071302091e3e70c0713022700447210c071302016270c07131409000570c0702092b000d70c0713020900607480c07130200057002107030209086210c071302300570c07130230050d70c07130200058a70c07020f09000d7280c07131409007
  | 7, 0, 10 => 0x28071302092b1a728071302092b0070007030209003e60713020949001a72107130201001a70713680209001a70007520251001a6460c070209000d7071302092b1a3f70c0752025100537287e070209000d7000c07131409186000c07130217006210c071302080570c071302091b3474607130209001a7
  | 7, 0, 11 => 0x280c0713020922728070209000d1a700071409000d1a6210c07130200327071302092b051a7078c130209001a7210c070201000d70c07130215051a70c078b1302090070c0713680227007070209000d1a3f70c07130200053e74621070302090070c07130302300570c071302092c1a7000c071314091b6
  | 7, 0, 12 => 0x280c070227000d707020900050d1a70c079013020900700071302092b1a60c070200050d8270713020900531a70c07131909005370c07130201001a70c07130209008f70c07130209083e70c07130209008e70c07521319090070752130209181a70c0713020f510070c07028d09000d70c07521302092b7
  | 7, 0, 13 => 0xc07911302000570c07130209390d70c071302091e0070c075202091b0d70c07130209370d7210c070302010070007130209241a6210c071302093d70c077a13020005700070209180d1a6000c0702092b0d60c070209000d53707521302091b1a70c0713020f00447280c071302092370c07520209180d7
  | 7, 0, 14 => 0xc07130209110070007130230051a60c0792130209007460c07680209007000c071302092e60c074b13020005707130200053a1a70028071302092b60007130209491a6000c071302260562107130200051a7210c07130209397000702091b0d1a6000c0713020923607130200050d1a7210c07130209377
  | 7, 0, 15 => 0x210c070209080d7000c070230050d60713020f00051a70c07130218051a7000c04130209006950c071302090070c0713140927007940c070209000d7070209000d7d1a70c070200053a0d70752130209291a7210c071316090072107130209081a70c07130293090070c070209000d8a7210c070200050d7
  | 7, 1, 0 => 0xc07130209154470c0713021b051a721076c13020900707130209001a3e70c07130209008472807130209008a7000c0713020910607130200051a4470c07130200053470713022b00051a70c071302092b0e70713030200051a70c07130209374470c07520209290d70c07130209301a70c0713030209397
  | 7, 1, 1 => 0xc070209150d1a7460c071302091570c071302090096707130209151a347280c07130209117000c071302091e60c070209000d3e7210c071302170070713020900781a7000c073509000d6000c07133b09006210c07030200057071302092b4c1a7460c071302093770c07136509007f70c0787130200057
  | 7, 1, 2 => 0xc07130209116210c0713020115707020927000d1a7077a130209001a72807130209371a70c07136802091570c071d1302092272107030209003e70c07131485090070c0713020900977000713020f003f60c07136802093774a07130209001a7000c071314000560c0779130209007070209000d821a7
  | 7, 1, 3 => 0x7130209391a600071302090e1a6280c070209150d70007130209371a6000c071409150d60752130200051a746076c13020900721071302092b1a70c07030209003e7000c07130243056071302092b0d1a7280c070209370d70c07520251001a72807130209151a70c07020998000d77e0c071409000d7
  | 7, 1, 4 => 0xc070200050d537000c070209390d60c071409000d1a7000c070209370d6210c0713020922721070209000d1a70c07520200050d70c07130209009a70c071302003a7870713020901001a707130285092b1a70c07130209220d70c07130209155370713020999001a7000713022b051a60c074d1302092b7
  | 7, 1, 5 => 0x2107030209010070c071302092b3479c0c07130209007079b130209001a70c071302090a5370c07130209003270c07521302097370c07521302090a707028509000d1a70c07020901000d70c07130209004470c071302091844707130209512b1a70c074b0209000d7000c0713022205600070200050d1a6
  | 7, 1, 6 => 0xc0713022e056810c07130201007210c071302150570c079b0209000d7210c07130209297079d130209001a70c07130226053a707020f09000d1a70c07130215050d70c071302091b4470c070209180d1a7460c07130209007460c071302091870c073509000d82707130209181a347002107030209156
  | 7, 1, 7 => 0xc07130209491a70c07870209000d7210c04130209007000c070251005360c079d0209000d7210c071302011870c0702091b0d1a7460c071302091b7071302091b1a347280c071409000d70c07136802091872128071302270070c071302092b3f70702092b000d1a707130209001a6072807130227000d7
  | 7, 1, 8 => 0xc071409180d607130209a0001a70713029f09001a7210c071302011b70c071302092b0570c07130230051a70c07136802091b70c07130200058279e07130209001a70c070209000d3f70c0713028d090070c07140900050d72807130209001a72807130209181a7280c071302092b70007131409001a6
  | 7, 1, 9 => 0xc0714091b0d6000c075e09000d60c0713020900a17212807030209007210c071302091e72807130227004470c07130209153e7000713020f092b6000c07131909006000c071302092b69e0c070209000d70c07130209005370c071302091853728071302091b1a70c0713030215057280c070209180d7
  | 7, 1, 10 => 0xc076c1302000574628071302270070c0713020900a270c070209150d8270c07791302000572107030209000570c071302091b537000c0713420922607130209001a8f7460c071302092970c07131609003e70713020005781a70713020f51001a7280c0702091b0d707521302092b1a7000c07133b00056
  | 7, 1, 11 => 0x7130209221a60c07130218050d7000702092b0d1a6002107030209186000713022700446460c071302010070c0752130209227810c0713020005707520209000d1a7
  | 8, 0, 0 => 0xc079d4d13020900846210c07130209008000c07130209151a7000c07130209003e70c074d130209001a80c071303028509008000c0713030200057000c070209000d7d7000c075213020929700210c0713020908700000c07130230056210c0713028509008000c07130200053a70c0713028509000d8000c07130209008a700210c07130200057
  | 8, 0, 1 => 0xc0791130209007210c07521302090080c07130209001a3f800280c07130209157280c074d1302090080c07526c130209008000c07020927000d7000c077a1302090079e7e0c0713020900800280c071302093770c07130209001a348287e0c07130209008004a0c07130209007000713020927001a70c074d87130209008000c070209000d827
  | 8, 0, 2 => 0xc079b130209007000713020f09001a7000c07028509000d7000c07130209181a7000713020951001a700000c070200050d600210c070209000d70c0713020900051a8000713028509001a7000c074b130209007000007130200051a600000c07130209396280c07130209001a8002107130209001a7000c07521302000570007130209000d1a7
  | 8, 0, 3 => 0x752130209001a7000c07130200057870c07521302090053800280c071302091b7210c07130209003e8009e0c0713020900700280c0713020918700000c0713140900600210c070302090079e280c07130209008460c0752130209008000c0787130209007000c079d130209007000c071302091b1a700071302092b001a7000713030209001a7
  | 8, 0, 4 => 0xc07130209000d1a800000c07130215056000c074d13020005700210c07130209157210c0713020901008210c074d130209008000c07130209150d7007e0c07130200057810c074d130209008217e0c071302090087e0c07130209000d800000c071302092260000070209000d1a6817e0c07130209008000c07520209000d70000071302092b1a6
  | 8, 0, 5 => 0x810c07130209007210c0713020900058000c076c13020900700280c071302000570c0713020900050d821280c07130209008280c07130209000d80c0713020951001a8000c0713030209157000c07130209008270c0713028509001a8000c07130200051a700000c07130201006210c07130209001a80c074d130209007f800002807130227006
  | 8, 0, 6 => 0x74d130209001a70c071303020900058000c0752130209157000c07130209007f700210c071302091b7280c07130209004480c07524d13020900800000c07130209306000c071302091b0d7280c0713030209008007e07130209001a700000c07130218056000c07130209003a77e0c075213020900800210c07130209187000c07130209180d7
  | 8, 0, 7 => 0xc07130302091b700287e07130209007280c071368020900800000c070209150d6000c071302092b1a7000c0713020900447000c071302092b007000c074d0209000d70c0752130209001a8000c071303020918746280c07130209008000c0713020f09007000007130209151a6007e0c070209000d700000c0713021b05600074b130209001a7
  | 8, 0, 8 => 0x210c0713020927008000c075213020918700280c070209000d700280c071302270070c0713020927000d800000c071409000d6000713020900051a7002807130209001a7280c075213020900800210c0713020100700000c075202510060007130209001a3f7000c070209000d1a700460c071302090070007130209001a3470c079d52130209008
  | 8, 0, 9 => 0xc0702091b0d6000c07130200050d70000210703020900681210c071302090080000071302091b1a600000c070209180d6000c07521302091b7000c07020900050d7000007130209181a600000c071302092b6000c0713020900537
  | 9, 0, 0 => 0xc07521302090070c07130302090070c07130209510070c0713028509007000c07130200056210c071302090070c07130209000d70c0713020927007000c071302091b6000c071302091860c0713020900057280c071302090070c07130209001a7000c071302091560c074d1302090077e0c07130209007
  | 9, 0, 1 => 0xc070209000d60007130209001a6
  | 10, 0, 0 => 0xc07130209006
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
  | 0, 0 => 0xffc02497fea0000f03f12487f403fff27136df81e0c7bffc02497fea03fff03f12480140000ce30fe0671e03f80d8ec920001f000adaef9e54998a62
  | 0, 1 => 0xd8ec927febffff0d8ec9207e1f3840fc0edb07e003fffffffff80140000024e2490001f07bafeefdf54998a7b0d8ec9207e1f384adaef9e50198800
  | 0, 2 => 0xd8ec9207e1f3ffce30fe067fe03ff5251061ab66759dcff0ffb67fe03fff03f124f81ffc000d8ec92780a0c7badaef9e7c9b8e7b0d8ec927febffff
  | 0, 3 => 0xffc0edb7fea0384adaef9e57f98bfff27f165f81ffc00d031120e01e0000adaef9e0010000000000007febffffce70fe9671e03fb0d8ec9204818200
  | 0, 4 => 0xd8ec9200000000fffffffd49d8a62adaef9e07f003ff0d8ec9254898a62525106183647184525106180040000ffffffff81ffc00f27136df81e0c62
  | 0, 5 => 0xadaef9e7ffbffe6fffffff80140000ffffffff81f8c00adaef9e57f9fbe6adaef9e7ffbffffffc02497fea019dadaed9654998a00fffffff87f5f384
  | 0, 6 => 0xadaef9e04918200adaef9e7ffb8fffcff0ffb671e03f80000000780bfc00adaed967ffbff84f27136df81e0c0052510618364019dffffffffc9f8e7b
  | 0, 7 => 0x7e1f384000000007e003ff5251061a80674000d8ee9a04818200fe71fede71e03f8f27136d80140000000000003607184ce70fe1671e03f9
  | 0, 8 => 0xd8ec927c8b8e7bfffffffffffff84ffffffffc9f8e620000000780a0c7bfdbffbefc9f8e62de71fe1e71e03f80d8ec9207e183ffce30fe0677e03fd
  | 0, 9 => 0xd8ec920481f2000d8ec920481f200fdbffbefc9ffe62a02e104781bfc00f03f124fffffffffffffff8015f000adaef9e7c9bfe62ffffffff81e0c00
  | 0, 10 => 0xadaef9e781bfc00304f00d9801fc03cff0ffb67fe03fc300f00498e1fc0702402490000007bfdbfdb6ffffff84000e0000001f000f27136dfffe0fff
  | 0, 11 => 0x2400410360719dcfb0ff267fe03fcadaef9e54998a00ffc02497fea007bfdbffbe80140000fff0fe97ffe03ff000e000780bfc000d8ec927c8bfe00
  | 0, 12 => 0xafeefdf7c9b8e7bafeefdf57f98bffce70fe1677e03fdcff0ffb679e03face70fe967fe03ff0d8ec9200018000018e01218e1fc0700000007c8bfe62
  | 0, 13 => 0xfceedb0481827b5011020836471840d8ec9207e1f39dfdbfdb68014000000000002b62759dadaef9e54998a7badaef9e781a0c7bf03f1248015f000
  | 0, 14 => 0x7febffff0d8ec9204818262ce30fe0671e03fbafeefdf0010007b5011020ab667584218e01e18e1fc07f031124e01e00005251061ab667584
  | 0, 15 => 0x2400410360019dfffffffd49d8a620d80c9207e00384fdbffbed7fdfbe65fdfcf387e5f384fdbfdb687f5f384f27f36df81ffc00f031124f81e0c00
  | 1, 0 => 0xfdbffbe80140000f03f124d01d8800adaef9e57f9fbe60fc0edb07e00384adaed96049182000fc0edb00000000ffffffffc9ffe62fffffffffffffe6
  | 1, 1 => 0x7febff840000000280204190fceedb07e1f384f03f124ffffff84f03f124f81ffc7b00000002b62759d00000000000007b0fc0edb04800262
  | 1, 2 => 0x24024907e003ff00000007fea0ffffffffff8374019dfffffff87f403840fcecd307e1f39dfdbffbe8495f200fdbffbed49d8a62fdbffbe87f5f384
  | 1, 3 => 0xd8ec927febff84fffffffd7fdfbe6fdbffbeffffffe6fffffff8014007bfdbfdb6f81ffc0000000000360019d000e000780bfc00afeefdf54998a62
  | 1, 4 => 0x240041000000190240249780a0c7b000e00007e1f384
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc80007fe12000f93f8000000400000003ef801e0c7bffc80007fe12000f93f80000004000ce34fe0671e9ff8ffffc107fe1f384a92cb8e54998a62
  | 0, 1 => 0xffffc107fffffaca92c8007da1b28006c07ff82400157fffffff82404157f93fbeffda1f2d3a92cbefd4998a73ffffc107fe1f384a92cb8e54998a62
  | 0, 2 => 0xffffc107fe1f384ce34fe0671e9ff856d3471ab66759dcef4fffe75e9ffff93f8007dbffea8ffffc10025e4d2ca92cb8e549f8e6aa92c8007dbfbea8
  | 0, 3 => 0xffc84107fe12104a92cb8e54998a62ffffc71ffffffbdd837800651edea8a92cb8e0000004200000007dbfbea8ce34fefe71e9ffba92c80054818200
  | 0, 4 => 0xffffc1002404104a92cbefd4998a73a92cb8e00000042a92c80054998a2056d3471ab60719556d347182404115fffffffffffffff00003ef801e0c7b
  | 0, 5 => 0xa92cb8e7dbfbeeaa92cbef80000053a92cbefd49f8e7ba92cb8e7db9bae2a92cb8e7dbfbeeaffc80007fe12000a92c80054998a20fffffffffe1f3d7
  | 0, 6 => 0xa92cb8e54818242a92cb8e549f8e6acef4fffe75e9fff00000007dbfbea8a92c8007dbfbea800003ef801e0c7b56d347182404115a92cbefd49f8e7b
  | 0, 7 => 0x7da1b28000000000000000056d3471ab66759da92cb8e54818242ce34fefe71e9ffb00003ef8000005356d34102b607184ce34fe1e71e9ff9
  | 0, 8 => 0xa92c800549f8e28fffffffffffffffa92cbefd49f8e7b0000000001e0c28a92cb8e549f8e6adef7ff1e75edffda92c80054818200ce34fe0671e9ff8
  | 0, 9 => 0xffffc107fe1f384a92c8007da1b280f93fb8e7dbffeeaa92c8007dbfbea8f93f8007dbffea8fffffffffe1f3d7a92cb8e7dbfbeeafffffff825e4d7f
  | 0, 10 => 0xa92cb8e7dbfbeea310b00f98a16003cef4fffe75e9fff310b00018a1600000003ef80000053ffffc107fffffacf93f8007da1f28000003ef801e0c7b
  | 0, 11 => 0x56d3471ab607195cef4ff0675e9ffca92cb8e54998a62ffc80007fe12000a92cb8e00000042fffcfe07fffbff8a92c8007dbfbea8a92c8007dbfbea8
  | 0, 12 => 0xa92cbefd49f8e7ba92cbefd4998a73cef4ff1e75e9ffdcef4fffe75e9fffce34fefe71e9ffba92c8005481820031cb01018e1600400000007dbfbea8
  | 0, 13 => 0xa92cbefd481825356d34102b607184ffffc107fe1f384ffffc100240410456d34102b66758ca92cb8e54998a62a92cb8e001e0c6af93f8007da1f280
  | 0, 14 => 0x56d34107fffffaca92c80054818200ce34fe0671e9ff8a92cbef8000005356d34102b66758c210800e18a12002c834800651e9ea856d3471ab66759d
  | 0, 15 => 0x6c047182400115fffffffd6d9cb7706c041002400104fffff9e7ff9fbe6ffffc71ffe1f395ffffc107fe1f384f93fbeffdbffefb0000000001e0c28
  | 1, 0 => 0xf93fb8e00004042f93f8005499ca20fffff9e7ff9fbe606c07ff82400157a92c8005481820006c07ff82400157ffffffffffffffffffffffffffffff
  | 1, 1 => 0x7dbfbea8000000000060408fffffffffe1f3d7f93f8007dbffea8f93f8007dbffea800000002926348800000000000000006c07ff82400157
  | 1, 2 => 0x3ef800000530000000001e0c28fffffff82404157fffffff82404157ffffc71ffe1f395f93fb8e7da1f2c2f93fb8e5499ca62fffff9e7fe1f3c6
  | 1, 3 => 0xffffc107fffffacffffffffff9fbf7fffff9e7fffffeefffffff82404157ffffc107fffffac000000000000000f93f8007dbffea8afecfffd6d98b77
  | 1, 4 => 0x618000001100003ef801e0c7bf93f8007da1f280
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 163 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 163 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 163 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 163 then wireAt i else 0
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
  | 5 => 57
  | 6 => 980
  | 7 => 2472
  | 8 => 804
  | 9 => 29
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfbd1fef5fa70c577ebb6b2fbd8ffa24ed7d294b5d6715b37d659e0e9cff782f7c420f6b5bdbe98c3b6eed59cb509f6d7b171b910ae1878b4aab2cff3a7febe5da22682d7a079f0529f36a4059277f96a9127c71f8a190e7489b52a8a88d2742a855481de83f3486083e0891f83969aec7ef223ec7e2718977d90ea6e7ce07e4d6be65b1c591f020153ab84934cd75e004ba9d394436e40de4105d7d23a9e73cc379afb9d377d550c31389dab2ee3589628d7f3c02546a7ce24de9966249f7ca91e2cd4db1a1bdab4169f098c0d1a686d0c3dfa730bccf5fb05f1fe5200df2f26007b4b3c
  | 6, 0 => 0xe25eb130db4f6d00d8687440d7bf7b10d164cff0d1484d00cce62560cc02ae70cbe3a530ca8170b0c3fc28d0c1f04f30c05aa5d0b735e2e0b163f130b10de740aac65360a7f7b200a7db2f10a5a9dcf0a3e7ec40a278e7c09a7d175094265e309213d85091b5e6b08f0d0a3088b9c37086f7d2c0838a80b07d035410740870e071a4b8707032e8b06df0ad806c9ac92068d7f01065bdc61064bea6c05f1fe5205c53e5a05b1723c05ada71c05995e6005835dae0578731d053f93c90511003c04bab5bf043055b1040225c903f1548403e5ded403e2370c03457383031706ff0281093e01e51bab01aea0f0013b44db011ca6ad00fb1d150059885900517073
  | 6, 1 => 0x1f4a28031f41c2f51f3b55841f1991791ed06adf1ecda10b1e7a45bc1e2cd4db1e268f701dbce7291d8a003f1d448efe1cfe8f8f1c9737191bd0f5dd1bba498a19e2ac9a197e5ef619105b4618e3578118d0bb45187f739717f8d4a717dcb59c17ace86d1746a36f173e3e6116e63efc163ee16816296fa715e56e6915e3d3db157b16b614e4044514dc884914d499e014d4151014c3af7b1475156814521112141f789b14022c5413e42aa013c2db4113b6c4f613810b821314630812e811bf1215290811b8b59e113c0cc5111ee2ff1100321e10e010e310d74b7f1086d656103c2c9f0fb28dd10f34cc290efd143c0eb704020e81a6530e71b71e0e44b21d
  | 6, 2 => 0x31b46110319bf51e317e0de431389dab313203ec30f7aa1230c08bd63018284c300fcdad3005149d2fdce7422fd1274c2fbaf9b72f9be7322f7214ce2f697ada2f4b61112f387eb52f28a87a2f1386072eee73662ea6c05d2df7a2052db48a952c84f2ec2c68b80d2c0dd38e2bfd54cf2be881982aea0a822ac2722d2a4b54ac2a2e53372a29588929b0dc7c2998c8a0297a895028ee64d128e9031f2801900927b7752327954413272c207e26cf3f89263ce2f525e485eb24f1ce8724979b832490325e2450e7f62402d8e523a342ba235ea31722f0b6ae22e685ee22bc3e9b219cac1221826178216eb1d720b74986206ce1971fefb9221fd528dc1fb112c1
  | 6, 3 => 0x3de33bca3d24cca43d00856a3ce2c1c13c86920c3c4114823c1a6d1b3be3bcbc3bcc4b8e3b93be243b8dc52e3b5e5e223b25588e3b23b9c03b01737d3ac12caf3a842e223a6c1a463a47a4e539ec9a3e39cae7463982931e38fabd8738f18e7e38d4e1af38d0422438b931e338a67e433893804938788079381d61f0381846ca38085b9d37e06bd637c5f46d379afb9d373c0349367be210363e5dbd3630c3f435b80f2934e4d99534c92bef34b0c9a334702ab83459aef9343d8fee3416e887340feda733e955cc33ac09bd338e7bf1336432ef335ad98e333c765833347131333436693320352c32fc7e7c32c9535d32c5f6c1327eb8fa3244205131bf7a59
  | 6, 4 => 0x54df2d5853f7bced53c77fd253792fec5306af2e528339cd51a9c397515d28bf50c47b7750a3282a4f7261b74f6827314e0141004ded216a4ddec60e4dab34e04d78d8134d4750f64c90e35a4c7fae3f4b70807e4b0b17e04ae0fea94a530523496f8d39492635e7491003c54848e8e14802432547edb25c47ea05f947c0492d46b69ef545fdbc6c45e6c05e45cc8e1c4555d85f45185f43450409fe4503f0ff447c9fe14479c3844444e7f44405890443fcdd0943f1bb5243cfd02243aebfc643a1a51a43872a964225f9b041a8357d418617b2417ac8314070f15f401eea823fea2dc83f25fd303f1714483efa49573eebd5b33ea33d053e7fbfe23e7aa4bc
  | 6, 5 => 0x65529d7b654707cf64d792ef64c4f24b64bf0c6a6447184c63b80c4463b650c5635e23ba63349cf7631d5ccd62d8cb5d62aea00c62aa3f2c626fb7916208bfd161012eac60c19c065fb1f3625f925c3b5f3c4d2a5ef29a6e5ece62175eb890765ea3a23d5e63ce775e4dc0b75e10bf4a5df171055dc5d6335dbd09885da0ea7d5d8d8d1b5d6f028e5d4f18e75d1d342d5cfc81f05ceb81e25c625c3c5c54356f5c25e44c5c1f765c5bfedc645be2bd595a87e8975a6c32fd5a2cc3f45a10a4e959e1e4e459d9829b59356f4c58c8962f58820a8258142410580f57e75738c89657180b2f566049e35645227856368f3655b7ac0b557e24d65519af9954e2df8c
  | 6, 6 => 0x75da1b4275c8eca17563da50754eca5474168185740906ce7408bcc473b14e6c7319db9a7200ab4071ecaa0371e7969571ac49f771aa9f2071a5614370945add700221d76f866c546f13ecd56ebfc49a6ea95c196e685c096e50b6566e17d5e86e04f38c6d80c7d46d5586316d0f96496d074e006cf1a2476cb32e136c89f1206c22d0986c102ecb6b49ec056aba7bd469fd26ac69d75d0b69904ec969742fbe693808176917c9836864e561684ce2416846fe276844b7b96804f34467ea1ea167cd96e567b577f667ae2a066762171c675227e76746965966ee43fd6683e9fa6664d7756614515465f9e14b65f4f599659111af65886935657287226553c9bc
  | 6, 7 => 0x833bb76a82e251ea82ddbc4b826338b7825afa19823970c18213353a81f0db4581d06ec881c973e881513246814babc181307eda811db93080d9dd8e80cb17ce8075b4dc8056590480387d7c80254e8c7f2823dc7f1bcb5b7e1a33e57e0138457deef6587db5b5307d7d847f7ce92b537cd889d67c3c79347bf653c87bc996417bc638427bb128467b89b69a7b6e10d67b3832d67ad078527abf79aa7a98c0657a8b4a927a5fb4237a27523079bb65aa796887ab794d5260793f4342792d9dbf78e96e7678e4d34078b998b1785b082d784f07f5782a5279780ef3357807bf3577c8fa8d778c98667789f0e877789a2c776b596c7744f5507706196e76f366ff
  | 6, 8 => 0x91f1be2191db2e5091774a669154f071912183c590fdd2b990f9298090f8b79390618dc19030b2e0902d5b0c901e07128fb7386f8fb21d498f4afac58f346e288edd14538e987ff28e953daa8e80771f8dc13ff38da3b4098d0e12bb8cb996418c809c4e8c78e2518c0b847c8c00a5f58b61815c8b5192278b4c23168b396a198b3305c98b24911a8ad5862f8ac0ad308a7f896a8a5e7ead8a190e748a16b9ce89ff2fcf89f45fd989d3f35c89c23b998934036e89052a1a884bebd28846696388263da48825a08787846d87875d8dfa8694fb5e861db87985bc7bb685a5c5f98513ded384d9857284b611ad84acbde384224d3683db04768371956a8360a216
  | 6, 9 => 0xa44fcf42a4045674a3bdcc08a354f705a31650a4a2b342f0a28d8aefa25a3aaaa1f0748ea1d9e057a18c90a4a16d86daa16d8495a0e6c7bba0e326caa0dd0c20a0d80c2aa068c1e5a01c2d8ba00dbbda9fce71729fc164519f64b6dd9e640f6a9e41297f9d4cbca09d1a358e9cee114a9c7b4b2b9c7227e79c34d3029c3353b09be4b17a9b88dbb69afaf98e9a88a6469a8733879a82b5079a4df45b9a2dbd9e9a24c25c9a0663f3998ead2999732f6f995f065f980c8b649738d5ef9732604e96e098e796053d6d95fb064595a7389d9511974f948420e294205715941a26d994042a8993c45b12936a0d269357cffb932815ae92c431c492c42ceb9208fdc8
  | 6, 10 => 0xb4d48607b466e3ebb3cdd795b3b21b96b35fcd45b3335f65b32936e1b3253994b31b4b89b2d752b1b297ea32b27e788cb219bac1b18412f2b13c9edfb128be77b093c22bb03177eeb0001035afd73875af7fe476af6708d4af23fb5aaef48215ae5de8edae1878b4adf57b1eadf2334dadccc609ad8e966cad6b79a3ad404cc7acd10173acb8ed97ac3336cbab86363dab768fc9ab21b500aaef456faaa50823aa94659eaa7810b9a9b862a5a98398f3a91fb509a904aae2a8390246a825b93ea7e64a35a7b0e629a78b5d0aa7732d32a73f6a12a65a6459a65948dca63ffba9a5e299cea5c8de28a56f2ef1a512ae92a4ffe8e8a47ecfbfa4751f1ca46bee4d
  | 6, 11 => 0xc5efdecec5461ea7c470f984c42a5ccec3a5fa49c2d474bfc25031d6c18e4d32c14879adc1397415c1276ef0c11761fec0dfaa11c0d361dbc095e8bfc0920075c06f50e4c034ab9ec002e6b8bffcf3b1bff74d00bfea2e07bfd0b51dbfa65265bf958d1abf8eb4d8bf80a1adbf06a4a6beee90cabed272c0be881086be4d5dcabd575833bd4686eebd134a26bce99221bce55b4dbcb6b952bc7f0165bc480c43bbeebb1cbb67b744bb36e3f9bb2cbb75ba04a7adb9879786b892642bb834fc82b82e8041b82dc39bb80394c9b7e6a973b7beecdcb7a2cdd1b74bc9e1b72db5ffb7277feeb71147a0b6545b60b61ca373b5da9890b4fd3cf9b4f821d3b4ecdffa
  | 6, 12 => 0xd99f30b5d932fd7dd8eef78cd8cca263d8c10cb7d8750cc7d7d02f1dd77bc1dad75cfad0d6e4da04d6a2fac1d67444b8d60f850dd5e9bc79d591b1d8d56153e1d516b8aad51086b0d4ee6b98d4c266a2d4700111d468d14fd44e819fd34f909bd3333986d30bc3aed2cd6514d2848c14d278a9afd26f97eed2526e28d1c5a1a2d1948ab7d179ef75d0ac8ed9d077b66ad06d092fceba8c0bce444b19ce2f3b1dcd830333ccbb6d5fcc488516cbdadb09cba87c99cb391579cb22681ccad7f953cacd1accca85d20cca58b31cca50469bc94bfe41c889fe93c7fd37bbc79aa2d3c73886b7c70a293ac706e2fdc6f8c983c6e72400c61f3d79c5fd5e6bc5fd3eb5
  | 6, 13 => 0xeace4efdeabefa38ea5381e0e9b2685de962040ee8f64f92e88d1fc5e884d77ce868b871e829c70ee8077a9ce72b5354e6f22e15e6e19820e6945943e648d4b9e583a530e526d930e508059ae49b9566e49552ffe4354bd1e3e26edde33b06fae3311f07e2dfa098e2d0373be294a368e29335cee24b1918e23f800ce234426ae1ee6ba4e1a0f5b8e191dad0e11d910ae107745ce0f2cafee0d15338e08152e8e03c95e6dfc4a1c8df8a33b3df1c4d41dedb0a06de9ae649de602316de3480bcde203460dd71a4dadd580b4fdd4d4ba9dd3bec44dc91ce6bdc520633dbe8bb26dbbebca1db53152fdb2f7cdedb2c04c2dad5bad8da731c82da668ee4d9a8cf76
  | 6, 14 => 0xfb832e29fb75dd83fb650da4fae71ad8fa98bf23fa263e65f9bd7ce9f997bd61f936809ef8fd18b4f84debdff7d0b414f79c521ef7471fbdf66fe2caf64991f0f5fa2ad6f5f6dd13f520d037f4cac417f49dcf8cf48139b0f46c736ff3b28264f37fa995f334fa26f2b9f64bf2a228c4f29a4c6cf2498171f243b559f23f7728f22ea55df225748ef20e644df18277b5f1750596f1416efcf130aceff0e113eaf0d41a31f063303bf05cae32f056e02aef6134dfeeff2269eecc850ceeb2876dee853c4cee1e5e59edf6a642ed652011ed27e1eeed1d4ba3ed00c7deecba8419ec9ce3f4ec6c2e4bec37ee7aebf7e90aebdcdd63eb299d55eb25183beb16bbe3
  | 6, 15 => 0xff9fd6b2ff52eed6fefac24ffed1c10afec3e67afea67829fe5857cdfe4d1684fdfa61a7fd9adb32fd7fd91afd76da79fd749fabfd6c8765fd03f230fce7d325fc4eac59fbcd1289fbaf015ffb99e7ed
  | 7, 0 => 0x733969f073325e007268fb906ee627e06e4120e06d7851e06d1977a068d4b130674bcee0672c3e806487f4b063e36ac0620bd3c05d7d4d705d2cb95056af0ba0551fc1505507aef0544cdf60540afd10537870a0532d237050cdc2204fa6d9d04ef3f9104da22f204d417550499b2c1047d93b6046f3483046a52d9045b3bb6043d33b9043ba3550435ad8f04347a6803d7bf6b03afd08103ad58cf0335143e0331cac6032aa7e1028cb8b402828f6e023e56a50235e7010229321f021dfac8021284da01c0e86001ac8f3d019520ef018d07760185196501271ba700fb7f9100bcc889008e8ae400868fed0083b1f300339b2900253bfe002424080013291c
  | 7, 1 => 0xd6a41550d4c96070d4180e80d39b4950d2f75e70cfdf2310cd053bd0c9e3f430c8fcf4b0c76b2fc0c4ef20b0c0c1c3f0c0600430bd7b45a0bc595ac0bb355150ba8a9e60b66943c0b2284d00b163f130b0d46330b0ab8450afaed940ae8e6460ae4e73e0ad0b8df0ac884410a9570fa0a6dfb220a61674a0a5db90d0a5a9dcf0a4b0a760a396b950a3643350a2632930a13133b0a01adfb09ca2bd409baeccb09ba7b6609b8d4f8097f4255096563b00945fced093426e009213d850918ed4008fdf28908ef16a608ed49b808c5873608c04d1d088b9c37087d4564086df8bb0861e973080df7c007fe25ca07df2a5807cfa02807cf1f67077e2f71076287e4
  | 7, 2 => 0x14e20fca14b7c4bd148065f6146907d9145fc26f1428370613e81e5613ce3c3e13ac2e7a138eec7e138bc72e1383ce79136036f6136027421345c7c5132f6d15132e5ae6130e3cd912e4a74a128628ed1280a9ed123727b51229b7271205328f11ffda5911e476b411cdb0681182c6e91158f64f11514c77112ec5f510c7913810ae9f6f10943a7610857f001082e40b104dd56b0fe6a8890fd7443b0fc7c1a20f9f8c4e0f7d0cdf0f5e8c8c0f4449ac0f27162b0f26a12a0f232de10f203bde0ed51c0e0e7b5b730e61175a0e233f920dfc2c400df47cab0ded9b600ddb596b0dc5d9140db6ae630db0d3410d9a8f580d9784310d95f4910d8687440d8247cf
  | 7, 3 => 0x1daa88951d8f52ef1d7f6e6c1d64beba1d1a31a91ca711891c92106b1c6347031c54452b1c1695531c166f5f1be6c5da1b9b06e31b8f4bc21b31df7a1b01564c1af0de741ae2c3e81a916ccd1a2448241a106f041a0a201f19ed676819d6e2541990b8d819729319196c97d419324a89192f3fd6191c8807190eaf2f18f4e10a18b26e221862384b184f7051184e84e3182bf8cf180be6e41804e84417ebe64817cdf58417bd685317a62952176b84f0175cc03e1747ce4017403b34173d300d172babbb1702826616e4f06916c7550716c4ecbb1699027b1688a7821674e95d161dea5715feb92815e38e4f1585b988158342ca15653d6815613a26150c5897
  | 7, 4 => 0x23a2a0162399309c238210bc2371f15e2353b7d123439c882304dae022e36ade2223c7e62217f0e521f51c2d21f0ebfc21da66e821d7edd521d6d25821c06e8b21ae4fdd21943d6c218a645621701c6821677a51214bd52e214525f5213b8299212bd5322112506520fee97020f3cabf20e11eae20c2d72820b6d8282090380e208cb324207c3c6c2072ccf6206d00e3204cfb9c1ffbcd6c1fe9942c1fcef5c61fa9b9161fa465041f90ec081f8d8b901f2f304f1f25c4b81ed603e91ecad99b1ec8714f1ec3d0d91e9a33da1e99e7201e9561b91e694a571e56cbc31e41518e1e1b2e8b1e056e4b1df5c4f81df4fadf1df3a9141de04d2a1dd645d51dcde2e2
  | 7, 5 => 0x29ebd86a29e3d32f29d03e9329b615c32996a85b2984acd3297400f82959a0af293af780290c466228e4af2928d0eb4928c5433128acf73c289037b828899da9287632fc2870857728508030284e8aef2849b12e283b0d95282ec36b281da14c27f8177827d27a5a27caf8d427c003a927bee5a62794709c27872db9273c4f3c2730f4cd272db5f026d096f526d06c1026c8b5c626b6092926ada6e02699ea1e26541c3f2638234226144d362611ef1a2608f2df25f87f7325efe98225c57f8825c5372925a2fee7259918d0258c71b625613c152547df0e253426f524c4815c24bc32c924b658dd24a86251241a19e723e5f4a623dff6a623bebf2123a58060
  | 7, 6 => 0x3059f8e1303f95fa30329c85303247ff2ffc54752ff9064d2ff39f242ff0c8502fdd25e22fcef3112fbbd2e12f9ebac62f8a59b22f2fa5122ef501342eed8aea2ee11b4d2eb0e8e12e57a0d32e4e0e2d2e1add622e12e0fb2df55eaa2dd5e4112dca65fb2dba570b2db8ca292d930dd02d7eac952d4b63a22d48cd4d2d484bf22d0b08af2ceb381e2cc710002cbfb75d2cb67a312c9a81342c9474892c81bcac2c60eef42c595b162c54c7862c002f4b2bf8c3742bc312f32baf016a2b7d99b12b67fde22b58942a2b3290202aff1c0f2afbe5a92ad101ba2aca669f2ab2c1112a97319a2a71985b2a5f79ad2a3e98622a3de8392a20277c2a18d0022a07de52
  | 7, 7 => 0x35895b0435835b8135823129356d3bf9355cf2863558608f354c0f9d3532e67c350e8d433509393734ebf8b934c8134534c730bd34a173d83497f91d348ee9a33487953334824e4b346473883459aef9340feda7340c055d3403b3df33f8bf9833b3dc6c33addc96339c7f5033902a3e338b14573376f899336432ef335987b83326806b3320574d33102a5c32fbd1a132f6d27b32f614c332e95e9632d4864e32c69f3432c4810632c2068732b645a5328dd6bf3276ea7c3247800a32447a0d32416ccd322f49853217679231f242ee31c427d731b52cbf31b2cb48319a2cef3196ee71316156cb3142eebf30fb29e030dac11430c9794130b5147d308d223d
  | 7, 8 => 0x3bfbc27a3be9c2bb3bd23dc43bbf50783ba453603b7a7d2d3b7006ee3b62a3043b3c9a4d3b119ce33b02a7df3afa570f3ae9f3253ae89a9b3ae45aa93ac91be63ac456db3a8916763a842e223a80be0f3a7a6f103a6c1a463a53efb23a5377493a4ffc3c3a458a983a32ce193a1fbb533a046aa139f6081139a200513964ff5d395fbbed395872b53955a8f739027ef638f9f1d03893beba387cf5323865c14c3851a76a3805db1037fc8ae137f723b837ca2b8337a2947b376a4f69371fff3136fb12e036f9e5dd36f8386a36f10f7e36d40a5d36d0471c36817d763648c2b735dc57f135db239335d968a535d7765e35ccf2f835cc150935a3e072358f846f
  | 7, 9 => 0x41588a44412b79d8411b3e6b4109df9d4106038a40eb068640d863c240bd4a3540b7d67f40b04b79409f91b940836ba9405d22dc4039a228403960b7400633023ff414543ff1e5783fe1dd833fe11e263fb806e93fb29a3f3faa646c3f9fabee3f6527fd3f4eb6553f36e8fe3f12e7d53efbbcfe3ebf5c103eb782c13eadf8b13e69e9703e51fe3b3e471fb43e41d5433e4191e33e2d410f3e2a98cc3e22f7d83e098a5f3e06d8cd3e04f26d3def7ffc3de6cc3b3dccbcab3dc8296e3dc651123d71fd593d530b143d35d61a3d1bf2473d1bc8603cdd86b93cc603293ca4f86c3ca233863c8ba8af3c7eb0e93c6ee10e3c5fea2a3c5d338d3c08061b3c05e1c6
  | 7, 10 => 0x481091ad4807b8db4804f0f947fbf96f47e55ee647c9430c47b9f59247ac84a94798a982479295b9477676ae4751d4de474a10fc473a6d924712418846e4f07d46d9577146bd386646b17d45469c001a464aa44845fca4ad45f3049045db788245d63c9845bd00e645b6924c458f6e974566e491455f94b3452de03145256a4c4516de6e4515b2ca450f98eb44cc4762448f9f01448ec957445d2992442669eb4421a80f4417128d440bbfca4407c96a43ff470e43fd432643db200343bdc42543b434ec43a70ae5439e6af143858c5c43546aa6433fa33f43304918432efcf842a6c56a429d04e1428ae6334222f01b41f753464183d824417ae7e74173da3e
  | 7, 11 => 0x4fbcef414fbc89ff4f1775264f09552f4ecd1a174eb544c74e96e5c74e9051494e68e09d4e54bcf84e4876704e40162e4e3475334e31041e4e1ca4aa4e10be834df6d1214defa2b84def43ed4ded216a4dbcbe694d8562b44d5e53024d46f6c24d20604a4d1a63024d131d7f4cfebf194ce2a00e4c924deb4c36b62c4c3481e84c2e2dab4b6f2d1f4b5b13894b4480574b2cafec4b2460544b053a144af127494aee95694ae809a44adda6ee4ac781234aafbd134aaa954e4a5fa1184a51eb444a4cd7ba4a4cbebc4a2917854a07ce4749d837ae49bc18a3495d70bd494f193048eca8e648bfb0db48af750d48ae4b264887d5014886f03d486b9cc54853a48d
  | 7, 12 => 0x554258ff553eb09b5539a68b5522f6105514d8fb54d197f454b71aea5496d325548179445466d4b054617bf954566bc6545568ef5431b23f540efd8e539e25065394105e5372b1b35361c47f533d603a53272c7c530dd6955302965c5301c4ca52f4abdd52f219fd52996d6752853664527ce92052751fef5271f78f5270ec6c526f455b525ccee85253265052504350522c9c195214eb31520b52db5206b0a251d54e5151bb2a8051750ba6516eeee85144eb74513eed2851367eb9511c228a511914bb51121b0551004d2d50b530d1509f8ca350836d98506e832d506db2785062e442505729215032f2b95008758d50039fe04ffb3acc4fe9e74b4fcc0b1b
  | 7, 13 => 0x5c70547a5c47f1045c2c90b25bfedc645bf8d22c5bae02ec5b7034a45b6d297d5b4c7f215b3bce105b212d615af33ad65adc2a955ab7c6e15a9cf1fb5a757c235a6c32fd5a2cc3f45a2b544f5a2919745a107d7559e1e4e459d8d2e559cb464e59a03a3d5943b16558e3a88858bd7e3858a0de185896b7bc587751ae586afed05845f86a58224c15581980fa5812724c580f57e7580aba2258039e4a57db40a857d412c657c5e87c578e7901578a7e9757430edf57323b6f56f3747f56f25adb56d3c25556b8c95b569a6a5b5695158656884bea56711b3c563a36375637f9c7562fd87f56214d92561e172c55f8209255f262bd55e7a0d655da2dc45593c9de
  | 7, 14 => 0x636371776312163262a89ff7629b960b629a543c628c80ec624689f46245d47962415fa3623567bb6210aaac61c7627361c65e3561a59074615159d7610788a560ed4a4f60dd91ac60a462ac608a602b606e4120601407685ffed7895fdec53c5fc6f96e5fc3c3085fb9609a5fb1f3625fb0237e5faaa4325f83829a5f71edf25f3975ba5f05686d5ef7b5895ee804db5ee0e9d25ed00e195ec362915e88f3ec5e86d97f5e7b8a525e3ee8a25e325bdf5e1f89135e06b56e5e053f7f5de69a595dcbb89c5dbd09885db7a25f5dac22065d995c535d7382a95d470a605d42352f5d185d8f5d1815015d05a0265d017f515d0113855ce560465cafb8405c9a57b9
  | 7, 15 => 0x69904ec9698f8f77697bee1b69742fbe6956c70268eeee2e68e0d73468e057d568badc8d689ad51f688c5c72687c0e716875b9f568631d3268562498682d4ebb6821124f6817d47468025c1d67f8c41b67d807bb67a5dec4679b211f6793ee46678c43f76785dc5d67821bad677670876772bf2167712c076758fd15674b1edf6722e9246722ad00670425a966f46f4766e46e6666af1a9a668c7880668b0c2266731261663c2b096625159d6624d962661bbe8c661451546604d82465a37f6d657bce9e6541ecd66527640a652273bc650660486504981964ef0a7e64d83182649f79ed6493563e644079e0641c235363d45e7463d1e19963d0bb3c63a5592a
  | 7, 16 => 0x70be6121709a1b237084376f707543f17032d0ab7026e8ed700eb7ac6fca853e6fc2e2136fa224ac6f43ea976f300be06f2eb18f6f266db86efd33116ee798b26ee55b736edf7c9c6ecf3bf56ec93c686ec57b246e9840396e7696f56e6656486e550da16df1abd96dc1cf2f6d7663b46d60d6bf6cfd717f6cdf4af96cca26066c873f416c81d66a6c7abbc76c734e9a6c6b07056c5e9d666c55ce416c453e1d6c322cc86c0ecbaf6bf872a76bd27cfc6b5844706b3af8516b3017626b2e708c6ad963c86ac4e77d6a8db7076a8daf246a5db3226a591a816a4a0e886a38ec4f6a2f57eb6a161b426a13ecfc69f45ddb69cae70769c7945069bc6b2669a8c8e7
  | 7, 17 => 0x7669dadc765f42f5762c2eb67625fb8f762067a375e8794b75c01453757828d8757141717537454075187efb7517258974e27ce574ce106174a7de207496ab95746f8f6a7445e3d374381a62741bfb577412504373fec65d73e8c98073e5a4f873e4b94e73e4978d73cb755b739d6ef2739214897371dd967370e283736b23c9732864177322a3cc731d845a7319db9a730c15d07303b0c272f0dfcd72d87a3472d5d47e729b2e0772949a0a727e079d725c9f15724243a371d8fff671d566ee71cfa26f71c71b6c71c312f171afb552717845627174668f715a4b967152b6dd7127c7897113677d70e8ab9670e3dc6970cf873f70cd5ae470cbec1270bef854
  | 7, 18 => 0x7d4a419d7d2a18b97d0f3df37d02a2e17cf70da37cf5b31f7cca0cc87ca027e27c85f1297c3f8c1e7c34289a7c1f7feb7c024af17bd6da417bd66e1b7b6ea85d7b634b9d7b3657e27b2108ee7af3b7bb7ad078527abbaecc7a9eb29b7a889f547a4717407a43b17a79ff987879d94eb879d5e149797ddbaa796200be793f4342793ed62d78ec302a78ebe05e78d0df7878c27ce87888ea1c7887bc0378823c8a7881ab04786ee844786dfc597862d6897860e639785978f07849d02477d2564377c666a777b45ddb77863a787775c56f7764e24077496a0977323623772fdc7b7728366e770250fa77012f0a76e3013076d0c1e37693552d768d3e1e76883f0f
  | 7, 19 => 0x8498e7e78469e184845a15cb8433a17c841371a883facee083f3c8c783b647ca83b6318783ad7b0a8304c4bf82fd722b82f711c782e4820982c9e5be82b0af5c828f2ba382771924826bebfa825d3a7f81eb3d0c81a2966481957b3581578c948157242d8130b34b812efbb88119fa0281149440810886ac80fcaa6180f5fc9980c69aef808e89b8806d4965805bd80e803b486080383f3b8032d812803070bd8023194e7f8e9d3a7f89bf0c7f7cb5047f6c93bd7f4a638f7f348d087f18940b7f05d58e7ed0a91e7eb5102b7ea436517e9acbe47e62c7897e3008187df7b7d97ddb6c327dd1f9c17dbb9eea7d9751727d9429127d8d73d27d8a94607d87c398
  | 7, 20 => 0x8bdc7e198bd6858c8bc0d98e8ba1dbf28b7e8f3a8b59fba28b04dcb88b00f6bf8af2be0a8aba401c8aa5b41d8a7a9db88a452ef08a1656d28a0183ea89dea0d689af8da289a3748f8998ffc98994e1e5895dfe5689432677890bfb0b88ddb23a88d4431e88c3bb4f88bf987188b6d63c8856635b883db4638833f551881a721687ebe46e87c93d7087614ac6873cfd4e8739d4ee8738119c87276c6e8724adb5871ac4fd86f0e7aa86d42db286bddedc868e67f08687e48e8687ba56866eb0a4865f7def86453eb986355d73861a5c81860c2be685bf237e85b1d8b38597ada68583b1c48574e552855e7b9c8515b8cd84eb872d84c8f40284b611ad84b1beab
  | 7, 21 => 0x9323bdfe92e7667292e53e3792ddd80692c42ceb92bbc7dd92a80de0927da66292646ea3923619c09226572c920b519791ecb7d9919d20cb91753aa9916040ff915a521291248d7d911c51379103db5190ca81e490ca31ab9094369190830544907751c89021167190145c8090113c01900e35ef8ff73fd78fccc2048fa4fb548f64cf5a8f3d59828f344e728f2f8aec8f088a868eef66838edfb5628ed3aa658ecc8e8d8ec451bd8ec351418e5910f58e3d634f8db72a9c8d7aed198d7869e68d6805fc8d3bd3218d20411d8d145d498d10f3898cd297818cb996418cb5433f8ca31e078c8a602e8c839dfd8c5216ac8c3d8abd8c3afb688bf682a68bf1c256
  | 7, 22 => 0x989a6e7d9897bb25989217579885625f986e80b7985daf729851bf229850b2c2984b90c49836ef269811ba8397e2ad7a97d1cea797bda31597941ecf9791bdef9785ee34977eaf299777ffc4977147d6974e7f59974a5a39972d529c970db1d896f04a0d96d72ef996d0132196c717719691d3cb9677bd2a9662c0bd965c9589965248e596517699964fe9e0964d688c964c72dd9603bfef95c62ad9959ee858957344d0956ad32895522fc3954a07bc95384cc5951eb3b89516b0fa950ffc1c94e8795694a6a29b9493f2d89492ddb29489f60f94872291947cc7b294726a86944b5ff9941f45fe940b257293b6579693a98caf9350940a934f2dc4934dee1b
  | 7, 23 => 0x9ee7c0519eddf8a19ed42a8b9e99574a9e7b41be9e68ddc59e672afb9e640f6a9e5912e49e54cbe69e4ff7719e44d54f9e3b61bc9e33d4ec9e28096e9df4f9a79deb9d439de50c1f9dbd5f8a9d6250469d5333bc9d43d6a49d4055a89d3f16bb9d3df8079d2bd9599cebfdea9ce83a339cd5fbe69cd1e6d59c8e5d689c8456499c73ed129c6d66999c4db9bc9c4613889c44bee19c4060a49c3461a49c0add199c0635639bee1d959bd293199bcc03089b7956e89b52b2589b465a3b9b2a611f9ae8c2cb9ae513969ad9e68b9aa9e49c9a9d4eb79a67f3379a538d659a4707359a22a75d9a05b94e99eeacab99b6e7dd998e521e991a12f198c6cc9598a20661
  | 7, 24 => 0xa56961e6a5695ebba56948c3a53f8738a52e65f8a4fbd245a4f812cca4f18a74a4d4300ea4aa894da48abf72a4484375a40e61ada3f3bc78a3c73aaaa3b90a0fa3ab1b9fa3902ddca3572acaa34868fda33c3edda33be304a335d7c9a334fe9fa333f748a31efd93a317fe4ba2fae475a2e8982aa2a9a9faa2a0d34ba265b29da234f10ba21667e8a1f4e361a1e7ef97a1b586b0a19ac5dda1746973a14856ffa139947fa11daba0a1146739a101dc92a0ffafa4a0f8482ea0e18795a0ca5129a0a58af5a093d74aa0855b69a085054fa072054ba06bbb55a03a73baa03392da9ff7f4c19ff272839fa9c7779f7eb5b99f56ae149f0c24059f06ead19ef34f0e
  | 7, 25 => 0xac0d8531ac08012bab7e2dacab5b328cab5a70beab550995ab3fc371ab377bdcab0ce73faab60831aa9ee687aa9df40aaa6547cdaa0163e3a99fc019a9744f92a9583979a946f7e0a938cf61a9321411a917ebcda8fbccc2a8ef89a3a8d0e661a8ac96ada86c7320a862bd1da84a90f6a84135a5a82d86afa817e4a2a808398da7ff4628a7ea812ba7dc57c0a7ce698fa7ca4bdba7c25965a7ad4c0ba79c234da7764cf0a7737c15a7630b66a759c07ea7352dc1a72b3a68a721479da715035ca6e74e9fa6b0199ca67792b1a6768364a675d689a66aaf8fa640a41ca63ffba9a6375980a61e7dd3a5f87e3ba5ef21d7a5cc6a95a5c0e41ea5b088f5a593c971
  | 7, 26 => 0xb1bd907eb18017d5b177d426b1680541b167703cb1612315b158ad0fb1518f97b146c193b13c8e04b12e5d69b100e4fdb0da7c02b09ed18cb086c2b3b0458977b044ba39b00c731fafedb434afdfdc54afd5efccafbb196aaf947203af7e5c2daf668ffaaf2bc6ccaf0ef49faed8e7ccaed8630aaeb1faadaea402e0ae9dbea8ae8ba1cbae7a07f8ae52b517ae43e66cae3eb5b2ae3b7885ae08364cadf126b1adec1741adb40d89adb1d04aadb15d26ad74bff1ad5c62cbad50c77bad4fb26fad480b68ad404c73ad400959ad3d93c1ad35d9b8ad1aed5fad0bd023acfb41abaca5b365aca46ad4ac8e4406ac7a8dfcac584a90ac3c2b85ac3691f8ac2c6b59
  | 7, 27 => 0xb6c40d75b6b0cc98b6aa4e00b6967739b646a562b6423a46b63f02efb6358400b62871f1b60faad9b5f4ab45b5e1d761b5e1844eb5df9bc7b59cf503b5902909b58c339ab58b1f69b57ac8adb5784485b5636fb9b52c4562b52bb7ccb5001c9ab4fab571b4f8f85bb4d28f2cb4b71368b4b51309b49aea04b488245ab4826f84b4800872b46067c3b4566415b45384a3b4449263b426fbacb40748eeb403b48eb3fa7eaeb3c24a54b3a2aa65b3a27437b392fd0bb3687d88b35e9826b33c0441b332c521b317cf0db2f3ff3bb2f35618b2e0ea4bb2a87708b2a1789eb2a00218b28ec94bb275c1e6b274a0a9b23ccd8fb22e5d43b221b11eb2121efcb1ce41b3
  | 7, 28 => 0xbb5f66ffbb53be6abb49c479bb4347f4bb19715abb0d1c18bb047345bae2b179bae239e0bad421dfbad40945ba98dc13ba506113ba47a138ba0bd188b9f8d31ab9f6f76eb9f5dbe8b9cec865b9a901a3b9a82248b9776341b975a333b96455b7b960c546b955142bb94d0b18b93a9098b92d4918b91f90c3b90f9e2eb8f95d6bb8e7f6cdb8d3c4d2b8bf43d0b8b97ddfb8b4c543b8acffccb8a25620b89d1e9cb892642bb87e0ee6b8788586b85e0dceb8388016b82ebfcdb8111ef0b8110090b7beecdcb7a8f6efb7a54ad1b7a27342b79ae05fb791c31db75d2cebb7570902b749d50ab73cd9f4b735745cb72f4b60b7012f7eb6e6a261b6e02c80b6c4937a
  | 7, 29 => 0xc129af56c124aa0ac10c93d2c102d8c7c0e7a473c0df4715c0de6698c0dd1e2fc0bcc3eec0ad9bb0c0a94172c0922250c088584ac06c393fc069b951c03c173ec0324461c00f909ec00aaad9bfdab30ebfccba17bfc27170bf949c09bf851e63bf6dea7dbf1f539ebf04b412bef99761bee4b902bedae378bed1f422be8849f2be5cbf44be54e56bbe45ef81be38c660be04d134be047fa0bde751e3bde508e2bdb59ca2bd90d5bfbd6af3bebd197d31bd16353ebcfc7cefbcdd6a6abca90354bc9e6e98bc885194bc878051bc689002bc59e8a9bc3e1591bc2979f5bc16551fbbecc5edbbdea910bbdbb2cabbdaac58bbce6b82bba81f8dbb96819fbb67b744
  | 7, 30 => 0xc93586ddc912b581c90b667ac8f6618fc8e2cba9c8c4803ec8870988c87fb9aac87c4895c860298ac8122111c80e2f6dc80802e0c7eb9b5dc7b9162ac79e44c6c78f981cc78c0d48c7293beec7230208c722d832c7147b79c708d5a6c6fe3e7cc6f48042c6d9a3e1c69e7be3c69e7530c5fd3eb5c5f87b2fc5d622bcc5a7e8ddc56938b8c553eeacc53e1ac2c532c1fdc524134fc4e8f3d0c4bf1d36c4b083a1c47c4c2fc4745bfcc466dd92c44253a6c3f04a81c3e22da4c3b84176c37fe0f5c35a0575c35920a9c339f945c3101f35c2f4002ac2c79a78c29eb99cc242ca78c2427bd8c23b429cc232b877c20f561cc1f9607cc17b45e8c16ea460c1438dfb
  | 7, 31 => 0xd07fa50ed06fa9abd01e03c8d008a737cff10b82cf8afa0bcf8adf10cf73c5f6cf601d72cf4e52a2cf0fe20ccf0ee494ceea398ccee9677acee2179cce9d354ace8368cace562f7dce317d5ace00c349cdfbffc3cdfb0190cd5d3db9cd572452cd43454dcd258cd1cd2585ccccfecc85ccc52a17ccc274f0cc99ac06cc930831cc67d89bcc4f8ac5cbd8ec5fcb9f0c58cb914436cb6cf6becb69ce5ecb676701cb5ca53dcb3a78bdcb349801cb14503ccb0583ddcac05273caae28b9ca78df97ca6c5fc3ca4926caca2b492bca21b0f2ca1565b7ca11e51bc9f8ee7ac9f3d846c9b056b5c9a339fdc999d57cc976101fc97228f4c96fe6b4c956066fc93a47e5
  | 7, 32 => 0xd7caf959d7ad4458d793416cd77ba68ed7539f65d751d736d734ab98d71e836ad7015a53d6ff5fa4d6f1bbdfd6e2b88bd6d828a2d6be49fdd69f69c9d69eb6ddd69761b5d5e9bc79d5d51448d5b0b094d5443201d520732bd5025119d4f57348d4f0f799d4dfb9a3d441c802d41e8b73d41a6eb4d4144138d40806fed3dc70f3d3d7cff6d3c381e6d3a57e94d39eec29d394c8cad36d52f2d35f5289d35d4250d338bdb8d317d4d0d2fbb24bd2e347b4d2d954e0d2b65212d271ba71d23c8d64d205d566d1e96afbd1b3db49d1b1b30ed1689b67d167e1cfd1598b03d13543f8d130e37ad11e25d5d10ff778d10eeb0ed0eed897d0d31777d0b92cb0d0973915
  | 7, 33 => 0xde4dbcd2de3eec65de3480bcde20735bde165839ddb43528dd96d22cdd7ca3d1dd4c907edd3b2710dd22cdcfdd20a7efdd09945fdcf8f7dcdc993ba3dc91ce6bdc68f316dc56894adc0b8b92dc06615adbcb2692dbc1030fdba90328dba270bddb57d13adb3dab48db35421cdb2f7cdedb0fe5b7daff36dfdae3d806dabfe321dabcacbbdaaaa38edaa08db0da8c8b31da753f05da6a175ad9fdeee2d9e0ee8ed9c3afa4d9bc721ed9a8cf76d98f9349d982c8fbd96efa81d96a2915d95b6233d93d87e6d921aa69d9137c0cd90b1697d8ec8c0ad8d69c0bd8d63aa6d88137bcd871e3f2d8627df6d848ff2fd8114742d80abb2ad808765ed7e5e446d7e10ea1
  | 7, 34 => 0xe6d7f775e6d3c175e6c57e21e6aaed47e67c845ee62d6797e60e9ef2e5aec729e57ab028e566aeebe550f252e542f83be5419b8be4f0f9e8e4b59193e446398ce441c246e41c46fee419deb2e410fbabe3e26edde3c487a3e37b7f5ae3764d97e36ea3a8e35b55cee3156161e31177c2e30df211e309cd73e2d0f16ee2ba2073e2a3a791e2a072a0e27b5cc0e2785dd5e27552aee23a18e3e2236101e2178fcee20829d2e2017376e1ed1bc9e1e47322e1e260f1e1d0d371e191dad0e17ef874e16fddd7e16bb0c1e1410c7ae10d0180e03c95e6dffb16f0dff4c0afdf99d6a4df38302cdf138139df130c3cdf0b317cdec4dbe8deb5616ddea768b3de9849e3
  | 7, 35 => 0xec20b13cec1a7a9bec15bfe8ec14f7caec14803fec0e5b5dec0e5227ec01c0ebebcd9563ebc90cddebc3d50cebbb6a07eba52384eb9304d6eb706397eb413746eb03f5d0eadc87a5ead8cca8ead47602eacca4d1eabefa38eab44034eaa78c21eaa74fe6ea982129ea901c00ea8b3a97ea4ae76aea40e8c9ea3d9d77ea26e595ea15c9b5e9f97dc1e9e08265e9dd1f94e9c3c2e1e9a4ea40e99a6c8be9827d08e95c5000e93d90ece92b2b22e9060583e8d7ce25e8c7fbc5e8bab8e2e89864f9e884d77ce8822df7e86a87c4e847af82e7e58adae79d5b38e78ddb80e7729b76e73c7e08e731742de72b5354e72b167be7287141e71705cde70ef770e6eae76b
  | 7, 36 => 0xf3a8a818f3a4cbb1f3a1f4fef396896af374f7f6f3733036f33eee0ff303c3f4f3031826f2d2b8d4f2d02965f2c6f385f2b8f010f28ad33cf27d7a01f2713ad7f2640f8ef205c88bf1e406f9f1c0ad66f1bc7ddcf1bbcc04f180c0ebf165d328f1411580f1195156f100029ef0e4d49bf0c49457f0be3d76f0b4a34cf054f380f03cb3c8efc36d4fefbeadf2efa76438ef95be8def8b2bfcef7db586ef37a9a1ef2e9b0fef2c4c96ef127c04ef102d8beee8ad45eea09446ee96a5c4ee5cbc09ee4a0ad4ee12c54dedf34286ede76e22eda5e1e9ed8d83bded6f9e87ed6a337fed2d3eceed27dc13ed26731fecdc901dec83f7cfec65e546ec5ed828ec2ec555
  | 7, 37 => 0xfb810b30fb77b89bfb6b568bfb665942fb50f6a5fb2e4632fad792e2fa95f779fa6aefcffa5d4e62fa554296fa39238bfa32138ffa2bdd19fa25ad8bfa215401f9fa9f5cf9b5e0ebf98630cef97849c4f96b7c3af91f3fb8f8fd18b4f8c66d80f8b827e0f8806e93f874971ff838a3f2f7e75b9af7ae3710f79c521ef7813a1af74885ccf732ec91f6fb34a4f6f0fbb0f6eb9a52f6b5bc52f66671a5f660409df642186cf62f3c0af61649e1f60f6f16f609c22af5faaeabf5ed89eef5d47131f5925f6af517e2e5f4d2a7daf4b893baf4b349d3f4b303e2f46969daf44f1ff8f44cfbc2f435c7dcf42bd9dcf42435d0f4081177f3cc9171f3b54d48f3b09a9b
  | 7, 38 => 0xffdba5c4ff3d1588ff3babfeff123350ff0402b5fef2921bfec627fefe9b01e4fe82066dfe69f639fde47742fddd6bbcfdd88395fdcbce57fdc30601fdb6fa3dfd90beb6fd8afa16fd6e64c1fd6ada13fd676c26fd4e7781fd4df844fd48911bfccebbc2fcbd4b15fcae0856fc926e0dfc3228fbfc1604f9fbfcccbffbb606f8fbb252fffba57992fba33aaefba0a2cafba0428cfb91db2efb898e25fb870272
  | 8, 0 => 0x126f593f11f546a611c9fc5911afac1a117fcfcb116093e1111d5c611106cdc71101c9f510eee49c10dfc44d10bcd6ce10af5719108a8de8106602d20f970d4b0f88aeee0f1c517e0ed133ec0eccb7400eb2ba8a0e62c7b30e532e160de1f81f0db3a33c0cda57470cd4669f0cc838990c9500f20c11c00d0c041eab0b8bbf6b0b203b970b15b6280af1fed60a9f6c030a5133e10a4a180909efeca509d69a71097037230907828d08719fb80820a7830801277907f0d02407a3890607852a5a075d3abb07540f0806c7f30306940e550451cc9a0426a54103e572760346c6ec0327c54502ded44202b75e6a019bcd0d01737d8800f26ece00339b29002f4827
  | 8, 1 => 0x2359e13c22e094e22238b79e220a9a9b2205790021f40ce021d460ea21b44742214b2741212e1271212bd53220bd10b4204508b5200848ee1eb9c8591eb180c41e21c84f1da3c2791da0f8bb1d43fbd41d42c60e1c91f0b51c7f660e1c75d1aa1c3bd1d81c1160c61c02e4e51b54b30e1b2750f31a51558f1a4426601a3039c419e4b47719b15e6819959b0d19728323196926bf194eea6e193ae90618b98c20186b8f5c17c2485d179ba568178866951742223f17416487172371541703b38d169f5cd916629d12161ad833155b070714f312d4147be17a144456111439cce4141f8fdd140ddc3213ec0a3313b478a2133606d912fd05a512d88d17128177ed
  | 8, 2 => 0x3b6b92a33b0612303a9cdd1a3a97ffb838d4e1af3860df7e380b1a5e37fc88ca376a4f69375c328c36fa74a836aa1577368f6cac36209e1535e8537e3573656434bd92e334bca48e34a3b43e33ac494933740dd1333c7658327eb8fa327c9e7a3263f9b831b30d7c315f0dca30a9414830a6803d307f0a6530797d6f307681d73069bd2d301873802fd3ed912fd10e1f2f55b7b22f1086872ea7d59d2dbb214e2d2b64b72cfda1512ccf19132c33b3742c1c5b082b7a0cc62b5379482aa9504829bc3f2e29ac8396296eb02d28f2496d28a5bcb4280d857f27d93e002639e611261b7d862547379b24f1d90e24c639ab24c4815c244d7067240356ad23bebf21
  | 8, 3 => 0x4ef5be6c4e793bc74def43ed4dcff4e94d2f3c8a4cae6cf64c9baf514c8d80f44c50a0f34b0d46544acbdc1e4a1cb69d4a0c99e049e5240849dfd6194937a4af490e14d748be36e948a30f48487c5601482cc71147e5621747aec13b475675db4749554c470ecdb246e757da46d9577146ce96874691d9b8465f78f8455fb1d0452de03144d38feb44aae8624488eff64433319843cc419643cb072843a4cbbe438a0115436b49e541cd32dd41a234a6417ac831417604ab414c6349411da5b740f62fdf409f8ab43ff9d5ab3f1911403ed6aa253e22f7d83e0800243da3a9703da141243d41059b3d0bb5b13cec2ddc3cc117773c5cd0913b8c25f93b883455
  | 8, 4 => 0x620d6f8d619f6a4561318505611f665760f5b64260e4386760c081b760bf4dc96091d258604bbc7e60364b425f8e85275f6ce3e65eec2d245e4e7aea5e471a635db7a25f5da0ea7d5cfc81f05c0fa18f5bf8a09c5b8a9b545b7badac5b1760205a910ab55a5fb9955a24f22f58bcfd2358871ddb573e8c8b56d55ab656cff38d56cdce4e56a65876564cc3ef563a36375619d07f55b00d5b557b785e555e780a5516b86d5514da2a54bb116253e32981538ed0be533d435d532569085310cae852b2351451bfab7251a2f1b551529dc4512e3a1050c1bb7d50ba5f8b50a840dd5072fcc4506e3a1a5046c4424f85907a4f4e6d214f2308104f1c75a54f01e97c
  | 8, 5 => 0x77afb27776e1ad9c76cf8eee76abcfae7673e45e764401fc76374ac775a33707751d0c7d74e1c74f745985b373f742fa73e927a172f58c2c7278be2071e3fb2171801e4470e422b070821968706ffaba70227bd66f1f7e7a6ebd78496ea16f056d97aec66d6ed5cb6d42739e6ce0bd3b6cd46e566c96dad26c8cdfa26c322cc86bf2d3266bee9c076bd02c766b3d020a6afb3f026a75398c6a20792e6a0e5a8069da458569904ec9690b0d39685bd80f67e36ec2679e3ab86746965967360e8c6722ad006716b47367108e52664b1a33664a2e4d6640f86d6608c413655e0be164d6e24c64bb1a686438425e63e020e463ce023662a89ff7628c80ec621b7fc5
  | 8, 6 => 0x8cb80d3c8cac4f718ca877188c5ba5cf8c53b6888c27a7848b3305c98b1d15ca8ac1d3288a3f96dd8969c3558911bc2488a3b6dc881c49d687a84624878389bf877f470c8726336286bb2776868acfaf868841c1867440dc8646d6de85db428985b3ccb185a3bc0f85823cea857f37778547b5508513d73f84fccbd184d0ab2d841693fa836cb1a6836a9b7e8319913682fc9636824f20f681a2fbbd816c4ed881555e53813745fe8130b34b8129707a8077f7197fbb0c1d7f2d59fd7e2a903d7dd7bdf57dcefbd27db3707d7db0481d7c40e7c27c3a52057c1b05047bdc910e7b592f407b4367897a7938dc7a51c30479ff8fe9795af53878e4f5a278cc00fd
  | 8, 7 => 0x9cf9c3bc9cee05e09c6b500d9c26fc249c0a3ca09c08a19f9bea8a5f9ba44aeb9b4c7f429b0e75849b0132a19aa7bad89a8d182a9a80d3c49a7af97c99f9d8c399d4553f9982f7c79972845b99661cd8991cda3d98e639c898c8770b98a7fe43989ed46797de4ccf97a2ad88979476b8967edfc8966e67f0964fc4fc960bbbd995f9626495a70165956af0e495546bd09542aab1950e425494ea215094acc9529452b81d94213f9093080b4c9301e1e192bd460992a93537928a05769244de8392427637923c767590dec3a290943691903af60b8fdd4beb8faa1b9f8f9730f68f66a91b8f0950aa8f0252678eabe4628e3118c78dbf9f568d8425078d4f66ca
  | 8, 8 => 0xb0b06ff8b01efd54aff87daeafd73875afabcd08af8e44b8af1d0a4eaef48215ae745bf7ae739e3fadf473f8adcd7c31adb8d1c0adacd301aba98afbab8e1314ab768fc9ab7128a0aaea7c7eaa6b1466a9536d8da8fc3611a8aceb64a888922ba83403ada811fe05a7de7870a77db8c7a70cc526a64e8b36a6304a8da5ef21d7a5dd0329a5c5513da5bb71b5a58567cea57263d1a54e664ba549f6c7a51431d7a451de4ea42a80b8a4072725a3d3d878a3c73aaaa3ac4ce7a304b735a26835d3a203df1fa1d1a5bba184c90da156df12a12b7e51a0c5688aa05927dda04f7c21a039bc459f2309dc9ee8568d9e60f45a9deb9d439dd97e959d717a869d3b975e
  | 8, 9 => 0xc8f91191c88323f1c7abb727c74aa3c2c6dc9e7ac66eb0c5c66c1ee5c613a061c5ca4838c5af49adc5a6a101c58557c3c5547d17c52d073fc4cca2acc3d12e09c3827a75c3753fb4c33bcbb0c242cba7c18ac36bc169a7a0c09467eac08d2267c016ba9bc00c52d3bff74d00bfd6d0e9bfb0bb14bfa320febf942fc8bebd2cbbbe2c3e52bd541193bc64b401bc00f525bb5f66ffbb359065bab4727aba53eca2ba2b822db9fc0058b9c4a930b9c192a0b96d0978b940c30cb8b93da7b806c79fb800f691b7acf0edb7794bf6b535655eb4d5fc31b4d33273b4800872b41a71fab399a266b35ff266b275c1e6b1f1f8aeb1838f47b158ad0fb14a7c74b141b29a
  | 8, 10 => 0xdf0b1436dee0faf3deae0fc1de9c7c68ddc41370ddb2f137dd44ebefdc851221dc5b1b28dc06615adbff73e2dbe0235adbdd221adb7c6105db747efcdab6ff36da70651bda5e734eda1ba67fda067d68da025fd3d982c8fbd963f390d916e5cfd87e9d01d7cf11d9d7c1c93cd753c3f4d6d37c15d69e5019d676da41d6494dafd544585fd41e6794d3ba0645d358ca24d2b37aa2d175aa0ed111535ad0c3bd27d0bc3a17d0ab1f49d0145ca1cf54f589cee4c42bce16f6e3cdef810bcddc3d11cd79adfbcd52d7cdcb884e68cb78c448cb694c08cb41d630cacb121cca965058ca94fea2ca32ce43ca146f43c9b1feafc98e47ffc972257ac9123a57c90dcec6
  | 8, 11 => 0xf2084b3af1dccc71f1af9c79f198da04f071128bf029aa86efb5a3deef9984d3ef7c4fd9eee8ad45ee9b0dd6ee9a4055ee18b783ed71f1d3ed03ec8becc677f9ec9f0221ec663512ec4ae460ec3c81d0ec01c0ebebeba476ebc5bbfbeb8687baeb7d2b56eb6b0ca8eb500845eb406b8feac36ef1eaac3b0bea5d0618ea4304a0e9e3dfc4e9b88a37e95ac8b5e892c0b4e78c552be76e1fb8e7125d9fe6a45857e68136c5e6527f1ce5d6a3fde5856fa9e5685c65e5563db7e50d18f3e4ee680be4d4507ee45de151e4386609e3e0a6aee3cc9162e3a3bb46e2a072a0e27df1c3e23f800ce1f09bdde0b0bd65e07b3ab3e042b81de010dfbadfcb65f5df5c7d15
  | 8, 12 => 0xff33d146fe7afba7fe5a0e72fdf4a2a0fddc089cfd1304b1fc4e4806fbd97b37fbcfa734fbadfa39fb8cf931fb3c38d9fab21684fa4e329af9392866f911b28ef8efc2edf8350b36f8037aa5f7fa7a3ef7e5a0b6f7af6be0f779aaaaf6b22f67f6a010b9f63e7977f5b49804f4ed8e48f4da989ff46969daf3c7c4c5f36e4cfcf303c3f4f27fda76f26d989ff24622c7
  | 9, 0 => 0xfe971ab2f9554771f92dd199e5f2c308d43a869fc68acfd0c43bc065c02871debc1d1430b03b1c5fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec95dbd0988575aab964e31041e44efaef6448b58423ef2c9303d084ce7242a74e0196926bf1957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2a8680c6020000055028814008c0040718080019150123020003203014604000000a0488172a8688009200e5485100124022a8b00a824805d510006049004aa2c02a09200f648405885402000000102440bd51000604900bb28202c82a0100000000000040000000000007d51000a0490080000000000007558015412401eca080b20a803d931016315007b28402c84a01000000000e100000000000000a9c6544004900baa2001c09200e550910012402000000000c2000026114008c0baac00aa092017650c0590d401
  | 1 => 0x20a8201c6020000000000008008c90a2018100000000401040020a8a0046040006406048c080086804091808005925012302000000000000200464c5100c040042804091810010d40006301000aa050246040000806038c04000a80c091808019510012302000b001024602006050d430c04002c02a09180801803140e3010021203024604000010002880800c221a091808000201812302002122a0046040060105048c04004a80407180800000541220500300428246040041514008c0400a0212829810001935006301
  | 2 => 0x8a0144040026504048c08002a8a809181001804240a302000000002220a0042508018c0800c420a20181001944240630200218a221a6020025500038c040000000070820011921500302000000000420800464c5400c040000000620820010d0080e301000320b2126040041504028c0800428040518100118008063010000c070246020065440048c0400ca21a031808018042412302000b00101c6020042406028c0800c221a07180800020180a302003008281c6020061109048c08000028084902800951000e301
  | 3 => 0x328a00c6040006406048c04008402c8498100098054123020022aa010a6040000000048414008aa8062980801805150d301000b0010246040010006048c0400c020a09181000194500630100328848046040006494018c08002c82c84981000c4058c53010002a030246040006494048c08002c02a0918100084058853020012a05024604006510d008c04000d28886980801845050d30100132820146040062105400c08008c02a03180800190590530200210a0212604002640e048c040000004051028010d43002301
  | 4 => 0x320b18a6020026454038c04002000c05181000810180a302000000001a2000000006028808000c80c071808001515412301001320b18a60200464d4048c0400868800918080019059013010002a868246020051544424c0800428800918100118008063020020003024602000180a048c08000a90a0918100180434123010028aa221a6020016002028c08002000c0718080184424023020031282a08604000000202880800c020a051810004001812302000008480440a0051140434c04004080c091810018d41504301
  | 5 => 0x2a070246020021500028c080084a28011810010902812302002080b20a602004350c100c04000101409181001180540630200218a021a6020040006028c08004c82c86980800004041220500000001802080065085008c08000c82c429810010d4001230100004070246020021500048c080084a10011810010d1000e301001328a0046020005509048c0800c420a82181000851000a302002000301c602000000001841800c021a0718080100018123020021a8600c6020026514018c040000202051028019431402301
  | 6 => 0x1b20b212604000010904881400c010a0518100184424403020000005024404000004002880800caa000918100105425043020002a2a8246040025406038c0400c2a12031810001905901302000040302460200600c5048c0400c2a1a03180801090080630200282a22126040050109214c0800c021a031808001915012301001aa6a0246020060144434c04008602c8698080000425082050018a62024602004350c400c04002a80c0918100099058c1301000b20b21a6020000000018410008c004091808010d4000e301
  | 7 => 0x200050246040065105008c08004a928091810001541412301000326a0246020026454048c08006c8a805181001180080a30200200070246020060055048c080084a108018100194414023010002a82824604001000a048c080040814091810000042109205003002a8246020046002048c08002001c091808010942040302002080b20a6040061109400c08004082a09181000004240a205000002a0144040062105018c08000a8140918100145501093020032a800246020051540434c04004ca28071808009501812302
  | 8 => 0x320b20a6020061509420c0800c2a1a86180801844548130200282a221a6020062105048c08002a8a809180801894140a3020031a8281c6020042402028c08000c82c869808010851109302002324282460400464c5048c0400848040918100109400063020021a0301c6020061109028c08004280c05181000002040a2050002a8480c6040060115214c0800c022a629808010d018123010010a030246040042440018c0800868a8011808014043505301000004082440a0046485210c08008c98a621808011920406302
  | 9 => 0x328828146040060144424c08004ca280118100099104123020021a0100c602005010d314c040084a0005181000000501220500292a420a6040042500048c080086a28011808010d038123010010a8a004604002140a048c080084880051810018142508302002326080c6020062501028c08008c92809181001091001230200288a02126040000016434804008c90209181001844340230100300a2a126040036514018c04000002c429010008521012302000008a00c4040006944424c0800c2282849810009905905302
  | 10 => 0x8001c4020000015048808000010a4210100000415042020000080824402000010d104804000022803100800005008520200000a2a104040063501038c0400868800318080000000851040023260824602000001620480800c420a01181000002501220500290a020a604006110d400c04008c10a4218100184454c13010002a408246040046485008c08004ca28031810009815412302000000b21240400464c5008c04004c88205181001495010530200308868806020053540414c0400c0212031810010543504301
  | 11 => 0x2000c4020000002048804000021003101000002540e201000008081c40200000020188080000290829010000042402202000000001420a000014442480800001aa09100800004000620200000608244020000108008808000018a011008000040012202000000101c40200001092048080000200031008000041406202000000b1824020000105048804000010a01101000000590120200000a021a402000010d400804000000084882800004300620100000848244040000115210808000002a031008000005412201
  | 12 => 0x20024404000010102880800001020310100000254122020000040814404000010403880400000a8011008000000812202000008680440200000060488080000182071008000015002202000002000c404000010c100804000002a0310100000018122010000084a10404000010503880400000000108280000500c5201000006202440200001010488080000102091010000005905201000008a00440200001140088080000228071008000003812201000000021020a00001090288080000208091008000015412201
  | 13 => 0x86024402000000040441400002000910080000314c420100000820144040000054048804000010a8010100000454c1201000004a00c40400001452048080000280829010000041402201000008488040400001454308040000280829008000041012202000008a98a4020000006038804000010809101000003501220100000a2a1a402000011520480800000800910080000454852020000042880404000010c40080400002284290100000415012010000086880402000014143080400002280110280000454c4201
  | 14 => 0x4a88240400000850288080000082071008000005905202000000b18a4020000041048808000021a8610080000450c1201000008408040400000c5100804000021a629008000035504201000002001c4020000105410804000021a071008000015412202000004282440400000850188080000082091008000042406202000004a82440a000014142080800002128010100000420022050000084a0a404000010d048804000018a031008000041402202000004a00440a0000094048808000000040882800005110d201
  | 15 => 0x8080440a00000812008140000210091028000031412201000006a00c4020000105400808000020203101000000000a10200000a2a124040000115104808000020a80100800004144020200000829024040000115104804000020a201008000005901201000008680c402000011420480800000a809101000004140a202000008402440400000d5104804000012a821010000053501201000002a01c4020000105048808000021080101000001040a2020000062a0040200001054048080000202801028000000806201
  | 16 => 0x822020000109404808000029282901000005350520100000a4a02404000010d410804000002805102800005050d201000008490a404000008100881400002000510280000255002050000086a0a40200001052148080000200091028000041406201000008a18a4020000141214808000022805102800004244120200000869824020000085204808000021a80900800004048520200000a0a1240400001404248080000100091028000043002201000008080c4020000109410808000018203100800003140e201
  | 17 => 0x8008280000000801050000000080204000000041040400000008288100000000c51010000000210204000000021040800000002008080000000121020000000004202000000000840800000002088100000000851020000000102204000000001840800000008208100000001011010000000212204000000041440400000000308080000000c110100000002022040000000310404000000086880800000000e101000000020020200000004004080000000860808000000012101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x5c0903416028150501300c120441003c03038010340c0200b028090200701805010030080100000
  | 5, 1 => 0x1205c0803c160541102c0e01408020080041a0001405c0d038080301906012
  | 6, 0 => 0xd0300c033020320c4300682f0b82d0b02b0a8290a0270982509023088100842007c1e0741c04c1b
  | 6, 1 => 0x120470344603445020081100803c0d10c42104081000d0fc3e0f43c0ec030e8390e0370d8350202a
  | 6, 2 => 0x16c30168591600315c561540f1500f04c5300c03148510685013c4e1284a134031304b03c4a1240f
  | 6, 3 => 0xc6703c3c02030198071946418c0f034031886103c08114601286017c0f15408178301745c03c0f
  | 6, 4 => 0x1e4781dc6d1d80f0c47504c741887300c721c41e03c6f1c06f1b86d0206c1ac0f0780f1a86906868
  | 6, 5 => 0x2280d2244a22087218080348521041184832080f1bc812004014c071fc7e1f46a1f07b1e8030206f
  | 6, 6 => 0x2789d0b4302709b2680f2643126097020962543a2501e24c9201c910f8082408f2388d00c862308b
  | 6, 7 => 0x2c0af2b8ad020ac06cab238aa2a4a8020a7020a61dc6d294371fca428c221d4a215848284312809f
  | 6, 8 => 0x34c13003004cbf2f83e2f40f2f0ba26c86238bb2e8b92e0b72d8072d4300e81a00cb42cc3c2c8b1
  | 6, 9 => 0x338cd020cc32c1a0c0ca034c91c41f07413320c631cc6078c5268080200d268c430cb31b01b078c2
  | 6, 10 => 0xa408378dd0f83701cdc0880f36cda020d90403c034d8020d7358d5350d300cd23441e3400d08ccf
  | 6, 11 => 0x3a01e39ca202008034b30fc0d39455284e63940d01ce438c080c8e2020303842c3800f0a4df0f8da
  | 6, 12 => 0x4c253bc033b8300f807020e503c0d3b4e13b01003cbf3ac4a1242a1241a378d93a8451142a00ce9
  | 6, 13 => 0x3f0c83ec7400cfa3e4bf01cf83dce53d8f53d0f313c13368303c8e8034e53c47215c0f36c573c008
  | 6, 14 => 0x1b87f03c7e0a0ee0208e03c234040f4006a1e89b1a8030a8b43fcc1040fe03c651841c094bf3f407
  | 6, 15 => 0x11008424dd1d8db420420e8310200f41c0d419051d00836c3b0790440c4a2e00f03cd63e4f340808
  | 6, 16 => 0x8c8c2d48c440891290f1290e06cb843408070df00c0d1fc4e1f90c078cc42c131e90a0680d26451
  | 6, 17 => 0x34a328d140f8a004c9f0c00f3ac292c8b11886144c9900c51078084481a444c20a08f0c0580ccb5
  | 6, 18 => 0x2b51c46cb70204f034082dc301291a4640d2ac40460af1280345d16454c829c07284c4294a510808
  | 6, 19 => 0x26c0d03d22484c81000f30c1e30d200340f2a51f158304540f1bc5d0340d478731ac0f03d1d03c03
  | 6, 20 => 0xbc2d158fc26826069260e80d268c9324201f06f309251f06d1908431c071546f01d240345f1fd23
  | 6, 21 => 0x11c0d1bc623f4772d0431b52b06ca200c754a89e2cd2929037034721203e2743026c244a1270c457
  | 6, 22 => 0x20860349a1b8902385d0343a228a12e48538d2e24c0d2d9034b52c23484170aa1304b168b22c498
  | 6, 23 => 0x1c465298ef068b9131374d8c83b5354d0a42fc6107933181321210c0c1314c0554bc080200818c0f
  | 6, 24 => 0x353a3d486194fc3ec741f40f0200d2e0081c0b93dcf4490084e40d3140d320033b01326c0306938
  | 6, 25 => 0x5101e50c07078305080d5041035d4003cd44fcc8034970213e0793d1f93c1283042c98218134ec08
  | 6, 26 => 0x3d4c3500f1844252cdb01c0d0954a524e55200d00d4700d4600cd9264983854525124034610200d
  | 6, 27 => 0x2ece3161513210e03cdb368f603494394030340f540f23580d3954f01c301544a3814e03cd736d4d
  | 6, 28 => 0x1fd230a84a00c033ac55548d612914020ab3fc0f3f80f3c80f040c14540f4540d2fc0326ce12e8a2
  | 6, 29 => 0x3e07a01c03330cb47c07078f60e80f3fc0d1e9533c808074c600c3e2e0db3b84a3cc1e3944a1b919
  | 6, 30 => 0x3fc7a00cd737d1434d5600cda3487d55408020081cd5426cda
  | 7, 0 => 0x5a166369675987a541651840d5900717d6300d625847a5815d57d5e5755c56d5a5655801c1055c0d
  | 7, 1 => 0x4a9755d15e01c7a5ccc25c8c2575675c5705756f00d6e01c0d5b56c5ad6a0796901d23035650340f
  | 7, 2 => 0x60d8236d5b5f07a605805fc0d5f97e54965034c200d7d5f0105ec3703d7a5e40d5e17703d765b40d
  | 7, 3 => 0x6405f63d230358e0340d5718d6300762c1e5f1776287a03c0d02189570076200d5f187619856103e
  | 7, 4 => 0x1c3e58d88035996199836c1065d9658176634b3654076000d651616302a64c03034036494703591
  | 7, 5 => 0x35a16807a67d930355e679771e99d5796d6712a6059b0349a0347a5ed77645856696f5800d6400f
  | 7, 6 => 0x6a9916a5646a15e01da25b40369d746449a00da6659a5690136597c0401003da36500d0356c5f9a2
  | 7, 7 => 0x41830356f068535dcda03c0f01cda6617766808155626c95d6c584021636c1af661ae6b5ac6ad7e
  | 7, 8 => 0x58da06d41303d6063d985dd66379b42683e580612687a01c0d6cc7a1e98d155706a181035855ad74
  | 7, 9 => 0xf00d7018f6896500dbf035be6f403609936f07a581bb48c866e9b96b1b86dd7a00d576d96003d5d
  | 7, 10 => 0x60d9a665c803c0d71c0d719c5219910a99a711c300c107082a70408570106280f0f05f7018f04184
  | 7, 11 => 0x72c0d5d5ca6400d6101063d5261c0f68184609a90206114d99155c95a98f580865d98d61ce8610c2
  | 7, 12 => 0x73c070419e58dce735606416573008600370f974041996700f035895947a61c1a6109a5c169034db
  | 7, 13 => 0x6340d6718e69d960218f5f1be041d26457c320080dd94744b35dc10035906b9d06f1b1660035bcb3
  | 7, 14 => 0x579b36d0107698b56d9b6b87a0dd7763590765250a9bd5b1d8575ca01dae75d7c759d503d65751d3
  | 7, 15 => 0x60d5e219836015e6f984779d06f80f155a97747a6a5dc6b9c65818d00c376f9720359376dcf01c37
  | 7, 16 => 0x5d5ad6fc087800f659c50355e26803645d45e87a0341e0200301c0d01c0f77cdb6b9bc1557560d68
  | 7, 17 => 0x7980f781d0625de0340f7957c661e467de378960035e101da36b80d041d10358957de0715936e558
  | 7, 18 => 0x7a9986f40d749bd6580d36c0d7a57003c860dde86a18d5d1c274807725d30340d03de75e9d10400f
  | 7, 19 => 0x5bd5e0343e00c0f7000d15598079a9579d85fde174960155c17adc06a810579c06618300c105787a
  | 7, 20 => 0x6040d021df5c19f03d66765a96d9d97b15e6e1d95840d751605807a5f1e15804170061035e75dc0d
  | 7, 21 => 0x581ef735775d83c0f80d0dc0f03c51580860340f36d9f5ddee57c0f0a9ee575ae0f80f7b55e01c0d
  | 7, 22 => 0x7980f041595840d6459f7357703dd27c56557962035896f5960340d0dcdb6f9945dc0d7c1d37bc7a
  | 7, 23 => 0x3db16fc0f0f8086f5776ddf2619595c0075c8db575777098d6f5617015e0359a00d5e1e8da61193
  | 7, 24 => 0x60c0f60d9b57c3e2680d659587b4b303d653680f59df403567705c1645f35c17761ddd7658403561
  | 7, 25 => 0x69c136d00d03df77d9706340d79c7a7d5ec63d5c6e83c0345303d8d6ad8c369dd5f81003d7866183
  | 7, 26 => 0x741d903c515798d7e5980340f5752565007021f84940357d771e80d7b42a6180f034db034075d01a
  | 7, 27 => 0x5d9bc035f860d6100d64035911e9230a9fa5bc865781039dc10340d26813585650dc0f67c24041d3
  | 7, 28 => 0x697c155b96c1d70347a03dd903df163586155bc0343e035837f57701c612cc0d041dc7f1be7ec2a
  | 7, 29 => 0x73db76580d035935c17e0359657d9601dff7f8db651ad369be6f92a0208603c0d645604a8075e80d
  | 7, 30 => 0x1e97a5e97f6ec085ddbe659766419f6455e5f1a57397f5840f036000340d0358460d7f7bc0d7015c
  | 7, 31 => 0xf9845859f1e8da805e6021870400f795845841063c0d00d607d40d01dd06700d64dc10343e61960
  | 7, 32 => 0x5a16774d6d7301003d835d1811559f03410035610f98501e020f99f0a89a635786f80d2695e26810
  | 7, 33 => 0xd6d03c0d575aa709705f9e748c3e7f1776196d0347a0dc0d36d5e2687a6c8105b40f680c848c08
  | 7, 34 => 0xfa0402170035e96c5773097e0a8c2369c161c0d01c376bd7e3080d5dc0d5d2035f9ec6f1fc5e19f
  | 7, 35 => 0x5dd9003e0757c37035700780f81999035e1155870355e8147a66970035db5bd836443e6a1b204008
  | 7, 36 => 0x75d6f06a00368530400f0f80d6d18d39db75f00d5be07021f9104db8007a805a9561770dd9739d75
  | 7, 37 => 0x5a56080d5e36d78675e061010689770a855824035d81000e0801dc15bd8d2183e0358f7800f0f87a
  | 7, 38 => 0x17dc0729f16157a03590579ee00c0d5f407719c574dc601c0d041ae635d20ddce6a5b367d7f67407
  | 7, 39 => 0x65dc05700d51c0f8318b5a5766359f041e55957565d905799082c0d021c101ce76640f0360a00dcc
  | 7, 40 => 0x704086f5c95c1d10340703d76745b50340d0400d1e9980348614dd303cda645cd616017480d1e808
  | 7, 41 => 0x358b17c0d6a07a7f8da6f00d64dae0358d7d5806be0600e04575776180f36c0d658037bc0d6b9bc
  | 7, 42 => 0x57c2a635e08340f6447a6285f671906007a14ddd6a5d97198f6658d5dc035c1c00200f73dc401d65
  | 7, 43 => 0x5dd8d021ed0343e0358f659bf64c076400d07962614106516760d611e9d4570530340d6c17200c0f
  | 7, 44 => 0x340d83c0f6620e6f0c25f00d5640f6cde9671931e82a00d96034030f97e5d03706991580c21e977
  | 7, 45 => 0x3081a5de102d01e0355e5f17e6ed5e03c0d17c0d0419403d575f1ea041bd6d577679915f190635ae
  | 7, 46 => 0x7ddc40341073d6003da91e9b36e174581775641000da90340d7189a5817a83c080340d219d8659da
  | 7, 47 => 0x5b1c95dc0d6b95c6580d0340d2199260598644086616b6a40d7b97703d7a1e9605ddd95e9a9579d9
  | 7, 48 => 0x6a83e01c1068c086a8c26180f844db5d87a6c09a790db36da5286015bdca035655cdbe8109a74d83
  | 7, 49 => 0x1c0d368db651be5fd846b1596f5de74c0d7e0100f1f15f2136f5af0418d58d7c7381074d7c74612
  | 7, 50 => 0x581a656db80357f655836016e6f5617c80d1e9d25d99c6f5960409a6b80721a0f00c86705d36f5c9
  | 7, 51 => 0x1e100356664c0d57d8248d9d0347a765d9785da7005503d61855777bd9d57da7021e01540d6ce14
  | 7, 52 => 0x5f09a5d40d6280d595735955f041a304d472ccc863571035d97d407761655f40f57d6003c0f1056b
  | 7, 53 => 0x724087916d67dc636c7a218da0f15e6017e74175040070357b6b5a36440857c7a0a80d69c0d5756d
  | 7, 54 => 0x646176a5890341051e16658c25a5b56240d0f8105781060c105840d5dc7a5480d5e9d06f80d6e552
  | 7, 55 => 0x340d5f15c5819e6e1eb571616540f7f010185fb0dc0d5486161c0d611740347a5bd92671cf705e9
  | 7, 56 => 0x584105d80f80d875bc3c581b95800d03596035d958d5e041880f9657d166659d0585776619448c9a
  | 7, 57 => 0x400777c3c75d7003c3e0a95c2cc106b9da03c0d0207a5bc0d658106440f59977040105d9c4035f8
  | 7, 58 => 0x69a195dd77771a45f200035655d9ee03d7701d5e7795e7700f74e185ddc1021735ed5e6e80d66d91
  | 7, 59 => 0x610085c5fa63c7a0355e034106b5af03c0f035ac269d21e80f7f9826a5985c5c6218070355e0dd76
  | 7, 60 => 0x64dbe5d9980f8b3794da62d607884100d9501c1e5dda95780f03d60704b35800d7ec105dd8767d84
  | 7, 61 => 0x3d8d659bc5dd5e6e95e1e87a00d7758177634557d0db5818f7457d7ac076a1df781c21e97e58183
  | 7, 62 => 0x1540d67d77641cc6580f74c0f7d970701d203d927e199561940340f636031e9916f80f3681067dbd
  | 7, 63 => 0x41e06fa01839940419703d6a65d74035ed5780d7642a841775bc0f61dc000c1e611bd5bc0f03d60
  | 7, 64 => 0x145d0021986b89a36e036342a5c007765e01545f1e80d5dc5561976369fa36c086609a63d9661158
  | 7, 65 => 0x6180d36d7c0358e5cc107000f03c07749d27047a5795e36de66100d57d90035f9675a681807660da
  | 7, 66 => 0x21db020510407a1e9cf6f80f035b75ddc00340d76803219c00349a63c10321d603c550dc0d7f810
  | 7, 67 => 0x4d850360a571ec64c7a6f9760415c611ae6455e3680821810035a900c8665990035600342a0dc0f
  | 7, 68 => 0x5e807594038100867cc878d77145de01d9157989644107912501c3e74d896557e7ec1069dc0641e0
  | 7, 69 => 0x79f6571ae0dc410a80d619bd700db035d3034087d18d6447a01dd3035607ac9a51c3e7319c5a9d2
  | 7, 70 => 0x579776400d7300f57d9b5d9980357a03483641997e1946e40d0219b635995d1d2581968696f02010
  | 7, 71 => 0x659641e80f5dc0f03583581705f20604d900ddd9635977498e40d6073d9067dc175855665d200cda
  | 7, 72 => 0x1455e5d9f07a9ef56c0d2693800c7a0340757db0578db7e5fa03cdb7015f5f95c6e9ae5a41a035d6
  | 7, 73 => 0x185be021ae5d1782680d83d8f430db0357c03606565756b97f6940f30a102198403c0d219ae0219f
  | 7, 74 => 0x358636c105857a641bb7380d36c075a161731e3034107c00d041b85de185c1e300c9a6742a615a4
  | 7, 75 => 0x79c0d3096d7c813571a36012a6f9be68dc10218c5c16114c0885dbc01d2300c5336d6774e1b1e97b
  | 7, 76 => 0x1e9ae671eb5fe1d6a9f87bd595d80d5f8086440d035777380d67d59871f81e8037c15e0357f0f9ef
  | 7, 77 => 0x1e9968789a3080f74206
  | 8, 0 => 0x422a8b22b01e278aa298a22704222035f801c7a6fa2601e257e1c18900d0422388a218821f01c0d
  | 8, 1 => 0x8a6298ca2d0400d8c2288ae278c6298c00701e295de2f040078940d7e22e885be87e2a7e0078922d
  | 8, 2 => 0xfa328840d8c80f8d6340dc3e8aa358c63687e2f01e350de3087e348ba1f8c63401e3389a2e03d8d
  | 8, 3 => 0x8b2238d18d0362e1ea2104223041f801e2388e2b042368de2d8a4077e007881f87e2268a23403407
  | 8, 4 => 0x8ae308d62f8b22f035f88bc0d01c0d8cc7a8d80789e308a007882218900d01e388c628041f88dc10
  | 8, 5 => 0x36348940d01e398a5be034378b23160e2e8b4078800d8822e8d83e8c8108aa378e2248ea2d8e407
  | 8, 6 => 0x1e3b8d22e8822589e2b8d237035be01e338c2247e220898078d40d8b98d8ba388da3b8900703407
  | 8, 7 => 0x8ea220423a041f8036328ba348a80d87e318be348ae2089223040108c23b636298ba348f2227e238
  | 8, 8 => 0x886378980d0363601e3001e340fa3d0422989df88a22a8b1f88e6248f63a8a6268da328c40d8c807
  | 8, 9 => 0x8be2f5de24896237e0108947a89c078903e0de240363b0fa3789e278ea2f8cc0d0de340de358b80d
  | 8, 10 => 0x892348e2398b23401e1f8b43e7e21f01e2e88a1f636308a62f01c3e042298c6328a5658962e03625
  | 8, 11 => 0x8ed838858d6fa3a8a00d8861f8b6218a80d7e2298d22e8f2268b00d89a2589a388d00d8d2240400d
  | 8, 12 => 0x34108e6348e62888620888100340d8aa3001c0f8800d8ae348b62c6363d01e268e23001e378cc0d
  | 8, 13 => 0x7e229034075de2701df88b8108962e8ba2c8e6268ac3e8900d8bc0d01e247e0378f4078ea258cdf8
  | 8, 14 => 0x5de310362b01e2d8ca360363603c100362e89d8d8ba2f8cc7a8b23b87c0d8ac075963a8a2318822e
  | 8, 15 => 0x88220886200fa366363c8c8078823a706378e00d01e228ea20042308e1658be2f8e22a034108a226
  | 8, 16 => 0x8900f889f88c6388f22903e248d6340422a8923760e258800d8b40d03e2489e2401e211ea208d229
  | 8, 17 => 0x89235034375de2a8b43e8c6268a6250362360c0d8b80d8e40d8a632882308ae1f8a40d8a62f01d77
  | 8, 18 => 0x8c2298de35042378ca3d01e3988c0d88a2e0422f03e2a8e6298da210340d8e40d036278d1f80400d
  | 8, 19 => 0x42318e62d8b63b87e300f9c188e2e8b2277e0070de208d22b8d0070dc0d8e23b01c0d8822e7e007
  | 8, 20 => 0x8de3b01e321e9f85de3a6362f889c18da338c80f5962e8b6248a22f5de270dc0d88e227e2340347a
  | 8, 21 => 0x8ba308ae2688a2e8b83e0f8107e2348800d8e9778ac3e8f0078ac108e4078e2397e1f88de208d227
  | 8, 22 => 0x1e281ea288e9c18da368ac078ed6501e2c8923101c3e036240362c01e2c8d22e8c5838c6248ac10
  | 8, 23 => 0x8e6298dc0d8d22c01c078880d036258ce378de2a8e6338e23b042248d80d01e288da338d03701df8
  | 8, 24 => 0x8b40d8d221042298ea26896258d63b8c00d8900d8ea2e8b47a882288822087d778823a036358a62e
  | 8, 25 => 0xde3b03e29
  | 9, 0 => 0x3e0dc3e0f83e0f8370f8370dc370f83e0f8070f83e0f83701c3e01c370f83701c370dc37
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 4 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 6 => checkCutEntry dom_44 roots_44 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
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
private theorem z6_320 : ∀ i, 320 ≤ i → i < 323 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 320 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 323 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320)))))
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
private theorem z7_432 : ∀ i, 432 ≤ i → i < 441 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 432 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 441 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)))))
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
private theorem z8_144 : ∀ i, 144 ≤ i → i < 155 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 144 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 155 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 18 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 2 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 18 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (14719105500956389376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [5, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [12]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [1, 13]⟩, ⟨.and, [15, 14]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129161__k11_aux

theorem PEqualNP.Outside.V_meta_129161__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719105500956389376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14719105500956389376 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129161__k11_aux.upper, PEqualNP.Outside.V_meta_129161__k11_aux.lower⟩
