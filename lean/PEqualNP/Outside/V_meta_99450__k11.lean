import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_99450__k11_aux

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

def dom_91 : Nat := 0xf0f0f0f000000000f0f0f0f
def goal_91 : Nat := 0xffaaff00ffaaff008800880088008800ffaaff00ffaaff008800880088008800
def roots_91 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xfffafff0fffafff08800880088008800fffafff0fffafff08800880088008800
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xfff0fff0fff0fff0c8c0c8c088008800fff0fff0fff0fff0c8c0c8c088008800
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xfffff0f0fafaf0f0ffffc0c000000000fffff0f0fafaf0f0ffffc0c000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ffaaff00ffff880088008800ffffff00ffaaff00ffff880088008800
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0fffafff0ffffc8c088008800fffffff0fffafff0ffffc8c088008800
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_91
def pairsG : List (Nat × Nat) := [(3, 11), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (17, 81), (19, 27), (19, 83), (24, 88), (25, 27), (25, 89), (26, 27), (26, 90), (64, 72), (65, 73), (65, 81), (66, 74), (67, 75), (67, 83), (80, 81), (80, 88), (82, 83), (82, 90)]
def r1sG : List Nat := [3, 8, 9, 9, 10, 10, 17, 19, 19, 24, 25, 25, 26, 26, 64, 65, 65, 66, 67, 67, 80, 80, 82, 82]
def r2sG : List Nat := [11, 72, 11, 73, 11, 74, 81, 27, 83, 88, 27, 89, 27, 90, 72, 73, 81, 74, 75, 83, 81, 88, 83, 90]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [73779272289096, 28670287759371, 90241994803281]
def xsM : List Nat := roots_91.map (· &&& dom_91)
def goalM : Nat := goal_91 &&& dom_91
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x7083f37a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000f0f0000f000f00000000000f000f00c0c0c0c000000000c0c0c0ca0a0a0a000000000a0a0a0af0f0f0f0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 92 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf03fc0003e3ece31b10d8dcdffc000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf93fc0a6febfce35b55d9dddffeb6a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_91 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_91 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_91 == dom_91) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_91 goalM u ys) : RunD dom_91 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_91 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_91 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_91 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_91 roots_91 goal_91 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_91 goal_91 := by
    have h0 : isConstB dom_91 goal_91 = false := by decide +kernel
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

end S_91

theorem low_91 : Lower dom_91 roots_91 goal_91 6 := S_91.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f0, 64, 68)] (by decide +kernel) (by decide +kernel) low_91

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (34, 38), (35, 39), (35, 43), (36, 38), (36, 100), (37, 39), (37, 101), (40, 104), (41, 43), (41, 105), (42, 43), (42, 46), (42, 106), (44, 46), (44, 108), (45, 47), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (66, 70), (66, 74), (67, 71), (67, 75), (96, 100), (96, 104), (97, 101), (97, 105), (98, 102), (98, 106), (99, 103), (99, 107)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 12, 13, 13, 14, 14, 14, 34, 35, 35, 36, 36, 37, 37, 40, 41, 41, 42, 42, 42, 44, 44, 45, 45, 64, 64, 65, 65, 66, 66, 67, 67, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [11, 68, 69, 38, 70, 15, 39, 71, 72, 11, 73, 11, 74, 76, 15, 77, 15, 46, 78, 38, 39, 43, 38, 100, 39, 101, 104, 43, 105, 43, 46, 106, 46, 108, 47, 109, 68, 72, 69, 73, 70, 74, 71, 75, 100, 104, 101, 105, 102, 106, 103, 107]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [109045631830084, 109045042857032, 8122490308676]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xff00ffff800000000ffc07ff000000f03c7e0fef0f00e03f18f9ccccc1b30c6e5ffff000000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff00ffffa0048aaaaffc27ff215555f43dfe0fef0f05e97f5af9ccccc3b31cee5ffffa9684b596
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(4, 68), (5, 69), (6, 38), (6, 70), (7, 39), (7, 71), (16, 48), (17, 49), (17, 81), (18, 50), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 55), (23, 87), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (64, 68), (65, 69), (65, 81), (66, 70), (67, 71), (67, 83), (80, 81), (80, 84), (80, 112), (82, 83), (82, 86), (82, 114), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115)]
def r1sG : List Nat := [4, 5, 6, 6, 7, 7, 16, 17, 17, 18, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 32, 33, 34, 34, 35, 35, 36, 36, 36, 37, 37, 37, 64, 65, 65, 66, 67, 67, 80, 80, 80, 82, 82, 82, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [68, 69, 38, 70, 39, 71, 48, 49, 81, 50, 51, 83, 52, 84, 53, 85, 54, 86, 55, 87, 48, 49, 38, 50, 39, 51, 38, 52, 100, 39, 53, 101, 68, 69, 81, 70, 71, 83, 81, 84, 112, 83, 86, 114, 100, 112, 101, 113, 102, 114, 103, 115]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [108951815598118, 108951060623441]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00000000ff000000ff000000ff000000ff0000f000f000f000f000f000f000f000f0cc00cc00cc00cc00cc00cc00cc00ccaa00aa00aa00aa00aa00aa00aa00aaff00ff00ff00ff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff000fff0000000fc0000fffc000000fc0ff03ff0e3803cf0e3ccc036e32ccdb2fffff00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff900fff556d4aafe44abfffc05549bfd4ff03ff0e3827cf0e3ccc276e32ccdb2fffff900aa92b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 7 := S_119.noCircuit

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f000000000f0f0f0f00000000, 16, 48)] (by decide +kernel) (by decide +kernel) low_91

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 11), (4, 68), (5, 69), (6, 38), (6, 70), (7, 15), (7, 39), (7, 71), (8, 72), (9, 11), (9, 73), (10, 11), (10, 74), (12, 76), (13, 15), (13, 77), (14, 15), (14, 46), (14, 78), (16, 48), (17, 49), (17, 81), (18, 50), (19, 27), (19, 51), (19, 83), (20, 52), (20, 84), (21, 53), (21, 85), (22, 54), (22, 86), (23, 31), (23, 55), (23, 87), (24, 56), (24, 88), (25, 27), (25, 57), (25, 89), (26, 27), (26, 58), (26, 90), (28, 60), (28, 92), (29, 31), (29, 61), (29, 93), (30, 31), (30, 62), (30, 94), (32, 48), (33, 49), (34, 38), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 52), (36, 100), (37, 39), (37, 53), (37, 101), (40, 56), (40, 104), (41, 43), (41, 57), (41, 105), (42, 43), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (64, 68), (64, 72), (65, 69), (65, 73), (65, 81), (66, 70), (66, 74), (67, 71), (67, 75), (67, 83), (80, 81), (80, 84), (80, 88), (80, 112), (82, 83), (82, 86), (82, 90), (82, 114), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 4, 5, 6, 6, 7, 7, 7, 8, 9, 9, 10, 10, 12, 13, 13, 14, 14, 14, 16, 17, 17, 18, 19, 19, 19, 20, 20, 21, 21, 22, 22, 23, 23, 23, 24, 24, 25, 25, 25, 26, 26, 26, 28, 28, 29, 29, 29, 30, 30, 30, 32, 33, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 41, 41, 41, 42, 42, 42, 42, 44, 44, 44, 45, 45, 45, 64, 64, 65, 65, 65, 66, 66, 67, 67, 67, 80, 80, 80, 80, 82, 82, 82, 82, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [11, 68, 69, 38, 70, 15, 39, 71, 72, 11, 73, 11, 74, 76, 15, 77, 15, 46, 78, 48, 49, 81, 50, 27, 51, 83, 52, 84, 53, 85, 54, 86, 31, 55, 87, 56, 88, 27, 57, 89, 27, 58, 90, 60, 92, 31, 61, 93, 31, 62, 94, 48, 49, 38, 50, 39, 43, 51, 38, 52, 100, 39, 53, 101, 56, 104, 43, 57, 105, 43, 46, 58, 106, 46, 60, 108, 47, 61, 109, 68, 72, 69, 73, 81, 70, 74, 71, 75, 83, 81, 84, 88, 112, 83, 86, 90, 114, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [108980886783048, 48507850394406, 90585860616273, 108951815729702, 109045631830084, 108951194841169, 33085514271243, 7890343243814, 90259241780305, 108976596388680, 90255150434372, 49577295033382, 108976591815752, 40781204687654, 107812976216132, 8122490841156, 73698055300676, 33085514139659, 108951192875089]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 6 => 78
  | 7 => 882
  | 8 => 860
  | 9 => 58
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xd841f88dd407f69ad12d4ba0c98b5632c405e489c067cfb8c001035dbe74452dbe425b80b96108cfb1c02771adf4fb33ab83590aaada023ba402870aa0827e779f9c75c3967649b991f94e098cf978fa8cdb9e198c54d1df8b72df2389c0b7f581cd50d4800e85d47c96f7547becda7a789afcba75dd8f62743815e571ceec956aab71546a4454d967721c61660a52e65f4614385e0cd01e591270ca591066044eb7ca424173127e4110b95f3d641b4739de84f139470a553788f9e63701c371319ed20f30d6b87e2c0753bf1e572e2b1cfc34231bcd58601bc3144119bd6b5618d7a5ef17f6bf5a1210e220109ab5fd0f1db23d0e80222b0711e34b03eb20ac
  | 6, 1 => 0xfed3f6a6fcadcda0f7be7622f56d71d5f1cc5bebefcc790bee78163be9ea7e2ee8d382a8e704dad0e6c9c847e6aa2290df4548b4dd939596
  | 7, 0 => 0x13a9910b138e4896137d159a133976fa132f3bae1320f996130cb9c8127d7552125300e012373fbc12344f22122a5076121b1c3311925abc1066cc86101329a20f4c529b0eda3acc0ed0b87e0e9ae28d0e51954f0e2613790e150fb00d5877940ccb350e0c0f1ef80ae9daa00a6e173a0a43a2c80a3cd9290a35e04f0959526e09380fd40929abb708ec05ad0891d3ec085e96e207d835b807c4f17b07b3f6a5079d593f072f7f9a067e8d7006702c4b060a6a3f05adbcb604c274a204bc7839046c56c70407a16f0402e11603d63cb3037b898703460249031902ed030ddf9002dd727602d6b59702a8b174012a1b3800e7463600e3454100ddacaa00bd3370
  | 7, 1 => 0x28a985ec289b38a42891e9e228727a442831dca6282aaa3b27de9f9a27999fb32757f5d6274327e326bde4b6268b5817267a268c265d765726041914254d36b024b8a5df24b2ba8123daaaca237cdf752378220f22fe1ce92290d028228d49a222776461226f8be6226d89732239875a221de1df2206bbbd21758c3320d44a1520a9d5a32014f6c61f989a2d1f732c101e99ebb21d1043301cf51ab41ceaccc41cbc460c1caf01861c463f541c1b4f211bf5e1041ae511771acdfe8f1abab82519edad7f19352012190ee44f19011df918de9e0718a60c7a17bf34b417bbf6e517ac0ee3174d7911166030cc161db57d15e1007b158a5a4a152fb4ee14bc4ede
  | 7, 2 => 0x38a299ca3852cac137dbbf0e36e9b4de36c2c61036ae2358366f70bd363adfb735fecd0835c4d8d83568e1ec35001e8d34fe19b3347febe234169700341521d833fc8fad331534613300750432dee43232988ce5328181fc31b3a37731aae3a531400f6730e7574830c1874830166e862fce003c2fc6405a2fc3c1782f9746aa2f3b37e52f3605002f2ce4cc2ed47f692ea2529b2e2d98992df7d7e62dc3e1b02dc2dfc42d8598e42d3c4e342d13142b2cc663a72cb24ee02c6000622c46766c2c09cb8b2bb7946e2b6264c42b51879f2ad468722a9d14172a994cca2a97ccdf2a80bb2d2a4e6ff529e3487529de0eb129c1f91429872c71295b615628e73446
  | 7, 3 => 0x4c37c6724be2eb4c4bc883e84bc468224b526d134b4d97c54af7ca634add0e754ac5b9a749fd1e334982a83a4966a7df496638ed49485ef2493c11254935f30748eba98648d1af47484b38dc48471d1646dbfe324653db0b4634331744b8afa1449cab7f44904b14446036eb4434ab20438943f443504fd4434e2aa4428bfec1427d6d00421dfd194128b85840d7e2fa407589db4062af31405c40e340383abf3ffb2f713fc3efb63fb540213fa462ac3f4cc78b3e9e3d9f3e5784fc3e06d4c33da1925e3d6d90453d459d153cdabede3c5a87423c338dad3c1464d73b6cdcb23afaf7193ab1f0823aa679b93a67699539fa21cc39b52a9d395d73d2391876fc
  | 7, 4 => 0x5c539b3d5c16ec3d5c09abb45bff5dc45bf9ce315bc1c96e5b5bdba75b2f385c5adb56825aca6fb35aa9b1995a9addfb5a6816945a5319465a25d20559b50b9859775ad4586024035843081a57a5037157994cfc577cac4657725e565756bf3657258dd656f9ffcb56eacb8856e7dcee56d087e555fa010c55db6cd454e2d8f7548979ee54357bce537e13f9532618e5531d996652f9014652f4068052bb119b51b27c0b51920652513ee176512fad33510ba27b51057281508cb8125000f1064fee32ef4fa2491a4f69438b4f56601e4f3dc68f4f27baa24ddd2f934dcababa4da15a284d9065bf4d2560234cdeec904cafc42b4ca2adc54c940c4e4c83a5fa
  | 7, 5 => 0x6def1a866dbd23816da735336d71e4736d25bd346cf2899a6c6033e76c27a52b6b828e3b6b4b174a6af397156addca896aab71546a8fa54c6a42d5ae6938c5786921447669031bbb68f9e0c368e33480688104866861f12767cdcc3e6770f19467607f7d67479495666eb6fb66028f3c65a3f96a658cbf666537c72564e7d4c564e4a61b64b2fce36403b6576401096263f6989a63e67dd563dee6086368653462fa3f2962d50a1d62be1fee6281343861c4ca0961ba7c19612b986860ad96c66077c58e60156c6f6008f1465fe8db155f7f5aa35f57bf115f2c42f95e6694185e5e75555e3f459e5e24b7b15e0501665dc52a045da43b845d6411ef5d2738d7
  | 7, 6 => 0x82649a208225cf0181f99a168159c9f080b9fb4580b9885780b0623380a90889809ab38380761e00806bd010804426fb800163fe7f16c98d7ee6df907ed72b9e7e61588b7e1cc0b37e1a41d17d6d98b07d6c15fc7d16a8c67d0d2faf7d0a8db37cfd474b7cc9d9287c0960437bfbc7d07b8560767b6994847b6057077b4e07a07b3f20127b3cfa317ac5a42979f6d08479d4591d79c76d9279bc33b478bfda4378804a33772179ca7713c9a1770b5dba7708dc6a768628ac767e664a7654765275fe789e75ae762f75ab53c2758401bd74cdec9b73a42ebe7318b3507316609d72d6cc9f72cd55e7713c407e708c04e0706079157020e91c6e295eb96e13b009
  | 7, 7 => 0x96bb7341966ea3a3960ed42695ee5489957fab21945b6115932af30191d10b0191bbdcff91890b869127c9dc911ea9a89113a2ba909417778ff1716e8f9568fc8f599bbe8f08cbd58eec82708e9fe9448e0bc07a8da15e9c8cd964bb8b7973b78ad8f9228ac96ee189f3052f89e1cbbf89da4aa789d827e989a815928956a05b8951777288f93b3988b9864e88afa992887a3a628850a225884118f6881f9cfd87f5ddf087ef607b87e64047878a31d4875bae1686a47f5d868e90528676cf7185325e86852758b6848f9194847892e484554d61841c76e0841b593183fff40483b5fb2483ad5b258327345182f8a7a782e3420f82af60f18278ac3382782715
  | 7, 8 => 0xa8cdcb30a8be96eda84c7657a8492c8aa82b1c4ca80442f3a7f7c580a66f9574a651fbc7a5d11986a5b70c88a586cc79a3fbf24ea3ba5e21a3580502a2d4b0bba2cdcad7a2ccd645a257c8cfa1d88848a1d49452a17419bfa13bc272a12ecd69a11191f4a0c97d86a0a7792fa090027b9ffe549f9f5f6e149ef5815a9ec525f09e40d3f99e0b91d79dede79d9d94ea5e9d693aad9d6834e89d4924db9d1992669d12b76f9cee39879cec36ec9c5cfa4a9c542b6c9bed21319be15a4e9b9baa649b7673659b11dea19b0e5f319a8db0ae9a552cae9a3f7dfe9a1ae87b99f0740999e8f17699890587995eda82993a630598d1428797acbdb1979656a297202e20
  | 7, 9 => 0xbd816734bd55d176bd3adb21bc464da1bc1796e1bbe8989fbbd88bbfbace1b3bbaa00935ba7e2584ba1b9cc9b96e7122b95f0b21b9279b05b89a4bd5b7fd40e1b7d46b43b7ae08a2b7a1f54db77241e9b7599c14b739b4d9b72f2cf1b710088cb665f7e0b61d94e1b5f12616b5c738d6b564c3ebb55bb435b530286ab525092eb4af6017b398956eb32dd002b2df2d80b2de4f3db2c32d25b2ab907ab17be717b1225d74b0e010e0b0a89646b07fffe4b03607c1afa095e0af24759cae98a93cae59e497ae46bcf3adc0bf04adb2e3d5ace5c93aacd93693acbd1471ac9d4b7eac5bd2c7ac52b293ac013418abd70eb2abc7603faafa63baaa1d5a1ca9c19100
  | 7, 10 => 0xcf007eb0ceb9c2d7ceb9b6ddce143b7dcdfbec0acdd1fc9ccd745317cd679067cd3d5fe9cd2dcdf1cd12eb77ccfe52cecc6437cccc3ce952cbedf5bbcb82671bcb214f4fcb0790c2cab5d486ca72c962ca5f237fca148ff1c9f7080bc9dbe0cfc945605bc8c84686c861f688c820d431c7c73524c71ad989c68757acc639282cc56630fac55a2a10c54238eec4af9538c47e3942c477d02fc45af3f8c4418cf6c43be9b6c412c2bac3b68ee5c3376a2fc3246cf4c2ad4645c219e298c1ef4465c1dcdf04c19d0f9bc18604b2c1609695c0ff2c16c0b3447cc07bc497c047c27ebfec9735bfa908e1bf87f530bf7ad17dbf55d6cbbdfb7090bdb64b1ebda6d551
  | 7, 11 => 0xe16874dae123dac1e0943642e02ea024e01c9ac7dfcc4edcdfc27458df565032df0f2d53df086da2def21a63deea97d0dedefa8adede42f7debb9e04debad3e1deb8a0cbde096a95dda7b50cdd287543dcd42ee6dc9f5b07dc40dd8fdc3351e5dbef145fdb8828b0db4abb3edb3e52f8db126aabdae8fa02da89dfb6da208f12d9ec8cf9d9c529f5d9c403e7d8c02ba6d8034276d7b9d970d74fbb92d74b9fccd72631afd71006a7d6e6c563d682427ad633f60ad627f433d5f04245d4faffb6d4a27a0dd40d082cd3a10dfcd3984e2ad34bb2d8d28a48fcd27dc9bcd2306997d1b12bfdd1a91410d151425bd0a2f2ecd02833bacfc1de9bcfc159bbcfb91ec9
  | 7, 12 => 0xf4a16f80f494a606f48dc47df3e928d1f29d48ebf264f621f1ee5b8bf1b5788ff19ff405f0c94cbff0befecff0af8180f05a6807f01e2c64ef9d34bfef3ced16eed6a05cee5c41c7ee232b98ee0f2c2aedc8dd90edc280a3edb5ee6dedb1d2a7ed8889f2ed4a3ecaecb2d012ec756757ebfa5a3aeb951f24eb9028f0eb477ce2ea86bbddea43a18ae9d6bf0ce9d2a346e95de944e927ea22e8a85c02e804970ae7d97a98e776c717e651a75de618b202e5fe8281e5fd3d0de5ef4e3ee5d3c32de5246e3be4cb9d88e4a125cde485ba91e3e75bade3d9d697e35afae6e32084a6e2a2270fe28c785fe270f368e267e2dce235ebd7e1e899f6e16b748fe1693461
  | 7, 13 => 0xff86af3aff39d38cfe172c6afde20363fdb3b671fd69f4c2fcef2995fcb7da38fcadcda0fc821ce0fc792c06fc6db308fc64b55cfc5978d2fc558119fc09642efb7aca63fb2c27e1fb0291e7fae590ccfacff10dfaa06856fa6b5027fa63eaaefa5467bafa3124d5f9f4b883f992519bf94e73fef8e4b3acf8d8aad7f8d54773f8cf0298f87651b8f84907b6f7fd7f57f7bb82e7f7aedcd5f7ae3510f78595cbf7716ffdf72cb833f6d24ef4f66e5f27f6650233f64e45d9f5cfbdb3f5a78820f4f61812f4a87c20
  | 8, 0 => 0x11aa665d11a74fbc1147512f1134d98b10cf47f7105fae6e100673930fd78a7a0fc3b1df0f6354fd0f3fa5900f0eb80d0ebf39420ea2ab780e0eabe20df8ccb50dd52f760dcb36fc0dadfa5a0dac57240d3268a60c773f860c5d09e50c51f0e90c0d30c80bfe0a830b0609310ab35a530a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a165c0409de22d1098434f408f35af2089092cb0833f08107c4f17b078c2302074f616d072f7f9a0703f3cf069910f8068a0226053879fc04d9263804c06354039fa6b50335e21d030b9f2e02c61e3b02aad2c5029f3d03025d084f012c9525011ae94c00e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x2617efd52603f20d25eb3ab6254a64ef25050bbd24ebbc0224582c84237cdf752337f35b224ab55922406769223364cd21fceae3211ed87820d53b2f20d44a15209f67772073dbac1f598dcd1d6cc1251d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401c4f95081c429a3b1bfa5e071bcad3701b7a5e6c1b3c369e1afe2ed51ac0a6871a8a871e1a69146e19adf7131935d7e519056fde18f6971718d249fc18c949bb17beeb92179e9253175364fb168f19c115ecdf7b15c9f8f4158a5a4a1526407d13e03d4013b9b29913b0aa6913a6229013753dcd13741cbf136fccfe13172ba712afea60127e0843120d0f3e12034bf411f56dd811f2fca4
  | 8, 2 => 0x36b8da2f36650291360b263135d682b235758c3a353ad8eb351f28e73517af453415ef49340a2dc33380ffa73320e7c332f7a626326090e2321af59831cd2cc231a90883316461b03152d1b930f8a76830ef0df930e2f8b830be6335308c6c302fed1c872f2a78582efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812de250752dc2dfc42dbc729b2d9095e52d85324f2d5eedfb2d3e919c2d121e5d2c54b4db2c07c3d52b7606152b61d0852b1fd4852adb030f2a92cbe42a709c152a6571862a4383fa2a23fcd82a134ad929cf964b29c1469029bd37e2298a64c9292cd5a028e43b1e28d33cda281f543527b71d7427700177263c19f42629e4ba
  | 8, 3 => 0x485d335648262bfc47aa8650479eb2bf4747e7a84732c7a14729fcca4719203d467d24f346710d20466ebc01465f8381462e36a1460f732745c7f056454ab35b44cc331244bce07c44a1f9124464ac9d43cc6717438943f44328eb01431145a44273a13c4272782d4210a9cf41ee0164416b83fa4129e34b4127055141063c8740c7e70740bb7374404f1c0b404bf1993f6bf1183f2081f13ef803273ea9d6383e8e344a3e70b6583e1d5bad3dd5d1c13d4653de3cecc7523c5a87423bef7fd43b6409d33b20111c3ad1ad2e3ac240543ab90383394fb8b438e1339038b59803386f3fd63842a06a379bce5137933a5537839df3375cae673758d8c136c21e23
  | 8, 4 => 0x5df314645d9313835d220a4f5cf92bd15ccd19515c99a7b05c8529465c4f4d0e5c2d37a15c09abb45bc117205b642e405b5f44915b104e755abc8ed05a718fc25a659f515a3189ca58afec95586cdc5d5852fa175709eed657071c3856e8bb2356bc14ea55ca6f1f555817c95531749d54faa4b654c439e7547a381d53064a7252f4ce4052c7434052bb119b5288adbf51b693ab50a5f51e4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984ddd2f934d8b8bdc4d1f0d0a4c976bcf4c197ce34beff0934bc883e84b9cd3284b8bd0864b7de2204b68370a4a3e124249d14abc4999d4f84982a83a493fdda948c49ed048812873
  | 8, 5 => 0x709f29e0709007b36ffad12e6ff842d26fe72bac6fbcfbd86efb5b9c6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ccba2d86c6fb5386c3fb0cc6c2af9786c21c35c6bdfc9916aad1ab56aa615616a2305c369a020e96990f250698745fb6921447667c38335670c27f966a00faf668492776633c4bb65a3f96a658d4dec6589e6d065386bc5650d0185649c97a1648b31c7640b0b2163edca6b63e0daa3632cf89862e4a8246256236e623d59bb61ea5a3f61c4ca0961aab76f61437d3a611f4c9560e2837260de9ed75fe8db155faa0f485f42f66a5f2c42f95f09e6af5ed814615ec4e5225e76f40d5e46c38d5e39d9dc5e10b92b
  | 8, 6 => 0x800a23d0800163fe7fd0a08c7f3218677f07cb617ee8f9c37ee6df907eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17df89e587dbe67387d7af2fe7d6c23487cd1c3137c5139427be7163e7be224367be06ce07b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a4a86af79fe75a079eed83c79eac4a4789c2ad6781bbe8877a9b5ef7761408c771805597703944876f5200b769239d87656ba3b7610422375ae762f75a33844757993917546e97a74a1af3c748f851c744b2fc67433b9e77432ac4a73f5bfea73f2d57473d6544573c806ee739aba4d72f0848b723112c2716e180b712e11c770c409cc
  | 8, 7 => 0x925f47ca924c0e4492271bc392251e7691890b86916cbbed913ca0a890bdf7529073265d904481bd9016997d8f7e85b78f76f72b8ed83cbc8e6174548e51afca8e158a828dbb17a38d8d8c8c8d7d2b808cf9d90f8c564a1f8bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a59084f8a31c075891d8b73890870db887fc3178836d176878f7c00878bfb77873abcfc873a781286f6d09986ca8c49869920c38679d8ee863e8dca85e9baae8584a56f8552cf1784a4eb09848e733984833e2e847d64f5846c584a84554d6184515c62843c7a3583f51b858379858d8335bccb8315e72a82912c5381825f1680f8674380bf2f2980761e008059a252
  | 8, 8 => 0xa7b45779a7325707a707e295a6ccf1cda6c36e48a6b6a45ca69ea38aa693bdeea641cd3da6132c8fa5efcd55a5bb94fba5b90342a5979a20a53e5d47a390573ea35d48d6a2f22a65a2dc573ea2856c09a22ad984a1227608a11191f4a0cdf1f5a01ea3699fdffdca9f7083209ea809f79e7fde839e57715f9e3da5289ddc40279db428559d99e6009d88b8ae9d5b548d9d4346a79cc887c49c702a6a9c2db8489b2729919af4a6149a1f04419a1ae87b99f3538199e605dd9980045f99563c299953801d98a02c339856c76d980b9786973ed5bb971b78fa971576b396d0746a96bfd52d95a5e40294ba15be93ef512a93ed392e936e5d7d92e0a5cc92b76c1d
  | 8, 9 => 0xb9a197a3b94a71c2b9344ae2b917cd8fb8c5c946b8a6039ab87c35b6b7f3667ab777c4cfb7304f88b6ec6992b6e81122b6e1f9a3b6b87180b6ad522db63c66bbb398956eb38e477eb36f1e86b3294770b2fefee4b2f317fab2eae545b29d1a79b2840b19b1c03c6db1b9b89cb12b8a76b0ba412eb074c118afe6373aafb0ccd5af8218c1af22ab5caedf1bd4aea6f46eae5f719fadeac070ad59fbe6ad3efc7bad2b887fac857047ac0707d9ac040c56ac03c689aba938e9aba72f48ab623f55ab5143c1ab31a285ab2c30bbaaf8f363aaab0016aa83b7faa9dcb0daa990779ba920f00ca8cdcb30a8be96eda87d0737a854886da850758ba8249728a7d6ccb2
  | 8, 10 => 0xcf7e006acf539ec1cf2bfc21cd75390ecd3d5fe9cd12eb77cd087d4bcbf8a2e1cbc2a3a1cb9ed109cb82b72ccb4cccc0cb0bf4d2cacc134fcaada87dcaa8a944c95ae30ec8056c20c7b2b977c77f12c8c6961c3bc5abd254c57e8c6bc577fa23c56e85b2c51ebd74c4fea445c4c3a943c42f1e97c401c7bcc3b68ee5c39c7c4bc397ce49c35c2706c31a71ffc2838668c23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c1162fb5c068b8e9c05ae385c01f313fbf203be4beaa9bedbe46a967be3cff8dbe33af47be137c31bdfb7090bdadf2e6bd501a59bd29a123bceb6dddbc61b383bc25a7b5bc234ea6bbe65413baf6b536ba7e2584ba6412eaba5dd02c
  | 8, 11 => 0xe2b31bb3e2699555e267e2dce1daa23be1693461e145aa89e05891e7e052c65fe04b7191dffc3c88dff6d8e6dfdf8bdfdf995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536ddcd7784dd836026dd2676c2dcdb46dbdcae7700dc3c4b8bdbed03a1db9cc1d4db22e5a3db1f1e4fdb1011a3da3e4308da3bba91d9d7a6ccd980a4dad92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5f04245d5a17579d58cc4afd56e1b5dd54d50f2d4faffb6d4f48d21d4950c5cd422d79ed4029aa7d3803890d3261dd9d303e22ad2ef6187d2ef3c3dd2cc32a8d292fa8ed18f0176d134612bd0cad57c
  | 8, 12 => 0xf52ca743f50052a3f4d53b27f4d26aa8f4a87c20f4063ffcf4062968f3f7ad9df3b5d1abf3481209f2d80fa1f2d2750bf29d48ebf2721ab8f16dda4df1551f9cf11ca230f110d2ecf0fd7c3cf0ca0198f0c94cbff08bbb4af023cf4bef7f5168ef602a22ef463ff4eeeb9debeee682d4ee9ef714ee5c5056ee4e9137ee43f5cfed4cb68ced407379ec06ed34ec02065ceb9a0147eb6e52dfea6b2033ea52f08fe9c11186e98519f3e955a311e86b9dcae7b46f4be7a23e5ee7919837e7484ecae682d354e646e807e5e6e061e5b9d19ce5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee49af9b4e48b24f7e444d4e2e3e7eb29e3db6be9e37423f2
  | 8, 13 => 0xff86af3aff350b83fea82cddfe1aa226fe02d276fdcbb131fdae81a5fd95197efcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5f9cf5244f9073b8ff886cad6f7705476f6b1a46cf5fca222f5d284e5f5cfbdb3f589f083
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d59321158a5a4a13753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c055555555555555557777777777777777ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00cc00cc00cc00cc00faf0faf0faf0faf0c8c0c8c0c8c0c8c0ffffffffaaaaaaaaffffffff00000000eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaafffff0f0fffff0f0ffffc0c0ffffc0c0aaaaaaaaaaaaaaaa8888888888888888ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000ff00ff00ff00ff33ff33ff33ff33ffffffcccc00000000ffffcccc00000000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffff00ff0000ff00ffff00ff0000ff00ffccccccccccccccccccccccccccccccccffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 0, 3 => 0xffffffffffffffff888888888888888800000000ffffffff00000000ffffffffffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f0c0c0f0f0c0c0aa55aa55aa55aa55aa55aa55aa55aa55a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffffffff00000000ffffcccc00000000fafafafafafafafac8c8c8c8c8c8c8c8
  | 0, 4 => 0xaaaaaaaa55555555aaaaaaaa55555555f00ff00ff00ff00ff00ff00ff00ff00ff0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0ffffffffffffffffccccccccccccccccff00ff00ff00ff00aa00aa00aa00aa00fafafafaaaaaaaaac8c8c8c88888888855555555555555555555555555555555ffff0000aaaa0000ffff0000aaaa0000
  | 0, 5 => 0xf0f0f0f0f0f0f0f3f3f3f3f3f3f3f3fcccc3333cccc3333cccc3333cccc3333cccc0000cccc0000cccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaa00aa00aa00aa00fff0fff0fff0fff000000000000000000000000000000000fffffffffffffffffafafafafafafafa0000000000000000
  | 0, 6 => 0xff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555ffffffffffffffffffffffff00000000ffffffffaaaaaaaaaaaaaaaaaaaaaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0
  | 0, 7 => 0x6666666666666666666666666666666600ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cccccccc88888888cccccccc88888888aaaaaaaa00000000aaaaaaaa00000000fff0fff0fff0fff0f0f0f0f0f0f0f0f0
  | 0, 8 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ff0000ffff0000ffff0000ffff0000ff5555555555555555aaaaaaaaaaaaaaaaffffffff0000000000000000fffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fcccccccc33333333cccccccc333333333333333333333333cccccccccccccccc99999999999999999999999999999999
  | 0, 9 => 0xf000f000f000f000f000f000f000f000fff0fff0fff0fff0ccc0ccc0ccc0ccc0fff0fff0ff00ff00ccc0ccc0cc00cc00aa00aa00aa00aa00aa00aa00aa00aa00fffafffafffafffa0000000000000000ffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffaaaaaaaa00000000fff0fff0fff0fff0fff0fff0fff0fff0
  | 0, 10 => 0xfffff0f000000000fffff0f000000000fffffffffffffffff0f0f0f0f0f0f0f033333333333333333333333333333333f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888ffff0000ffff0000ffff000000000000ffffffff000000000000000000000000aaaa5555aaaa5555aaaa5555aaaa5555
  | 0, 11 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8000f0f0f000f0f0f000f0f0f000f0f0ffffff0f0fffff0f0fffff0f0fffff0f0fff0fff0fff0fff0ff00ff00ff00ff00cccccccccccc8888cccccccccccc8888ffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ff000000000000000000
  | 0, 12 => 0xccccccccccccccccffffffffffffccccccccccccccccccccdddddddddddddddddddddddddddddddd44444444444444444444444444444444ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8aaaaaaaaaaaaaaaaaaaa8888aaaa8888ffccffccffccffcc0000000000000000ffffffff0000ffffffffffff00000000
  | 0, 13 => 0xfafafafafafafafafafafafafafafafaffffeeeeffffeeeecccccccccccccccceeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888fffafffafffafffaaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000cccc0000aaaaaaaaaaaaaaaa0000000000000000f0f0f0f0f0f0f0f0f0f0f0f000000000
  | 0, 14 => 0xffffffffffffffff333333333333333300000000000000003333333333333333ffffffffff00ff00ffffffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaffaaffaaffaa0000000000000000aaaaaaaaaaaaaaaaaaaaaaaa88888888ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00ff00ff00ff00ee00ee00ee00ee00
  | 0, 15 => 0x2222222222222222222222222222222200ff00ff00ff00ff00aa00aa00aa00aaffffffffaaaaaaaacccccccc88888888ffffffffff00ff000000000000000000ffaaffaaffaaffaaff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00
  | 1, 0 => 0xffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000cccccccccccccccc0000000000000000ffffff00ffffff00ffff0000ffff0000555555555555555544444444444444440f0f0f0f0f0f0f0f0f0f0f0f00000000ffff0000ffffff00ffff0000ffffff00bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb
  | 1, 1 => 0xffff0000ffff00000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000cccccccccc00cc00cccccccccc00cc00ffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 2 => 0x5050505050505050505050505050505ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0cccccccccccccccc555555555555555555ff55ff55ff55ffffccffccffccffcccccccccccccccccc03030303030303033333333333333333ffccffccffccffccffccffccffccffccffffffffffffffffffff0000ffff0000
  | 1, 3 => 0xffffffffccccccccffffffffcccccccccfcfcfcfcfcfcfcfcccccccccccccccc00000f0f00000f0f0000ffff0000ffffcccccccc00000000cccccccc00000000aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444f0f0f0f0f0f0f0f0ffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0
  | 1, 4 => 0xaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000aaaaaaaaaaaaaaaaff30ff30ff30ff30ff30ff30ff30ff30ccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333fafafafaaaaaaaaafafafafaaaaaaaaac8c8c8c888888888c8c8c8c888888888ffffccccffffcccc0000000000000000
  | 1, 5 => 0xffaaffaaffaaffaaffaaffaaffaaffaa1111111111111111111111111111111105050f0f05050f0f05050f0f05050f0fccccccccccccccccccc0ccc0ccc0ccc0cccccccc00000000cccccccccccccccc05050505555555550505050555555555ffff5555ffff5555ffff5555ffff555555550000555500005555000055550000
  | 1, 6 => 0xffffffffffffffffffffffffccccccccffffffff00000000cccccccc00000000ffffffffffffffffffffccccffffccccffff0000ffff0000cccc0000cccc0000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0ff00ff00ff00ff00ff33ff33ff33ff33ffff333333333333ffff333333333333
  | 1, 7 => 0xffffffff33333333333333333333333300005555000055550000555500005555ffffffff88888888ffffffff88888888f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f3f3f3f3f3f3f3f33333333333333333fcfcfcfcfcfcfcfcccccccccccccccccffffffffffffffffffff000000000000
  | 1, 8 => 0x11111111111111113333333333333333f5f5f5f555555555f5f5f5f555555555ffffffffffffffffcccccccc88888888fafafafafafafafaaaaaaaaaaaaaaaaaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa055555555555555555500550055005500ffff0000aaaa0000ffff000000000000fafafaf0fafafaf0fafafaf0fafafaf0
  | 1, 9 => 0x3333333333ff33ff3333333333ff33ffccccccccccccccccc8c8c8c8c8c8c8c8ffffffffcc00cc00ffffffffcc00cc00babababababababababababababababa03030303030303030303030303030303f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3f0f00000f0f00000f0f00000f0f0000000550055005500555555555555555555
  | 1, 10 => 0xaaaaaa88aaaaaa88aaaaaa88aaaaaa88ffffffffccccccccccccccccccccccccffffffffffffffffcccccccc00000000aaaaaaaaaaaaaaaaaaffaaffaaffaaffffffffffffffffff555555555555555555555555555555550000000000000000ffffccccffffccccffffccccffffccccfffffffffff0fff0ffffffff00000000
  | 1, 11 => 0xffccffccff00ff00ffccffccff00ff00ccffccffccffccffcccccccccccccccc00000000555555555555555555555555000000ff00ff00ff000000ff00ff00ffccccccccccffccffccccccccccffccffffff000000000000ffffffffffffffff00000000000000005555555555555555cccccccc88008800cccccccc88008800
  | 1, 12 => 0xff00ff00ff00ff00ff00ff00cc00cc00ff00ff00ff00ff00ff55ff55ff55ff55aaaa8800aaaa8800aaaa8800aaaa8800ffffccccccccccccffffccccccccccccffeeffeeffeeffeecccccccccccccccc00003333000033330000333300003333ffffccccffffccccccccccccccccccccccccffffccccffffcccccccccccccccc
  | 1, 13 => 0xffffcccc00000000ffffcccc0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cfaf0faf0faf0faf0faf0faf0faf0faf0ffffffffff00ff00cccccccccc00cc00cccccccccccccccccccccccc88888888ffff8888ffff8888ffff8888ffff88883333333333333333ffffffffffffffffffaaff00ffaaff00ffaaff00ffaaff00
  | 1, 14 => 0x33003300330033003300330033003300000f000f000f000f0f0f0f0f0f0f0f0fffffffff55555555ffffffff5555555555555555000000005555555500000000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cc00cc00cc00cc00ccccccccccccccccfffff0f0fffff0f0ffff0000ffff000055557777555577775555777755557777
  | 1, 15 => 0x50f050f050f050f050f050f050f050faaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0ff55ff55ff55ff555555555555555555fffafffafffafffafffafffafffafffacdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdeeeeeeeeeeeeeeee0000000000000000000f000f000f000f00ff00ff00ff00ffff33ff33ff33ff33ff33ff33ff33ff33
  | 2, 0 => 0xcccccccccccccc00cccccccccccccc00fffffffffffffffff000f000f000f000ff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffffffaaffaaaaaaaaaaaaaaaaaaffff3333ffff3333ffff3333ffff333333330000333300003333000033330000fffffffffafafafaffffffff00000000
  | 2, 1 => 0xfff0fff0ff00ff00fff0fff0ff00ff00cccc0000cccc0000cccccccccccccccc000000000000000000000000ffffffffffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffff00ff00ff00ffffff00ff00ff00fffffffff0f0f0f0ffffffff00000000aaaa8888aaaa88888888888888888888aaaaaaaaaaaaaaaaaa88aa88aa88aa88
  | 2, 2 => 0x3333333333330000333333333333ffffff00ffffff000000000000000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000f0f00000f0f00000f0f00000f0f8888888888888888ccccccccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffff0000ffffffffffff0000ffff000000000000ffff000000000000
  | 2, 3 => 0xcccccccccccccccccccccccccc00cc00ffffffff5555555555555555555555557777777777777777777777777777777700003333000033333333333333333333ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffffffffffffffccc0ccc0ccc0ccc0ffffffff33333333ffffffff3333333333333333000000003333333300000000
  | 2, 4 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8fffffcfcfffffcfcccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0fffcfffcfffcfffcccccccccccccccccccccc0c0ccccc0c0ccccc0c0ccccc0c0ffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff00000000ffff0000aaaa0000ffff0000aaaa
  | 2, 5 => 0xaaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ddddddddddddddddcccccccccccccccc00ff00ff00ff00ff00cc00cc00cc00cceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafefefefefefefefecccccccccccccccc00000000000000000000ffffffffffffffffffffffffffffcccccccccc00cc0000330033003300333333333333333333
  | 2, 6 => 0xffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555ffffffff88888888ffffffff00000000aaaa0000aaaa0000aaaaaaaaaaaaaaaaeeeecccceeeecccceeeecccceeeeccccaaffaaffaaaaaaaaaaffaaffaaaaaaaa37373737373737373737373737373737f0f0f0f0f0f0f0f0fffff0f0fffff0f0
  | 2, 7 => 0xaaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffffffffaaffaaffffffff00000000fffffff0fffffff0ffff0000ffff0000ffffffffffffffffaa00aa00aa00aa00aaaaffffaaaaffffaaaaaaaaaaaaaaaafffffffffffffffffcfcfcfcfcfcfcfc33333333330033003333333333003300aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8
  | 2, 8 => 0xffffaa00ffffaa00ffffaa00ffffaa00f0f0f0f0fff0fff0f0f0f0f0fff0fff03333333377777777333333337777777732323232323232323232323232323232f0f0f0f0f0f0f0f0f0f0f0f0c0c0c0c0000f000f00ff00ff000f000f00ff00ff555555ff555555ff555555ff555555ff00330033003300330033003300330033
  | 2, 9 => 0x5555555500000000555555550000000000ff00ff00000000ffffffff000000ff000000ff000000ff000000ffccccccccc8c8c8c8ccccccccc8c8c8c8bbbbbbbbbbbbbbbb3333333333333333ccccccccccc0ccc0ccccccccccc0ccc0eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeac8c0c8c0c8c0c8c0c8c0c8c0c8c0c8c0
  | 2, 10 => 0xff000000ff0000ffff0000fffffffffffffffffffff0f0f0f000000000ffffffffffccffccccccccccccccccccfffffff0fffffff00000000000000000000000005555555500000000ffffffffcccccccccc88cc88cccccccccc88cc88ffffffffeeeeeeeeccccccccccccccccf3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0
  | 2, 11 => 0xf000f000f000f000f000f000f000fffffffffffffffffffffccccccccccccffffffffaaaaaaaa0000000000000000ffffffccffffffccccccccccccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffcccccccccccccccc
  | 2, 12 => 0xccc0ccc0cc00cc00ccc0ccc0cc00cc00aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa04444444444444444cccccccccccccccc00005555555555550000555555555555fafafafafafafafafafafafa00000000ffff555555555555ffff555555555555fcfcfcfcfcfcfcfc0000000000000000ffff3333ffff33333333333333333333
  | 2, 13 => 0x33333333222222223333333322222222ffffffffcccccccc0000000000000000ff00ff00ff00ff00ff00cc00ff00cc00ddddccccddddccccddddccccddddccccf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffff00000f0fffffffff00000f0f
  | 2, 14 => 0xaaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaa00000000ccffccccccffccccccffccccccffcccc5555555555555555ffffffffffffffffff50ff50ff50ff50ff50ff50ff50ff50aaaaaaaaaaaaaaaaaaaaaaaaaa00aa0000000000000000000f0f0f0f0f0f0f0fffff000000000000ffffffff00000000
  | 2, 15 => 0x333333333333333333333333fffff0f0fffff0f0000000000000000000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffffffffff00003333ffffffff00003333ffff0000ffff5555ffff0000ffff555500000000333333330000000033333333ccccccccccccccccffffffffffffffff
  | 3, 0 => 0xcccfcccfcccfcccfcccfcccfcccfcccf00550055005500550055005500550055f5f5f5f5f5f5f5f55555555555555555333f333f333f333f333f333f333f333f33303330333033303330333033303330ffffffffffffffffc8c8c8c8c8c8c8c80000ffff0000ffff0000ffff00000000aaaaaaaaaaaaaaaa8800880088008800
  | 3, 1 => 0x55555500555555005555550055555500ffffffffffffffffeeeeeeeeeeeeeeee00000000fffff0f000000000fffff0f0f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8aafaaafaaafaaafaaafaaafaaafaaafabbaabbaabbaabbaabbaabbaabbaabbaa00003f3f00003f3f00003f3f00003f3f33333333333333330000000000000000
  | 3, 2 => 0xeecceecceecceecceecceecceecceeccffaaaaaaffaaaaaaffaaaaaaffaaaaaa00aa00aa00aa00aa00aa00aa00aa00aaffffffffffffffffffccffccffccffccffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff
  | 3, 3 => 0xfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaa88888888888888880000000000000000fffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000fcccfcccfcccfcccfcccfcccfcccfccc00000000cccccccc00000000cccccccc
  | 3, 4 => 0xffffffffffff0000ffffffff00000000fffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaa88888888aaaaaaaa88888888ffffffffff000000ffffffffff000000faaafaaafaaafaaafaaafaaafaaafaaaffffffffffff00000000000000000000ffffffccffffffccffffffccffffffcc
  | 3, 5 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff00000000ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa00000000aaaaaaaa00000000aaaaaaaa
  | 3, 6 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff000ff00ff00ff00ff0000000000000000cccccccccccccccccccc0000cccc0000ffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 3, 7 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffccccffffccccffff0000ffff0000cc88cc88cc88cc88cc88cc88cc88cc88ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafaaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffaaaaffffaaaa0000000000000000
  | 3, 8 => 0xffffffffffffaaaaffffffffffffaaaa00ff00ff0000000000ff00ff00000000ffffffffffffffffff000000ff000000ffffffffffffffffff00ff0000000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe
  | 3, 9 => 0xff000000ff000000ff000000ff000f0f0f0f0f0f0f0f000000000000000000000000ffffffff0000000000000000fffff0f0ffff0000fffff0f0ffff0000ff88ff88ff88ff88ff88ff88ff88ff88ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00
  | 3, 10 => 0xcccccc00cccccc00cccccc00cccccc00ffffffffffffffffffaaffaaffaaffaacccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000ffffffffffffffffcccc0000cccc0000fcfcccccfcfcccccfcfcccccfcfcccccffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfc
  | 3, 11 => 0xcc00cc00cc00cc00cc00cc00cc00ccffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00aa88aa88aa88aa88aa88aa88aa88aa880000cccc0000cccc0000cccc0000ccccfffffffffffffffff0f00000f0f00000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 3, 12 => 0xffff0000ffff0000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffff00ffffffffffffff00cccccccccccc0000cccccccccccc0000ffffaaaaffff0000ffffaaaaffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaa
  | 3, 13 => 0xffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeeccccccccffffccccffff0000ffffccccffff0000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00ffffaaaaffffaaaaffff0000ffff0000
  | 3, 14 => 0xffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0ececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc0000ff000000ff000000ff000000ff0000fffffffffffffffffffff0f0fffff0f0
  | 3, 15 => 0xffffffffcccc0000ffffffffcccc000000f000f000f000f000f000f000f000f0fffffffffcfcfcfcfffffffffcfcfcfcffffffffffff0000ffff0000ffff0000cccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 4, 0 => 0xaaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffff0f0fffff0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f00ffffffffffffffffa0a0a0a0a0a0a0a0ffccffccccccccccffccffcccccccccc
  | 4, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffaaaa0000ffffffffaaaa0000cccccccccccccccccc00cc00cc00cc00ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00aaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x50101c03c010018000140400c1106c00600005010080441a0018000640400c0f0040060000501008060170018000140401c01058006000150100303c0100180001404020070500060000502007024130018000101200c11004006000050400303c01001800014040200e0040060000d0100800c0c02d8000140a02007024006000050100801c060018000140400c02004006
  | 6, 0, 1 => 0x50100801c090018000140a00c0f0040060000501003044230a18000a4050100f01c01601404020030441f0a1c000100800c1109c006000050102604401001800014040940f0040060000d0100800c2402d8000142000c1108c0060000d01003044230018000140402003088006000050100f01c210018050800800c1107c00700004020070241e0018000140800c110041d6
  | 6, 0, 2 => 0x50100807009001800014040dc0700400600005010080d809001800014080d4110040060003402003044010018000640402003024006000050100800c110cd8000540402003024006000320100800c240c580001410020030240060000501030044230018000140403c010bc00600005020030b80100180003404020030441f600015020030b42c0018000140400c110ac2a6
  | 6, 0, 3 => 0x50280800c090018000a4050100801c09600005010080440110d8000100f01c010780060000402003108010018000140402003104016000050100800c4000180001404020030fc00600005010070243e0018000140400c110043d6000050100800c010f1800014040203b00400600020020030e8390018000140f01c0104c00600005010380442b0018000140a03c07004006
  | 6, 0, 4 => 0x502003044500018000140403c07004006000050104f138010018000140400c4d00400600005010030444c12d8001280402003090496000050404811c0100180001404020090bc0060c805010030900108dc000144600c11004006000050100800c111158000140403c070240060000402003044011118050400800c0107c007
  | 7, 0, 0 => 0x50100800c2400461700060020030440104c0070004a014040200317c00700005010080440117800700029014040201101c0170000501003004231540070000504003044010f8007000051740417011004007000050100800c5b004007000050105a04401164587000570100800c110840070004a0100800c1112400700005020030902104c007000050100815801154547000050100800c1114c007000321480800c11004517
  | 7, 0, 1 => 0x4020031b46c078007000050100800c111ac007000150100800c0115400700005168030440104c587000051a80800c240040070c8050100800c2402c018000050100800c1102c6970002901404020680440170002901404020670045970000501003004550f8007000050100800c66004007000050104813c01154007000050100800c65190007000050100800c630040070000501056044010f8547000050100800c11188007
  | 7, 0, 2 => 0x29014041d008044017000050100800c1102c737000050100800c241c800700029014710100800c11700005010031c02400400700005010081bc030e800700005044011643e04c007000290140800c670041370001501003044010f8007000050105a00c24004587000050100800c07024007000290140402003044217000050100800c3a084007000050100800c6e00400700005020011545904c007000050105c00c01154007
  | 7, 0, 3 => 0x50100800c801fc0070000501003044011f8007000320100800c11084517000050100800c7d004007000320100800c110047c7000050100800c0c084007000050107b00c11130007000290142002003044017000050800800c3a004007000050207a1e40104c007000050100800c111e00070002901404020030047770002903404020030440170000501024004590f8007000040200300476078007000291d40402003044017
  | 7, 0, 4 => 0x8c0108b00c8a0040070000522408044881640070005701003044010f80070000521c8604401164007000290141002003044017000040202401c01078007000050100800c24024857000290148402003044017000050100800c2420c0070000500c240043e04c007000040201108459078007000050101103c07004007000050100804401208007000050100800c24004007000570100800c01154007000810200304401078007
  | 7, 0, 5 => 0x5010030e8010f800700029014041204f0440170000402003090210780070008e0100823424004007000050100800c5f08400700005010030440f084007000290140402003004557000290140400c11004237000050109111c01164007000052400800c110848f70004a0800800c110e40070000800c11084130780070008e0208d0440104c007000050104800c8a0040070000d0100800c0c004007000040200304409078007
  | 7, 0, 6 => 0x321c40402003044007000050100800c2c154007000290140804401164137000050100800c96004007000290140402003254017000290140417003044017000290540402003044017000050100800c11250007000052440311c0104c007000050100824c01164007000052240800c242200070000521c8600c24004007000050100800c01248007000050100801c0102400700005010080c011084007000290140400c110043e7
  | 7, 0, 7 => 0x9f020032700104c007000320800800c1100400700005010030442c0f800700005010080442b164007000050100800c9e004007000050200324c0104c00700005020030440127400701404020032700107c0080002901404020240045970000416803044010785870004a0100800c3915400700005010080449b164007000050100800c11268007000990140402098044017000320100800c0115451700005010080441725c007
  | 7, 0, 8 => 0x290100800c670041e7000052a40800c112a0007000a70140402003044a67000050103700c2400400700005010a500c011540070004a01003044390f8007000050100800ca4004007000050100800c0128c007000050100828803284007000150100800c110b00070003201003044010f851701404020030446c00028801404020031e40107c0080000501003030010f8007000050100800c24004a07000040200115459078007
  | 7, 0, 9 => 0x52c00402003004007000052400800c011548f700005010af00c4c1540070002915c04020030440170000800c011541307800700005020030442b04c007000050100800c6c2b80070000501008044012b4007000050100800c24004857000050100800c091d8007000050100800cac004007000290140800c2400413700004044011643e078007000050100800cab004007000050100800c112a800700005020030449b04c007
  | 7, 0, 10 => 0x5010080c0011540070000524003044010f88f7000050100800c67084007000050100800c012e800700005020032e40104c00700003044010f81307800700005010b802003090017000050100800c240ac007000b70100800cb6004007000052d40800cb40040070000501003044012cc587000050100800cb2004007000050100800c8a08400700005010b100c24004007000050100800c2426c007000050100303c01154007
  | 7, 0, 11 => 0x50100800cc50040070000517404020113100070000501030044010f8007000050100800c1130c007000051480804401164007000050100800c113080070002901404020030e80170000d3040800c110040070000400c240043e078007000050100809007024007000050100830011004007000050100317c010f8007000050100800c012fc0070000502003044882f8007000bd0100800c9c00400700005010082f0012ec007
  | 7, 0, 12 => 0x890200304488078007000872180304401078007000cd0100800c9c0040070008c0108b00c24004007000050100800c6d1b0007000050100800ccc15400700005010081e40132c00700005010030448808c007000050100832824004007000051740832424004007000050104811c79004007000050100800c11320007000050102403c01164007000050100800c0131c0070008c22c030440104c007000050100831803044007
  | 7, 0, 13 => 0x501003044c40f8007000050100800c1134cd27000042440311c01078007000050800800c111b00070000d0100800c111b0007000291280402003044397000053440400c0f0040070004a0100800c3a0e4007000051480800c24004007000d00100800c110040070000500c2403c0104c007000050100800c0133c007000290140402003030017000050100800cc41540070002901404020030442c7000050100800cce004007
  | 7, 0, 14 => 0x50100800c1136469700029014042bc030444c7000050201101c0104c00700029020030440104c1e7000040200324c01078007000050100800c180040070000501003228010f8007000050100800cd8004007000050100800c1135c007000050100800ca10040070000501003084550f8007000050100800cd6084007000050100800c011d80070140402003354011b0008000050100800c113500070002901008044011641e7
  | 7, 0, 15 => 0x5020033800104c00700005010df00c47004007000050100809007004007000290100800c240041e70000501003378010f8007000050100800c1137400700004020030449b07800700005010080e01108400700029014040200317c017000050100304401370007000050100804421164007000050100319c010f8007000050100800cdb004007000050100800cb6024007000290140400c1103c017000da0140402003044017
  | 7, 1, 0 => 0x5010e800c1113000700005010083001126c00700005010e700c2400400700005010e600c1100400700005020030442104c007000750100804401164007000050100800c11024007000050100800c11394007000290140402030044017000053900402003084007000050100800ce300400700004020030442b07800700005020030b4013880070000d0100800c1102c697000050100800ce108400700005020680440104c007
  | 7, 1, 1 => 0x50100800c113c00070000402003044013bc0070000501008090013b80070004a01404020ed0440070000501003090090f8007000050100800c4e004007000050100800cec004007000050100800c24084007000050100800ceb0040070000508008044011640070000501008004771640070000d0100804401164007000050100811c07004007000053a80800c11220007000e9014040200309001700005010081a024004007
  | 7, 1, 2 => 0x5010083cc79004007000750100800c24004007000290140402003044c470000501048020a2044007000050107402024004007000050100800c0b15469700005010030440b08c697000050100800cf2004007000052d4040200302400700005020030047704c0070000d020030440104c007000051c40402003090007000052100804401164007000053c40800c11084007000600100800c1100400700075020030440104c007
  | 7, 1, 3 => 0x50100800c24004fa700005010032700f004007000050100800455164007000050101100423164007000290140402003228017000050100800c011d885700005010030440b0f86970005202003044010780070000501003044013e4007000050800800c2400400700005010f800c013dc0070000501003358010f80070000d0100800c240040070000501008044013d8007000290140402003084557000f50100800c113d0007
  | 7, 1, 4 => 0x50800800c1102c0070000d0100800c1102c007000052100800c240040070000501011004590f800700005010081bc113f800700005020560440104c54700029014040200319c0170000400c2403c01078007000050100800c113f4007000050100303c7900400700005010fc00c11130007000290140400c110843e700005010b100c011d8007000050100800cfb00400700005010080e001154007000050100800c111c8007
  | 7, 1, 5 => 0x51204f0440104c007000050110500c11410007000050100800c1140c007000050100809007004857000053900400c010f8007000054080800c014040070000521cb802003044017000050100800c311540070000501003384010f8007000050100815824004547001000100800c110040070000501008044013fc00700005020030045504c0070000500c110042304c007000050400800c24004007000050100800c96084007
  | 7, 1, 6 => 0x501003090010f8007000050100800c244200070000501008328011d8007000290140402003090097000053c40800c01154007000050104813c2400400700005170030440104c007000050100800d0700400700015020030440104c0070000501003044310f8007000050400800c47004007000050100800c1120c0070000500c110043e04c00700005010484181100400700005010030900108c007000053440800c2d084007
  | 7, 1, 7 => 0x4020030442107800700005010083b411084007000050100800c0c1b0007000190100800c24004007000050100800d0e004007000040200304401434517000053c403044010f800700005020240045904c007000050100800d0c154007000050105c00c24004007000050100800c24084857000150100800c240040070000001404020070240060000542c0400c110840070010a0100800c11084007000050100800ce1424007
  | 7, 1, 8 => 0x20020030440107800700029014040201100459700004020030047707800700005010080e801164007000050100800c2445400700057020030440104c00700005020c90440145000700005010080d824004007000050100800d13004007000041d00804401078007000050100800c11448007000290140400c011543e7000290140402003358017000150100800c47004007001114400800c11084007000050110f00c11084007
  | 7, 1, 9 => 0x5020030e80104c007000840200304401078007000050100800d1a004007001190100800c01460007000050100800c0c02c697000050100801c011d800700029014e40100800c017000290140402003384017000050100800c0145c007000570100800c240040070000501003258010f8007000052400800c11005167000290140402038044017000050105a00c110ac5870010a1740402011004007000050104813c96004007
  | 7, 1, 10 => 0x5010080300116400700005010b100c11004007000050100800c1126c007000050100800c6d47400700005010080442c1640070000542c0400c01154007000290140402003044317000d10540800c2d004007000050100800c110044b70010a0100800c01154007000050100800c0147000700005010080c0111b000700005010030900f024007000290140800c11004137000050111b00c4700400700005344030b4010f8007
  | 7, 1, 11 => 0x122015210200304401700029014f1020030440170000502003044014800070000501003090010f8857000050100800c211d8007000050100807024004007001114400800c011540070010a01003044010f8007000050110f00c011540070000402003004550780070000400c110042307800700005010083b401154007000050100800c110ac007000050100800d1f004007000290140402003090017000050100800c11478007
  | 7, 1, 12 => 0x4a020030443904c0070002901404020030450c70011144003044010f800700032020030440104c5170000400c110043e07800700005020030300104c007000050100804407024007000050100800c014a0007000050100800d27004007000050100800d2600400700005020030442c04c007000054940402011084007000050100800d2400400700005010081bc17154007000053440800d23004007000050100803c07004007
  | 7, 1, 13 => 0x501008328110040070000501008090070840070000501003090014b40070004a0100800c240e4007000050100800d2c1b0007000050101103c01164007000050100800d2b004007000050100800c110052a7000320100800c240045170000524008044011648f700005010af0444c164007000050100800d29004007000080440116413078007000050100800c240b0007000050106f044170f8007000050100800c1102c287
  | 7, 1, 14 => 0x5010030444c000737001350100800c11004007000050100800c114d0007000050100800c6d0240070000500c1103c0104c007000052bc030444c04c007000290140402003258017000050100800d331b00070000402024004590780070000521c8600c1126c0070000501003045320f8007000050100800c014c4007000050100817c01164007000290153001008044017000050100800c114bc007000050100800d2e004007
  | 7, 1, 15 => 0x290150b010030440170002942804020030440170002901404020032ac01700005010080c024004007000054940402001154007000050100800c24004497000320100800c110c4007000054dc0800c11004007000050100800c114d800700005010030900f004007000052400800c240048f700005010af00c2413000700029014d1020030b40170000800c240041307800700005010031b46c0f8007000050200317c0104c007
  | 7, 2, 0 => 0x5020030453b04c00700005010084e807004007000050100822801164007000050100800c014e4007000294451002003044017000290140443c03044017000290100800c110041e700004020030e8010780070002901404020ed0440170000501008288031540070000549404044010f8007000050100808455164007000053440800c2d0b0007000050100800c114e0007000050105a00c110845870000501003004760f8007
  | 7, 2, 1 => 0x50100819c01164007000050100800ce0004007000050100311c01500007000050100800c09154007000050100800c114fc00700005010a200c110f80070013e0100800c110040070000501011084590f80070000502003044c404c007000054f40800c11004007000050100303c0700400700029014040200319c21700029014040206f044177000050100800c24018007000050100800c240053c700005010080c01102c007
  | 7, 2, 2 => 0x40200303001078007000050100800d151d8007000050100800c0151400700004020030442c0780070000501008044013b80070000501003044090f800700005010081e879084007000050100800c01510007000050100800c1108400700005020032280104c007000050100850c24004007000050100800c24310007000050100304401508007000050102401c010f800700005020030845504c007000050100800c11504007
  | 7, 2, 3 => 0x50100800c011dc0070000d0100800c11004007000050100800d4a004007000050104800c110ac007000050100809424004007000050100800d491b000700005010080900916400700005010083b5480040070000501003090210f80070000551c0800c112200070002901404020031b46c7000040214604401078007000050200319c0104c007000050800800c111300070000d0100800c111300070000500c110843e04c007
  | 7, 2, 4 => 0x53440402003024007000040200317c010780070000521c8600c1108400700005020030900904c0070002901404020030047670003242c0400c110040070000400c1103c010780070000521803044015340070009002003044010788f7000042bc030444c078007000050100800d4c004007000050100800c0152c0070000501003044230006970008e0100823411084007000050105a00c0115458700005010030900f004857
  | 7, 2, 5 => 0x50100854001154007000050100800c011540070002901404020a200c11700029014040201108459700004020030443953c007000290140400c670043e7000040200304401538007000050109100c47084007000040203004401078007000050100800c2400477700005010030900105800700005010081bc5f05c00700005010080440b1646970000501001154590f8007000290152501008044017000050100800c24050007
  | 7, 2, 6 => 0x501008384011640070009f0100800c9c084007000050107a1e4010f8007000050100800d55004007000050100800c11420007000290140402003044097000050100800c93084007000050100800c11005547000050100800c2418800700004020030440154c00700005020030440b04c697000050100800d52004007000050100800d510040070000500c011543e04c00700005020033580104c00700029014040202401c017
  | 7, 2, 7 => 0x8e010082340115400700005040480201100400700005010b802003044217000050100800d5c004007000290140402003090217000050100800d5b15400700005020380440104c0070015a014045640304401700004020035600107800700005020110045904c007000050100800c95004007000050100800c2402c697000050280800c2400400700005020030440155c007000290140800c11084137000050100800d56090017
  | 7, 2, 8 => 0x5020030443104c007000050100800cb90840070000400c110843e0780070008e0108d044010f80070000557804020030040070002901404020033c8017000052240800c881540070000521c8600c01154007000050100800c0c024007000320100800c110055d7000050100303c011d800700004020032280107800700005010080e024004007000050100809001164007000050100800c11424007000040200308455078007
  | 7, 2, 9 => 0x290140402001154597000050100800c240c4007000324940402011004007000050100800d65004007000050100800c11590007014040216300c110040080000522403044880f8007000050105c1581100400700005010080450c16400700005588040200304400700005020030900104c007000050100800c24005617000050100800c11454007000040200319c01078007000050100800c01580007000050104f0440157c007
  | 7, 2, 10 => 0x290140800c011541370000501008090010bc007000050110f00d67004007000053c40800c2400400700005010081bc11598007000050100800c9c02400700005020030450c04c00700005010030440f0240070002901404044011643e700005148081a0110040070008c0108b00c1108400700005010030442b000587000050102403c07004007000050105a00c110042a7000050100800d2e084007000051740832411084007
  | 7, 2, 11 => 0x2901403044010f813700005010030900f08400700005010085ac115a80070009f01003270010f8007128050100800c1107c008000050100800c9b154007000050100800c2443000700029014040207a1e401700029014040200304401700005010085a411004007000050100800c3a004007001680100800c11004007000040200309009078007000050100800c79024007000050100825801164007000051480800c11084007
  | 7, 2, 12 => 0x4020030440b0786970000400c011543e07800700005010b800c110043e700005010030442b0f8007000570104802011004007000050100800c240056e7000290140400c240043e7000050116d00c2400400700005010030449b0f800700005020032580104c007000050100800d6c08400700005010082780116400700005344080b40116400700005010b802003004557000050100801c011b0007000050100800c2b154007
  | 7, 2, 13 => 0x2901487218030440170000501008044015c4547000050100800d4800400700005174083240115400700005010032e4010f8007000295c00402003044017000050100804407084007000290100800c110841e700029238040208d0440170000501003044014b4007000050100800c015bc0070002901404020034380170000501008090011648570004a0140400c1108c007000050100800c0c004007000050100800c110b0007
  | 7, 2, 14 => 0x5020ed0440104c007000051480800c0115400700029014042440311c01700005578042e00800c017000050117300c1108400700005174c9044010f800700004020033840107800700029014040200344c01700005020030900104c85700005010081a01108400700005010032d80f0040070010a020030440104c007000050100800c115c80070008c0108b00c01154007000040203804401078007000290148902003044887
  | 7, 2, 15 => 0x55e80800c11004007000050206f0441704c007000050100800c1107c6970000402003270015e400700178014040200319c017000050100800c115dc0070004a0100800c115d800700005010035d4010f80070000543c030440104c0070000542c0400c2400400700005010481bc111300070000800c1100413078007000050100800c011dc76700005010080c0111300070010a0100800c240040070017401404020030440b7
  | 7, 3, 0 => 0x50400800c011b000700005010081b46c16400700005010081bc2405c0070000422c03044015f0007000750100800c110840070002927c040200327001700029014040200324c017000050107402011084007001114400800c24004007000050110f00c24004007000050100800c114f069700004020030900107800700005010083b4240040070000514803044010f80070017b0100800c11004007000050100800c5f004007
  | 7, 3, 1 => 0x5020031b46c04c007000050100800c11018007000050100801c01154007000290100800c011541e70002901404020030442b7000052d40400c0f00400700004020030450c078007000050100800c11600007000050100800c015fc0070002901404020030449b7000050800800c110840070000501008158110042a7000050100800c211dc007000052400800c110057e70000d0100800c110840070000502003044015f48f7
  | 7, 3, 2 => 0x150100800c011b0007000050100815811084547000050100800c0161000700005010081a0011540070002901404020032e4017000050100800d58004007000050101101c010f80070002901003044010f81e7000050100800c0160c007000050100800c114ec007000050400800c11084007014040206f00c1107c008000050100800476164007000050100800d82004007000052100800c11084007000050200304401604007
  | 7, 3, 3 => 0x50106f00c1108c007000d1020030b401078007000292300422c03044017000050104813c11084007000050100800c8a004007000290145d020c90440170000501068044010f800700005020030047604c007000050100800d87004007000050100800c2115400700005010030442308400700005010030444c618007000040200325801078007000050100800c1161400700005028080900700400700005010480205f004007
  | 7, 3, 4 => 0x29014040200304534700005020a200c1104c007000050100800cde00400700005020110845904c007000290145202003044017000050100800c1102d5d7000054940402024004007000050100800c011dd887000050105c00c11084007000750100800c01154007000150100800c11084007000050100804409164007000050100800c67004007000050107402001154007000051c404020031540070000501003044210f8007
  | 7, 3, 5 => 0x50100800c1163c007000290140400c2403c017000050100800d8e024007000040200309001078857000040200304401634007000050100863079004007000054400800c1126c0070c805010030440108c008000050202401c0104c00700005010030458b0f8007000050105a0e011004007000050100800d8a154007000050800800c01154007000051c40400c110f80070000502003044016240070000d0100800c01154007
  | 7, 3, 6 => 0x52100800c01154007000050100800c2419c017000050100800d6700400700004020ed04401078007000050100800c110500070000508003044010f8007000000140403c07004006000050119400c0f004007001936480402003044017000050100800c116440070000501003004770f80070011002003044016400070000d01003044010f800700005020030440904c007000050100828803090007000050100809021164007
  | 7, 3, 7 => 0x50100800c24024007000050400800c01154007
  | 8, 0, 0 => 0x50100800c1148c01002000014040206f044011640080008c0100800c110041e0020000140402003044010015d800005011960200304401002000014040200304401388008000050100800c011b05500200027c050100800c1108400800005010af020030446c00200001404020a200c110040080000402003044470041e00200001404020030440165400800005010080440108459002000015470100800c11004008000050111002003044210020000140400c11004590f8008
  | 8, 0, 1 => 0x50100800d2c044010020000100800c110043e078008000050100800c2400421002000014040219900c110040080000501048020111e401002000014890100800c11084008000050100800c1100598002000014043e00800c011540080000001404020030440b1a5c00014040200365c11004008000050100800c11200010020000000501003004550f800700000014040200335801001c000140800c110042104c0080000501003044011b03e002000014040200304401024008
  | 8, 0, 2 => 0x50100800c110040067200001404020031b401154008000050100800c113540100200000005010080e011004007000050100800d33044010020000a4050100800c11004888000050119b0200304401002000000050100804401164007000050100800c11228010020000100800c110041e00085800005020030440104d9a002000128040200304401078008000050206f00c1100413002000014900100800c11004008000000a4050100800c11085c00014040200304421154008
  | 8, 0, 3 => 0x5010031b4110043e002000014040219f00c11004008000051749002003044010020005e0050100800c11004008000050100800c110057d002000000053900402003004007000042440800c110041e002000678050100800c11004008000050100800c1102c21002000000050100800ce1004007000050100800c1119c010020000140800c1100413674008000050100815803044010020000140402003090011d8008000050100800c11130001a6000014040206f00c24004008
  | 8, 0, 4 => 0x14040200309001001c0027c050100800c01154008000290c8050100800c1100600001404020030440136400800000014040200304431001c00014040206f00c1102c008000050100800c11004001a60000a4050100800c110b40180000534404020030046c002000014042bc080440116400800005011100200300455002000014041680800c11084008000000140800c1100413001c00015a00100800c11004008000050100800c011dc55002000014041200800c11004008
  | 8, 0, 5 => 0x53440402003044210020000140437c0800c11004008000050100800c11004001ce000174040200304401078008000050100800c110054f00203201404020030440b0040090009f0140400c110043e002000014040200309011024008000052bc0800c1100413002000000053c40800c1100400700005020030440104c00152000014040200304401001a18000050100800c2403c010020000140444003044010f800800029014040200304401166000014040200304401000618
  | 8, 0, 6 => 0x501003044011543e002000014040200335811004008000052240400c110043e002000014041680304401000588000050100800c110055f002000000290140402003004557000050100800c110840034a00001404021a200c11004008000050104802056044010020000a4050100800c110046c800005010af0200309001002000014040218c00c11004008000050100800c110840023e000000050100800c1143000700005224040200300455002000014040200309001000548
  | 8, 0, 7 => 0x50100800c11694010020000a40564804020030440180009f014d10100800c010020000100800c1100421078008000050105a020030045500200001404020030440169000800111014040201100459002000000050100800c9600400700005408040200300455002000014040200302c0115400800005010030440b004230020000a4050100800c6700400800005010af020030440b00200068c050100800c1100400800099014040200304401002000000290140400c110043e7
  | 8, 0, 8 => 0x50100800c242d801002000014040200363811004008001a701404020030440100200044405020030440104c008000053900402003044010020000140800c110043904c008000050100800d4904401002000014040200304401598008000040206f00c110041e0020000140416803044010f8008000050100800ce10440100200001489020030440122000800000014d1020030b401001c000a4050100800c6d044018000056980402003044010020000140400c1102c010f8008
  | 8, 0, 9 => 0x193014040200304401002000000050100800c2400485700005010085ac0304421002000444050100800c24004008000053440402003004550020000000542c0400c11004007000050100800c24004390020000010a0100800c1100400700029014044400800c11006000014046ac0800c11004008000056a8040200304401002000488290140402003044018000050100800c1100579002000015a90100800c110040080000521c0402003044010020000100800c110041e6a0008
  | 8, 0, 10 => 0x50100800dad04401002000014d101003044010f8008000050100800c790046c002000001114400800c11004007001ac014040200304401002000000050110f00c11004007000000100800c110041e001c0000005010083b41100400700005010084e803090010020000140402003270011b0008000050100800c2404401002000238050100800c110840080002927c050100800c110060000140402003004550008f800005010081e81100459002000014040200304421190008
  | 8, 0, 11 => 0x50100800c11270210020000a4050100800c110045580002901404020032601100600001404021b000c11004008000050100800c110049b0020000140402003044016bc00800029014890100800c11006000014040200304421078008000050207a00c110041300200029c29014040200304401800029014044840800c11006000344150100800c1100400800000014040206f04417001c000140400c110043e0008f8000050100800c11084130020000140402003044016b8008
  | 8, 0, 12 => 0x56cc040200304401002000238051740402011004008000050100800c112206c002000014046c80800c11004008000050100800c11004002820000100800c110041e6c4008000050100800c111e4210020000a40501008044011640080004a01404020030444c002000014b50100800c24004008000050100800c1100514002000014040207a00c24004008000042bc0800c110041e0020000140402003044010ac008000050100800c1100571002000230050100800c11004008
  | 8, 0, 13 => 0x50100800c11004d30020006d8050100800c1100400800005020030440105c13002000014040200300455404008000050105c0200304401002000014040200304401000858000050100800c11004a60020000a4050105a02003044018000050100800c11004006d60000a405020030440104c008000050104800c110044c002000128050100800c11004008000050100800c116d0010020000140402003044960040080000001404020031b46c001c000a4050100800c1102c018
  | 8, 0, 14 => 0x521c04020030449b0020000140402003044016e4008000050100800c0115413002000014040200304401001b88000050100800c2400417002000000050100800c011d800700005010910200304401002000014042e00800c11004008000050100822c03044210020000c8044400800c11004008001b70140402003044010020000a4050100800c240040080008e014040200300455002000014040200304401434008000053440800c110b4010020000140402003044011fc008
  | 8, 0, 15 => 0x15a0140402003044010020000a4050100800c110048f800005240040200304421002000014040200300455078008000050100800c110059000200001404020030901100485800029014d10100800c110060000140402011004596fc008000056f80402003044010020000140402003045bd004008001bc0140402003044010020000140402003045bb0040080000501074020030440100200001404021ba00c1100400800000015250100804401001c002380501003044010f8008
  | 8, 1, 0 => 0x5010030449c0043e0020000140800c110041370400800005010087000304401002000014040205600c1108400800000014040202401c01001c00014046500800c24004008000050100804401220590020000140400c110043e078008000050100800c79004550020000140446c0800c110040080000001404020a200c11001c0001404020031941100400800000014040201108459001c00014040200327001154008001110100800c110041e0020000140400c110043e04c008
  | 8, 1, 1 => 0x32014040201100459002000010081e8030440107800800000014040200309021001c0001404020110b40116400800005010087100304401002000014040200304421000698001c3014040200304401002000014040208600c110840080000501003044790043e00200000005020030442104c00700005010480200304421002000708050100800c110040080000534404020030442c00200001404020030440125c00800000014040200304409001c000145d0100800c11004008
  | 8, 1, 2 => 0x14041680304401161c00014900100800c01154008000320140800c11004130020000140402003044010840080000d0100800c11004001a6000014040200304421000518000050100800c8000455002000014040206f00c11130008000050100800c11004001f200001404020031b4111b000800005010087140304401002000014041200823411004008000050100822c03004550020000140402003090012200080000501003044010f99500200001404020030444c084008
  | 8, 1, 3 => 0x50100800c11004cb0020000140402003044016a0008000290100800c110041e0020000140402003044011d80080000501003044010f9c6002000014710100800c11004008000050104800c1111c01002000014040206f00c1100400800032014040200309001002000000050100800455164007000050100800c240b40100200001404020110046c164008000051740412008044010020000a48e01404020030440180000502003044011641300200001404020030440b220008
  | 8, 1, 4 => 0x50104802003004550020000a4050100800c110041e80000502003044011b013002000014040200304401674008001ca0140402003044010020000000501011004590f8007000050100800cc90442100200001404021c900c11004008000000a4050100800c67005c00230050104800c1100400800005011c8020030440100200071c050100800c11004008000050100815803004550020000a4050100800c11004138000050100800c24004590020000149001003044010f8008
  | 8, 1, 5 => 0x1403044010f813001c0001404020030044c154008000050104800c110043e002000014040202404407004008000290140402003044790060000140402003090011b00080000573004020030440100200000005010081e87900400700005011cb0200304401002000000050100800c11004007000050100800c01154001a60000a4050100800c11270018000050105600c110043e002000014040208600c01154008000e901404020030440100200000005020030045504c007
  | 8, 1, 6 => 0x5020031b4110041300200001404020030901108400800005011d10200304401002000014040200313c1108400800005740040200304401002000014042bc0800c1100400800005010480206f044010020000140800c110041373c008000050100800c0115400146000014040201100459001ce8000000140400c240043e001c00014870100800c110840080000501003044010f8001a600001404020030440153400800005010081b411004590020000100800c110041e001cd8
  | 8, 1, 7 => 0x50100800c01155180020000000521c8600c11004007000050110502003044010020000100800c11004880780080000d01404020030440100200001404020031b424004008000050100800c11084001620000a4050100822c03044018000000100800c110841e001c0027c050100804401164008000750140402003044010020000008e0100823411004007000050100800c11004003ea0000140400c110043e000518000050100800c110054000200001404021d200c11004008
  | 8, 1, 8 => 0x50100800c1100400622000014044400800c24004008000052a4040200304401002000000050109100c4700400700005224040201100459002000014040205604401000548000050100800c1175401002000230050100800c1108400800029014900100800c110060000140402011004597500080009f0140800c11004130020000140402003045d3004008000050100800cc9004550020000140402003044470840080008e0c8040200304401002000000052240800c11220007
  | 8, 1, 9 => 0x14040200324c01001c0001489020030440104c008001d90140402003044010020000a4050100800c1119c01800029014040205600c110060002300521c0400c11004008000320100800c110041e00200027c050100800c24004008001d80140402003044010020000100800c110b401078008000050100800c1175c010020000140402003044010011680000501003324110043e00200000029014040201100459700005011d60200304401002000014040201100455164008
  | 8, 1, 10 => 0x52240402003090010020000a4050100800c11004698000050100800c1108400216000444050100800c1100400800029014040208600c11006000014040200304401618008000000a405020030440104dc0001404020f300c1100400800029014041200800c110060000140800c110045504c0080004a014040200304421002000014040201102c01164008001780a4050100800c110060000009f0100800c9c004007000050100800c110843e002000014870100800c01154008
  | 8, 1, 11 => 0x14042e00800c11005c00000050100800c110ac0070000402003044011b01e0020000a4050100800c110044c8000bd01404020030440100200012805010081bc03044008000000a4050100800c24005c00014040200309001154008000050100800c4f00455002000014040213a00c110040080000521c0400c110043e0020000140402003768110040080000001404020030449b001c000140402003044d3084008000050105a0201100459002000014040207a04479004008
  | 8, 1, 12 => 0x5010080c003044010020000140402003044017700080000001404020032e401001c000000400c110043e078007000050100800c110057600200001404020030900b004008000050100800c47004550020000145a020030440104c00800029014040200304401146000128050800800c110040080000501003090110043e00200001404020030045500058800005020030440104ddb0020000140800c1102c0104c008000000100800c011541e001c00014042440800c11084008
  | 8, 1, 13 => 0x29014040215900c11006000334050100800c11004008001e001404020030440100200001404020030440177c0080000501008044011640023e000014047780800c11004008000050105a0200309001002000014040200319411084008000052d4040200304401002000230050100800c0115400800005344040201100459002000014040207a00c11004008000050100800c0c004001a60003d4050100800c1100400800005011dd0200304401002000014040200323411084008
  | 8, 1, 14 => 0x32014900100800c110060000140424403044470040080004a014040200300455002000015e30100800c11004008000050100800c011543e0020000140402003044010b0008000053440800c11004130020000a4050100800cc9044018000050100800de2044010020000008c0108b00c1100400700004020031b4110041e0020000145d0100800c110840080008c0140400c110043e00200026429014040200304401800005784040200304401002000000051740832411004007
  | 8, 1, 15 => 0x504004020030440100200027c040200304401078008000050100800c11004000a20000140400c110043e001b58000000140400c2403c01001c001280501003044010f8008000052100402003044010020000140402003004551fc008000050100800c240040023e0000a4050100800c11004008000050100800c110057c0020000140402003044012f8008000053440402003090010020000140402003004550008580004a0100800c1100439002000000051480800c11004007
  | 8, 2, 0 => 0x320100800c1100400146000224040200304401078008000290140402003090110060000a4050100800c4f044018001930a4050100800c11006000794050100800c11004008000050100800c8d00455002000014042bc0304401130008000050109100c110043e0020000140402003045e400400800005344040200311c010020000a40521c04020030440180009f0100800c1127001002000014040200324c11004008000050109102003004550020000140400c110043e000858
  | 8, 2, 1 => 0x50100800c112204c0020000a4050100800c1111c0180011901404020030440100200001404020110045904c00800005174040200300455002000015e80100800c1100400800005020030440104c0079e0000140402003045e6004008000290140402003044011620000140400c8d044010f800800000014040201101c01001c00000290100800c110041e7000050119402003044010020000100800c110045507800800005010081bc0304421002000014040200304401001cd8
  | 8, 2, 2 => 0x8e014040200309001002032014040206f00c11004009000057a80402003044010020000149002003044010008f8000041680800c110041e0020000145d01003044010f800800000014040200304421001c00014047a40800c1100400800029230050100800c1100600023805020030440104c00800004020030440b0041e0020000140402003044016fc008000050100800c11004000aa00000005010081a011004007000050107b020030440100200001404020032e411004008
  | 8, 2, 3 => 0x5020030449c004130020000a44a01404020030440180004a01404020030e801002000014874400800c11004008000050100800c1108400152000000750100800c11004007000290140402003044010fa00001404020030900104c008000050100800c11310010020000140800c110041307800800000014041d00804401001c000145d010081bc11004008000050100800c11004490020000140402003045eb00400800000014710100800c11001c0001404020bc00c11004008
  | 8, 2, 4 => 0x57b404020030440100200001404020030909c004008000050100800c111b0001a60000140400c240440f004008000d10100800c110041e0020000c8050100800c110040080000502003044790041300200001404020030900107800800000014200200304401001c00000050100800c011dc00700000034040200304401001c000a4050100800c110048580002901404020030440129a000015ec0100800c11004008000050100800c0108455002000014042bc0800c11084008
  | 8, 2, 5 => 0x14100200304401001c00174570100800c11004008000050100800dee044010020002dc050100800c2400400800000014840200304401001c00014040203800c11004008000050100800c241e4010020000140402003044014f0008000050110502003044210020000a405010910200304401800005010081bc0300455002000014ea0100800c110040080000501003044010843e0020000140402003044012cc0080000402003044010780023e00001404020030440107c008
  | 8, 2, 6 => 0x14040200300455001c0000005010030440108c007000050208b00c11004130020000150b0100800c11004008000051740402011004001520000140402003044011b000800005240040201100459002000014040200311c7900400800005011ef0200304401002000014a90100800c110840080015a0a4050100800c1100600000005010081581100454700029014040200323411006000014040200327047004008000050106f00c110043e0020000140402003044012b8008
  | 8, 2, 7 => 0x14041700304401001c0001404020030045500054800000054040200304401001c00444050100800c11084008000050100800c110e42100200001490020030440104c00800005010f80200304401002000015f00100800c11004008000000140400c110043e001c00014040205604401164008000050100822c03090010020000a4051740402003044018000050100800c2400409002000000050104813c11004007000050110f0200304401002000230320100800c11004008
  | 8, 2, 8 => 0x5010af00c110043e00200001404020037cc11004008000050100800c6d04401002000000050100809001164007000057c8040200304401002000128320100800c110040080000501003044010f80015200001408158030440104c0080000501003044010f9f10020000140402003090b4004008000052400402003090010020000140402011004590006980000501008218110045900200000005020110045904c00700005010480201100459002000014042bc0800c01154008
  | 8, 2, 9 => 0x40200304401079f6002000015f50100800c1100400800005010081e803044210020003d4050100800c11084008000050100800c1100477002000488050100800c11004008000290140402003044010860000100800c110041307800800005020030440104c001a6000014040200304401001ce80000501008158030900100200001404021f400c11004008000051200800c110041300200001404020030440b004698000050100800c11004fe00200001404020110044c164008
  | 8, 2, 10 => 0x50100800d56044010020000140800c1100413000518000050100800c117e401002000014040200309001130008000050100800c11005f80020000a405010081bc030440180008c014040200322801002000000570100800c110040070009f014040200304401002000014040200309001000698000050100800c01154006220007dc050100800c11004008000050100821803090010020000140800c110044c04c008000000140800c2400413001c00014041200800c24004008
  | 8, 2, 11 => 0x1110140400c110043e0020000140402003044170840080000501003044010e43e0020000a4050100800c11084008000000a4050100800c11005c00000050100800c3a004007000050100800c11004550020000140402003044017ec00800005224040200304401002000444050100800c01154008000050100800c2400400146000014040200300439154008000050100800c110c40100200001404020030440b000698000a7014040200304401002000014047e80800c11004008
  | 8, 2, 12 => 0x50105a0200304401002000000050100800c110b000700032014520200304401002000014040200304401001618000050100800cc9090010020000a405010af020030440180000540804020030440100200001404020030450c0040080000521c0402011004590020000140402003044214100080002901404020030440115200001404020030440176c008000050100800c1102c01002000014041200800c96004008000057f004020030440100200001404020ed00c11004008
  | 8, 2, 13 => 0x5010080440116400162000014040206f00c5f004008000050107a00c110043e0020000000402011004590780070000521c0800c11004130020000140400c110043e7f800800005010080901100459002000240040200304401078008001fd0140402003044010020000004a0100800c110e4007000050100800c110856a002000000320100800c1100451700000014040200303001001c00014040207a00c011540080004a01404020030446c0020000100800c110041e660008
  | 8, 2, 14 => 0x8c014040201100459002000014048000800c1100400800000020030440104c1e001c0001048020030440107800800005344040200304401002000014040200341811004008000050200309011004130020000140800c4f0440104c00800005010080444700459002000014870100800c24004008000050100800d8e090010020000100815803044010780080000501003044010f9df002000014043a00800c11004008001ff0140402003044010020000140402011004596b8008
  | 8, 2, 15 => 0x402003044011301e0020000140800c1111c0104c008000000100800c240041e001c0001404020030041715400800000014040200317c01001c00014040200304401804008000050100800c4f090010020000100800c110041e000698000050100800c11220210020000a4050100800c0115400800005020030440104c0016200000005010030440f004007000050100800c110040034a000000052400800c110048f700000014042bc030444c001c00010082180304401078008
  | 8, 3, 0 => 0x50100800c110e801002000128050100804401164008000050100800c2411c010020000140400c11004170f80080000501008044011643e0020000140402003044010017e800029444050100800c110060000c805010081a011004008000290140402003044010e600023005020030440104c00800005174d1020030440100200001404020110045980800800000014040203004401001c000140402003044010016e8000290140400c110043e002000014040200309001000588
  | 8, 3, 1 => 0x5020030440104c00216000464050100800c01154008000050100800c2401c0100200012805020030440104c008000050109102011004590020000140800c110043e04c00800174014040200304401002000014040206f0440105c008000050100800c1108459002000014048100800c1100400800005010fc0200304401002000230050100800c2400400800032014040200304421002000014040220300c110040080000501008044011640021600001404020030442d084008
  | 8, 3, 2 => 0x50100800c110046400200001404020030440181c0080000501008818030440100200001404020030900100085800000014040200308455001c00014040216b00c11004008000050100800c111b021002000128050100800c24004008000050100800c0c044010020000a405010081e803044018000050100800c240043e002000000050100800c11310007000050120502003044010020001280522404020030440080000521c900200304401002000014040200304401001e78
  | 8, 3, 3 => 0x4a01404020030440b0020000140402003004553dc008000050100800c1100609002000014042440800c24004008000000140400c110843e001c00014040206f00c111b0008000050100800c110051d0020000140402003044213d0008000050100800c6d0046c00200001404020bc00c011540080020801404020030440100200001404020030048815400800000014040200322801001c000140402003044212a0008000050105a020030442b00200001491020030440104c008
  | 8, 3, 4 => 0x51740800c1100413002000014f10100800c110040080002901404020030440105e00001404020031b411084008000050100800c1117c0100200001404020030460c0040080003201404020030045500200001404020030b401154008000050100800c8d0900100200001404020030440182c008000870100800c110041e0020000140400c11004880f8008000051740402011004590020000160a0100800c1100400800000014040200319c01001c000140800c8d0440104c008
  | 8, 3, 5 => 0x14040200309009001c000145d0100800c24004008000040200304401078001620000c80501003044010f8008000050100800c11838010020000140402003004552ec00800005010030442d0043e002000014041205a00c11004008000b7014040200304401002000834050100800c11004008000050100800c01154590020000100800c2404401078008
  | 9, 0, 0 => 0x40200304401078007014040200309011004008014040200313c11004008014870100800c11004008014040200332411004008014040200304401000518014040200304401130008000050100800c24004007014040200304401000698014040208600c1100400800005020030440104c007014041200800c11004008014040205600c11004008000050100804401164007014900100800c11004008014040208b00c11004008
  | 9, 0, 1 => 0x444050100800c110040080140402003044010e4008014042bc0800c11004008014040200304401000548000050100800c11004007014040206f00c110040080140402003044010840080145d0100800c11004008014040200323411004008014042440800c11004008014040200304401000858128050100800c110040080140402003044010f8008230050100800c11004008014040200304447004008014040200304401000588
  | 9, 0, 2 => 0x14040200304401154008014890100800c1100400827c050100800c11004008014044400800c1100400801404020031b4110040080000501003044010f8007000050100800c011540070140402003044011b00080140402003044011640080c8050100800c1100400801404020030442d004008014040200304401220008000050100800c1108400701404020030440105c0080a4050100800c11004008014040207a00c11004008
  | 9, 0, 3 => 0x1404020030447900400801404020030449c00400801404020030440107800801404020030440104c008238050100800c110040080140402003044010008f8014d10100800c11004008014041680800c1100400801404020030440b004008000290140402003044017
  | 10, 0, 0 => 0x50100800c11004007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x38003e003807c0e3ff8c7fffff1ffffe3f1fffc7bffc0000fffffff0000000000000001fe0000000007fffffff8000000000003f007e03fc03fe03f07f01f8783e0783f07c1c00f0fc601b8e0039ce039c721c1ce67618dcbfffffff80000000000000000000
  | 0, 1 => 0xf00003838000038c00000000000000001c001f001c03e3ffc039cfffffff0000000000001ff1e1fe01e003e70707c3c718f9ffffffff80e71c8707399d863728007f8000000001ffffffffc03e38e0039c00000700000e070001c200000007fff0007fff80007ff00
  | 0, 2 => 0x380070007003980060727ffffffff87fffe3e3ffffe39ffff00000003c007c0000000000001c7001ce7000e380e0073380c0e5fff00fffffffffc00000003ffff8007fffffffc0000001fffe003fff03c3e003c007ce0e0f878e31f2001fe0000000007ffffffff00f8
  | 0, 3 => 0xfffffffc00001c0000381c000708007fffe0000001ffffffffffffc003fc00fffffff00000000ffffe000000000000007f807fc0700f81c7ff18f80e0e3470706624630d0e3ff8c7c78f81a39c7cc1236793ffc000003c007c0000000000001c7001ce000003870007c38700f9
  | 0, 4 => 0xe38ff18f80e71cb8f8c66279c8d7ffffffff8000fffe0000fff80040000000fc00000ff00f800fc1f1fffffff81e003e70707c3c718f90000000380e000070700000630071c0073800000e00001c0e00038471ffc631fc638de3e31989e7234000000000000000e0e733b00000
  | 0, 5 => 0xffffffffffffffc7ffc1ffc7f8381ff803ff87ff07c1c1f0f039c18003c0000000000e0e0f87800001c0001c000000380e0e733b000e1e3800e7380e000070700000630000000000000000000000000000000000000ffffffffffffffffffffc7001ce00000000000000000000
  | 0, 6 => 0x3ff00003ff800003fc0000000001c003801f801fc01f03f3ffc03ff03fe07fff00ff8003e0200001ff8000000000000007ffffe3800e707f18e378f8c66279c8d7fffffffffffffe0000000000003ffc039ce039c721c1ce67618dca00000007e00fc07f8e7ffb7e0fe
  | 0, 7 => 0x1f8f01f38fe703bf3f0783bef0e7ffffffe0003ffe0001fffe003fc00000000001fff0000ffff001fff81e1f07e1ffc18f8f83c38e70603f0f07c00f800f807fe01f83fc7e00070007800f80001c0e0003878e00000e039c72000000000000000000007e00fc07f807fc07e0fe
  | 0, 8 => 0xf00003838000038c007ff807fe0003ffffffe0000003fc71ffc63e039c721c1ce67618dcbffe000000000007ffffffffffff000000000ff81fc03fc01fc0f80fe00783e07800f83e3e0f0e39c180fc3c1f03c007ce0e0f878e31f3c0e1fc18e031f88181f0f8821e3
  | 0, 9 => 0x3f000003fc000003f000000000000780001c1c1f001c63e0000000003c0000e0e00000e30000000000701c0000e0e00000c600e3800e7000000000000000000007ff80739ffffffe3839ccec31b97fffffffe039c72000000000000000000007ffffc07fffffc07fffe
  | 0, 10 => 0x3f007e000000000000007ffffffff803f01fe01ff01f83f80fc3c1ffc3ff831f1f07871ce0c000000000000000000000000000e3800e0380e71c8707399d800708007f80000000000000000000003ffc00000000000000000000000038e00318fe31c68e0e733b7391a
  | 0, 11 => 0xe0000e0000001c38003e1c3807cfffffffe07fc0fe000000fe07c04003fc00fc01f80fffffffffc1fc00000007fff0007fff80007ff00fc0f0e000f001f38383e1e00070fffffffffffc001fffe0001ffc03fffffff03fe07f00ff007f03e02000000000000000000000000000
  | 0, 12 => 0xf001f38383e1e38c7cffffffc007800f9c1c1f0f1c63e7f1fffe31fc63fde3e3f9f9e73f6381e03001e000670700c0471818e0000e000f001c38383e1c38c7cf1c0073800000e03839ccec00387f03c3e000000000000000000001ffe01fffffffff8000000000000
  | 0, 13 => 0xe3800e73f0e7fcbfc73ffdbf37fffc7fff807800f9c1c1f0f1c63e7fe3c3fce3f9c7efcfcfe7efbdfbc0001c0000003800007038000e1e3800e7380e71c8707399d863728007f8000000001c1c1f0f0000038e0039c0000000000000000000000000007e00fc00000000000000
  | 0, 14 => 0xfffffffff0ffe0c7c7c1e1c738300000001f87ff063e3e0f0e39c1bffc0000fffffff000000000000000000007e00fc07fffffc07e0fee3800e70000000000000000000071c00739c0738e40001c0e0003878e0039ce039c721c1ce67618dca000000071fc0007e7e00007de00
  | 0, 15 => 0x380007380e70087070181863027ffffffe00038e40001ccec00397ffc039c03c007c0000e070001c3ffe000000000000000000000000e3800e73fff8003fffc0003ff807e0787c1ff83ff9ffc1fff1fe3fc00000000000000e000f800e01f1c700000701ce390e0e733b0c600
  | 1, 0 => 0xff003fff8003ffffffffff80000000000000001fffe000000003f03c3e000000000000000000000001fe0000000007fffffff800001c7ff18c0f00033838060238c0c7ffffffe07fc0fe0000000000000003fc000000000ffffffffffe01c7e1fcffe1fff98f8ff3fb8e7e7
  | 1, 1 => 0xff00000000000000000000007ff80001ffffffffe01ff01f83f80000000fc01f800000000000001ffe00007ffffffffff80007ff0000000003fff80000000000000007e00000007800f9c1c00001c60038e3ff9ce039c72ffffffff18dca000000000000000e0e733b00000
  | 1, 2 => 0x1c7ff18c0f18034038c00240c80000000000780001c1c1f001c63e0000000003c007ce0e0f878e31f238ffe318fe3ffff1f1fffff39fffc0f0f800f001f38383e1e38c7c81f8783ff87ff063e3e0f0e39c1bf03c3e0fffe07cfffff878ffff3fffffff80000007fffffff80000
  | 1, 3 => 0xffff0f83fffffff8383e1e38c7cfffffffe07800f9c1c1f0f1c63e7ffc03fffffffff00000000ffffff80000001e003e00000000000000000000380e0000707399d863000e07f8c00780019c7c63313c60600000000fffffffffffffffffffe00000007e00fc07f807fc07e0fe
  | 1, 4 => 0xe3800e73fffffffffffffffffff80000001c0738e43839ccec31b940000000fffff80ffff0780ffe0df81fff181e003e71f1fcfcf39fb03f0f07ff0ffe0c7c7c1e1c738371c00739f873fe43839ccec31b97800038000000700000e070001c3f81fff000000000000000000000
  | 1, 5 => 0xe3800e73ffff1cbffff99dbfff280387806380c702060603020840bfffffff03fe07f00e3000903e03f81e1f001e000070707c00718f8fc0000000f001f38383e1e38c7c8e3ff8c6078c01bc7c63313ce46871ffc631fc638dffffffffe7234001fe00000000071f18cc480000
  | 1, 6 => 0xfffffffffffffff8383e1e38c7cfff8000007800f80000000000003fffffff03c007cffffffffe31f2001fe00000000070707c3c00000000000000007ffc0003fffc007f800780000780001c1c1f0f1c63e00000000fffff83ffff0787ffe0c07e1e0ffe1ffc18f8f83c38e706
  | 1, 7 => 0xfff0f07ff0ffe0c7c7c1e1c73830e3800c63f8c71a00000001ce46bffc0380fffffff0000e070001c207e1e0ffe1ffc1ff8fffc3fe7fe00000003f007e007c001e00700301f8783ff87ff063e3e0f0e39c1bf03c3e003c007ce0e0f878e31f3fffffff80000000000000000000
  | 1, 8 => 0x70f00ff0ffe0c7c7c1e1c73830e3ff8c7ff8ff1bc7c63313ce46bfffffff03c007c0000e070001c3c7001ce701ce390e0e733b0c6e50000000380e7000707399d863720e3ff8c63f8c001c7c60001ce40000000000000000000000000000000000007e1cfc07f8e7ffb7e6fe
  | 1, 9 => 0x3fffffff0ffe0c7c7ffffc73fffe0787c000000e1c001f0e1c03e7ffc0000fffffffe0e00000e3001c7001ce7e1cff90f8e73fb0e6e703f0f07c00f800c007c001c038000000001f87ff07fe3fff0ff9ff800000000000000ff00ff800000038ffe318fe31c6f1f18cc4f391a
  | 1, 10 => 0xe0000e0380e01c0707399d86370ffff87c007800f9c1c1f0f1c63e7fffffff03c007c0000000000001c7001ce701cfff8e0e7fff8c6fffffffffc7f18e378f8c66279c8d0e3ff8c600000000000000000003f03ffe003c007cffffffffe31f3ffe00007ffffff8000000000000
  | 1, 11 => 0xfc000003fff81f3fffc0003ff807ffffffe07800f9c1c1f0f1c63e4003fc631fc638de3e31989e7235fffffff8000fff80007fff800fffc0ffffc0f001f38383ffff8c7f80000001fffffffffffffffffffc00000001fc638de3e31989e7235f80000001e003e0000000000000
  | 1, 12 => 0x3fff8003838000038c0000000001fffc71bfffe3313ffc68000000000000001c1ce67600001f81e1f001e003e70707c3c718f9ff8f0ff00f001f38383e1e38c7c81f8003ff87ff060000000039c1bf03ffe003c007ce0e0f878e31f3fffe1ff81e003e70707c3c718f9
  | 1, 13 => 0xfff800000003ffffffff8c7cfffffffe07800f801c000f0060040000000fc39f80ff1cff80fcdfdffe000001e003e7070000071800fc0f0f800f001f0000381c00070f007ff0000000e1fffffffe003840fc3c1ffffffffffffffffffffe00000007fff0007ffff33b7ff00
  | 1, 14 => 0x3f0f80007c7c000073807ffffffe07fc0fe01fe00fe07c07ffffc63fffffffe3e31989e723438e00000fe31c6800000000000000000003ff07e03ff83fe03fc7f0000000007800f9c1c1f0f1c63e4003fc000000000ffffffff000003fffe3ffffffc7f1f18cc4fff1e
  | 1, 15 => 0xfffffffc0f181fc038c01fc0c8080000001c0038003839ccec3039071ffc631fc638de3e31989e7235c7001ce7fffff97ffffffb7fffffc7fff8c0f181f7838fe1e78cfcffc787f800000000000000000003fffffff0001fff0000ffff001fe07e1e0ffffffc1ffff83c3fff06
  | 2, 0 => 0xfc0f00000f001f38383e1e38c007ffffffff800001fe000001f800071ffc63fffe38dffff1989ffe3400000000fe300071f1800073900fff00e7380e71c8707399d8637281fff83ff87ff07fffffffe39c180003c0000000001f1f078700001ffe01ce7ffffff8000000000000
  | 2, 1 => 0x3ffffe03fffc0003ff800007800007800f9c1c1f0f1c63e400000000000000fffffffffffffc7001ce701ce390e0e733b0c6e500000003fff8003fffc0003ff807ff80001ffffffe0000000000003800038000000700000e070001c3c7001ce701c0380e0e70380c6e1
  | 2, 2 => 0x3f0f07ff0ffe0c7c7c1e1c73830007f800000000000000000000038e0039cfc3fff31f1fe7f71cfcfffe01ff81ff03f8000000001f01e0000e000f001f38383e1e38c7cfff807ffc073ffe3839ccec31bffffffc00fffffffffffffff00000000000000000000000000000000
  | 2, 3 => 0xfc0f0f800f001f3838000038c007ffff8c63f8c71bc7c63313ce4687fffc7ffffff8fffff1f8fffe3c07e000ffe1ffc18f8f83c38e70600000003fff8003ffffe003fffc7ffffffe0780001c1c1f001c63e3ffc3c1ffffffff1f1f07871ce0c07e00007e1ffc18000000000000
  | 2, 4 => 0xe00f0e0000001c38383e1e3807cfe07ffc007800f9c1c1f0f1c63e40000000fc01f80ff00ff80fc1fdf81e1f001e003e70707c3c718f9000f000000000038383e1e3807c0007f801fffffffffffffffffffc00000000000000ffffffff00001ffe01ce7ffffff800000000c6e5
  | 2, 5 => 0xe3800e7380e0000707399d863007e3fffc607800f9c1c1f0f1c63e7fffffff000007c0000f878001f3ff001ce71fce3f0e0e733b0c6e5ff8f0ff00f001f38383e1e38c7c80000001fffffffffffffffffffffffffff03c007ce0e00000e300007e1e0ffe1ffc18f8f83c38e706
  | 2, 6 => 0xff0000000003ffffffffffff8e3ff8c63f8c71bc7c63313ce46bffc0380fffffff00000000000000000000701ce390e0e733b0c6e5fc0f0f800f001f3f3f3f9fb8c7cfff80739c073ffe3839ccec31b947fffc7ffffff8f1fff078f1fe0c00000007e00fc07ffffffffe0fe
  | 2, 7 => 0xe3800e7380e70007073980063727ff80739ffffffe0000000000000003fc000000000ffffffff00001ffffffff01c0000e0e00000c600fff00fff80e71c8707399d86372ffffffffff83ff9ffc1fff1fe3fc0fc0000fc3ff831f1f00001ce01c0001c07000e380e0e733b0c0e5
  | 2, 8 => 0xff00380e0003fffffffc630000000001f803f01ffffff01ffff80fffc7ffc3ff83ffff1f8fffe3c070000e7e1cfc10f8e03c30e60600000003f007e038003e003807c7ffffffe00000fe0001fffe003fffffffff1fc7fffe3e31989e73fe07e1e0f8000fc1800003c380006
  | 2, 9 => 0xff18c00000038f8c66279c8d0007fffe0000001fffffffffffffffc03ff0001fff00000000001fff8001c001e003e70007c38700f9e3f0fe7ff0ffe0c7c7c1e1c73837e00000007800f9c1c1f001c63e38e0039ce039c72fc1cfe76f8dfa0000000000000070007c00700f8
  | 2, 10 => 0xfff00fffffffffc00000003fffffffffffff803f000000000000003fffc3e003c007ce0e0f878e31f2001fe0000000000000000000000000ff18c0000003fffffffffffffe00070007800f9c1c1c0e1c6387fffc3fc03c007ce0e0f878e31f200000007e1ffc07f8fffc07e7fe
  | 2, 11 => 0xfffffffc00001fc000001fc0000fffffffe07800f9c1c1f0f1c63e7ffc039c00000000000000000001f81fff001e003e70707c3c718f9e3f00e73f0fffcc707399d8637280000001fffffffffffffffffffc0000000fffe000ffff0000ffe01f81ffff81e003e70707c3c718f9
  | 2, 12 => 0xf00003838000038c0000000001c0738003839cc0031b90703c06003c007ce0e0f878e31f238ffe318fe31c6f1f18cc4f391ae3800e73f0e7fc80000000000000e3ff8c63f8c71bc7c63313ce46bf03c3e00000000000000000000007ffe0ffe1ffc18f8f83c38e706
  | 2, 13 => 0x3f00073f0ffe0c7070181863027fff87c000000000000000000000000000003c0000ffff0000e3001f81fff001e003e71f1fcfcf18f91c7ff18fff1fe37ff8ffe27fcff000000003800701c6003301c80680000000fc01f80fffffffffffffffe01fffffffff8000000001f01
  | 2, 14 => 0x380e000070700000630071c00739c0738e40000000000003f03ffe003c007ce0e0ffffe31f238ffe31ffffffffffffffffffff00000003fff8e03fffc6603ff8d71c00739c0738e43838000031800000000003fe07f00ff007f03e0200000007ffffff8000000000000
  | 2, 15 => 0xf07ff0ffe0c7c7c1e1c73830007f800000000000000000000000000000fffffff00000000ffffe001ffff800000000007fff800fffff0007fffffffc0000000073830007f8c60000001ffffffffce4680003c1f00000001f1f07871ce0df81e1f07fffffffffffffffffff
  | 3, 0 => 0xfffffffc0f001ff8383e1ff8c7c8e3ff8c6000071a000033120006871ffc631fc638de3e31989e7235ffffffffe1ffff8f8f83ff8e70700000003f0ffe007c7c1e0073837ffffffe00000e1c001f0e1c03e7ffc03fffffffff0000000000001c7001ce00000000000000000000
  | 3, 1 => 0xff0007f180038f8c66279c807fffffffc7f38fdf9f9fcfdf7bf4003fc000000000fffffffffc1fdc0001c07e00ff87f807ff87e0ffe3800e7380e7fc87073ffd8637ff1c00739f87f8e43e3fccec39f97ffc03fffffffff000000001fe0e07e1e0f80000000000000000000
  | 3, 2 => 0xfc0f0f838fe01f3f3f3e1e3ef7cf1c00739c0738e5ffffccec31b978e0039c0001c720000e676001cbfffffffffff03e7ffffc3c7fff9fff00003fffffffffffffffffff80000001ffffffe00000000000038fc039ffc3fff31c1ce6761cfce00001ff8000000000000007ffff
  | 3, 3 => 0xfc0f0f83f007e03fc03fe03f07f7fff87f9ffffffff9f9fcfdf7bf78e0039ce039c720000000018dcbc0001c000000000000000000000fc0f0f83ffffff3ffffffe3fffffff80001ffffffe0000000000003f03c3e0ffc007cffe0f878ff1f2001e1f0000000070707c3c718f9
  | 3, 4 => 0xfffff003ffffffc0000000000000007f801f800001fffffffff8003fffffff0000000e000f800e01f1c7001c0701ce3900007038000e1fff00003ffffffffffc0000000071c00739f8738e5fe39ccedf9b97ffffc0000000000000000000001f81fff07fff03e7fffffffffff9
  | 3, 5 => 0xe0000e0380071c0700399c06072f1c0073800700e4003800ec018078e3c39ce039c72fcfcfe7e18dcbfffe1f07ffffff8000000000000fc0f0f800f001f3ffffe1e38c7cf1c7ff39ffff8e5fffffffffff97fffffffe039c72ffffffff18dca00001ce00000000e0e733b0c6e5
  | 3, 6 => 0xffff0f83fffffffffffe1e3fffcfff80001fffffffffffff01ffffbfffffff00000000000000000001f81e1f0000000070707c3c00000000ff003fff8003fffffffc00007fc787f9ffff8fdfffffcfdffff4003fc000000000ffffffff00000001e0007e00fc07ff07ffc7e0fe
  | 3, 7 => 0xfc0f0f800f001f0038001e00c00fe07ffc00000001fffffffe00003800038003c0070e0e0e070e31c3ffe00007ffffff8e0e00000c600ff8f0ff380e71c8707399d86372fffffffff873fe5fe39ffedf9bff8e0039c00000001c1ce67600001c71ffce00000000000000000000
  | 3, 8 => 0xfffffe73ffffffffffffffc6372fff800000003ffe0000000000003fffffff0000000ffff000000001fffffffffff0000000000000000ffffffffffffffffc03fe03f07f7fffffffffffffffffe0001ffc000000000fc01f8000000000fc1fdff1e1fe7ffcfff7ffe7fff7feff
  | 3, 9 => 0x3fff800000000003ff807ffffffe00000000000000000000003ffff00000000000000000000001fe007e00fc07fffffff80000e0000e03fff81c3ffff81c3fff0ffffffc1fffffffffffffffc63e7f03c3e0ffc1ffce0e0f878e31f2001fe007fff0007fff80007ff00
  | 3, 10 => 0xf00000f000038383e1e38c007fffffffffff8e5ffffccedfff97803c3800000070e0e0f878001c2001fe000000000007f803f80000fffffffc00000038383e1e000007e0787c007800f9ffc1fff1c63e78e0039cffffc721c1ce67618dcbf81fff07fe0ffe7fffffffff8ff
  | 3, 11 => 0xfc0f0f8000001f00003e1e0007cfff80001fffc001fffe0001ffc03f03c3e0fffe000ffff0000ffe01c0001c0701c0380e0e70380c6e1fc000f800f001f0000000038c7cfffffffe0000001fe01ff0000003ffc039cfffffffffffe676fffcbffe01ce7ffffffff8e7ffb7e6ff
  | 3, 12 => 0xfff00ffc00000000000000000007e0787c00000001c001f001c03e3ffffc00fffffffffffffffffe01f81e00001e003e70707c3c00000e38ff00380e71cbfffffffc000071c00739c7f38e5f9f9ccedf7b978e3ff9cfc39ff2fffffffffcdffffffffffffffff8e0e733b0c6e5
  | 3, 13 => 0xe3800003ffff1cbfffc0003ff807fc787c1c7f38fdc1c1f0f1c63e7f03fc0003c007cffffffff00000001fe007000e007fffffff8c0e4fffffffc0f00003838000038c000007f801fffff01ffffffffffff8003c000fffe000fffff878ffe01c71ffce00000007fffffff80000
  | 3, 14 => 0xffffffffffffffffffffffc0000000000000000001fffe0001ffc03fe3fffce3f9c7efffffffffbdfbc7001ce7e00fc07f807fc07e0fefc0f0f838f071f3f383f9e3ec7e8007f8000780001ffffffffc6000003fc0000000000000ffff00001ffffffffe00fc07ffffffffe0fe
  | 3, 15 => 0xffff0003fffffff8383e1e00000000000000003f000001ff00003fbfffc3e0fffffffffe0fff8ff1ffffffe0000000007fffffff80000fc0f0f8000001c0000381c00070fffffffffffff01ffffff01ffffbf03c3e003c007c0000000000001c7001ce7000e000e0073000c0e4
  | 4, 0 => 0xe380000380e71c870700000630071c00739c0738e5fe39ffec31b940000000fffe000ffffff80ffe0000000007fffe007ffff3007ffe4000ff003f007e03fc03fe03f07f0000000007fc00001fe000007c03fffffffe001c001c00e600181c9f81e1f07fff03e70707c3c718f9
  | 4, 1 => 0x71c7ff39c0738e43839ccec31b97ffc0000fffffff1c1ce67600001f81e1f001e00007070000071800fffffffc0000000707399d800007ffffffffffc001ffffffffffc038e00000e039c721c1ce67600001ffffe007fffffffffffffffe0fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x24922296d205a53d803f403f07f0e3f70c6bf2d71f979637178c46bffe2000fffffff49494aab40091249ff0824894a5ffffffff8000024922297f207e53fc03fe03f07f256a5aaa4f93647c9c84f2fd689f8e0479ce079c723c3ce67639dcbfffffffc91290049494aa24b596
  | 0, 1 => 0x4924452adfb0083dbd88043ff90b2c9135b69d2d69ec69fa21fbbffffe679cfffffff5959ceef50999ff1e3fe53f4a7e7a7a7e3e7defdffffffffc9f79cafafbdddafffbdb6ffd6bfb27fbffffffffff83fb8e0479ca0694703434e47439dca92488a57fff0107fff90087ff21
  | 0, 2 => 0x208002138007040f0039800e0725b6ddd6a9027fbe1213bfde0037bf9220006fdadff49494aab40091c7023ce7034e381e1a733a1cee56db007bedbb5ad000000003ffffa4919d6bfffc04092932a888025bf03c3e027c84fce4e4f878eb5f36c9ff5836c96effffffffff40f8
  | 0, 3 => 0xfffffffec9b59c2dadbd5d2fffb8003bffe00000016d6d6aa97fede493fe1024c84b492929544694d24924452fe40fca7f807fc07e0fe555aa4a781e0eb4f0f0e664e71d9c76618dc60f8327987cc1274793ffe2000fffffff49494aab40091cf267deda74b7a7b1a7eba7eeff
  | 0, 4 => 0xe386618f81e71ca2a294c8a18a94924cc21f900097fe0040dff808092488a5fc81694ff00fd00fc1fdfffffffdbf6b7e7b7b7ebe7ffff4924452bc9f0082faf88042ff90f3c88f3969d2de8e869d8e8f3bb471fb8631f8638dc3c31989c6235249330824894a5bebef77f80000
  | 0, 5 => 0xdb6ddd692dfa5ac27fc0bfc0f80c8df841f224a491c9c9f0f02941a403c2000100048e4e4f87800001c4023c8302c6391e1e733b14ae1e3811e7381e4080f0f29150e752b6db33df244a40125252a012d65800000006ddadff6d6d6abb694d3cf267dec81090049084aa24a496
  | 0, 6 => 0x4924452bffb0083ffd88043ff909249114be903d29fc01fe01f83f9248894a4a6c920ff00ff8003e0324910f7a4894a5a4a4a555dffb7e3811e72368c6354546333542467ffffffffffffffb7b7bfdfad77bffe679cf27de723c3ce67639dcb4d2675afe48feb7f9e7ffb7e0fe
  | 0, 7 => 0x1f8e11f31ec623b6360783b4a0e5b6ddd6a0003fbe0001bfde00379249114a9224ddf92924aab96a91f81e1f02509481c4c4c961c10902762d2e892d925f906fe01fa2fc7e0487004f909f8c8c9d0f0d2ba78e00000e079c720808422200080db6ccf7ff52fca7fc97fc07f5fe
  | 0, 8 => 0x480405009f2008393908043ad10924a214a9226d29fffe40200037871fb863725ce72aeae7332af6e7fff100049129001212100814a2124922296456c9ae49b654ee554bfe04383e4f909f8a4a49a58a95380fc3c1fb5ed6fc76766d3c7dedfc0e3dc19c273b89393f0f896be3
  | 0, 9 => 0x3f200003fc008003f01036db33df6fdad69ededfa21ffffdb6d114ab7ed6b4f6f66810ffed28200084703c0101e1e10081ce21efb77ffe48948024a4a55125acb7ffccf39ffffffefafbddfef3bb7ffffffff27de729a9ad76696bacdb6ccf7fffffda7fffffc87ffff
  | 0, 10 => 0xb6d88003f64ff7d25252aad00247ffffffffd4bf29ff25ff89fd7f80fc3c1fd837b031b1b078714a0c4924452c80090049004a804a096e3811e4381e71c8f0f399d8a570c927fc209225297b7b7bfde00003ffe2000922520000000000000011c62339ab4a5631e1e733b6311a
  | 0, 11 => 0xe4030e8093213d39093e1c3a57cedb4ceb404d80d6000000de07c06db7feb5fd93fdffffffffffc1fcdb6ccf7ffff9107fffda887ffb7fc0f0e009f213f39393e1e1a574fffffffffffe441ffff6aa9ffedf6db775a037e06b00ff007f03e0292488a54912000494900004b500
  | 0, 12 => 0x97213f19191a0e1a534ffffffe16fdadf9ededfaf9d6be7f1ffbe33fce7fde7e7f9f9ef7f6381c03003c004660600c0461018ec070f809f213d39393e1c3ad7cf1c08f39c0f38e47879ccec73b97f4bd3ea92240009292904096b21fff10f7fffffffa4a4a555eb5de
  | 0, 13 => 0xe7933ef7f3e7fdbfcf3ffdbf77fffe7fff94fd29f9ededfaf9f7bf7fe3c7fce7f9cfefcfcfe7efbdfbc0021c010242381212703814ae1efb77fffc9f79cafafbdddafffbc927fc209225297fffffffe000038e0479c802100010108444109084924452fe40fca6d806fc06a0de
  | 0, 14 => 0xffffffff68dec0e6e6e5f1e5acb0000000090252061212050600003fff314afffffffdbdb4aabd6a90492cc52fec9fca7fffffc87e0feeba55f7a48940024a4a11125ac271c08f39c0f38e47879ccec73b97cf2679ce97bd7b7d7deeff39dca92488a57bfe0107f7f10087ff21
  | 0, 15 => 0x380107300c60086060181842025b6ddd6a0003ca40001aecc0035bffe679cb7ed6fc7474ec7c79ddbfff98a54912900494900004b500eba55f7bfffc083fffe9153ffd2fe4f97cbff93ff9ffc9fff1febfc90080a02480494e400f800e81f1c70238c703ce391e1e733b1ce61
  | 1, 0 => 0xdb6ffd6bfffa5afffffffffff90800220009224001fffe402000003f03c3e002000008080904082121b6dffad6d9b4a5ffffffffcb5001c7ee18c5e10a330b086423188d6db6eeb406fc0d601b600de05402493ff5a491294bffffffffbfe43c7e3fcffc3ffb99f9ff3fb9efe7
  | 1, 1 => 0x924ff84000000024a4a551000007ffd514bffffffffe93ff57f83f89240000fc81f9449004a8040091fff98a57ffffffffffb55dfff6949200003fff80812524000100007e0602804f909f9c9c8d071d69a7cf3ff9ce97bd7bffffffff39dcb040230820084211e1e733b00000
  | 1, 2 => 0x186cc1080c18024030c00240880360303c04f90969c9c9f021d6be490080a025c84fce464f838e95f238fdc318fc37efe1e1add5e315afd2f4faadfb13f3dbdbe1e3fffc81b06834906d2061236050e01403f4bd3eafffe4fcfffff878ffff3fffffffed9bda5ffffffffcb596
  | 1, 3 => 0xffff8f83fffffffb7b7ebefad7cffb7eff44fd89f9c9edf0f9d7fe5248014a26ec4b4000000006bed3f81000013e427e2020241420048c3011c6381e2188f0f399d8e7108e2770c01f0431b878633138406092488a5fddbfffff6dffbbfd5fe000000036406ca3680354034068
  | 1, 4 => 0xe3811e73b7ef7fdf5f7bbfde77680000000c0b18e45858c4645298526d194fffffb20ffff2790ffe4ff81edf193e427e73737cbc77bfb4bf4f57f68dec0e6e6c1e1e5a8373c88f39f9f3fecfa79ddecf3bb7900438024c84f46424e870695d3fc9fff8010000049494aa241090
  | 1, 5 => 0xeba55f7bffff1cbffff99dbfff280387006300c602060603020840965b314a036e02900c3000903e03f81e1f013e425a72727c2875af9fc0800009f213f19191a0e1a5348c3770c6060c013058622130c44a79ffe735f96bcfffffffffc6234209dc000481084e1e18cc480000
  | 1, 6 => 0xffffffffffffffffffffffffffffffc40016fdadf88080905080123fffffffffffffffffffffffffff249ff0800800247b7b7ebe0000000000000000377c00012aac00247e0787c04f909f9c9c9f0f1d6be5249114afffe923ffff2293ffe4327f1e0fec9bda5adada7d78a506
  | 1, 7 => 0xfff8f07f68dec0c6c6c1e1c5283061800c62d08508000000018c46bffe6380fffffff6d6deafb695d24fe5e5ffe5bfcbff8dffc3fe5fe009020176006c006c001e00500313f9797fb06f60736372f0f2965bf27cbe5b7c96fcf6e4fd78ff5fffffffffed9bda5ededeff7cb596
  | 1, 8 => 0x70e00d605ac0c2c2c0e0c10811e7f70c7ff0ff3b9786b7138c56bfffffffb7ed6fcf6f6fd7cfffffcf267def83cf395f1e7bbb5eef7e3811e7381e71c8f0f399d8e7728e3f70c63f0c401878622018c44a4926610491294b5959ceef00001cf267defe7cffb7f9e7ffb7eeff
  | 1, 9 => 0x3f3faff60dec0c6c6e5f1c52cb7e0787c04d909e9c949f0e1d6be7fff2140fffffffeded6abbeb4d3c7227cefc3cfb91f9e73fb1eee70360d06800d800c006c001c02801249114bf927f2ffe13ff07f83f800088004800900ff00ff800000028b541086c11c6a0a08cc4a001a
  | 1, 10 => 0xe3011e6381e31c8f0f399d8e770ffffc7c16fdadf9c9c9f0f1d6be7fffffffb7ed6fcd2d2dd6cd6bbdc7023ce703ceff9e1e777f9ceedfffffffe7e9ce374f4e77375acf0e3f70c62408401050422010c44bf93fff06fdadffffffffffeb5f3fffdcf7fffffffededefd5eb5de
  | 1, 11 => 0xfd2c452bfff93f3fffda0e3ffb4ff6fdfea4f92df9c9c9faf9d6bfc00198630d8218dc3c31989c6234492675a8000b4a00004aa2000defc0f3fd49f213f39393f5f3ad7fc9244000dbb5bfedadad576d29a400000000d8218d4141088940011f81008013e427e3232341c34a69
  | 1, 12 => 0x4924452bfff8083fffc8043ff90a4922295fffc35bfffe5133ffca7080471060588623c3ce67629443fc9f1f037ed6fff6f6fd7df5af9ffaf5ffadfb53f3dbdbf1f3fffe80d8001f204a400000000002941bf93fff027c84fcf6f6fd7ceb5f3fb7e1f7dbf6b7e72727c3c7ffff
  | 1, 13 => 0x77fc00000002dadad552ad58edb6eeb406d80d001ec00f807c0596489adfcf9fb4ff3cff90fddfffff98a55bf6b7e7b7b341c7ff69fc0f0f809f213f39393e1e3ad7cf927ff20d2b5af7fffffffe52b840fc3c1ffdfffff7f7f6fbf7dedf964abad7fff4317ffff33b7ff21
  | 1, 14 => 0x120402b60d80006c6c000052804924cc2002b40d600da00fe02807fffb863fffffffcbcb5babc62b438f10000fc31c6a0a08444a00086c962797ff27ed3ff93fe43fd7fa40202804f909f9c9c8d071d69a6db7feb5d913b4bffffffff9412c3bfdc37cfd39c6e1e18cc4eb51e
  | 1, 15 => 0x9a6dd9480c1812c030c01bc088051408d29c0238a47879ccec7039175fb96b9fa638dd3d31989d6a35df6efffffffffb7ffffffb7fffffc6fcf889f393f7939fe1e7adfcffc78ff90442001212128892525249266100000ddf00004aef0009097e9eafffffd91ffff93cbfff27
  | 2, 0 => 0xfc0f0d009f213f39393e1e3ad34fffffffffd4a401ff256a89fd6d975fb96bfffe3adffff3999ffe7610488210fc300061e1800063100fffddf7bc9f79cafafb99dafff2c9fffc3fb26f697fffffffe294180903c1048129031b1b078700001fff77defffffffedaceff7ea4de
  | 2, 1 => 0x6db4452bffffed3fffdaa43ffb4c80784004b909f9c9c9f0f0d29a4000000000000002424201029443d74abef793ee395f5f733b5ffe5db6cc52bfffa5affffdaaefff90fffd514bfffffffb693bf57a837b880479020484703434e474295c3c7023ce703ca381e1e723a1cee5
  | 2, 2 => 0x1b0707e40948004848141052836db7feb5244800125252a892d4038e0479ce87bd733d3de6f739dca92400a501360100000000001f01e0010e0097213f19193a1e1a574f3c88f7bc0f3dec7879ccec73bffffffe10fffffffffffffff40091249100024894a5a4a4a55580000
  | 2, 3 => 0xfc0f0f809f213f39393e1e3ad7cffff70c73f4e71b878633138c4687ffbc7fdfb7b8fdbdb1f8fd6a3c0360007ec1bd81848481418a5066d2647abfff92d3ffffe043fffcffffffff6fdad69ededfaa9fffffffe3c1ffffffff5b5b4faf54a9c07e10006c1bd818484814180000
  | 2, 4 => 0xf40f0e8097213f39393e1e3a57cff6fffeb6f92df9ededfaf9febfedb6a8a5fd93fdfff49ffabfc1fdfb7edf7dbf6b7e7b7b7ebc7ffffb40f0a8096013739393e1e3a07c4927fc20dbb5bfffffffffed29a40000000491294b6d6d6abb00000db600c65b76b5a000000003ceed
  | 2, 5 => 0xe3811e7381e6188f0f399d8e752fe3ff7c66f98df9cdcdf2f1defeedb6eeb500016dc0000dd6c001bdff123ce73fce7f3e3e773f3ceedff9f3ff6dfa5bf3dbd3f5f3ff7f80000000499096848484020d29a7fffffffb7ed6fcf6f6fd7cffffe05a160aa409d81848483c380006
  | 2, 6 => 0x924ff841244a52ffffffffca5108c3660841f0c31a8386111284423ffe6380fffffff4949caeb401910402308302c6391e1e733b14a61fe0f1fc19f633fbf3f3f9fbad7cfbeccf39c0f3ffe7879ddfe73bb46ff3c5fdb37b0b1bdb078f16a0c4924452fec9fefffb6ffddfe0fe
  | 2, 7 => 0xe3811e7381e70c0f0f39950e772fffeefbdfffffffb7b79ddfad733fffffffdb37b4bffffffff96b2dffffffff93e9105f5f5aaa5ffb7efb11fffc9f79c8f0f399dafffbffffffffffdbff9ffedfff9ffffc0fc300ad837b031b1b028314a01c5023ca702ce391e1e733b1cae5
  | 2, 8 => 0xd34ffc63a5ea5affffffffce710924b33dff903f29ff6dff21ffffc0fdbc7fd837b039b9b178796a2c072060eec18d810d8c03c30a40624922297f207e53fc03fe03f07f4925dd6a000009600012ade00258f3fb8e71f8779dc3c31989c63bc05a160a8000d81800003c380006
  | 2, 9 => 0x6618c00000020a084402188900019d6a000000048496aa852adc92400a5000169400000000001bdf8161d013e427e72327c3c74af9e3f1fe7f60dec0c6c6e1f1c52c37e0703c04f909f9c9c9f071d6be79e0c7bce4f9cf6fc3cfe76f9dfac8040d0126425a72127c0874af9
  | 2, 10 => 0x249002949325ad000000001a57ffffffffffd4bf29b725bf89ad77bffff3eab7ed6fcf6f6f878ffff3fffffffc91290049494aa24b5960006618c00000029a98c442bd99fe0687804f909f9c9c9d0f1d6ba7fffe7fcb7ed6fcf4f4fc7cfbdfa4b64c57fe5bfca7f8dffc07e5fe
  | 2, 11 => 0x92499840000012c000001bc00007fffffffffffffffffffffffffffffe679c92252001010844410909fedfffd5bf627e7b7b7ebe7fff9e3f19e73e1ffdccf4f79bdce772a4922295fffdbfffffed577ffda400000006dda0206d6d201069443f81efff93e427e7b7b7ebe7ffff
  | 2, 12 => 0x6c0405009f212d39391a043ad34b0c00319c0f38607879cc2073b94703806027c84fce4e47838eb4f2186cc318b42142414108806311ae7933ef7f3e7fdb6c637f9b526f4f3f70c6bf2d79f9796b7578c46bf27cbe59201200928095409612d27fff0fec1bd81cdcdcbe38a506
  | 2, 13 => 0x3f0907360dec0c64641a1c42027fffc7c1244a4010101208104241249114afffe020ffff2010ffe43f89fdf017e52fef3f3fcfcf5af93cfee39ffe1fe77ff0ffe27f8ff020910423900709860033018806892488a5fc81f94ff24ff90fd5fffff10a57ffffffa4a4a555a1f49
  | 2, 14 => 0xc3011c6381e0080f0f29150e710f1c08f39c0f38e430318ccc21313f93eff027c8dffe4e4ffffeb5f238fdc31bfef7fff7f7bdddf7b7b4d3665affff8e93fffce643ff9df1c08f39c0f38e47879ccec73b940000000015a06b006d003b01403249100036ed6ffa4a4a555a0048
  | 2, 15 => 0x707d204a40c6c6c1e1c52835b6ffd6b200240125252a8928258000000024c84b400000000694d2000675a800000000004aa200096fff8803fffffffd25252aad52a74927fce69225297ffffffff0c4480001c1f00000001212050414a0df81e1f037ed6fff6f6fd7df5af9
  | 3, 0 => 0xfe4f9fc09f213ff9393e1ffad7c8a2d5042000071a0000331200068f3fb8e79f8738dd3c39d89d633d27f3f0fec1bda58d8d83f78a50601b0603f60dec006c6c1e0052837fffffff6ddade9ed6dfae9ffffdb6c01efb6ed6b400000000d6bbdc7023ce50348101a1a522a1cea5
  | 3, 1 => 0x186ee1087e184270f0c662718807fffffffeffbdfdfdfdfefdffffc001deb50000000b6b6b554bc16dc9265d2fe64ffa7f927ff87eaffe7933ef781e7fd8f0f3ffd8e77ff1d0af3df0ff8e47e7fccec7bf9526c014f926d2200000000017e0e07e1e0fc812900090902820a506
  | 3, 2 => 0xfd0f0fa39fe13f3f3f3e1e3ef7cf1c2af39d2f78e5ffffccec73b968a046940001c520000c66600189fffffffffffb7e7ffffebe7fffffff88003ffffffdb5b5aaeda53480000000dbb5bfe92929556801238ec479ff07de723c3ce6763dfce00000f78000000000000005ffb7
  | 3, 3 => 0xfc9f2f97fa07e53fe03ff03f87f7fffcff9ffffffffbfbfdfff7bf5860018ca0694300000000039dcbc0021c000000000000402000080fdbf6fbfffffff3ffffffe3ffffb6d800016ddad680000000080123f03c3e0ffc84fcffe4f878ff5f2000e1f000000005252582855ab1
  | 3, 4 => 0xfffff843fffffff6f6f7fbd00244927fc21fb25297fffffffff8083fffffffb6a5694f692fd44febfdc7021c0703ce391616713914ae1fffcc003ffffffffffdaaed002471c08f39f9f38e5fe79ccedfbb97ffffe1092252009292954400001fedfffd7fff6ffffffffffffff9
  | 3, 5 => 0xe0810e1381271c0f09399c0e572e1808e3000f00c4007800ec03807ce3c79ce179c7afcfcfe7e39dcbffff1f07ffffffe4e4ed75e10d8fc0f4f81bf693f3ffffe1e3ad7cfdf7ffbdffffaf7fffffffffff97ffffffffb7ff7bffffffffbffee00023ce00000001a1a522a1cea5
  | 3, 6 => 0xffffcfabfffffffffffebeffffcffff73dffffffffffffff77ffffedb6eeb50001200000095440012df81e1f0018002472727c3c41090db6ff843fffa5affffffffd00007fd7affdffff9fdfffffcfdffff4001de100000000b6b6b55400001693e552fec0fee7ff27ffc7e0fe
  | 3, 7 => 0xd80d0d000d201a0039001e00d00ff27ffe09625297ffffffff04243a0143c027c8470e4e4e070eb5c3fff10847ffffffbebeb55dbce69ff8f1ff389e71caf2f3d9daef7afffffffffdfbfedff7dffedfffff8e0479cc0318423c3ce67610909e79ffce401080049494aa208484
  | 3, 8 => 0xfffffe73ffffffffffffffde776db6c40000003fbe0000955600123fffffffdb37200ffffb55496b2dfffffffffff9106dedcaa26b596fffffffffffffffff6fffbffaff7ffffffffffffffffffffffffffc92400a5b48169400000000fc1fdff3e7fefffcfff7ffe7fff7feff
  | 3, 9 => 0x4920052adbb008000000003ff90edb6eeb404480000124008805400001dfff00000009292954496b2d6dbff087ec9fefffffffffa0048e9254f2bfff91c3ffff81c3fff0ffffffe1fffffffffffffffd6be7f27c3e0ffc9ffcede4faf8eb5f3b6dffad7fff0107fffdaaa7ff21
  | 3, 10 => 0xd80f0d009f201a39393e1e3ad10ffffffffffffce5ffffeeedfffdfc03c3802148478e4e4f878295c3249bb080089025807f803f80000fffffffe4c94923dbdbf5f25acb7e0797c0df91bf9ffc9fff1d6be7ae8479cffffc727d7de67679dcbfdbfffaffedfffffffffffffaff
  | 3, 11 => 0xb40b0a800001370000361a0006c7ffe6295fffe441fffe4021ffc87f4bd3eafffe020ffffb050fff63c2021c4703c2381e1e70381cee16c0007809b212d000000003ad7cffffffffb44b601ff25ff892d65bfff77defffffffffffeefffffdbfff77defffffffffbefffffeeff
  | 3, 12 => 0x6db007be4894800000000025acb7e0787c04d00929c901f081d43e3fffff5afffffffffffffffffed3f81e10013e427e72727c3c20048f3cff843a5ef5effffffffc002075c28fb9cff38e5f9f9ccedf7b97df7ffbdfdfbffffffffffffddfffffffffffffffffffffffffffff
  | 3, 13 => 0xeba4452bffff1cbfffd88cbffb0ffc787c1cff39fdd9d9f4f5d6be7f93fe106fdadffffffffff40091659ff4a7489eadffffffff9c0e4fffffffedfb4883dbdad553ffdbffffffffffffffffffffffffffff64bd34afffe068fffff878ffe43e79ffce6499ca5ffffffff88484
  | 3, 14 => 0xfffffffffffffffffffffff5aef0002229400000016d6c40217fc87ff3fffceffbdfffffffffffbdfbcf267defe50fca7f887fe27e4fefc8f0f939f273f3f393f9e3ed7eed27fea0dfb52d7ffffffffd6886492ee10000094b0000dfef00001fffffffffdbfefffffffffff5fe
  | 3, 15 => 0xffff8803fffffffb7b7ebed00241249114a0003f280001bf000037bfffebe5fffffffffedfffbff5fffffff086d9bda5ffffffff80000fc0f0f8089211c29293c1c2ad78fffffffffffff69ffffffa9ffffff03c3e027c84fcc0c0d868c21b1c7023ce7010e081e0873221c4e4
  | 4, 0 => 0xe380042381e71c8f0f188c8e730f1c19f39d0f3ae5fe79ffec73b95249994afffe920ffffff90ffe42d3488e77fffe187ffff3087ffe5b6dffad7f207e53fe4bff13f07f2492229406fc04001fe002007c07ffffffff225e10be92f744bebedfa5e1f07fff27e76f6fc3c75af9
  | 4, 1 => 0x79e7ff39c0f38e57d7deeec73b97ffe6610fffffff7d7deeff40091f81e1f013e40107272582875ab1ffffffff48d690afafbddda5acb7fffffffffff6d7ffffffffffedf8e04610e079c723c3ce67600081fffff5affffffffffffffffe0fe
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 527 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 527 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 527 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 527 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 6 => 2
  | 7 => 311
  | 8 => 318
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xe19e92367afa4dd7
  | 7, 0 => 0x35d32f5833a2557d32f7a62632574ada30f8a76830e893b330e2f8b830be6335308c6c302e36586b2d5eedfb2d121e5d2cdd6e902ba14e5f2aeb6d2b2aafe87f287b3a16283886fe27b71d74276fbca32465667b23981680231151c222ee67972086e9f01f3d62c71ebb6f221c71e4881bcad37019f6988819a37236199cc2f1195e111b1931313f18c949bb1815c0da17e67a60172d309e16aed34e165ad6cc14f58bc9146ac20b13b0aa6912dfbd1b12a578e8124f981e120d0f3e1164664f10c2f505105fae6e0f6354fd0dac57240d69f8b30c51f0e90bbd3af40703f3cf06ec477604311bd203afe77802f837d301f65bcb01c0a2e7019b0ddb01520e14
  | 7, 1 => 0x6de910696cf2dada6c6df3a36bc734426b7f01cc6b78404b6b34f9f16afe209f6a5d6d8d698741c96810395f6788b51966fc8cd36613f98e65b31ead6501cb2c640b0b2163e0daa36212ade961a5612861434150607efacb6062d4eb5d81b6995ca815a85a659f5159c0a23559a76ea1583e83c657f32f0756b5173b55e5f96d5476faa3541c01f053ba1c82536a91e252ab43455149e0dc4e04f6154daf738d4d3e1ed84d21f0954ce7ac624c30b8a949dd75b749d14abc485aadf047f5327945c7f05645553f88444248e842d1484940e2c686406ff8b63e02b9c43df3b5183dab0aa53c3132a73acbca7e39d6b62d399419c338a5bb7e37ffac0336463192
  | 7, 2 => 0xa4e4364da48c7509a454e127a2b7fc6fa25a43c8a20951b7a1bba7cc9e57715f9dbfc3e49d65f69e9d46d0fb9d3b690a9a9a9c9d9a1f044197b27a7e9757991a95cf48e8937bc7e4928f37499271097d90faa9728fe4f7088e51afca8c5bedf68b313f378b00c48f8ab5742a893753b2890870db881bae0986d7a6008698f625867f2035861c2e0f85ab3a86846c584a8423565c83d55b4e83b3d1098395fa12800a23d07f7740317ebd748f7e36f1407e0913087c5fa1537bfd909a7a7d51517a5cce3079fe75a079a807f8796f777578273e62744b2fc67378819a72562a0c721be5d971e3825270c409cc709007b370833a4e6f61bd9c6e5d542a6df680d7
  | 7, 3 => 0xd9540efed92f797bd8c49050d7c38756d70629ebd64c5e49d5d00441d58334a3d46a395dd3e17c61d39c51fed3407cefd1b7081dcf1008b0cd955fcccd88a925ca3cff01c8844109c675a168c61e73d1c577fa23c490a242c47709d4c16ce0f6c13a6001c001cd12be8be309be31eb63bd8f8998bc21c0afbbe8538dbbc864ccbbc40b66baaa81e8b9a197a3b9344ae2b8d0c4b4b777c4cfb745e89db73af671b6b87180b678c9cab5a4d64fb38e477eb30c7f63b29efa65b1a7239cb132cff3b12b8a76afac493faf8218c1af750a15af03fbbaae5f719fac65e7a8ac20bb8eaa7af8f7a920f00ca890d603a75f0fd6a6b6a45ca5efcd55a5b7b460a53e5d47
  | 7, 4 => 0xffd52eb8feff169ffdc0814afd9c6aa0fce00f9cfb7b65c8fa76bac0fa4d8e88fa3c768df9b12052f986b781f97b01bbf905cab7f85763bff6819ca5f5fd26dcf5e99d22f5aa601df55246cef3f424f1f2801299f2426102f15d236df128040bf10f8f43eefdf988eee682d4ee587d50ee1758c0edfb81e6ea9f905bea7e72b0e892bc86e79ea438e668c321e639df8de5cf861ae5ba54d6e5a6d24de53031e4e511578ae444d4e2e2bad37ce23069f9e08e32fbdfdf8bdfdf7e4a35df752a01df358e02dedfcd84dede61eadd777b33dd3d3700db8b2296d969bdae
  | 8, 0 => 0x343d60ba32c3fab131e4c1ee31caa44b315793512eaf12402d4e2c012b6edaf1299e18fb2946da2728c93b4a2406283b23c8f7f1237eb47f22a83ace227957f720e76f151f6c42e51f54e0291f233dd11f1de2f31e7b260f1dedaf2f1b5837d81b23c1681aea0a4d19d9378519cec221194af0fa191da0511795e897166637bb165c071915d5932114e4c638145fd9fd143b447a13d5d671137f559c12859ef01203cd3d1133706110fb98ac0fccaf800ebc67fb0e0815b50d82bce40a944c7d0a7c280e09d68ccf09b19a3509362f25090539cd07db97c805dedabf0542e9eb0455b2390449746d03b7b65302364b0c0207384501dbcf0801203cb500e490f2
  | 8, 1 => 0x686b79bd67fd978d6673a3f3661c891c65a9e554657e3cb1653f837664fe0ced62c0d36d619d587e615fcb716123ef475ffebdc45f0070025dfdfb1f5df503545cd9d4965b03cc9f5ab1743c58d9d4175843cc1456f6dacc56cab36255eec6f4549491a253af9a6d53a138d5536d36bc52d9dbb35259d3f651e8ca485169f3c25146eedb4d654bd948729a8747e83f48475dbbe84751ba5d455186bb451c491b4518904744fac76443007ac4426ce24241bedf3841a5e61041579f7d40fbaa513ff68f7c3f3c68383e95daab3d5b38783d421e443c82caf53c1a0eb13b7a38d33a93fdb63a5d6d8d3958a0f3392c4c5d378e462f3674907336703f8934f24128
  | 8, 2 => 0x9d7dd3be9d74f3089ac5a49b9a6fb1559a24df7599a889eb988a940b95f6170295cf9faa95beaa369575775e92e93b1e9222e7709176e31190bb5efa8fd5b8278d7050208cf5db518ca08ee28c7642ed8bfe1f158a80765f8a4c21108a1e349e87d44ae685618e7785096e758245fc6c81a96b4a805cdfa17f4e6f717c5cd0ed7c493b477bf5a68f7ba151157b9511f57b71e4607a73dcc5796de2c778bbf1df78684b4e775fe21d75835276757c98e97506df3b74b531aa74a06e04712eded3712464306ffb47d66fe334a96fdeeb236f7703606ecbe70b6ce1db266c7230226be59fe46ba28d866b6945db6992b6f7696c7d4d6905f1de68cac957687be4eb
  | 8, 3 => 0xccaea0ebcb56f0a8caea6e3dcad798a1ca247a61c9c5b1c5c9a9074bc93813c2c88e04d1c78ef939c74fc98cc749d4ecc665ab70c5d12534c3c94e1ec2f82f95c28895cfc25b793ec24a4dcbc0b1d38bbffa6377bf932072bf5373f7bf043721be9151c1bcfc50b1bca76cc7bc493651bbec2fc5bb73ec4ebac7e909b91526ddb8d96746b873dd03b6c6f64cb5f3d32ab54ee1f2b5416367b3a73663b359fd8cb270e6dfb1835a13aec60e88ae13f666adb40031acd12ef0ac905a35ab8343f3aa8f5ebaaa179779a9167427a787170ba7451c10a54897d8a4df4548a4219285a3bc95ada31aba40a1f93924a0580e3aa02f27be9f665d639e6b37349e2ebeaa
  | 8, 4 => 0xff4ee851ff42f187ff1600c5fbb07c3ffb8c9ad2faea3f8cfa15893bf98822def9305a69f8213c27f7e6f7f4f6ba45b7f65a6128f4ea3e47f4985f28f43ab31cf1b3c92ff1585dc2f0cb414af09436ceefced22eef8f5aa1ef56e089ec49cb77eb937f53e9b49d18e9b0e5b2e98d012ee90c618ae815afe5e6c9add1e6b6c017e60659a2e39c45fae28124aee1b418c1e02ff8c6dfdc66f4df4c7c1bdf2178c2def13f23dec9a6b6de2301cddd4e61d9db9620ccda67937ed9ce1a0cd8a178c2d85ec19bd7202886d5785759d46d5c29d3360f72d2e7ae7fd220727dd170931fd12c9509d0a58c92d0a04b2ccee4c0d7ce88a557cdfdc547
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x49461c45c661121493459263
  | 7, 1 => 0x2118133224410623202a3253
  | 7, 2 => 0x31402071b8a18e151a691620
  | 7, 3 => 0x528418e209a49031a2642a0
  | 7, 4 => 0xc228880201344b45472125b
  | 7, 5 => 0x29269a2e16a27140a4312501
  | 7, 6 => 0x9304a50966249045990b24c
  | 7, 7 => 0x40c6c28e148a68b65a42381b
  | 7, 8 => 0x9122c085c6902a18cc3138e0
  | 7, 9 => 0xb8942d989a2d9914
  | 8, 0 => 0x44270144a89489b69189471a
  | 8, 1 => 0x2a12918a03126e169245c302
  | 8, 2 => 0x8594908948e251224a488283
  | 8, 3 => 0x48124a6ca6097098a43242e2
  | 8, 4 => 0x2e388384a2cc8d28cc9022e3
  | 8, 5 => 0xc109164a4c371c9222512d9
  | 8, 6 => 0x49a9196e2091922662900293
  | 8, 7 => 0x51181801c6945044520da249
  | 8, 8 => 0x6c124970c6cb8524147144cb
  | 8, 9 => 0x214842cb64c4035100c9848
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_91 roots_91 6 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 7 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 4 => checkCutEntry dom_111 roots_111 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 3 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_91 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 64 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_64 : ∀ i, 64 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 78 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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
private theorem z7_880 : ∀ i, 880 ≤ i → i < 882 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 880 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 882 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208)))) (range_split (range_split (range_split z7_224 (range_split z7_240 z7_256)) (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320))) (range_split (range_split z7_336 (range_split z7_352 z7_368)) (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432))))) (range_split (range_split (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)))) (range_split (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))) (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 860 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 848 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 860 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304))) (range_split (range_split z8_320 (range_split z8_336 z8_352)) (range_split (range_split z8_368 z8_384) (range_split z8_400 z8_416))))) (range_split (range_split (range_split (range_split z8_432 (range_split z8_448 z8_464)) (range_split z8_480 (range_split z8_496 z8_512))) (range_split (range_split z8_528 (range_split z8_544 z8_560)) (range_split (range_split z8_576 z8_592) (range_split z8_608 z8_624)))) (range_split (range_split (range_split z8_640 (range_split z8_656 z8_672)) (range_split (range_split z8_688 z8_704) (range_split z8_720 z8_736))) (range_split (range_split z8_752 (range_split z8_768 z8_784)) (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 58 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 58 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732509980843610248531356452864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_99450__k11_aux

theorem PEqualNP.Outside.V_meta_99450__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732509980843610248531356452864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732509980843610248531356452864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_99450__k11_aux.upper, PEqualNP.Outside.V_meta_99450__k11_aux.lower⟩
