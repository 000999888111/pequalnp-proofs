import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_101286__k11_aux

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

def dom_93 : Nat := 0x333333330000000033333333
def goal_93 : Nat := 0xffffff00ffffff00a0000000a0000000ffffff00ffffff00a0000000a0000000
def roots_93 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcf8fcf0a8880000fcf8fcf0a8880000fcf8fcf0a8880000fcf8fcf0a8880000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0xffffff00ffffff00a8880000a8880000ffffff00ffffff00a8880000a8880000
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffff00ffffff00cc88cc0088880000ffffff00ffffff00cc88cc0088880000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffff0ffffff00f0f0f0f0a0000000fffffff0ffffff00f0f0f0f0a0000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffff0ffffff00fcf8fcf0a8880000fffffff0ffffff00fcf8fcf0a8880000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_93
def pairsG : List (Nat × Nat) := [(8, 72), (9, 73), (12, 76), (13, 29), (13, 77), (16, 80), (17, 81), (20, 84), (21, 29), (21, 85), (24, 88), (25, 29), (25, 89), (28, 29), (28, 92), (64, 72), (64, 80), (65, 73), (65, 81), (68, 76), (68, 84), (69, 77), (69, 85)]
def r1sG : List Nat := [8, 9, 12, 13, 13, 16, 17, 20, 21, 21, 24, 25, 25, 28, 28, 64, 64, 65, 65, 68, 68, 69, 69]
def r2sG : List Nat := [72, 73, 76, 29, 77, 80, 81, 84, 29, 85, 88, 29, 89, 29, 92, 72, 80, 73, 81, 76, 84, 77, 85]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [75922491134024, 75956716652624]
def xsM : List Nat := roots_93.map (· &&& dom_93)
def goalM : Nat := goal_93 &&& dom_93
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x15464867
  | 5, 0 => 0xdcc6ccf1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000c0c0c0c222222220000000022222222cccc000000000000cccc00033003300000000003300330080808080000000008080808333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 94 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3c31ce661b5a00ffc001f07f0018c7f8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c35ce663b5aaaffd0abf47f0158c7fd6f7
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_93 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_93 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_93 == dom_93) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_93 goalM u ys) : RunD dom_93 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_93 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_93 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_93 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_93 roots_93 goal_93 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_93 goal_93 := by
    have h0 : isConstB dom_93 goal_93 = false := by decide +kernel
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

end S_93

theorem low_93 : Lower dom_93 roots_93 goal_93 6 := S_93.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 19), (4, 36), (5, 37), (6, 38), (7, 23), (7, 39), (10, 42), (11, 27), (11, 43), (12, 44), (13, 29), (13, 45), (14, 46), (15, 31), (15, 47), (17, 19), (18, 19), (20, 52), (21, 23), (21, 29), (21, 53), (22, 23), (22, 54), (25, 27), (25, 29), (26, 27), (26, 58), (28, 29), (28, 60), (30, 31), (30, 62), (32, 36), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (41, 43), (41, 45), (48, 52), (49, 51), (49, 53), (50, 51), (50, 54), (50, 58), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 10, 11, 11, 12, 13, 13, 14, 15, 15, 17, 18, 20, 21, 21, 21, 22, 22, 25, 25, 26, 26, 28, 28, 30, 30, 32, 33, 34, 34, 35, 35, 35, 40, 40, 41, 41, 48, 49, 49, 50, 50, 50, 56, 56, 57, 57]
def r2sG : List Nat := [19, 36, 37, 38, 23, 39, 42, 27, 43, 44, 29, 45, 46, 31, 47, 19, 19, 52, 23, 29, 53, 23, 54, 27, 29, 27, 58, 29, 60, 31, 62, 36, 37, 38, 42, 39, 43, 51, 42, 44, 43, 45, 52, 51, 53, 51, 54, 58, 58, 60, 59, 61]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [62736940868650]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x82e0f823
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffff0000aaaaaaaaaaaaaaaaffffffff00000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaa0000aaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fff8000c1b39019cedb5fffff80000000f03c07f807fc000000787e7e3e0e03e666171f9c1800019c8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc207fffa491c3b392bbdedb5fffffd4525b6ef83d47f887fc0a568bf97e7e3e5e97e66e5f1f9c38202bbda491
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc00000000cccccccc, 17, 19)] (by decide +kernel) (by decide +kernel) low_93

namespace S_123
def pairsG : List (Nat × Nat) := [(3, 19), (8, 72), (9, 73), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (16, 80), (17, 19), (17, 81), (18, 19), (18, 82), (24, 88), (25, 27), (25, 89), (26, 27), (26, 58), (26, 90), (34, 42), (35, 43), (35, 51), (40, 42), (40, 104), (41, 43), (41, 105), (48, 112), (49, 51), (49, 113), (50, 51), (50, 58), (50, 114), (56, 58), (56, 120), (57, 59), (57, 121), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (96, 104), (96, 112), (97, 105), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 8, 9, 10, 10, 11, 11, 11, 16, 17, 17, 18, 18, 24, 25, 25, 26, 26, 26, 34, 35, 35, 40, 40, 41, 41, 48, 49, 49, 50, 50, 50, 56, 56, 57, 57, 64, 64, 65, 65, 66, 66, 67, 67, 96, 96, 97, 97, 98, 98, 99, 99]
def r2sG : List Nat := [19, 72, 73, 42, 74, 27, 43, 75, 80, 19, 81, 19, 82, 88, 27, 89, 27, 58, 90, 42, 43, 51, 42, 104, 43, 105, 112, 51, 113, 51, 58, 114, 58, 120, 59, 121, 72, 80, 73, 81, 74, 82, 75, 83, 104, 112, 105, 113, 106, 114, 107, 115]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [109097305919560, 109096650098768, 12520671301704]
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
    [(0x33333333000000003333333300000000, 4, 36)] (by decide +kernel) (by decide +kernel) low_93

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 19), (4, 36), (5, 37), (6, 38), (7, 23), (7, 39), (8, 72), (9, 73), (10, 42), (10, 74), (11, 27), (11, 43), (11, 75), (12, 44), (12, 76), (13, 29), (13, 45), (13, 77), (14, 46), (14, 78), (15, 31), (15, 47), (15, 79), (16, 80), (17, 19), (17, 81), (18, 19), (18, 82), (20, 52), (20, 84), (21, 23), (21, 29), (21, 53), (21, 85), (22, 23), (22, 54), (22, 86), (24, 88), (25, 27), (25, 29), (25, 89), (26, 27), (26, 58), (26, 90), (28, 29), (28, 60), (28, 92), (30, 31), (30, 62), (30, 94), (32, 36), (33, 37), (34, 38), (34, 42), (35, 39), (35, 43), (35, 51), (40, 42), (40, 44), (40, 104), (41, 43), (41, 45), (41, 105), (48, 52), (48, 112), (49, 51), (49, 53), (49, 113), (50, 51), (50, 54), (50, 58), (50, 114), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 72), (64, 80), (65, 73), (65, 81), (66, 74), (66, 82), (67, 75), (67, 83), (68, 76), (68, 84), (68, 100), (69, 77), (69, 85), (69, 101), (70, 78), (70, 86), (70, 102), (71, 79), (71, 87), (71, 103), (96, 100), (96, 104), (96, 112), (97, 101), (97, 105), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115)]
def r1sG : List Nat := [3, 4, 5, 6, 7, 7, 8, 9, 10, 10, 11, 11, 11, 12, 12, 13, 13, 13, 14, 14, 15, 15, 15, 16, 17, 17, 18, 18, 20, 20, 21, 21, 21, 21, 22, 22, 22, 24, 25, 25, 25, 26, 26, 26, 28, 28, 28, 30, 30, 30, 32, 33, 34, 34, 35, 35, 35, 40, 40, 40, 41, 41, 41, 48, 48, 49, 49, 49, 50, 50, 50, 50, 56, 56, 56, 57, 57, 57, 64, 64, 65, 65, 66, 66, 67, 67, 68, 68, 68, 69, 69, 69, 70, 70, 70, 71, 71, 71, 96, 96, 96, 97, 97, 97, 98, 98, 98, 99, 99, 99]
def r2sG : List Nat := [19, 36, 37, 38, 23, 39, 72, 73, 42, 74, 27, 43, 75, 44, 76, 29, 45, 77, 46, 78, 31, 47, 79, 80, 19, 81, 19, 82, 52, 84, 23, 29, 53, 85, 23, 54, 86, 88, 27, 29, 89, 27, 58, 90, 29, 60, 92, 31, 62, 94, 36, 37, 38, 42, 39, 43, 51, 42, 44, 104, 43, 45, 105, 52, 112, 51, 53, 113, 51, 54, 58, 114, 58, 60, 120, 59, 61, 121, 72, 80, 73, 81, 74, 82, 75, 83, 76, 84, 100, 77, 85, 101, 78, 86, 102, 79, 87, 103, 100, 104, 112, 101, 105, 113, 102, 106, 114, 103, 107, 115]
def mpG : Nat := 0x3fffffffffffffffffffffffffff
def pool6G : List Nat := [108917271701034, 62801851917341, 75922491134024, 45144756982570, 78194427512912, 106898285275721, 109096818512682, 109096717470800, 23335398941725, 23219434820381, 77026786168904, 61701854925610, 62738253489181, 76111469695049, 23155365136413, 73714877944904, 77026297729352, 108916921870920, 78194428168272, 62736941130794, 16557352952868]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 12
  | 6 => 179
  | 7 => 1155
  | 8 => 966
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1a28b987
  | 5, 0 => 0xef90d879e57901bdd90d4f08bd0ea3d4996afb0a7fc9425f78cbf1dd51c2e3933c7b410d3af27b01371e4f0f22ccdc94
  | 6, 0 => 0x505ba3aa4d0bf7934c32160f4aeca9a94a219f0048c11ed543f31b6c4266cd1441e27cfb3f4349bb3c723dc93b8adb3e39d9aef939d55cb337ababdd3701c371336b8a0231b2df2e3114d51630e32dcb30d6b87e2fcdde402fb0e3eb2d3482bb2ce4040c2c0753bf2b80bda32ae8f9212a8825a629fdea5129a6d8f3275e69d92680375d252e872424ff3a46221e456e2056d2531d40f99f1d132bc91b4098fe1b1668801aaedae419e8657317f6bf5a174583d3171e68f21457dfd814384f3713dda38513a2a078133f39911221af0810591fd60eb8f3270b250b4609fa7e3908e809e8077d83d407060c4806aeda6f03eb20ac026e974501dc666300c214d8
  | 6, 1 => 0xb2b0f3a5b1c02771b0b67190b051baafadf4fb33adbd0f28abe7e8beaa88c957a808b95da801e1eca7a3c8d1a6f10a679e5eb6869aa0f1cd999d70b997e50e4496566d4b95acbbbb9521aa1c924d2ef2906507588ffa1e2d8d7eed9d8cf978fa8cdb9e198b72df2388153f0f86da593a844879548432071c8380946e8364c86c7fabbe917f21088e7e0f21177d7d493e789afcba7530fe6d752af34d74156b19724ae4b26ead52ac6dedff5d6ace234b6ab52b856a85264469c6e5cf69127b51671ef09465e7b66e6471c77962e1393c6161affb61043d68600840f46003590d5f3ffd0a5e0cd01e5dccc7ea5ac4c764591270ca575c5472519275ea51507658
  | 6, 2 => 0xffe31750fed3f6a6fd089c6afcab66d2fabed1d1f9f324cef9e7df9ff818ec60f7f614cff3f4aba0f38bfca2f28e4b8ef033c63befb2201eea6af135e8188695e7f3f112e7cb6f04e704dad0e436b320e30d8435e1c1183bdf612b5adf4548b4ddfa12dbdaef20b9d9b0febcd83ef486d809d7f2d42aa891d34e9126d21209d7d1f3486dd1915ba5d12d4ba0cdc6dbe2cd7ddedbcbd48e47cad52075c9439cb4c55347b5c3877ec6c0a1650bc001035dbea111e9be650d77bd894f17b96108cfb874273ab65d81f4b50425b5
  | 7, 0 => 0xdcc2f820db22c3a0d5877940d16d6460cd582ae0c4aed7e0c33e2950ba175da0b6c7e5f0b4e86960a91bd830a8a9ccb0a6e173a0a5779500a43a2c80a35e04f0a305a71098f4acd098c97f209768e8d0909518d08ff05a50891d3ec085d631f0854b33407f001d107c28202079d593f074f5184073101d6072f7f9a06e6829306d0221406c574c406702c4b060a6a3f05b0d54a05a109890593684104cf7e7604c274a204c119b904bc78390414915903d97a8c037872b2034829b80324718a0307533202f837d302d6b597025be68501fdae0801f65bcb01dd0ad401c0a2e701284b56010daddf00fe0bba00f7f11000e7463600e3454100ddacaa002bd691
  | 7, 1 => 0x1cfaceec1cf51ab41cd9d5571cbc460c1caf01861c1b4f211bf5e1041baa94c31b61e0a31b5820661b1668801ad0228919f6988819dea58d19352012191b9f8b19011df918485866175e0d31174d7911173fb097166030cc165ad6cc163e723d163044fe162ffba3158ea45c1522ccae1479277d146ac20b14415da413feeb2a1385109f1384daeb137d159a13608136133976fa1320f996130fd46b12ba189012373fbc12344f22122f385d122a5076120f6c5a120d0f3e11a581a211925abc1164664f115a7d0811279cb410e7060f1066cc860fddb04c0fac48fb0fa26a3a0f01e3c30e9ba7580e70d7ff0e51954f0e150fb00e0908ff0e07e7d70df55ab6
  | 7, 2 => 0x2a6230c02a52b62929e3487529872c71293bf0c228e7344628c575b728a985ec2891e9e2282aaa3b27e6dd35279a93582799272d2757f5d6274327e326fe810e268b5817267a268c267858ab2650a4c826089d1526024f48258e4f99254d36b0252081eb250042a524b2ba8124a7126b246eb85f23e7ab3f23daaaca23aa150623981680233bb589232b1c3b231151c222ee679722776461226f8be6226d89732239875a22296db4221de1df21f97daf21dba33e214eb2f620e5525020d44a1520cdd00120b904b820a9d5a32086e9f0207819f820734a8b2014f6c61f989a2d1f732c101f5c86281f4becda1f48da541f303c131f02efd31e22fe391d9eec04
  | 7, 3 => 0x363e06d336279ac535fecd0835d2ac5935c8ed59356a6b8035179ab534c9ae9d347febe233f4f10c33a2557d338cd1a7338a409333758fe3335782653347b6d5331ca41b331534613300750432ca9fd232c06a0632988ce5328181fc327e91ab32399eb131ddb2e431d426d331400f6730e7574830c1874830b1484b30ac606430a7b3163056d599300dcf042fcdde402fc3c1782fa440a72f890e292f5384f62f3605002f2ce4cc2eae8b412ea2529b2e9539902e06bcc32df7d7e62db8c1c32d9ef2452d13142b2d054bb12cd8c6212cc663a72c76e7bc2c6000622c46766c2c3c23272c0bc31d2c09cb8b2bb7946e2ba205482b51879f2a9d14172a994cca
  | 7, 4 => 0x42d14849428bfec1428814b94286ca78427d6d00425cbab8421dfd1941c9edef412b806d40b0f8cf4062af31405f465d4058f17e3fbe81843f565a033f1870c53f0b15ba3ec509dd3ea6761b3e9e3d9f3e9706b43e8be7613e5784fc3dbcd7213da1925e3d79f0be3d6d90453d306db33d1f488b3cdabede3c7aba583c766e513c58ab683c1464d73bce382f3bac22e33b8dcaae3b82ee0b3b7ba0d23b772aa23b7208123b2e2d9b3b161c453ab1f0823a9dbba63a67699539b52a9d395d73d2391876fc390a1faa3904d840390150a338f0b75538a299ca386bbf5338087fa737ccf3823798d13937754f5e372418d336e9b4de369f1995367e9fd2366f70bd
  | 7, 5 => 0x5149e0dc5143c95d513ee176512a4ed85105728150a89573507ceb4f503cfc324fee32ef4f3dc68f4f27baa24f1f13f54ee9b0de4edfaee24e2650954dfdcfab4dcfdff64dcababa4dabdfd74dab52544d9dd3c94d51dbb64d4045134cbfb1264cafc42b4c940c4e4c37c6724c04f3214bd606374bc468224b9524194b8645984b526d134b4d97c54af7ca634add0e754abd17144a8bac234a80849f49dd75b74982a83a4966a7df4958754d493dc61d48eba98648d1af47485aadf048471d16470a0c42470492d146dbfe324669239345da05c444de564844c5664a449cab7f449aec0f449028304474265b446036eb4434ab2044052520438943f44384788b
  | 7, 6 => 0x602988996024a0b25fe8db155f57bf115e5e75555e2af37d5e0501665ded0e415dced7795dcc6e765d6411ef5d378f395ca815a85c5e68305c27e4395c09abb45bc1c96e5bc0aead5b5bdba75b2b97465ae63bb05acce0dd5a9addfb5a7c32be5a7aa1765a5319465a50481d5a42c9925a3f1ea55a25d20559eaab6659cac03a59b50b9859af49fa593f69f95850fe9257836091577cac465744d1d657070c4f56fee7b256f9ffcb56d087e556a610fd56522feb564a2530563011c7562a450e55e5f96d55cf124055a24069556ef3b35569db40551bf51d54f180ab54e2d8f7548979ee547a41505462dc1652bede4352bb119b518a81b5517d032a5171bdfd
  | 7, 7 => 0x6e6c0d696e295eb96e13b0096e0f47026def1a866d7e288e6cf2899a6cd6c8606c8a5b1b6c27a52b6ba5a53a6b828e3b6b7adb2e6b71051d6af397156aef6af06ace234b6a5d6d8d6a4678106a31dc946a28a5d769d17f0b6931d8966921447669031bbb6884795d6861f12767959c2c67626fc1675cdf6967501ccf6747949567429e446740383966fc534966c92d0466ae447a666ff89a665459e065a3f96a64e7d4c564e4a61b64c9200f64b2fce363d279b563c5e812630d969562fa3f2962f6364962f2ad8e62ccf2c462af59116204a61d61c4ca0961b945d7617e618d617bcd02616319ae614d25566143415061270de0610e0eaf60ec502060b18af3
  | 7, 8 => 0x7f7740317f480f877ed72b9e7ecb9a337ebd748f7ea23caf7e61588b7e1a41d17e0f21177e09bf007e0913087ddf8e827dd0fff87dae52e77d9e90e37d6c15fc7d3698b97ca4138f7c0960437b6994847b4e4f277b4e07a07b3f20127b3cfa317b3c6fc47b0d64677ae2c92f7a2dbd7279a807f879945916784cd0287805485577fcaf7477f13b08777a8584775bb92976db9df97655c9c1763e52c075ae762f759330d2758401bd7552461275490a0e74ffc07c7473effc73803e2a7318b3507201586d71d4fb06713c407e7136584b70c409cc70abd6ca709007b3708d871c708c04e0706e71056f61bd9c6f07bddd6ece9a516eb8d1a76ead52ac6e93a462
  | 7, 9 => 0x8e9fe9448e32566e8da15e9c8d6196138d44168d8d31ab898d1a424e8cc120bc8c82decf8c4df8118b7973b78ad8f9228ac96ee18aabbf458a6c67b389c8886b89a815928972a068896c9c9e8943d5b088afa992882df267881bae0987ef607b87e64047875bae168739ef878706894b86fba0df86a47f5d868e905285d32e1385325e868496e31e84948c63848f9194847892e48472edc68469c0f9846045eb84554d61843e0b28841c76e0841b3290840eb8c683fff40483b3d10983af0ef98395fa12834dc402832e30be832734518303c5de82f8317e82af60f182683ec3817ed1328159c9f0814e4b04813db1b680b9fb4580980f6f802f8b5e802d20f9
  | 7, 10 => 0x9d12b76f9cbc98229c8253ef9c71baa19c5cfa4a9c5450049c542b6c9b7673659b11dea19afabf3e9a8f70539a552cae9a53094c9a3f8c8b9a3f7dfe9a3e72399a383f6a9a29480f9a1ae87b99ffa31e99eba47299e8769b99beb85e998e19b7996a544a9969f8b9993a630598d1428797b27a7e97acbdb1979656a29741ea319725890997202e20971b8fdd965f42d8965daa8996416d5295c5ea9c95b7921b958aec58957ad50395588faa9503056194c26a99945b61159430861d93455bfa9334d6a1926e76979248a43491bbdcff911ea9a89113a2ba9110daea90faa97290e33b389094177790864efd901b65d28ff1716e8f0e14ce8ee289038eac1c1c
  | 7, 11 => 0xac9d4b7eac910fbfac76ca47ac5bd2c7ac52b293ac1fcc24ac1dc4f6ac1622fbac124d99abcca8bdab751e6daafa63baaa9420a4aa8805b3aa1d5a1ca93de178a8e9570ca8b2df49a89574a1a890d603a88a8f0ba871e4ffa84df81ca7c51076a6d67604a664adcfa6572f44a651fbc7a5fb1a82a5eb437ea5d11986a5b7b460a5b70c88a54b9c4ea4d3afe8a458f83ba3fbf24ea3f43a8ba37e9414a3248fb8a30438a1a2d4b0bba2cdcad7a1d88848a13bc272a11191f4a0efc996a0aa0458a02c1f6a9ffe549f9f6208409f4f3b7b9f25729f9ef5815a9ec525f09e9a6f8f9e937c8b9e40d3f99e2165459e176ecb9dede79d9d68ef7e9d6834e89d199266
  | 7, 12 => 0xb8215df7b7fd40e1b7d46b43b7ae08a2b7a1f54db777c4cfb7599c14b745e89db72f2cf1b7103733b6925245b67ec999b678c9cab665f7e0b5f12616b5a4d64fb5a174f8b57b861fb55bb435b5386053b530286ab4dfba77b47ff5d5b3dd09e5b372a86ab362808cb33107d2b32dd002b2e60a1cb2df2d80b2de4f3db2d23b4ab2c32d25b2b322e4b2ab907ab298a124b2050e1db1dcdac7b17be717b0d173beb0bdb0bbb0b93c27b0730254b061f5bdb05d4150b03607c1aff5525cafdf39f1afc067caafbc58b3afa095e0af9d1730af95b2a8af8f98a5af7d8e39af750a15af2f93d3af1c85d1af12edf9ae98a93cadc0bf04ad5428b2ad116071ace5c93a
  | 7, 13 => 0xc9288a81c8f6e72fc8d5a967c8c49cb4c861f688c81a5adfc68757acc67ed741c639282cc5f4c71fc5bb06c0c5baed76c5984299c56630fac537b917c45af3f8c43be9b6c42598aac3b68ee5c3a8c66bc393c34cc3877ec6c1ef4465c1e36010c1dcdf04c1af5cdcc19d0f9bc19019f2c18604b2c1816788c1609695c0a1650bc07bc497c066b090c047c27ebffec577bf3e9b05bedeba0fbe86551cbdfb7090bdd6c696bdaa96bcbda6d551bd8f8998bd4bc386bc788bb5bc7877c8bc21c0afbc1796e1bbd88bbfbbc40b66bb364ee9bac6341ebaa00935ba7e2584b966b376b9279b05b908a40ab8f8d12bb8d73c9cb8c18decb89cf869b89a4bd5b8648361
  | 7, 14 => 0xd633f60ad6183806d5bb12bad5723b89d544ecead4faffb6d4a27a0dd46da0e1d44bf036d42cda16d428dd9ed40d082cd3e8f60cd382c7acd3628168d3407cefd27dc9bcd271b2e9d240b5b8d238ff48d2306997d1b12bfdd17678aed0a2f2ecd0776c40d0563805d0298d22d02833bacfcce651cf94320fcf8fac33cf426a46cf007eb0ced644e2ceb9b6ddce860bb7ce143b7dcdd1fc9ccdb1a3c1cd97494dcd955fcccd8b460ccd88ff95cd679067cd221a8ccd0b20feccf1fc32ccd5d24dccbfe827ccab5ddbcc057ca9cbee435dcbc5e90bcbc0b069cb67d928cb3d801fcb214f4fcaef4076cad1201bcac3a190c9f7080bc9bb2ccdc963e4c0c945605b
  | 7, 15 => 0xe457fac5e3fe676ce3e840e8e3e75bade3e02e5be3d9d697e36fac04e2a2270fe29b2344e28c785fe267e2dce2443485e21090ece1c859c1e17911d7e13c4d92e123dac1e0f8803fe0656ffee0466f40dfa6d682df752a01df2f56a6df0f2d53df0df2f6df0681a5deea97d0dedefa8adda7b50cdd8c6fafdd749ccbdd5f7297dd1950dedd0386cadc9f5b07dc40dd8fdc3e8f5edbef145fdb6cb036db57c61adb33a2eadb2d59deda89dfb6da208f12d9ec8cf9d9c529f5d9aee5d4d9804336d969bdaed9616ea0d92f797bd9245769d8c49050d8c02ba6d8bcdf0bd82b1f97d8034276d761f70dd7547389d74b9fccd72631afd6e6c563d69e9c4fd65b3f0f
  | 7, 16 => 0xf0ffd9aaf0efa983f0c94cbff0af8180f08e2ed0f0804fb8f01e2c64efeb3a30ef57b508ef237065ef189e53ee9f484bee5c41c7ee587d50ee4b3756edf7ac00edb1d2a7ed828e9eecdbbd2aec5cc121ec0c0acfebfa5a3aebe9a055ebcdba36ebbf6fd7eba62559eb9028f0eb72ee97eb5b6847eb57e23beb0a8804eaf33fcaead9fd4dea86bbdde9d2a346e9a35f3de99c96b3e96612c8e8a85c02e84f7ceae839ce3ae81538b7e7f9ecdfe7f3f112e7c77049e776c717e74ea068e73c13c8e72928a9e70ad82de6c04563e65905a8e62fd004e6036a68e5fe8281e5eb0704e5e4a01de5d3c32de5ab03aae592816be500e72fe4cb9d88e4a125cde485ba91
  | 7, 17 => 0xfe9349c5fe41f3a9fe172c6afdf39789fde618fefd9c6aa0fd9364acfd8d0b63fd7f85defd450104fd29e40ffd0dbf9cfcef2995fc821ce0fc6db308fc699d43fc64b55cfc5978d2fc305541fc2a0446fc29c4fafbaa49f4fb9fd784fb7aca63fb626c70fb2c27e1fb0291e7fae01976facff10dfa5e78defa4d8e88f98b3b6cf90d2aacf90d0fe3f8b10098f86e9ce7f7fd7f57f7db01daf7aedcd5f6be1b59f66e5f27f5c5df46f5a8419df59009adf55246cef50b5f9ef4d3bca8f4a87c20f48dc47df477ebd1f477ac21f4119e02f3ff4328f3e928d1f376fbc5f3250db1f2f19ae5f2eaf353f2d50014f2c921e4f264f621f25253aef22a66b7f1b5788f
  | 7, 18 => 0xffd52eb8ffb18372fef5b678
  | 8, 0 => 0x13172ba712859ef0127e0843120d0f3e12034bf411f2fca411aa665d11a74fbc10fb98ac10cf47f7100673930fd78a7a0fc3b1df0f6354fd0f0eb80d0ebf39420ea2ab780df8ccb50dcb36fc0dc84fe20dadfa5a0dac57240d3268a60c773f860c61d3620c5d09e50c51f0e90b0609310ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d60a165c0409de22d108f35af207c4f17b078c2302074f5184072f7f9a0703f3cf069910f8068a02260653c13a053879fc04e2615e04c0635403c5ab72039fa6b50373a729030b9f2e02c61e3b029f3d0301dbcf08012c952500e34df100ddf2a300cfb35b0028e6e600274461
  | 8, 1 => 0x298a64c9292cd5a028e43b1e28d33cda28c93b4a281f543527b71d7427700177263c19f42629e4ba2617efd52603f20d254a64ef25050bbd24582c842406283b23d4433c23c8f7f1224ab55921fceae3211ed87820d44a15209f67771f598dcd1f233dd11d29cf891cf51ab41cca14431cb620801c92f1f71c4f9d401c4f95081c429a3b1bfa5e071bcad3701b7a5e6c1b37b0251b1668801afe2ed51ac0a6871a69146e1a017ca419cec22119adf713194af0fa191da05119056fde18d249fc182316f117beeb92175364fb168f19c11634e8be15ecdf7b15d59321158a5a4a14e4c63813e03d4013d5d67113b9b29913b0aa6913a62290137f559c13741cbf
  | 8, 2 => 0x37933a5537839df3375cae673758d8c136c21e2336b8da2f36a4a3bc36703f8936650291360b263135d682b235758c3a353ad8eb351f28e73517af45346eef693415ef4933fa8a6f33c660013380ffa7333debc032f7a62632ebe77732624d2e326090e2321af59831f62cad31e4c1ee31cd2cc231a90883316461b03157935130f8a76830e2f8b830be63352fed1c872efa42272ee480802ecb0af82e8161812e5ad0f42e4d59812dc2dfc42dbc729b2d9095e52d85324f2d5db3a82d3e919c2d0125432cfa0dc62c54b4db2c07c3d52b7606152adb030f2a92cbe42a709c152a6571862a4383fa2a23fcd82a134ad929d9da5e29c1469029bd37e2299e18fb
  | 8, 3 => 0x47aa86504763d5124747e7a84729fcca4719203d46a7880d467d24f3466ebc01465f8381462e36a1460f732745f2116545d30e8d454ab35b451c491b44cc331244bce07c44a1f91243cc6717438943f44328eb01431145a44273a13c426ce2424210a9cf41bedf38416b83fa41579f7d412b806d4129e34b4123d2d441063c8740c7e70740bb7374404f1c0b404bf1993f6bf1183f565a033f3c68383ef803273ee651823ea9d6383e70b6583dd5d1c13d79f0be3d6e44253d421e443d4090303c82caf53c5a87423c1a0eb13bef7fd43b772aa23b6409d33b26574a3ad1ad2e3ac240543958a0f3394fb8b4392c4c5d38e1339038b598033842a06a379bce51
  | 8, 4 => 0x5bc117205b642e405b104e755abc8ed05ab1743c5a718fc25a659f515a3189ca58d9d41758afec955886daca586cdc5d5843cc14582b812f5709eed656e4d51855eec6f455802c59555817c9551bf51d54e7127f54c439e7547a381d53af9a6d53a138d5536d36bc53064a7252f4ce4052d9dbb352c7434052bb119b5288adbf51fdb13b51e8ca4851b693ab5146eedb50a5f51e4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984d8b8bdc4d4d1ae64d1f0d0a4c976bcf4c197ce34beff0934bc1e32f4b9cd3284b8bd0864b7de2204ad6c4c94a80849f4a3e124249d14abc4999d4f84982a83a4979bcf248c49ed048812873
  | 8, 5 => 0x67c38335670c27f966a83bea66a00faf668492776673a3f36633c4bb661c891c65ac0cb865a9e55465a3f96a658d4dec6589e6d0657e3cb1653f8376650d0185649c97a1648b31c7640b0b2163edca6b63e72fb763e0daa363794d07632cf89862fdb38362fb681962e4a8246256236e623d59bb61da8d7c61c4ca0961acaf4061aab76f616e6cfb615fcb7161437d3a611f4c9560e2837260de9ed760800df65fe8db155fbbd8765faa0f485f2c42f95f09e6af5f0070025ed814615ec4e5225e76f40d5e46c38d5e39d9dc5e10b92b5df314645d9313835d2be6265d2251fb5d220a4f5cf92bd15ccd19515c99a7b05c5e68305c4f4d0e5c2d37a15c09abb4
  | 8, 6 => 0x79eed83c79eac4a479925e63796de2c7789c2ad6781bbe887761408c775fe21d77180559770394487610422375ae762f75a3384475799391756a51b37506df3b74a1af3c748f851c744b2fc67433b9e773f2d57473d6544573c806ee739aba4d72f0848b723112c2716e180b712eded37124643070c409cc709007b36ffad12e6ff842d26fe72bac6fbcfbd86efb5b9c6ece9a516e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86ca5b7746c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916ba28d866b6945db6aef6af06aad1ab56aa615616a49ed7c69a020e9698745fb696c7d4d6921447668cac957
  | 8, 7 => 0x8552cf1784a4eb098494356b848e733984833e2e847d64f5847427a6846c584a845f52cd84554d6184515c62843c7a3583cb0ce1838f11738379858d834f78638319792382b4986e82912c538245fc6c81ae02be81a96b4a81825f168166b81280f8674380bf2f2980761e008065600a8059a2527fc58d287f3218677ee8f9c37ee6df907eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1a41d17df89e587ddf8e827dbe67387d6c23487cc8d37b7cc55b347c5139427c35fc257be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a7d51517a72d5957a4f05177a4a86af7a0189a879fe75a0
  | 8, 8 => 0x96bfd52d969dce7695f6170295beaa369579d74f9575775e95244d069510fdda943c37c09430861d93ef512a93bd7363936e5d7d92e0a5cc92b76c1d925f47ca925af4c59258643392251e76916cbbed913ca0a890bdf75290bb5efa9016997d8f7e85b78f76f72b8f0439188e6174548d8d8c8c8d7d2b808d6196138d3fc2168d217f1f8cf9d90f8cf5db518ca426748c564a1f8bfe1f158bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a80765f8a59084f89c8886b896c9c9e891d8b73890870db887fc31787d44ae6879cb8be878f7c00873abcfc873a781286f6d09986ef7c7886ca8c49869920c38679d8ee863e8dca85e9baae85618e77
  | 8, 9 => 0xa990779ba9167427a90a9eb1a8d2b317a8cdcb30a854886da850758ba8249728a7d6ccb2a7b45779a7325707a707e295a6c36e48a6b6a45ca69ea38aa693bdeea641cd3da6132c8fa5b90342a5979a20a54897d8a3bc95ada35d48d6a31aba40a2dc573ea22ad984a1f93924a1b7ccb9a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9f7083209e937c8b9e3da5289ddc40279db428559d99e6009d7dd3be9d68ef7e9d5b548d9d4346a79cc887c49c702a6a9c5450049b53d3019af4a6149ac5a49b9a6434249a24df759a1ae87b99f3538199eba47299d191d89980045f98a02c339856c76d980b9786971b78fa96d0746a
  | 8, 10 => 0xba6412eaba5dd02cb9a9397fb94a71c2b917cd8fb91526ddb8c5c946b8a6039ab89cf869b7f3667ab777c4cfb7304f88b6ec6992b6e81122b6e1f9a3b6d8d75bb6b87180b6ad522db68da774b63c66bbb54ee1f2b5416367b4c678f3b398956eb36f1e86b359fd8cb34f9867b3294770b30751c1b2eae545b2b08fa7b2840b19b2716118b1c03c6db12b8a76b0def860b0ba412eafe6373aafb0ccd5af3dcd76aea6f46eae5f719fadeac070adb40031ad8c860fad59fbe6ad3efc7bad2b887fac857047ac6a2aeaac4113c9ac0707d9ac040c56ac03c689aba938e9aba72f48ab8343f3ab623f55ab5143c1ab31a285aaab0016aa83b7faaa57ed2ba9dcb0da
  | 8, 11 => 0xcb078035caa8a944ca247a61c9dc7472c963e4c0c95ae30ec949d226c8056c20c78ef939c77f12c8c749d4ecc6ff1725c6d80480c6961c3bc647bb61c6160ec4c5b466f5c5abd254c520b378c4fea445c4c3a943c42f1e97c401c7bcc3b68ee5c3a8c66bc39c7c4bc397ce49c35c2706c31a71ffc2838668c25b793ec24a4dcbc1d0a481c1c961a3c1c7c6d9c1a17268c0b1d38bc068b8e9c05ae385c01f313fbf203be4beaa9bedbea0b357be9151c1be46a967be3cff8dbe33af47be137c31bdfb7090bdadf2e6bd29a123bceb6dddbc99bf6dbc61b383bc25a7b5bc234ea6bc1bf5eebbec2fc5bbe65413bb8c1028bb73ec4ebaf6b536bac7e909ba7e2584
  | 8, 12 => 0xddcd7784ddcd5c28dd836026dd2676c2dcdb46dbdcae7700dc3c4b8bdbed03a1db9cc1d4db22e5a3db1f1e4fdb17a115da3e4308da3bba91d9d02d79d980a4dad92f797bd90dbaecd8bf007fd8a178c2d8a058a1d76b586dd7575791d744e4e4d70629ebd6d9413cd64c5e49d5f04245d5a17579d56a2110d54d50f2d4faffb6d46d5c29d422d79ed4029aa7d3261dd9d303e22ad2ef6187d292fa8ed271b2e9d2093797d170931fd134612bd0cad57cd0a58c92cfa4cb5dcf94320fcf7e006acf539ec1cf3c511ccf2bfc21ce077de0cd75390ecd3d5fe9cd2c68a3cd221a8ccd12eb77ccf7257bcce12fcccbc2a3a1cb9ed109cb56f0a8cb10881bcb0bf4d2
  | 8, 13 => 0xeee682d4ee9ef714ee4e9137ee18f3a5ed4cb68cecdca221ec06ed34ec02065cebbf6fd7eb9a0147eb94363ceb6e52dfea52f08fe9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae86b9dcae8509b6ce815afe5e81538b7e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae65117a9e646e807e60659a2e605e7c2e5e6e061e5b9d19ce5b3348ae5439b84e4f1973be4ee52bee48b24f7e42de242e3db6be9e39c45fae2b31bb3e2699555e267e2dce231d891e1e9a166e1daa23be1b418c1e19a597ce145aa89e05891e7e052c65fe04b7191e02ff8c6dffc3c88dff6d8e6df7e4a35df752a01df632782df333469def13f23deea97d0ded08536
  | 8, 14 => 0xfe02d276fdf39789fde618fefdcbb131fdae81a5fd6648a9fcfd74c7fc959272fc519ce6fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb615ed6fb443382faea3f8cfa7fc083fa3b72c5fa15893bf9305a69f9073b8ff886cad6f7705476f6ba45b7f6b1a46cf65a6128f5fca222f5d284e5f5cfbdb3f589f083f52ca743f50052a3f4ea3e47f4d53b27f4d26aa8f4a87c20f498f3c6f43ab31cf3f7ad9df3b5d1abf2d80fa1f2d2750bf284aa95f2721ab8f1b3c92ff1714c2bf1551f9cf110d2ecf0fd7c3cf0fa02bdf0f93e04f0c94cbff0af7675f09436cef08bbb4af06e3af4f023cf4bef7f5168ef602a22ef56e089ef463ff4eeeb9deb
  | 8, 15 => 0xff42f187ff350b83ff27f417feb4916afea82cddfe1aa226
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71b37b02519d9378515d59321158a5a4a13753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffcccccccc88880000ffff0000ffff0000aaaa0000aaaa0000ffffffffffff0000ffffffffaaaa0000ffffff00ffffff00ffaaff00ffaaff00f0f0f0f0f000f000f0f0f0f0f000f000ccccccccccccccccccccccccccccccccffffffffffffffff0000000000000000
  | 0, 1 => 0xffffffffffffff00ffffffff00000000fffffff0fffffff0f0f0f0f0f0f0f0f0aaaa0000aaaa0000aaaa0000aaaa0000ffffffffff00ff00ffffffffff00ff00ffffff00ffff0000ffaaff00aaaa0000ffffffffff000000ffffffffaa000000ffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xffffff00ffffff000000000000000000ffffffffffffffffcccccccccccc0000ffffffffffffffffccccccccccccccccffffff00ff00ff00ffaaff00ff00ff00ffffff00ffffff00cccccc00cccccc00ffffffffffffffffaaaa0000aaaa0000ffffffccffffffccccccccccccccccccffffff00ffffff00aaaa0000aaaa0000
  | 0, 3 => 0xcc00cc00cc00cc00cc00cc00cc00cc00ffccffccffccffccaa88aa88aa88aa88cccccccccccccccccc88cc88cc88cc88ffff0000ffff0000ffff0000ffff0000cc33cc33cc33cc33cc33cc33cc33cc33aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffffcccccccc000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 4 => 0xffffff00ffffff00ffffff00ffffff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0ff00ff00fff0fff0000000000000ffff0000ffff5555ffff5555ffff33333333333333333333333333333333ffaaffaaffaaffaa00000000000000005555ffff5555ffff5555ffff5555ffffcccccccccccccccccccccccc88888888
  | 0, 5 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaa88aa88aa88aa88ff00ff0000ff00ffff00ff0000ff00fffffff0f0ffff0000aaaaa0a0aaaa0000cccccc00cccccc00cccccc00cccccc0000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ee00ee00ee00ee00
  | 0, 6 => 0xffffffff00000000fffffffffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000fffff0f0ffff0000fafaf0f0aaaa0000ffaaffaaffaaffaacc88cc88cc88cc88aa00aa00aa00aa00aa00aa00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 7 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0aa88aa88aa88aa88aa88aa88aa88aa88ffff0000ffff0000fafa0000aaaa0000fffffffffffffffff0f0f0f0000000000000000000000000ffffffffffffffffffffccccffffcccccccccccccccccccc55aa55aa55aa55aa55aa55aa55aa55aaffffff00ffffff00ff00ff00ff00ff00
  | 0, 8 => 0xcccccccccccc0000cccccccccccc0000ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffff0000ffff0000ffcc0000ffcc0000aa55aa55aa55aa55aa55aa55aa55aa55aaaaaaaaaaaaaaaa8888888888888888a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ffccffccffccffccffccffccffccffcc
  | 0, 9 => 0xffffffffffffffffff00ff00ff00ff00ff00ff0000000000ff00ff0000000000ffff0000ffff0000cccc0000cccc0000fffff0f0fffff0f0fafaf0f0fafaf0f0f0f00000f0f00000a0a00000a0a00000eeeecccceeeeccccaaaa0000aaaa0000ffff000000000000aaaa000000000000ffff0000ffff00000000ffff0000ffff
  | 0, 10 => 0xf00ff00ff00ff00ff00ff00ff00ff00fcccccccccccc0000cccccccc88880000cccccc00cccccc00cc88cc00cc88cc00ffffffffcccc0000ffffffff88880000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffffffffffffffffff00000000fffff0f0ffff0000fffff0f0ffff0000fffffffffffffffff0f0f0f0f0f0f0f0
  | 0, 11 => 0xffccff00ffccff00ff88ff00ff88ff00fff0fff000000000fff0fff000000000ffffffffffffffff3333333333333333aaff0000aaff0000aaaa0000aaaa0000aaaaaaaa55555555aaaaaaaa5555555500000000000000003333333333333333ffffccccffffcccceeeecccceeeecccccccc0000cccc00008888000088880000
  | 0, 12 => 0xff000000ff00ff00ff00ff00fffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000ff00ff00ff00ff00ff00ff00f000f000ffffffffffffffffcccc0000cccc0000ffff0000ffff00000000000000000000ffffffffffffffff8888000088880000fcfcf0f0fcfcf0f0f8f8f0f0f8f8f0f0
  | 0, 13 => 0xaaaaaaaaaaaaaaaa5555555555555555f0f0f0f0f0f00000f0f0f0f0f0f00000cccccccc88888888cccccccc88888888eeeecccceeeecccceeeecccceeeeccccffff0000ffff0000aa880000aa880000ff00ff00ff00ff00ff00ff0000000000fcfcfcfc00000000fcfcfcfc00000000cccc3333cccc3333cccc3333cccc3333
  | 0, 14 => 0xffffffffaa000000ffffffffaa000000ffaaff00ffaaff00ffaaff00ffaaff00ffff0000ffff0000ffaa0000aaaa0000ffffff00ffff0000aaaaaa00aaaa0000fcccfcccfcccfcccfcccfcccfcccfcccff00ff00ff00ff00ff00ff00aa00aa00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffff
  | 0, 15 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0cccccccccccccccc3333333333333333ffffffffffffffffffff0000ffff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffaaffffffaa0000000000000000ff000000ff000000ff000000ff000000ffff0000ffff0000a8a80000a8a800005555aaaa5555aaaa5555aaaa5555aaaa
  | 1, 0 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff00ff00ff00ff00cc00ff00cc0000ffff0000ffff0000ffff0000ffff00cc88cc88cc88cc88cc88cc88cc88cc88ff00ff00ff00ff00aa00aa00aa00aa0099999999999999999999999999999999ff00ff00ff00ff0000ff00ff00ff00ff00000000000000005555ffff5555ffff
  | 1, 1 => 0xff000000ff000000aa000000aa000000ffffffff0000000000000000ffffffff0000ffff0000ffff0000ffff0000ffff88888888888888888888888888888888ff00ff00ff00ff00f000f000f000f000f0f0f0f0f0f00000f0f0f0f0a0a00000ffaaff00aaaa0000ffaaff00aaaa0000000000ff000000ffffffffffffffffff
  | 1, 2 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffaaaa0000ffffffffaaaa0000ffaaff00ff00ff00ffaaff00ff00ff00ffffffffffffffffaaaaaaaaaaaa0000cccccccccccccccc8888888888888888eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffaaaaaaaaaaaaaaaaff0000ffff0000ffff0000ffff0000ff
  | 1, 3 => 0xffffff00ffff0000ffffff00ffff000055555555555555555555555555555555f0f0f0f0f0f0f0f00000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888555555555555ffff555555555555ffffeeeecccceeeeccccccccccccccccccccaaaa5555aaaa5555aaaa5555aaaa5555fcfcfcfcccccccccfcfcfcfccccccccc
  | 1, 4 => 0xffaaffaaffaaffaaffaaffaaffaaffaaff00ff00ff00ff000000000000000000ffffff00ffffff00ffff0000ffff0000ffccffccffccffccccccccccccccccccffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555aaaaa000aaaaa000aaaaa000aaaaa000
  | 1, 5 => 0xdddddddddddddddddddddddddddddddd44444444444444444444444444444444aaaaffffaaaaffffaaaaffffaaaaffff000000ff0000ffff000000ff0000ffff00000000000000005555555555555555fffff0f0fffff0f0fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaa8888aaaa8888fffffffffffffffffcfcfcfccccccccc
  | 1, 6 => 0xffff000000000000ffff000000000000aaaaaaaaaaaa0000aaaaaaaaaaaa000033333333333300003333333333330000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffffffffffffcccccc00cccccc000000000000000000ccccccccccccccccaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a00000000000000000aaaa0000aaaa0000
  | 1, 7 => 0xffff0000ffff0000aaaa0000aaaaffffffffffffffffffaaffaaffaaffaaa888a888a888a888a888a888a888a88855550000555500005555000055550000fcfcfcfcfcfcfcfccccccccccccccccc000000ff000000ff000000ff000000ffffffffffffff0000ffffffff00000000ffffffffffff0000ffffffffffff0000
  | 1, 8 => 0xfafafafafafafafafafafafafafafafaffffffff000000000000000000000000ffffffffaaaaaaaacccccccc88888888aa000000aa000000aa000000aa000000aaaaaaaaaaaaaa00aaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff000000f0f00000f0f00000f0f00000f0f00000ffffffffffffffffcc88cc88cc88cc88
  | 1, 9 => 0xccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffff0000ffff0000ffff000000000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 1, 10 => 0xffff5555ffff55555555555555555555ff00ffffff00ffffff00ffffff00ffffffffffffffffffffaa88aa88aa88aa88cccccccc88880000cccccccc8888000088880000888800008888000088880000aaffaaffaaffaaffaaaaaaaaaaaaaaaa00ffffff00ffffff00ffffff00ffffffffffaaaaffffaaaaffffaaaaffffaaaa
  | 1, 11 => 0xaaaa8888aaaa8888aaaa8888aaaa8888fff0fff0fff0fff0fcf0fcf0fcf0fcf003330333033303330333033303330333fc00fc00fc00fc00fc00fc00fc00fc00f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f003030303030303033333333333333333aaaaaaaaaa88aa88aaaaaaaaaa88aa88
  | 1, 12 => 0xff00ff00f000f000ff00ff00f000f000aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff88ff00ff88ff00ff88ff00ff88ff0000000000fcfcfcfc00000000fcfcfcfca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a005050505050505050505050505050505
  | 1, 13 => 0xaaaaaaaaaaaaaaaa000000000000000005050505555555550505050555555555ffff5555ffff5555ffff5555ffff5555ff00ff00ff00ff00fc00fc00fc00fc00ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa00000000aaaaaaaa00000000ccccccccddddddddccccccccdddddddddddddddddddddddd5555555555555555
  | 1, 14 => 0xffffffffffffffffffffccccffffcccc000000000000000000ff00ff00ff00ffffff5500ffff5500ffff5500ffff55000000000000000000aaaaaaaaaaaaaaaaffffffffff00ff00ffffffff00000000fafaf0f0fafaf0f0fafaf0f0fafaf0f0a0a00000a0a00000a0a00000a0a0000011111111111111111111111111111111
  | 1, 15 => 0xffffffffffffffff888888888888888800005555000055550000555500005555fafa0000fafa0000aaaa0000aaaa0000ffffffff88880000ffffffff88880000ffffaaaaffff0000ffffaaaaffff0000ffffffffffffffff5555555555555555ffffffffffffffffffffffffccccccccffffffff00000000cccccccc00000000
  | 2, 0 => 0xf5f5f5f555555555f5f5f5f555555555ffffffffffffffffcccccccc8888888800000000000000000f0f0f0fffffffff000000000000ffff00000000ffffffffeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa030f030f030f030f030f030f030f030faaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 2, 1 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000ecececececececececececececececec0000555500005555555555555555555503030303030303030303030303030303a8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0dcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0055005500550055555555555555555511111111111111113333333333333333
  | 2, 2 => 0x55555555555555550000000000000000ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffff00ff0000000000ff00ff00ff000000ff00ff00ff000000ffaaffaaffaaffaaffaaffaaaaaaaaaaffffffffffffffffffffffffaaaaaaaaff00ff00aa00aa00ff00ff00aa00aa00fafafafafafafafaaaaaaaaaaaaaaaaa
  | 2, 3 => 0xffff0000ffff0000ffff0000aaaa0000f8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f0ff00ffff0000ffffff00ffff0000ffffffff0000ffff0000eeee0000eeee0000aaaaaa88aaaaaa88aaaaaa88aaaaaa88ffff0000ffff0000ffaa0000ffaa0000ffffffffccccccccccccccccccccccccbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa
  | 2, 4 => 0xccccffffccccffffccccccccccccccccffff0000ffff0000fcfc0000fcfc0000fafaf0f0fafaf0f0aaaa0000aaaa0000ccffccffccffccffcccccccccccccccc00000000555555555555555555555555fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000
  | 2, 5 => 0xaaaa00aaaaaa00aaaaaa00aaaaaa00aaffff8888ffff8888ffff8888ffff8888fffffffffffffffffafafafaaaaaaaaaaaaa8800aaaa8800aaaa8800aaaa8800ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffff0000aaaa0000aaaa0000aaaa0000cccc0000cccc0000cccc0000cccc000000003333000033330000333300003333
  | 2, 6 => 0xffffffff000f000fffffffff000f000fccccfcfcccccfcfcccccfcfcccccfcfcafafafafafafafafaaaaaaaaaaaaaaaaaa880000aa880000aa880000aa880000eeee0000eeee0000aaaa0000aaaa0000aaaaafafaaaaafafaaaaafafaaaaafaf5555777755557777555577775555777733333300333333003333330033333300
  | 2, 7 => 0xfcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8cccccccccccccccc0000000000000000ff00ff00aa000000ff00ff00aa000000ffffffffffff0000aaaaaaaaaaaa0000000f000f000f000f0f0f0f0f0f0f0f0fffffffff55555555ffffffff5555555555555555000000005555555500000000ffffffffffffffffaaaaaa00aaaaaa00
  | 2, 8 => 0xff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500ffffffff03030303ffffffff03030303a8a80000a8a80000a8a80000a8a80000aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ffffcc00ffffcc00ffffcc00ffffcc0055775577557755775577557755775577ff55ff55ff55ff555555555555555555
  | 2, 9 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaa0000ff000000ff000000ff000000ff00ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffff00ffffff00ffffff00ffff0000ffffffffffffffffaaaaa0a0aaaaa0a0ffff00ffffff00ff00ff00ff00ff00ffffffccccffffccccffffccccffffcccc00000f0f0000ffff00000f0f0000ffff
  | 2, 10 => 0xaaff0000aaff0000aaff0000aaff0000aaaaaaffaaaaaaffaaaaaaffaaaaaaff11111111111111115555555555555555aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccff000000000000000000000000ffffffffaaaaa0a0aaaaa0a0aaaa0000aaaa000000000000fff0fff000000000fff0fff0
  | 2, 11 => 0x3333000033333333333333333333aaaaaa00aaaaaa00aaaa0000aaaa0000f0f0f0f0f0fff0fff0f0f0f0f0fff0fffffffffffffffffffcccfcccfcccfcccffffffff00000000fcfcfcfc0000000055555555555500005555555555550000f0f0f0f0fffffffff0f0f0f0f0f0f0f000000f0f00000f0f00000f0f00000f0f
  | 2, 12 => 0x330033003300333333333333333333ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffaa0000ffaa0000aaaa0000aaaa0000ffffffff00000000aaaaaaaa00000000ffffffffffffffff000000ff000000ffffffffff555555555555555555555555aaaa8080aaaa8080aaaa8080aaaa8080
  | 2, 13 => 0xcc88cc00cc88cc00cc88cc00cc88cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaaaaaa00aaaaaa00ffffccccffffccccaaaa8888aaaa8888aaaaa0a0aaaa0000aaaaa0a0aaaa0000eecceecceecceecceecceecceecceecc33223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8
  | 2, 14 => 0xffffffffffffffffaaaaffffaaaaffffffffffffffffffffaaaaaaaa000000000000ffff0000ffff0000000000000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffff05050505050505055555555555555555000000000f0f0f0f000000000f0f0f0f55555555555555555555ffff5555ffff0f0f0f0f0f000f000f0f0f0f0f000f00
  | 2, 15 => 0xfffffffffffffffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aaaa8888aaaa8888aaaa0000aaaa0000a8a88888a8a88888a8a88888a8a88888ffff0000ffff00005555000055550000ff00ffffff00ffff0000ffff0000ffffaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a800000f0f00000f0f0f0f0f0f0f0f0f0f
  | 3, 0 => 0xffff0000ffff0000fafa0000fafa0000000f000f00ff00ff000f000f00ff00ffffff0000ffff0000ff000000ff000000555555ff555555ff555555ff555555ff55555f5f55555f5f55555f5f55555f5f00330033003300330033003300330033fafafafaaaaaaaaafafafafaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 3, 1 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaa55ff55ff55ff55ff55ff55ff55ff55ffffffffffffffffffeeeeeeeeeeeeeeeeffff0000ffff0000f0f00000f0f00000ffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffff55550000555500000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0aaaaafafaaaaafafaaaaafafaaaaafafa
  | 3, 2 => 0xff00ff00000000ffffffffffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeffffffffffffffffffaaffaaaaaaaaaa55445544554455445544554455445544aaaa8888aaaa0000aaaa8888aaaa0000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffaaff00ffaaff00ff00ff00ff00ff00
  | 3, 3 => 0xff000000ff0000ffff0000ffffffaa0000aaaa0000ffaa0000aaaa0000ffffffffaaaa0000ffffffff000000000000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffffffffffffff000000ff00000000000000555555550000000055555555
  | 3, 4 => 0xaaaaaaaaffffffffaaaaaaaaaaaaaaaaffccffccffccffccfcccfcccfcccfccc000f000f000f000f000f000f000f000faaaaaaaaaaaa0000aaaa0000aaaa0000aaaaaa00aaaa0000aaaaaa00aaaa0000ffffffff0f0f0f0fffffffff00000000ffaaff00ffaaff00aaaa0000aaaa0000ccccccccffffffffcccccccccccccccc
  | 3, 5 => 0xfffffffffffffffffffffffff0f0f0f000550055555555550055005555555555fffff000fffff000fffff000fffff000aaaa000000000000aaaa00000000000000000000000000005555000055550000ffffffffffffffffa8a8a8a8a8a8a8a8ddddddddddddddddccccccccccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 3, 6 => 0xffffffaaffffffaaffffffaaffffffaaaabbaabbaabbaabbaabbaabbaabbaabbfffffffffffffffffafafafafafafafaf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffff00ffffff00aaaaaa00aaaaaa00f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050ffffffffaaaa0000aaaa0000aaaa0000
  | 3, 7 => 0x33333333222222223333333322222222ccddccddccddccddccddccddccddccddfafaf0f0fafaf0f0f0f0f0f0f0f0f0f0f0f0f0f0a0a00000f0f0f0f0a0a00000f0fff0ff00ff00fff0fff0ff00ff00ffccccccccccccffffccccccccccccffffffffffffffffffffaaaa8888aaaa8888cfcfcfcfcfcfcfcfcccccccccccccccc
  | 3, 8 => 0xee00ee00ee00ee00ee00ee00ee00ee00ffffffffffff0000cccccccccccc000055555050555550505555505055555050545454545454545454545454545454540000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff00000000000000000000000f0f0f0f0f0f0f0fff88ff88ff88ff88ff88ff88ff88ff88
  | 3, 9 => 0xaaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0ffffaaaaffffaaaa000000000000000000000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffababababababababababababababababfffff0f0fffff0f0aaaaa0a0aaaaa0a0ffffffffffffffffffffaaaaffffaaaaaa888888aa888888aa888888aa888888
  | 3, 10 => 0xf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5aaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a800550055005500550055005500550055f5f5f5f5f5f5f5f55555555555555555ffffffff00ff00ffffffffff00ff00ff00ff00ff0000000000ff00ff00000000fafaf0f0aaaa0000fafaf0f0aaaa0000ffffffffffffffff5555ffff5555ffff
  | 3, 11 => 0x55555500555555005555550055555500f0f0ffff0000fffff0f0ffff0000fffffafa0000aaaa0000fafa0000aaaa0000aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aa57575757575757575757575757575757aaaa0000aaaa00000000000000000000f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 3, 12 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaaaa88aa00aa88aa00aa88aa00aa88aa00ffffffffffffffff0000ffff0000ffffff55ff5555555555ff55ff5555555555ffffffffffffffffffccffccffccffccaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000
  | 3, 13 => 0xfaaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffceeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 3, 14 => 0xaaaaaaaa00000000aaaaaaaaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffffffffff000000ffffffffff0000000000000000000000ff00ff00ff00ff00
  | 3, 15 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa000000000000000000f0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000000000000000ffff0000ffff0000ffaa0000ffaa0000ffaa0000ffaa00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0aeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffcccccc
  | 4, 0 => 0xfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffee00000000ffff000000000000ffff0000fff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 4, 1 => 0xffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00fff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000000000000eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffcc22222222222222222222222222222222
  | 4, 2 => 0xffffffff0000000000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f000ffffffffffffffffffffffffff00ff00fefefefefefefefefefefefefefefefe0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
  | 4, 3 => 0xffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa0f0f00000f0f00000f0f00000f0f0000ffffffffaaaaaaaaffffffff00000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0
  | 4, 4 => 0xfff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffff00ff00ff00ff00ff00ff00ffccffccffccffccff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00aa00ff00aa00ff00aa00ff00aa00fffffffffffffffff0f00000f0f00000fafa0000fafa0000fafa0000fafa0000
  | 4, 5 => 0xffaaffaaffaaffaaff00ff00ff00ff0000000000f0f0f0f000000000f0f0f0f0fffffffff0f00000fffffffff0f00000ffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffffffff000f000fffffffff000f000ffff0000aaaa0000ffff0000aaaa0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 4, 6 => 0xffaaffaaff00ff00ffaaffaaff00ff00ffffffffffffffffaa00aa00aa00aa00ffffccccffff0000ffffccccffff0000ffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00
  | 4, 7 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a033333333333333330000000000000000ffffffffffffffffffffffffffff000000000000ff00ff0000000000ff00ff00ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f0ffffff00ff00ff00ffffff00ff00ff00
  | 4, 8 => 0xfffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffff0000f0f00000ffff0000f0f00000ffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0fffffffffffffffffff0fff0fff0fff00f0f0f0f000000000f0f0f0f00000000
  | 4, 9 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00ffcc0000ffcc0000ffcc0000ffcc0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffffffffffa0a0a0a0a0a0a0a0
  | 4, 10 => 0x30303030303030303030303030303030fffff0f0fffff0f0ffff0000ffff0000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x400c02004005
  | 5, 0, 0 => 0x902007058055010080080101400600009020070541050000405007004005000090200704c12500009020070441050000f0200e0040d50300400c0700400602403008010140060000c02c070040050000a00c070040050000902007018055
  | 6, 0, 0 => 0x901c28004050018000242702007054126000090200508c1800181c0982501c010680070000902007090230018000240801c0101422600009020070042105d8000240801c150341760000902007080050018000241c01c1f078006000090200704c0d0018000240801c1d014006000090700706c1a0018000280801c01014006000090200700419015800024080040d060176
  | 6, 0, 1 => 0x90e00103418001800020070040d0dc176000360203500405001800024080d0070040060000901c15014290018000241c01c330c8006030040200700405001c00024080c430014006000090200700405001800024080bc0101400600009070070b82d0018000702c01c0106800600009020070042b00180002401014180a400600009020070a80500180002407004240a4006
  | 6, 0, 2 => 0x90200711c050018001180801c4501400600009110070b81a0018000243801c010840060000907007004430018000241c0200705412600009070070b83e0018000241c01c281080060003b02408004050618000241c02001104006000091000707c050018000241c0203f0f8006000090203d01c3c0058000ec0902007004246000090700801c3a0498000241c01c010e4006
  | 6, 0, 3 => 0x520240801c150158000240801c550140060005402007004050018000e0070040d0dc0060001c020530041a00180014851020500041a60000913c070040d05d8000304e01c0101400600009020070044d049800024081300112c006000090700801c1512980001c01014290dc00600009020070041005d8000100801c011240060000801c0508c370018000240801c01068486
  | 6, 0, 4 => 0x902007004630158000240801c1208c6260000f020070040d05d8000240801c010146160000902060004050018000245f01c010140060005e02007004050018000240801c051740060000901c01170290018000700801c0116c006000090700801c121698000240801c5916000600009070570041a0018000240801c5601400600009020070a80d05d8000ec0801c01014376
  | 6, 0, 5 => 0x1c1a8020041a0018000240803801034176000090e0070040d0018000206901c0101400600009020071a01a00180002408054050600060000901c010346700180c0240301c0101400700009020070542400180002407004050a40060000919865004050018000240801c0508c0060001c190350041a0018000240801c010141760000901c01048291898000240800424060006
  | 6, 0, 6 => 0x91d40801c010018000240801c011d00060001c178081cc1a001800024080fc010140060000800405060370018000247201c010140060000801c0109037001800024081c40106800600070020070041a0018000241c020070046f6000090203d01c01001800024081b80101400600009020071b4050018000241c020071b061600009020070046b0018000241c01c15048296
  | 6, 0, 7 => 0x90207f004050018000241c020070687e600009020070440d05d8000247d0200705405600009070081f01a0018000240801c010481760000901c010342905d8000240801c010347b600009020070342305d8000247a01c13068006000090207301c050018000240801c011e40060000902007054120158000240801c011e00060000801c15014370018001dc1c1d807004006
  | 6, 0, 8 => 0x90e007034230018000243801c010341760100900c0801c01001c000248601c4d0680060000901c01068850018000241c01c8420c0060000902001014180018000240801c01090006000090700801c8200180002408004120606260000901c0508c290018000240801c3c00405600009070070041a2058000240801c012006260000902002004050018000240b02007004006
  | 6, 0, 9 => 0x9020072100500180002007004120dc6260000900c070048f0018000241401c010140060001c020070041a2398000240801c150488d600009070070a08c0018000705e22c010680060000907008054120618000ec0901c010142960003b0240801c0508d8000240822801014006000090700801c152018000301c22407004006000880240801c010358000241c02001068876
  | 6, 0, 10 => 0x1c02007054120dd8000240801c0516800600009020070049705d8002581c25407004006000090700801c152518001481c098500041a600009070070a0930018000240801c15134126000091e8070a81a05d8000241c02007248126000090700801c162458000240801c0104000600009098070040500180002007004050dc0060000907007074830018000249001c01068006
  | 6, 0, 11 => 0x241c020072681260000902007004990018000240826007014006
  | 7, 0, 0 => 0x90700801c1a08c17700009070a701c0120c007000090704f0041a060a67000460700801c45034007000090700801c0106491700009294070041a0a4007000090700801ca40340070000928c070041a288007000521440801c01068007000092840801c01068007000090700801c012800070000927c080041a06000700009020070549e23400700009070081401a08c9d7000090700801c01270007000090700801c0126c007
  | 7, 0, 1 => 0x90700801c1d2440070003b0241c020070540d700009070661941a08c007000090700801caf2b80070003b0241c02007004ad700009020070041a2b000700009070080a81a0600070000907008004ab06000700009070500041a0a49d7000092a80801c01014007000090700801c012a4007000090700801c47034007000090e00801c010340070001c0206901c012780070003b0240801c010348d700009070082a0070f01a7
  | 7, 0, 2 => 0x927c0801c15068007000090700801c1a2d4007000091440801c01034007000090700801c01250007000090700801c20244007000091f40801c0125c6270000913c070041a234a6700009070b401c010a40070001c02007034230dc0070003b0241c02007004217000090700801cb30680070003b0241c020b2068187000090700801c012c4007000090700801c012c00070000907007068230a400700009070070041a0a4177
  | 7, 0, 3 => 0x9020070040d288007000090700801c012f40070003b0240801cb20688d70000902007004212f000700009070081b801278007000090700801cbb0340070001c01c01034290dc00700009020070040d2e8007000b9070080041a06000700009020070a81a234007000b82dc0801c012d80070000902007004ab2340070003b0241c020070049e70001c02007004b60dc007000090700801c6d278007000090201a08c18234007
  | 7, 0, 4 => 0x909cc201c01068007000040240801c01014007000b9020070041a234007000092a808304010340070001c020070685a0dc0070000927c0801c0124400700009020070041a034177000090200700405278007000090700801cc00680070000902007004912fc0070005207008140350041a700009070070a015068007000090041a060292340070001c02007004120dc007000090700801c152ac00700009070be01c0120c007
  | 7, 0, 5 => 0x1c02007004c80dc00700009020c701c01014007000520700801c01278c67000090700824423060007000090700801cc5068007000090700801c922780070000c0704e01c01034007000090707601c0131000700009020310c01a234007000090700801c0130c0070003b0705e020070041a70003b0241c020070685d700009020070040509000700009020070041a234007000090202f0041a2340070000907015068180a4007
  | 7, 0, 6 => 0x909c7a0041a06000700009070080fc012780070000801c012b48d0dc0070000901c15068292340070000907001244180a40070001c02001278180dc007000090200733c1a338007000090703801c01278007000093340801c01034007000000240801c010486260000902007004cc23400700009070080bc15068007000090700801c2a24400700009070cb0041a3280070001c020c90041a0dc00700009070070a001244007
  | 7, 0, 7 => 0x901c01244292340070003b0241c02007068237000090700801c3e08c007000090704007c1a060007000091f40801c012786270000801c012788d0dc00700036020350041a2340070000907007004d20a400700009070080c43024400700009020070040d000177000000240801c0101400600009070080bc012440070000909c070041a3440070001c1a4070041a0a400700009340080040d060007000090200724423234007
  | 7, 0, 8 => 0x90700801c0135c00700009070070043e0a400700009070071b41a0a4007000090708601c010680070000907007054910a4007000093580801c010340070003b0241c198650041a70001c020070549e0dc00700036070080d41506800700009070081b81a08c0070000909c0801c0d08c007000090700801c01354007000090700801cd40340070000909c0801c010341770003b0241c2d00801c017000090700801c6c34c007
  | 7, 0, 9 => 0x93400801c01084007000090706e0041a0a40070000909c070040d0a400700009020db0041a36800700046070081141a060007000091000707c1a23400700009070082901a060007000093400801c150340070000909c7a01c1506800700009020070680508c007000090700801c1a3640070003b0700801c010343770000929c0801c010140070000909c0801c012d8007000090700801c013600070003b0241c01c01068297
  | 7, 0, 10 => 0x907008004e6060007000090700801c013940070000c0704e008010680070000907008004e40600070000901c01068050a400700009070e301c010340070001c020070041a3880070000907008004e138000700036070080d4012440070000909c0801c01048007000090700801cdf08c007000090700811c1a060007000090700837801068007000090700801c1a3740070003b024080041a0608d7000090704037007068007
  | 7, 0, 11 => 0x90200711c1a234007000090700801c013a000700052070070041a0a4c6700009070072481a0a40070001c02007004ab0dc0070001c0201a08c180dc007000090703801c1a08c00700046020071141a2340070000907007004df0a400700009020072901a2340070000909c7a01c01244007000090700801c840c80070001c020e70d4010680070003b0241c020150681870001c13c070041a0dca670000900c0801c01014007
  | 7, 0, 12 => 0x9070081cc072780070003b0240801c150688d70003b0241c02001244187000092f80801c010140070001c0041a060290dc007000092a808304012c4007000090700801c013b80070000902007004e62340070000902001034180006270000902007004e42340070003b0700801cb2068377000093b40801c012f0007000090704001c1f24400700009070ec01c15068007000eb07007004ea0a4007000090700801ce9068007
  | 7, 0, 13 => 0x93d40801c012780070001c0202f0041a0dc0070000907008004f4060007000000241c02007054126000090700801c153980070003b070081a4070041a7000090700801c15390007000090200700491090007000091f40801c1a08c62700009070a701c3208c007000090703f0041a0a40070000801c1a08c8d0dc007000f30700801c0103400700009070083c8013c4007000090700801c8c3c0007000090700801c01048ef7
  | 7, 0, 14 => 0xb80240801c01014007000091f4070041a0a4627000090700801cb22780070000902007004ea0140070003b0240801c012448d700009020072ec1a234007000070041a0a48d0dc007000093ec0801c010340070000902001244050600070000907008004fa060007000460700801c45244007000f90700801cf8068007000093dc0801c4d06800700009070070041a3d8a670001c1780801c01034007000090700801c0d174007
  | 7, 0, 15 => 0x92940801c010340071481c0980801c010680080001c01c15068290dc0070000907008004970600070000902007004f4234007000090e0070041a034007000090700801c01244fa7000090700801d003fc00700009020070040d3f8007000090700801c013f40070000c0704e0041a060007000090700801c47244007000090700801c01034617000fc0700801c01034007000091440801c15068007000090700801c01244f47
  | 7, 1, 0 => 0x90700841c070040070000907008140010349d7000091440801c012440070003b0241c0206e0041a70003b02427020070040d7000090700801d06068007000090700801c010690570001c020070041a4100070001c02007244230dc0070000902007004fa23400700009070080050306000700009070080041a408007000090700801c014040070000902007004210006270003b0241c020070043e70003b0241c020071b41a7
  | 7, 1, 1 => 0x9070080080127800700009070080c01a4300070003b0240801c010680570001c01c01244290dc007000090200700497234007000090702614001068007000090700801c0142c007000090700801c0d08c007000090200705491014007000090700801c01034177000090700801c153e8007000092a80830415068007000090700801d0a278007000090700801c01424007000090700801c1a4200070000c138070041a234007
  | 7, 1, 2 => 0x90700801c1525c007001120240801c0101400700009070a744407004007000090700801d1008c0070000907066194010340070241c0980801c010340080003b0241c02007004df700009070080041a43c007000d0020070040d0dc007000090700801c012d8007000271e8070041a0dc007000090200700503234007000090203101c010140070000c0704e01c15068007000090700801d0e230007000090700801c01434007
  | 7, 1, 3 => 0x90706622c010680070003b070080041a0603770000c0704e01c01244007000090700801d1808c0070000907007005100a4007000090200103418234007000090700801c013e9177000094580801c01034007000090700801c010480070003b0241c020073d02370003b3ac1c02007004ea7000092a808304012440070000907008454070541a70000909d1401c0106800700009070070040d0a4007000090711302007004007
  | 7, 1, 4 => 0x907008478010340070000907008004210600070001c020072901a0dc007000094740801c0106800700009070080540d0600070000902007470150680070000907008004ad060007000090700801c0146c007000094680801c012440070003b0241c01c013d02970003b0241c0203f0041a70000907007278230a4007000090700801d19278007000090707301c1a0a4007000090700801c1a168007000090700801c3c0049e7
  | 7, 1, 5 => 0x9070074901a0a4007000090700801c0148c0070001c02007004e60dc0070000907008488012780070001c02007004e40dc0070000902007470012440070000902007004ad23400700121020070041a48000700009070080049e06000700009070072c81a0a4007000090200700405384007000090700801c15004127000090700801c012acef70003b0241c29c070043270000947c0801c010680070003b020070041a234377
  | 7, 1, 6 => 0x90700801c01128007000090700801c014b0007070081a8070d401068008000090700801c0508c007000090700801cbc08c007000094ac0801c01034007000090700801c014a800700009020070042123400700009020074a41a4a0007000090700801c3a278007000090200749c1a234007000090708902007004007000090212601c010680070003b0700801c1506837700009020070540d234007000090700801c01494007
  | 7, 1, 7 => 0x1c020072ec1a0dc0070001c178080041a06000700009070080685d06000700009070070052f0a4007000094b80801c010340070000801c0103437000627000520241c02007054917000090700801c15084007000090707601c010c800700009020070049e234007000f3070080041a06000700052070081b80106800700009070084b4070f001700009070080081a08c0070001c0206901c01034007000090700801c152b4007
  | 7, 1, 8 => 0xaa020c10041a0dc007000090700801c472d8007000090700801c014cc007000090700801c014c80070000902007004120346270003b0241c020070040d7000090700801c6d034007000f3020070041a234007000090700801c014c40070001c02007004f40dc007000090700801c1a4c000700009070020041a0a4007000090700801c152780070000907007004050a40070000907007004bc0a40070003b0700801c01244377
  | 7, 1, 9 => 0x13a0700801c014e4007000090700801c014e0007001370700801c01068007000000240801c0103417600009070081b801034007000090700801c9108cef700009020070041a2fc007000090700801cb108c0070005e020070041a23400700009020070685d23400700009294080041a0600070000801c01244050dc00700009020074d81a2340070001c02007004fa0dc007000090700800535060007000090700801c014d0007
  | 7, 1, 10 => 0x90700801c1a1693e700009070080041a0601770000907007004910a4ef700009070083c8013840070000907007004b10a40070241c0213d01c0103400800009070074641a0a40070001c1780801c15068007000090700801c014f000700009070080041a4ec00700009020070040503400700009020070040d2f00070001c02007004970dc0070003b0241c0200727823700009070070f0010682970003b0241c0207301c1a7
  | 7, 1, 11 => 0x1c1780801c01244007000090700801c911740070000907001068180a400700009020500041a2349d7000090700801c01500007000520700801c01034c670003b0241c01c01278297000090700801c014fc007000090700801c92034007000770700801c0106800700009070084881a08c00700009070b40200106000700009070070a001068007000090700801c012ac007000090200700405124007000090700806823060007
  | 7, 1, 12 => 0x9070080fc01034007000092d00801c01234007000090700801c0150c007000095080801c01034007000090700801c13068007000090200706823234007000520240801c01014007000090700801c0150400700009020070041a2341770000901c010342928800700009020070052901400700009071220041a0a400700009020070544d0340070001c02001034180dc007000090703801c0103400700009070082a007068007
  | 7, 1, 13 => 0x3b0241c02007004bc7000090700801c0118c917000095300801c010680070000801c010348d0dc007000090700801c0152c00700009070b40200705400700009070070041a5280070000901c0106829234007000095240801d2927800700009198650041a23400700009020070041a520007000090714701c01518007001450700801c01068007000090200700405060007000090700801c0151000700009070070e81a0a4007
  | 7, 1, 14 => 0x240801c0508c00600009358070041a5380070001c020070540d0dc007000090700801c842780070000902007004052300070000909c7a01c2a0680070001c02007004ad0dc00700009070070541a0a4007000090700801c150b40070003b0241c020020041a7000090706619415068007000090709501c01034007000090700801c01330007000091f40801c010346270003b0241c0200700405700009070070054d0a4007
  | 7, 1, 15 => 0x90700801d53068007000b82dc0801c01278007000090702601c012780070000907066194012440070001c020070049e0dc007000090700801c9a0340070001c020070041a548c67000090700801c015440070001c020070041a540007000090201506818234007000090706637001068007000090700801d4f08c0070241c020dc01c010340080001c02007004210dc007000090700801c152793e7000090700801c9108c007
  | 7, 2, 0 => 0x90200700557068007000090200124418234007000090700801c015580070000909c0801c0125c007000093400801c010340070003b0241c02007004b170000909c7a01c010680070003b0241c02007004b070003b0241c01c1a08c297000090700801c0155400700009070070054f0a4007000090700801c150480d70000907007004910a40070001c020690041a0600070000002407004050a4006000090700801c01550007
  | 7, 2, 1 => 0x9020070041a0900070001c0206901c15068007000090700857007068007000090700801c2a3980070001c0215b01c15068007000090200700491014ef7000090700801c013e8ab70003b0241c0200106818700009070080043e06000700009070081b41a060007000090700805491060007000090200740001014007000090700801c01568007000081a4070041a2340070001c021590041a0dc00700009020c10041a560007
  | 7, 2, 2 => 0x90700801c01580007000460240801c01014007000090700801c1a57c0070003b0240801c010688d700009020070043e23400700009524074a41a0a400700009020071b41a234007000a5020070041a0dc007000090700801c01578007000090200705491234007000090200106805060007000092dc0801c0101400700009070ec01c0106800700009070085740106800700009070081cc070340070000909c080040d060007
  | 7, 2, 3 => 0xeb07008004ea060007000090700801c01069627000090700801c01584007000090700801c150f800700052070080041a060c6700052070080080106800700009070082481a060007000090700801c01398007000000243801c0103400600009070080c4303900070001c020500041a0dc9d7000090700801c01390007000090206e0041a234007000090700801cb20340070001c0206901c012440070000907008004df060007
  | 7, 2, 4 => 0x1c198650041a0dc007001120700801c0158c00700009020070040524c0070000902007004df234007000090700826007278007000093400801c01014007000090700831ce108c0070000909c0801c0108400700009070380041a06000700009070070541a0a53e700009070081b8150680070000909c0801c15034007000090700801c9e16800700009070072101a0a4007000091100801c150680070001c020070041a0dc177
  | 7, 2, 5 => 0xeb02007004ea234007000090700801c1a5a4007000090700832401278007000b82dc070041a0a400700052020070041a234c67000000ec0902007004056000090700801c6d244007000090700801c015a00070001c01c01068290dc00700009020070040508c00700009020072481a23400700009020070541a014007000090700801c1f0f8007000090700801c1a59c00700009070075981a594007000090700801c01590007
  | 7, 2, 6 => 0x90700801c015b4007000090700801c015b0007000090700801c013e8007000090203f0041a234007000eb0700801c153a8007000090700801c015ac007000095240801c4d068007000091f4080041a06062700009070a700432060007000080041a0608d0dc007000090e0070041a23400700009070080080103400700009070081b801244007000090700801c1537c00700009070c7004e10a4007000090700801d6a230007
  | 7, 2, 7 => 0x90700801d00108007000090700801c3c0040d70000929c0700432234007000090700801c0125c007000094680801c01068007000090700801cb608c00700009070080041a5c000700009070080fc150680070000913c0801c01014007000091440814001068007000090700801c6c2300070001c02015068180dc0070000909c7a01c01398007000090700801d6f034007000090700801c015b8007000090200700491014007
  | 7, 2, 8 => 0x9020074700106800700009070080fc0124400700009070085d001068007000090700801c015cc00700009070a701c150c80070003b02549020074a41a70000907007004b60a40070001c020350041a5c8007000090700801c1208c0070000801c150688d0dc0070001c02001244180dc007000090707201c0124400700009070074008c0a40070000907007034230a4007000090700801d19034007000090700801c015c4007
  | 7, 2, 9 => 0x9070080041a5e000700009070070685a0a400700009070083241a08c007000090700801cc808c0070003b0241c020072101a70000801c012448d0dc007000960700801c013a80070000927c0801c01278007000090700848801034007000090200700577234007000090200700563014007000095240801c010140070000907007004120a4007000090700801c1506976700009070080040d06000700009020070040d001757
  | 7, 2, 10 => 0x9020072b42323400700009020070040512c0070003b0700801c010683770001c020070043e0dc00700009020070040d234007000090700801c015f00070001c02007054910dc007000090700801c015ec0070003b0241c020013d0187000090709801c1a0a4007000090700827823060007000095240801d2937c00700009020070041a5e8007000090700801c015e4007000090704f01c01278a67000090700801c3a034007
  | 7, 2, 11 => 0x90200700510234007000b82dc081b8010680070001c0206e0041a0dc00700027020070040d0dc0070003b0241c020072c89e7000090700801c012b40070003b0241c020c7004e1700009020070058023400700009070085fd7e06800700009070c90041a0a4007000090700801c015f40070003b2e0b7020070041a7000090700801c2a27800700009070081cc072f40070003b0241c098070041a70000907007004c80a4007
  | 7, 2, 12 => 0xb90700801c0127800700009070070041a6180070000909d8501c010680070000801c01068050dc0070003b0240801c013d08d7000090200727823234007000090700801c01610007000090207301c1a234007000090700801c0108400700009070082c81a060007000090700801c0160c0070000901c012b429234007000090700707c1a608007000090700801c15034007000090718101c010a40070000907001278180a4007
  | 7, 2, 13 => 0x3b0241c020074008c7000090700801c016280070003b0241c0200703423700009070080041a62400700009020072c81a234007000090200700588234007000090700801c01090007000090218701c012440070000902007004c80340070000901c01278292340070001c020072481a0dc0070001c02007004df0dc00700009070080c430278007000090700801c0127800700009070400203f06800700009070080bc01278007
  | 7, 2, 14 => 0x360240801c010140070003b0241c01c0103429700009070a701c840c800700009070a701c01638007000090700801d8d230007000090700801c33068007000092a8086300106800700009070081cc072440070003b0241c02007004b670000907008004050600070000907008004bc06000700009070070549e0a4007000091440801c015ac0070001c0e0070041a0dc0070000962c0801c01034007000090704001c2e068007
  | 7, 2, 15 => 0x91e8070041a2e8007000090700801c2a06817700009070084b4070040070007d020070041a0dc6270001c29c07004320dc0070000902007004052340070000927c070041a0a4007000090700801cab08c0070000902007004bc2340070241c38c0801c01034008000090719001c0103400700036070080d40127800700009020070058f2340070003b0241c02007004127000090704f01c1a08ca6700009070081b8012d8007
  | 7, 3, 0 => 0x907008004b1060007000090200700412014007000090701a08c180a4007000090700801c15014007000095240801d29034007000090700801c152f000700009020070044d03400700009070084641a0600070003b0241c0209801c1a70000902007004050dc007000090700801c01648007000090700801c156440070000909c7a01c0127800700009020020041a23400700009020070040523c0070003b0241c020070685a7
  | 7, 3, 1 => 0x3b0241c01cb2068297000b90700801c1a08c0070001c020070041a65c007000090719602031068007000090200700595234007000090204c01c01014007000090704001c1f27800700009070080081506800700009020070044501400700009070070a81a0a4007000091f41c02007054917000090719402007004007000520702601c01068007000090700800491060ef70000907007004ab0a4007000090700801c0164c007
  | 7, 3, 2 => 0x90700801c150353e70000902007004b12340070000901c1a08c292340070000902007004c801400700009020074641a234007000090700801c8403400700009020070f0010688d70003b0240801c012b48d70001c17808140010680070000909d9901c0106800700009070080bc1a08c0070003b0241c0218101c0170000902007004300140070003b0241c020012781870001c02007004ea66000700009070081fc01244007
  | 7, 3, 3 => 0x19d0700801c01034007000090700801c3c0541a700009070080e81a060007000460700801c4527800700009070310c01a0a400700009070070041a0a4007000090700801c010b40070000c0706a01c01068007000090700801ca4278007000090702f0041a0a4007000b9070070041a0a40070000907008008012440070000902007004ad670007000090700801c152a4007000090200700491234ef700009070070041a66d9a7
  | 7, 3, 4 => 0x3b0241c020070549e700009021220041a2340070001c02007005100dc0070000909c4f01c01034007000090700801c016840070001c020076801a0dc007000090200106818234007000090700801c4727800700009020070041a67c007000090719e02007004007000090700801c152c4007000b82dc0801c01034007000090702601c010340070001c020070040d0dc0070003b0240801c012788d7000092840801c01244007
  | 7, 3, 5 => 0x93400801c0d08c0070000927c0801c0168c0070000909c7a01c1a08c0070000909c7a01c01068177001a2070080041a060007000091440801c012780070000907007244230a400700009070080541a0600070003b0700801c013d0377000090700801c3c0049170001c02007278230dc00700009020070e81a2340070001c0207301c1a0dc007258090707602007004008000090204e01c0101400700009070080054d060007
  | 7, 3, 6 => 0x9070080054f0600070001c02007005a70dc00700009020070541a23400700009070080049106000700009070086980706800700000024080040506000600009070650041a6940070003b0249f020070041a700009020070054d234007000091f40801c01014007000090700801cbb278007000090700801d8d24c0070001c01c01278290dc007000090700801c0169000700036070350041a0a4007000000240801c01090006
  | 7, 3, 7 => 0x91980801c01014007000960700801c016b00070000909c0801c2a034007000090700801c016ac0070000c0704e01c01278007000090700801c016a8007000090700801da92780070003b0241c020070a81a7000092a80830401278007000090205001c01014007000092940801c015780070003b0241c02007004ab70000901c0155c1a0a40070003b0241c0201a08c187000090700801c016a000700009340070040d0a4007
  | 7, 3, 8 => 0x240801c1501400600009070080bc6d0680070001c020020041a0dc007001af070080d401068007000090700801c016b8007000090700801c0168c007000090700801c0d168007000096b40801c010340070003b0240801c1a08c8d70000902007004052ac0070001c02007004050dc0070001c02007004bc0dc00700009020070054f234007000090207a01c010140070000902007004912340070003b0241c0041a060297
  | 7, 3, 9 => 0x3b024070041a0a48d7000090700801c016cc00700009070086c8016c4007000091100801c0106800700046070071141a0a4007000090700801ce608c007000090700826007034007000090700801ce408c00700009070072901a0a400700009020070041a048627000090700801c013981770003b0241c020310c01a7000090700801c010f80070000902007004050c8007000090700801c016c00070003b0241c0202f0041a7
  | 7, 3, 10 => 0x3b0241c01c1506829700009020070041a014007000090700801dba068007000090700801c016e4007000090708601c150680070000907007004e60a40070000907007004e40a400700009070086e01a060007000096dc0801c01034007000090700801c016d800700009070070041a19c00700009524084a41a060007000090700711c1a0a40070000909c0801c0103400700009070086d4016d0007000090700832401034007
  | 7, 3, 11 => 0x9070080541a0613e700009070083781506800700009070080c4070f800700009070082101a06000700009144070041a0a4007000090700801c0137c0070001c02007004910dcef7000090700801dbe0680070003b0241c020072442370001c02007004b10dc00700009070086f4010340070001c01c1a08c290dc00700009070086f0010340070000902007034230006270001c178081940106800700009071bb01c01068007
  | 7, 3, 12 => 0xb82dc080041a0600070001c0204e008010680070001c02001068180dc007000090700801cfa08c007000090707201c01068007000092a8083041a08c00700009071c001c010c80070003b0241c01c0124429700009070072ec1a0a40070000901c0103429000627000090700801cf408c0070003b0700801c012783770003b0d81c020350041a7000090700801c1a6fc007000eb070080bc013a8007000090700801c01078007
  | 7, 3, 13 => 0x90700801c9708c0070000907007004fa0a4007000092a8c10041a0a40070001c020070e81a0dc007000090700801c0171000700009020070541a2353e70000970c1c020070041a700009071c201c010680070000907007004f40a400700009020072101a2340070001c021220041a0dc0070003b024d0020070040d70003b024271e8070041a700009070080041a7049d700009020073040101400700009020072440508c007
  | 7, 3, 14 => 0x9020c7004e12340070000907007004970a40070000927c0801c010340070001c0206901c01390007000090700801dc723000700009070a701c010c8007000b83340801c0106800700009098070041a234007000095240801d29244007000090700801dc60680070000801c010688d0dc007000090700801c1a1745a70003b0241c1000707c1a7000090704001c1f0f8007000090700801c017140070000901c01244050a4007
  | 7, 3, 15 => 0x90700801c84244007000090700801c0172c007000090700803423060007000f30700801c01278007000090700801c017280070003b1181c020071141a7000090700801c01200007000b82dc0801c150680070000907007005030a4007000090702601c150680070001c020070541a0dc007000090704f01c01034a67000097240801c010140070000909c0801c01014007000090200763401014007000090700801c01720007
  | 7, 4, 0 => 0x90700801c150681270003b0241c020072c80d7000090200763001034007000090218501c010340070000902007054010140070001c1780801c01278007000090700801c9e1740070000907008004b606000700009020071940101400700009020070041a734627000770700801c010340070003b0241c0200711c1a7000090700801c2a03400700009070084008c060007000090700831c153840070001c138070041a730007
  | 7, 4, 1 => 0xb90700801c0103400700009020074008c2340070003b0700801c1a08c37700009020070342323400700009070080041206000700009020070040d001ce70001c020070054f0dc007000b82dc0801c01244007000090702601c012440070001c02007004910dc00700009070081b8470680070000002007004050dc0060000907001034180a40070003b0241c02007004e67000090700801c015dc0070003b0241c02007004e47
  | 7, 4, 2 => 0x3b070070041a0a43770000901c0103429234007000090700874407004007000090700801c01740007000090700801cad08c00700009070080685a06000700009070080c430034007000090218701c01068007000090700801c010340070000902007004b6234007000092940801c0127800700009020070041f014007000090700801c0173c00700009070080bc010340070003b02451020070041a7000090200716401014007
  | 7, 4, 3 => 0x9070070540d0a4007000090700801c01758007000090700801c9e08c00700009070070043275400700009020070040520c007000090700801c01278177000090700801c017500070000907007004ad0a4007000090200700412234007000090700801c152d80070000907008004c8060007000090706401c010680070000907008140012789d7001d3070070041a748007000090700801c2108c0070000c0240801c01014007
  | 7, 4, 4 => 0x3b0301c138070041a7000090700801c017680070000902007004050a4007000090700801c01049d97000090209801c1a234007000090706619401278007000093d40801c010680070003b0240801c0124405700009020012b418234007000090700876001384007000090700801c150480070003b0241c02007004fa70003b024aa020c10041a7000090700875c010680070000907007004210a400700009020070685a234007
  | 7, 4, 5 => 0x90700801c0104862700009021de01c010680070000902007004ad0340070000909c7a01c01034007000090218101c012340070000907008774070040070000902001278182340070003b0241c02007004977000f30700801c1a08c00700009020070040516000700036070080d40103400700009020c90041a2340070000907007005dc76c007000eb0240801c010140070000902007004c823400700009070070049e0a4007
  | 7, 4, 6 => 0x9070070685d0a4007000b7020070041a7840070000902007004056d00070000902007054ad234007000090704001c1f0340070001c1985e19401068007000090700801c01780007000090700860407054007000090700801c1606800700009070080549e060007000090700801c0177c007000090700801c91168007000090700801d8d108007000091000801c01014007000f3070070041a0a4007000092840801c012ac007
  | 7, 4, 7 => 0x9020070d401014007000090706602073068007000092940801c1a08c007000090700801c01014007000090700801c012f000700009020070041a795757000090700801c014bc0070003b0241c02001034187000090212601c1506800700009021b501c0101400700009070082600724400700009071e402007004007000090700801c0164400700009071e301c2e068007000090700801c017880070001c178070041a0a4007
  | 7, 4, 8 => 0x1c020c7004e10dc0070000947c0801c01244007000090700801c01798007
  | 8, 0, 0 => 0x241c020070041a108008024aa0700801c012440080241c020c70041a0600082e0090700801c010340080301c020070041a0dc0080241c02007004ea0340080241c79c0801c010680080241c020070041a4a0008118090700801c012780080240801c012b41a2340080241c0218101c010680080241c020070041a76c0080241c020010689e0600080258b0700801c010680080241c2dc0801c012780080241c01c01068180a4008
  | 8, 0, 1 => 0x247d0700801c010680080003b0241c020070049e70241c020070049e08c0080241c020077a0010680080700801c01068290dc0080241c020070541a2780080241c0207301c01068008024d00700801c01278008000090700801c01244ef70241c020075a801068008000090700801c012c40070000907007068230a4007000090700801d190680070240801c010689e2340080241c01c010688c0a4008000090700801c3c0041a7
  | 8, 0, 2 => 0x241c020070541a1680080241c020c701c150680080241c020074001a08c0080241c0203101c010340080241c02007004190680080000907008488010680070241c020071b0010680080ec090700801c010680d80241c020f201c010340080241c7a40801c0106800800009070080041a0600070240801c010688d4800083ac1c020070041a0dc008025490700801d290680080241c020070044d0680080240831c070041a234008
  | 8, 0, 3 => 0x241c29c080041a0600080241c0207a01c010680080241c13c0801c0127800800009020070041a234007025ec0700801c010680080241c1980801c010680080241c01d000041a0a40080241c021eb01c010680080301c0204e01c010680080241c020070041a73400807040020070041a0dc0087a8090700801c010680080241c0200700491278008000090700801c3a0680070240801c010688d6700080241c0205001c01068008
  | 8, 0, 4 => 0xec090700801c010340080240801c010688d0009d80241c020070542e0680080241c2dc070041a0a4008024270704f01c010680080ec090700801c010681880241c020070041a0c8008000090700801c150680070241c020070041a5c80080ec520241c020070041a82e01c2dc0801c010680080241c020070041a2ac008000090700801c015340070241c020c701c012440080241c021ed01c010680080ec090700801c014a41a8
  | 8, 0, 5 => 0x241c021d801c010680080241c020070049e000628000090700801c0153c007024d00700801c1a08c008000090700801c01244007000000240801c01014006025490700801c012780080241c7b80801c010680082a81c020070041a0dc0080241c020070040d3840080240836c070041a2340080241c020070041a6600080241c020cb01c010680080241c020070041a79400811809070070041a0a4008024a7020070041a234008
  | 8, 0, 6 => 0x24270700801c2a0680080241c020070041a66c0080241c020072441a08c0080241c29c0801c012440087c4090700801c010680080003b0241c01c010682970241c01c01068230a4008024d0070070041a0a40080241c021f001c010680080241c020070041a6940080003b0241c020070682370241c020070049e0011780241c021ef01c010680080241c19808140010680080ec090700801c010688c80241c29c0801c15068008
  | 8, 0, 7 => 0x241c020070041a7d40080700831c070041a0dc0080241c13c070041a0a40080241c020070e8010680080241c021f401c01068008024d0020070041a034008000095240801d290680070ec090700801d000041a8025ad0700801c010680080241c01c012441a0a40080241c02007005f30680080ec097c81c020070041a80700801c010689e0dc0080241c13c0801c1a08c0082e009070080041a0600080241c02001068ea060008
  | 8, 0, 8 => 0x90700801c840680070241c2f80801c012440080ec09070b7020070041a80241c7e00801c01068008025b70700801c01068008025c90700801c01068008024270700801c010680080700801c01068377dc0080241c02007054f80680080241c02007634010680082e4090700801c010680082e009020070041a2340080241c02007004e12300080240801c01068ea2340080241c020077d801068008024d6020070041a234008
  | 8, 0, 9 => 0xb82dc0801c01068007000090702601c010680070001c020070041a0dc0070241c0217f01c150680080241c02007054010680080d8090700801c012780080ec460241c020070041a80241c02007068230006280241c020310041a0600080241c020070049e2b8008000090700801c150693e70241c021b201c012780082e0090700801c15068008025490700801c1a08c0080241c02007004ad2340080241c020070541a3a8008
  | 8, 0, 10 => 0x24080c4070041a2340080247d0700801c0125c0080241c29c0801c840680080ec09071fc020070041a82e0090700801c01244008000090700831c013840070241c02007004913a8008148090700801c010340080241c01c01068290006280241c020070049e2340080241c02007005290340080241c7ec0801c010680080241c020070041a7e80080241c020077e40106800802549070070041a0a40080241c0206a01c01068008
  | 8, 0, 11 => 0x241c0203101c15068008070a7020070041a0dc0080241c020070041a7fc0080241c020070041a704008030090700801c010680080241c02007004452780080241c020070040d6b00080700801c01068370009d80ec090700801c010682380ec090700801dfe0041a80241c021fd01c010680080241c020070041a3980080241c020070041a3900080ec093401c020070041a80241c020070049e0dc0080241c020070040d060008
  | 8, 0, 12 => 0x241c1980819401068008000090700801d002300070241c020070041a80c0080ec090700801c012441a8000090700801c0d08c0070249f0700801c010680080240801c010680d0006280241c020070040d2300080241c8080801c010680080241c020070041a20c0080700801c01068378040080241c8000801c010680080241c02007004302780080ec09070080041a060008024f70700801c150680080241c020070041a560008
  | 8, 0, 13 => 0x241c020070041a3e800881c090700801c010680080240801c01068e12340080241c02007068238180080241c8140801c0106800800009070070040d0a40070241c8100801c010680080241c020070041a3d0008448090700801c012440080ec090704f020070041a80ec09020070041a2340083ac090700801c01068008000090700801c012d80073ac09070080bc010680080241c020070041a0a40080241c0203101c01244008
  | 8, 0, 14 => 0x241c020070041a25c0080241c02007068232340080241c020070541a384008000090700801c1a1680070241c1000801c010680080241c82c0801c010680080241c0204e01c012780080241c0200782801068008824090700801c010680080241c02007630010680080d8090700801c1a08c0080241c0218501c01068008000090700801c010480070241c020070041a5480080240801c012441a0140080241c020070041a820008
  | 8, 0, 15 => 0x247d0700801c012780080000907008324010680070241c020070041a7840080ec095241c020070041a80241c0200106818840008000090700801c013200070260f0700801c01068008838090700801c010680080241c02007005030680080241c8340801c010680080241c021b501c010680080241c02007400010340080000907008260070680070d809070070041a0a40080241c0220c01c01068008024270700801c01398008
  | 8, 1, 0 => 0x240801c010688d3680080241c0221101c010680080241c0205001c012780080241c100080c4070680080241c78c0801c150680080241c020010680d0600080241c01c01068290dc0080241c2dc0801c010340080000902007004ad2340070241c6580801c010680080000907008604070040070241c020072bc0106800800009070080049e0600070241c02007004913840082e01c020070041a0dc0080241c01c0106829234008
  | 8, 1, 1 => 0x241c020500d4010680080240801ccf0041a2340080241c0211501c010680080240801c010680d2340080241c020070049e000ef86bc090700801c010680080241c0207a01c012780080241c01c010c01a0a400800009020070049e2340070241c1980801c01278008848090700801c01068008025490700801c0137c0080241c020070041a380008024aa0700801c01068008118090700801c010340080241c01c011141a0a4008
  | 8, 1, 2 => 0x241c020070041a0840082e0090700801c012d80080241c0219901c010680080003b0241c020070040d70241c020070040d08c0080241c020070541a0340080241c01c010682976c0080241c02007004ad068008024d00700801c01034008024270707a01c010680080241c020070043227800814809070080041a0600080241c01d660041a0a4008070080c4070041a0dc008000090700801c152780070241c020014a41a060008
  | 8, 1, 3 => 0x241c02007055290680080241c020010688c0600080ec360241c020070041a80240801c01068182340080241c0221301c010680080241c0200700491034008000090704f01c01068a670247d0700801c1a08c0080241c138070041a0a400814809020070041a2340080000927c0801c010680070241c020070041a2780080240801c014a41a234008024aa07008140010680080241c020070049e000c68070661780801c01068008
  | 8, 1, 4 => 0x241c0205001c1a08c0080ec090700801c010688d80241c020070541a0600080247d070070041a0a40080241c020070041a4300080241c020070041a7dc0080241c13c0801c01034008000090700801c2a0680070ec1c020070041a0dc0080241c020070041a1680080241c01c0106829748008026140700801c01068008000090700801c012ac0070241c020c701c01068008148090700801c15068008000090700806823060007
  | 8, 1, 5 => 0x241c1980801c1a08c0080241c02007005292440080241c0200771c010680080ec090700801c010683780240801c010688c2340080241c020070041a670008858090700801c010680080241c020070040d3100080000907001068180a40072e00909c0801c010680080241c02007304012780080003b0241c020072c81a7030090706601c010680080700801c01068e10dc0080241c0e00801c01068008854090700801c01068008
  | 8, 1, 6 => 0x241c020070541a230008024510700801c0106800800009070080c4300680070241c7000801c010680080241c0200700491060008000090700801c0106800700009070080bc010680070241c0200706823000ef80241c1d80801c01034008000b90700801c010680070ec090700801c011141a80241c140070041a0a40080241c0207a01c1a08c008148090700801c012440080000902007068232340070241c020070040d001d98
  | 8, 1, 7 => 0x24270700801c012780080241c01c0106829000ef80241c020070040d0006280241c020070041a2e80080241c021000041a0600080241c020070041a8600080700801c01068370021780241c1e8070041a0a4008025490700801c010340080241c020070042e0680080000901c01068292340070241c020070683208c0080241c198070041a0a4008024a30700801c010680080241c29c0801c010c80080ec090700801c010c01a8
  | 8, 1, 8 => 0x240801d000041a2340080241c02007054012780080241c2d00801c01068008024aa07008304010680080241c02007194012780080241c020db01c010680080241c2dc080041a060008000090700801c9108c0070261a0700801c010680080241c29c0801c010680080241c02007004912300080240801c010688d5380080241c02001068180021980241c01c01068320a400800009070070541a0a40070241c020070041a288008
  | 8, 1, 9 => 0x700801c010680d0dc008870090700801c010680080241c02007400150680080241c020070049e000a680000907007004910a40070ec0907008138070041a80001c020070049e0dc00711809070080041a0600083cc090700801c0106800800036070080d4010680070241c01c0106829000c680241c32c070041a0a40080241c020070041a6080080241c02007004910140080241c020070041a8040080241c0221b01c01068008
  | 8, 1, 10 => 0x241c2dc0801c15068008024ed0700801c01068008000090704001c1f068007024d0070080041a060008030090700801c012780080ec091f41c020070041a80241c020010681887400811809020070041a2340080241c02007004630680080241c020073041a08c0080241c020070041f2780080241c3340801c01068008024b7020070041a234008000093400801c010340070000909c7a01c010680070241c51c0801c01068008
  | 8, 1, 11 => 0x24d0020070041a23400887c090700801c010680080d8090700801c010340080700801c01068180dc0080ec090700801c012c81a80ec0907008140070041a81481c020070041a0dc0080241c01c010699b0a4008118090700801c15068008878090700801c010680080241c01cc10041a0a40080003b0241c020010681870241c2f80801c010680080241c02001068230600080241c02007400012440080241c0211101c01068008
  | 8, 1, 12 => 0xec09070081e8070041a80241c020070041a7540080241c0222001c010680080241c3580801c010680080003b0240801c010688d70241c0203f01c010680080ec0907066020070041a80240801c01068232340083ac090700801c012780080241c020012441a060008000460700801c450680070241c020070049e0a40080241c2dc0801c01244008024270700801c1a08c008024270700801c01068178000090700801ca4068007
  | 8, 1, 13 => 0x3b0241c020070541a70241c020070541a08c0080241c020071941a08c0080241c0217f01c0106800802427070070041a0a40080241c0200788401068008000090700801c013980070241c02007004fa278008000090700801c013900070241c13c080041a060008024d00700801c150680080241c020070040d234008118090700801c012440080241c020070049e0013e8000090700801c470680072e0090700801c01068008
  | 8, 1, 14 => 0x24d00700801c012440082e0092a80801c010680080241c01c150041a0a40080241c01c650041a0a4008000091440801c010680070241c0222201c010680080241c0200706823000a680241c02007004450340080240801c010688d3380080240801c012441a2340080001c02007068230dc0070241c02007004120340080241c1000801c012780080241c020070040d0dc0080ec090700801c010683283ac090700831c07004008
  | 8, 1, 15 => 0x4e8090700801c010680080241c8900801c010680080003b0241c020070049170241c020070d4012780080241c020f201c010680080241c020070041a0f8008258090700801c01034008000090700801cbb0680070241c020070049108c0080001c01c01068290dc0070241c020070041a88c0080241c020070549106800800009020070040d0006270241c02007004300340080244f020070041a2340080241c020070049124c008
  | 8, 2, 0 => 0x26260700801c01068008000092a808304010680070ec09070087c0070041a80241c01c0107c1a0a4008000090700801c013d0007448090700801c010680080241c02001068180006280241c8940801c010680080241c13c0801c1506800802427020070041a0340080241c020072bc01278008024f70700801c01068008030090700801c1a08c00802549070080041a0600080241c0203101c010680080241c01c0106829000a68
  | 8, 2, 1 => 0x241c0204e01c010340080241c02007068230a40080240801c010688d0006280241c13c0801c012440080241c020070041a37c0080241c8a40801c0106800802549020070041a2340080ec090700801cc10041a80241c020078a0010680080000c0704e01c010680070700801d000041a0dc008024aa0700801c012780080241c89c0801c0106800803009070070041a0a4008000090200700491014007000090700801c013e8007
  | 8, 2, 2 => 0x1480907008140070041a80247d0700801c010340080241c01c01068290019a83ac09070070041a0a4008024a50700801c010680080241c02007068238200088a8090700801c010680080241c020070041a7300080241c020070041a3f8008025490700801c15068008000090700801c0140c0073ac1c020070041a3a80083ac090700801c1a08c008024fb0700801c01068008000090700801c0125c0073ac09070a702007004008
  | 8, 2, 3 => 0x241c100070041a0a40080241c0205001c0103400874c090700801c010680080241c020070041a5180080241c020070049158c0080241c02007005dc068008025490700801c012440080241c020071b0010340082e0090700801c4706800800009070080040d0600070ec0909c1c020070041a80241c198080c4010680080241c02007290010680080241c1000801c1a08c0080241c01c01068290013e80262b0700801c01068008
  | 8, 2, 4 => 0x90700801c012b40070241c020070040d000ef80241c01c350041a0a40088b4090700801c010680080241c0207a01c010340080d809070080041a0600080003b0700801c010683770241c78c0801c0106800800009020070040d2340070241c1980801c010340080241c020c701c012780083401c020070041a0dc0080ec090700801c150041a80ec090700801c650041a88b0090700801c010680080241c29c070041a0c8008
  | 8, 2, 5 => 0x241c0223001c010680080ec0c0241c020070041a80241c0203101c013900080d809020070041a2340080700801c012441a0dc008000090700801c010840070241c8bc0801c010680080241c020072ec010680080241c020070040d0c80080ec090700801c0107c1a80700801c01068378b8008000090700801c150340070241c0200106818234008024aa0700801c1a08c008025160700801c010680080240801c010688d001758
  | 8, 2, 6 => 0x241c02007005100680080240801c010688d0dc0080241c020070041a5d80080241c02007006340680080241c020070041a8cc0080241c0200733c010680080d8090700801c150680080241c020070041a034008026320700801c010680080704f020070041a0dc0080241c020011141a0600080241c020070040d000c68024aa070070041a0a4008000090700801c012780070241c8c40801c010680080241c02001068180dc008
  | 8, 2, 7 => 0x241c020070541a0dc00848409020070041a2340080d8090700801c012440080001c1780801c01068007000090700801c1a1740070ec090700801c01068f480252b0700801c010680080241c020070689e08c0080241c29c0801c012780080240801c011141a2340080eceb0241c020070041a83ac090700801c6d0680080241c020070049e0009d8000f30700801c010680070ec090700801c010682980241c020070541a234008
  | 8, 2, 8 => 0xec0907040020070041a80241c1000801c010f80080241c02007004912340080241c020c701c1a08c0080252e0700801c010680080241c01c010689e0a40080241c020070041a3d80080700801c01068370006280241c020e701c010680080241c020070041a3fc008026350700801c010680080241c02007054450680085241c020070041a0dc008148090700801c010680080241c02007304010340080240801c010c01a234008
  | 8, 2, 9 => 0x24270700801c01034008024ed0700801c012780080000907008140010689d70241c02007004452440080ec090700801c350041a80241c31c070041a0a40080241c020070041a3c00080241c02007004910dc0083e4090700801c15068008000092940801c010680070241c0212201c010680080241c0204e0041a0600080241c02007004322300080241c02007054300680080241c020070041a8d80080241c51c0801c01278008
  | 8, 2, 10 => 0x907066194010680070241c0980801c010680080241c0200719401034008030520700801c010680080241c020070041a0140080241c020070041a2f000800009070b402007004007000090700801c1a08c00702408138070041a2340080241c020c201c01068008000090700801c01068177026380700801c010680080241c02007004302440080247d070080041a0600080241c0203101d290680080241c8dc0801c01068008
  | 8, 2, 11 => 0x241c198080041a0600080241c29c0801c1a08c0080241c020070040d000a680241c02007068230009d82e0090700801c01278008024a3070070041a0a40080241c02007004ea2780080247d020070041a2340080001c020070040d0dc007026390700801c0106800800009070070041a0a40070241c020500041a0600080241c0204e01c150680080ec092a81c020070041a80241c020070541a1080080241c0200705401034008
  | 8, 2, 12 => 0x9070080541a060007025420700801c010680080241c01c01068290009d802408140070041a2340080241c0204e01c012440080241c01c01068292880080241c020070544d0680080247d0700801c150680080241c020070041f0340080241c020070041a3440080241c0200106818000ef80241c0203101c1a2300080241c020070041a5380080241c0207a0041a0600080241c0200722c01068008000090200106818234007
  | 8, 2, 13 => 0x247d0700801c012440080ec090700801c010689e80700801c010688d0dc0080240801c010688d000ef8024081e8070041a2340080241c0205001c150680080241c0223a01c0106800802466020070041a2340080241c0200700491068ef80241c020070041a2c4008030090700801c010340080d81c020070041a0dc0080241c02001068320600080241c29c070041a0a40080241c02007438010680080241c0200740001068008
  | 8, 2, 14 => 0x3ac090700801c010340080ec090700831c070041a80241c020070040d0a40080241c02007068230023e88f4090700801c010680080241c0207a01c150680080240801c010683223400800009020070541a2340070000907008004910600070241c1980801c150680080700801c01068378f00080263b0700801c010680080241c0203101c012780084e8090700801c012780080247d0700801c010686280241c0200106818000c68
  | 8, 2, 15 => 0x241c1000801c010340080241c9040801c010680080241c7f00801c010680080241c0207a01c012440080000902007004912340070241c020070f0010680080241c1980801c012440080240801c010688d000c680241c02001068189000080241c020070541a0c80080240801c01069e52340080241c020070040d0013e81481c020070d4010680080241c020070041a8fc0080001c0206901c010680070241c0205001c01244008
  | 8, 3, 0 => 0x241c02007004e12780080241c020070d4010340080241c01c01068ea0a400811809070080c4070680080ec090700801c012780080003b0241c020070041a70241c02007004910c8008000090700801c010f8007000090700801c6d0680070241c020070040d34c008000090700801c15244007024d00700801c010680082e0090700801c1a08c0080241c020070041a8740080241c02007004912ac0080241c020070054d068008
  | 8, 3, 1 => 0x241c0224501c010680080241c02007304150680080ec09070a7020070041a80241c020070054f06800802427070080041a0600080241c020070049e5180080241c020070049106800800009020070041a0140070300907008008010680080241c9100801c01068008026430700801c010680080241c0224201c010680080240801cc10041a23400800009070081b8010680070000909c0801c010340072e009070070041a0a4008
  | 8, 3, 2 => 0x1c02001068180dc007000090703801c0106800702427020070041a2340080241c020070041a3100080241c01c01068293280080241c020150041a0600081f41c020070041a0dc008918090700801c01068008000eb0700801c013a80070241c020070049e6c4008000520700801c01068c67000090700801c920680070241c0203101c1a08c008024aa0700801c010340080241c13c0801c01068008000090700801c0137c007
  | 8, 3, 3 => 0x25490700801c010680080241c020070040d0840080241c0200791c010680080240801c150041a2340080240801c650041a2340080241c0200107c1a060008024270700801c150680080241c020076341506800807008140070041a0dc0080241c01c01068295940080241c1d80801c0106800800009070080fc010680070241c02001068187e80080241c0200106818000a680241c02007304012440080241c0c4070041a0a4008
  | 8, 3, 4 => 0x241c0211401c010680080241c02007634012440080241c020070041a9200080241c02007194150680080700801c0106837000ef80241c020070040d2780080241c13c0801c01068a680ec090700801c1a08c0080240801c010688d000a68000091f40801c0106862700009070a701c010c8007070081e8070041a0dc00803009070080041a0600080241c020070041a6380080000801c010688d0dc00707066020070041a0dc008
  | 8, 3, 5 => 0x241c020070541f0680080241c01c01068e10a40080241c02001068180a40080ecb80241c020070041a80ec090700801c01068ea803009020070041a2340080241c020010681880c0080241c020c701c010340080ec09070070041a0a40080241c020dc01c010680080700801c01068320dc0080240801c0107c1a2340080001c020070541a0dc007025c90700801c01244008024270700801c012440080241c02007068e108c008
  | 8, 3, 6 => 0x241c9300801c010680080241c92c0801c010680080241c01c017701a0a4008030090700801c15068008070080c46901c01068008928090700801c010680080001c02007004910dc007148090700801c012780082e009070081b8010680080241c020c901c010680080241c02001068180013e80241c02007005292780080241c02007054012440083ac09070080041a060008026490700801c010680080241c0200719401244008
  | 8, 3, 7 => 0x90700801c014400070241c9380801c01068008024271f40801c01068008030090700801c012440080240801c010688d0013e80241c020070040d3c40080241c020070557e0680083ac09020070041a234008000090700801c010340070241c100080041a0600080241c020070041f2440080240801c01068292340080241c020c70041a3840080241c020070049e0600080241c9340801c0106800874c09070070041a0a4008
  | 8, 3, 8 => 0x2440020070041a2340080241c020070041a9400080241c0224f01c01068008024aa0700801c012c40080003b0241c02007004f47000090700801c9e08c0070241c020070049120c0080241c020070041a8180080241c021b201c0106800800009070081cc070680070241c020070048c2780083ac090700801c150680080241c02007248010680080700801cc10041a0dc0080ec09070080c4070041a80241c020070541a0a4008
  | 8, 3, 9 => 0x3ac090700801c012440080241c02007068238cc0080241c020070041a2340080241c020070041a2d80080241c1000801c1506800800009070070049e0a40070241c02007004910a4008948090700801c010680080241c020070049e4e40080241c020074001a230008944090700801c010680080241c020070680d08c0080241c29c0801c010340080241c020070049e2f00080d8090700801c010680080241c020070040d0009d8
  | 8, 3, 10 => 0x241c0200740001278008484090700801c010680080241c1000801c01244008148090700801c1a08c0080241c1000801c1f0680080241c0225401c010680080241c020070d4150680080241c020070041a04800809c1c020070041a0dc0080241c020070041a8f00080241c01c010680d0a4008024270207a01c01068008024aa070080041a060008026530700801c01068008000090700801cb20680070240801c350041a234008
  | 8, 3, 11 => 0x241c02007004c8068008000090700801c01014007000090700801c012f00070241c02007068239580080241c01c014a41a0a40080241c021b501c012440083e4090700801c01068008258090700801c010680080241c02007004916d00080241c02007068230600080700801c150041a0dc008024aa020070041a234008026550700801c010680080700801c650041a0dc0080ec090700801c01068e182e0520700801c01068008
  | 8, 3, 12 => 0x241c0200759801068008024aa0700801c150680080000907008008010680070241c020070d4012440080700801c0106837000a6814809070070041a0a4008
  | 9, 0, 0 => 0x241c02007054010680080241c0200719401068008024270700801c010680080241c0200730401068008000090700801c012440070241c020070041a000c680241c020070041a0c8008000090700801c150680070241c020070041a000ef80241c0207a01c0106800800009020070041a2340070241c1980801c010680080241c0205001c0106800800009070080041a0600070247d0700801c010680080241c0204e01c01068008
  | 9, 0, 1 => 0x241c020070041a3a80080241c29c0801c010680080241c020070041a0009d8000090700801c010680070241c020c701c010680080241c020070041a278008024aa0700801c010680080241c020070d4010680080241c1000801c010680080241c020070041a0013e83ac090700801c010680080241c020070041a0a4008030090700801c010680080241c020070041f0680080241c020070041a000a680001c020070041a0dc007
  | 9, 0, 2 => 0x24d00700801c01068008118090700801c010680080241c2dc0801c010680080241c020074000106800800009070070041a0a4007000090700801c1a08c0070241c020070041a2300080241c020070041a060008148090700801c010680080241c02007005290680080241c020070041a034008000090700801c012780070241c020070041a3840080ec090700801c010680080241c0203101c010680082e0090700801c01068008
  | 9, 0, 3 => 0x241c02007004300680080241c02007004450680080241c020070041a0dc0080241c020070041a2340080d8090700801c01068008000090700801c010340070241c020070041a000628025490700801c010680080241c13c0801c010680080241c02007004910680080003b0241c020070041a70241c020070041a08c008
  | 10, 0, 0 => 0x90700801c01068007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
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
  | 0, 0 => 0xfff000000000fc07fc1ff80fbfffffffc0f001f000000000000000000000e0380000070f0c000003ffc00003ffffffc01c3c300000000000000fc39f80fff8f0dffff00000000000000003f000007fe000fc0fc0f003c007ce387031f07ce7fffffffc0000000000000000000
  | 0, 1 => 0xfff00000fffffff0000000000000003ffc000000003f01ff07fe03e00000000e0380000070f0c000003ffc00003fffffffffe0007fffc000000000fc39f800070f0c000003ffc00003ffffffc01c000000000fff00000fffffff000000000000000000003f007e03ffe0007fffc0
  | 0, 2 => 0x3fffffffc0f001f38e1c0c000000ffffffff03c007ce387031f07ce400000003f0e7e03ffe0007fffc00000000003c0000e387031f07c03ffffffff80e000001c3c3000000fc0fc0f003c007ce387031f07ce40000000380e000001c3c3000000
  | 0, 3 => 0xe380001f07c03f03f03c380071c001c000739cb1fc0fc0f00000070e380001f07cc400000003fff8003ffffff80000003f03f0f003e003e380fcff07c1b8e38e33380e71c801c3c3739cb5ffffffff03c007c0000000000003ffc003ffffffffc0fe00f801fc1
  | 0, 4 => 0xfffff80fffffffffff0000000003f007e03ffe0007fffc000000000fc01f800000000000003fffffffc7f1fffffe3c3cffffff03f03f0ffc3ff831c78fce0f831b8e38e3300000000000000000000ffffffff1fc7fffff8f0f3fffffff03f03c00f001f0000000701c31
  | 0, 5 => 0xe380000000000000f01ce00d00000000000000038e00007c1f00e38e38cce001c700070001ce72c4003ffffff007e00001fff80003f00000000e0380000070f0c000000000000000f000038e1c0c7c1f00ffffffff03fe07f0007ffe0000fc0000000380070038fc0007f9f80
  | 0, 6 => 0xfffff0000000ffffffffffffffffffc03ffffffff01ff07fe03e00000000000000000000000000000000000380e000001c3c3000000e38e38cc0000070e380001f07cc400000003800700001c000739c80fc0ffff003c007cff87ff1fffcfc003f00000000003801c007c0038
  | 0, 7 => 0xfff000000000ff87fc1fffcfb8038030380071c001c000739cb100000000e0380000070f0c000003fffffffc000000000000000000000000000fffffffffffffffffffff03f03c00f001f38e1c0c7c1f39e38e38cc1c383f2ff88f0c318dd400000003f007e03ffe0007fffc0
  | 0, 8 => 0xfc00000003c007ce387030000003ffff03c3fffffff8e1c0c7c1f39fc00000003c007c000000000000000000003ff00003fffc0c0000001c71c733e3c7c0d00770f3ce722b8e38e33000001c0000000701c311c7e38331fc638d0388f33ce0dd3f03f03c3ff07ff3fffc0c7ffff9
  | 0, 9 => 0xfffffffffc01f80fff8001ffff0000000003f007e000000000000000000000003c0000e387030000000003ffc0380e0003f1dff37fe03e0000000000000000000f00000003f03f03c380e000001c3c300000000000000e0380000000000000000000000000007ffc0000007fffff
  | 0, 10 => 0xfff000ff03fe07ffc0003fff8007f00000000f001f0000000000000000000000000000e380001f07c03ffc00003ffffffc000000000000000000ff000000003f803e007f07ffffffffffffffc00000000000000000000fffe000ffffffe000003fffffffc0000003f01ff07fe03e
  | 0, 11 => 0xfc01f80fff8001ffff0000000003f007e00000000000000fffffffffc3ff831c78fce0f83180000000380e000001c3c3000000e381c733e039c72ff8f0f2318d2800000003f0ffe0c71e3f383e0c6fc0fc0f0e3f807ce3f7f3df07ce4000000000000000000000000000
  | 0, 12 => 0xffffffff03fe07f0007ffe0000fc003ffc03f007e03fffff07ffffe000000000000000fc00001ff800000000003f007e03f000007fe000ffffffff03c0000e387030000000000000000000000000000000000ffffffff00000000000000000000003ffc000000003f01ff07fe03e
  | 0, 13 => 0xe38e38cc1fc638dff8f0f2318d28000000000000003f01ff0000000fc0e00c003c007c0000001c070c7f03f03c38fe01f38fdfcf7c1f3900000000e000000007000000000000000003f007e00000000000000fc00000003c007c00000000000000fc0fc3c0f07e0f8e1c0c03e0c6
  | 0, 14 => 0xfff00000fffffff007000000000000000003f0e7e03ffe3c37fffc000000000fc380000070f0c0000000000000380e700001c3c3000000fc0fc0f003c007cff87031fffce400000003f007e0001c000739c80fff000ff0001ffffc07fc0007f04003ffffffff80000000007fffff
  | 0, 15 => 0xfff0000000000000f01ce00d3f03f03c3f0ffe0c71e3f383e0c6fffffffffffe000ffffffe0000000fff003ff0ffe0f81fc03fc00f8e38e38cc0000000000000000000000000003f000003ffe0000000000000000000000000000f000000038e38e3307f1f1cbfe3c3cf39cb5
  | 1, 0 => 0xfff00fffffff03f803e007f0400000003f000003ffe0007c1f000000000003fff800007fffffff038038030000001c38e00007c1f3100000000e001c000070001ce720381f81f0c7018fc4702030f07c730000000003fe07f0007ffe0000fc000000007f1fffffe3c3cffffff
  | 1, 1 => 0xe0000000070000000003ffc000000000003ffffffffffffffffffff0001fff0000001ffffff8038030000001c0000000701c31000000000000000fc00001ff80000000000000000000003c000000000000000fc39f800070f0c000003fffffffffffffffffffffffffff
  | 1, 2 => 0xe38e38cce0380000070f0c000003ffc00003ffffffc01c3c300000000000000fc39f80fff8001ffff03ffffffff80e71c801c3c3000000fc0fc0f000000700000001c070c7fe3fe3f00f001f38e1c0c7c1f39ffffffffe039c720070f0dce72d7fffffffff0001ffffe00000003f
  | 1, 3 => 0xfffff80ffffffe00000071c71ccc7f18e37fe3c3c8c634a000fff00000000000000000000038e38030380e71c801c3c3701c311c7fffff1fc638dff8f0f3fffffff03f03c00f001f38e1c0c7c1f391c71c733e03838d0070f0c318d2bf03f03c00f001f38e1c0c7c1f39
  | 1, 4 => 0xe38e38ccfc39ff2fff8f0dffffd400000000000000000000000000000000000fffe000ffffffe000003f03f03c00f001f38e1c0c7c1f39fffffffffffe07fffffffe0000fc000000000ff8000001fff80000000000000fffe38dffffffe318d280000000380e000001c3c3738000
  | 1, 5 => 0xfc7fc7f31fc63fdff8f0f3f1fdec700700c00f000338e1c0c0c0308ffffffffe039fff0070f0dfffffffffffffc00001fc0000007fffff000000001fc638dff8f0f2318d28003ffc03fff8003ffffffffe03ee38e38cce0380700070f0dc070c7fffffffc0f001f38e1c0c7c1f39
  | 1, 6 => 0xfffe00000000000000038e00000380e71c801c3c300000003f00000fc3ff831c78fce0000038e38e333f0e7fc801c3c3739cb5ffffffff03c0000e387031f07c00000000000f001f38e1c0c7c1f39000e3800e0380000070f0dce00d00000000380e000001c3c3000000
  | 1, 7 => 0xffffffff0001c720000001ce72d7fffffffff0e7fcbffe3c37ffff5e00e00c000000700000001ce70c4000000007f18003fe3c3c800000fc0ffff003c007ce387031f07ce7fffffffc00001fc00000000003ffff00000fffffff0000000000003ffc00003fffffffffffff800000
  | 1, 8 => 0xe38fffcce039c72fc77fcdfff2ffffc000000000000000000000000fffe38cc03c007c0000001c070c400000003800000001c000000000e3800000e039c720070f0dce720000000003f000003ffe000000000000000000000000fc07fc0000003fffffffc00001c38e00007c1f31
  | 1, 9 => 0xffffffff03c1fffe387031fffffff03f03c000001f00000007c1f3900000000fffe00000000000000038e38e33380e7fc801c3c37ffff5ffffffff03fe07ffc07fffff80fc003ffc000000000001ff000003e000fff000000000fc07fc1ff80fb8e38e33380e71c801c3c3739cb5
  | 1, 10 => 0x1c71c7331fc638dff8f0f2318d2bfffffffff007fffffe0007fffffffffffffe001c700070001ce72c7f00000000f001f00000000000000000000000000000000000000003ffffffff80e71c801c3c3739cb5ffffffff03fffff0007fffffffff8e38e333ffff1cbfffffff39cb5
  | 1, 11 => 0xe00e00c0e0380700070f0dc070c4003ffc000000003fe1ff07fff3e03f03f0ffc3ff830078fce000318000000000000003fe00007fff00ffffffff0001ffffc07fc1fffffc003ffc0000000000000007fe03e03f0000ffc3ff831c78fce0f831b8e38030380e71c801c000739cb1
  | 1, 12 => 0xfc01f80fc00001ff80000000000380e700001c3c3739c801c01c0301fc600cff8f0f2300c238038e30000001c00003c0739c3500000000fc01f80fff8001ffff00003fffc00000003fe1ffc7fff3f000e380000000000000f01ce00d071c000cc7f18e340e200c800340
  | 1, 13 => 0xe38e38cc0000000000000000000071c71ccc7f18e37fe3c3c8c634a1c71c733fffe38dffffffe318d28000000000000003fe00007fff00fffe38ccfffffff0070f0dce72d78e00000380e71c8000000000000fc0fc7f303c007cff8f0f3f1fdeff1ff1fcc7f18e37fe3c3c8c634a
  | 1, 14 => 0xfffffffffffe07cffffffff07ce4000000000ff81fc001fff80003f00000000fffe380ffffffe318d000000000380e71c801c3c3739cb5fff00000fffffff0000000000000003ffc0380e0003f1dff37fe03e0000000000000000000f0000000001c01c0c7018e04702030806042
  | 1, 15 => 0xffffffff00000700000001c070c471c71ccc0000e340000000c634a00000000e0380000070f0c000003ffc00003ffffffc000000000000e3800000ffffc72ffffffe000003fffffffc7f18e37fe3c3c8c634afffffffffffffffe387031f07ce7ffc000000f001f0000000000000
  | 2, 0 => 0x1c71c7331fc638dff8f0f2318d2bfffffffc0f001f0000000701c3100000000fffffffffffffffffffc003ffffc0000003ffffffffffffff8ff8fce039c720070f0dce72d7ffc003ffffffffc01e00f8000c1000e3800e039c000070f0dce72d3fe3fe3f38fe71fb8fdfcf7f9fbd
  | 2, 1 => 0xfff00000fffffff03f803e000003f03fe3c00f001f38e1fcc7f9f3d1c71c7331fc638dff8f0f2318d280fc0003ff0ffe0c01e0038000c0000e380000000000000f01ce00d3f03f1fc00f001f3fe1c3c7c7f3b1c71c7331fc638dff8f0f2318d2801c01c0ff0ffe0c71e3f383e0c6
  | 2, 2 => 0x1c71c733000000000000000000038e38e333fff8003ffffff800000fffffffffc01f80000000000000000000003f007e03ffe000000000e38e38ccfc39ff20070f0dce72d7ffffffffffffffc01c3c3739cb500000000fc01f800070001ce72038e3fff3380e71c801c3c3739cb5
  | 2, 3 => 0xfffe0000070f0c000000003ffc000000003f01ff07fe03efffffffffc01fff0000001fffffc000000038fe00038fdfcf000000e00e00c0e039c700070f0dce72c400000003f0e0003ffe3c3000000ffffc0f003c007ce387031f07ce78ff8ff3f80e71c801c3c3739cb5
  | 2, 4 => 0xffffffff03c007ce387031f07ce4000000000f00003fe1ffc000000000fff00e0380000070f0c000003fffffffc0f001f38e1c0c7c1f390001c7331fc638dff8f0f2318d28003ffc000000003f01ff07fe03efffffffffffffff0000001ffffffffc000000007ffc000000000000
  | 2, 5 => 0xe38e38cce0380720070f0c0000d780380303fff81c3fffffff01c31ffffffffe039c720070f0dce72d40000000380e000001c3c3701c00000e3800fffe000fffffffce00d00000000380e000001c3c30000000000000003c0000e3870300000000fc0fc3c0007e0c00000003e0c6
  | 2, 6 => 0xfff000fffffffff000003e000007f03fffc00f001f38e1c0c7fff3ffffe38ffe039c720070f0dce72d400000003800000001c00000000000000000e0380000070f0c000003fff8e3ff80e7ffc01c3c3739ff51ff1ff3f1fc7f8fff8f0f23f8f3800000003f0ffe0071e3f383e0c0
  | 2, 7 => 0xfc0ffff000000700000f01ce70d7f03f03c0000000000000000000000000000fc01f800070000000003ffc0000380e71c801c3c3000000fff000fffffffff03f803e007f07ffc71ccfffffffffe3c3c8c634a1c7000001fc638d0000000000003ffffffff80e700001c3c3739c80
  | 2, 8 => 0x1c71c733ffc7f8dffff0f3ffff28000000007000e03fe20000c6340fff0000ffffffff007800e0003000000000000000000003c0000000e38e38cce0380000070f0dce00d000000003fff8003fffffffc1f001ff1ff3f1ffe38fff8fffe318d3871c71ccc7f18e37fe3c3c8c634a
  | 2, 9 => 0xe38e38cce039c720070f0dce72d4000000000007e000000007fffc0fffe38cce039c720070f0dce72d400000003ffffe03ffffff800000ffffffffe0380000070f0dce00d3fffffffc0ff81fc001fff80003ffc0fc0f0fffe07cffffffff07ce7fffffffc0007ffc0000007fffff
  | 2, 10 => 0xe3fe0000077ffe000003ffffffff80e71fc01c3c3739cbf007007031fc638dff8f0f2318d2b8e38e33380e7ffc01c3c37fffffffffffff03c007fe387031f07cfc000000000000003ffffffffffff000e3800e0380000070f0c000000003ffc000000003fffff07ffffe
  | 2, 11 => 0x3f03f0ffc3ff831c78fce0f83180000000380e000001c3c3000000000fffff0000000fc07fffff80fffffffffc0f001f3fe1c0c7fff39fff0000003c007c000000000000071c000007f18e37fe3c3c800000000fffff0000000fc07fc1ff80fbffc003fc0007ffc000000001fc1
  | 2, 12 => 0x3f03f0ffc3ff831c78fce0f831bfffffffc0ff81ff8e1ffffc1f3ffc0fc0f003c007c00070300000e40000000380e000001c3c3000000fff00000e039c720000000000003fffffffc00001fc00000000003ffff1c7331fc638dff8f0f2318d280038000380e000001c3c3700030
  | 2, 13 => 0xe380001f07c038e38e33380e71c801c3c3000000e38e38cce039c000070f0dce7203f03f03c380e01c001c3c3701c3100000000e0380000070f0c000003f03f03c38f071f38fdc0c7f9fb90380380cfc39f821c78f0c0f83138038e30380071c001c3c0739cb5
  | 2, 14 => 0xffffffffe039fff0070f0dffffffffffffff80e71c8000000000000ffffffff00000000000000000000003ffffc0000003f01ff07fffff1c7000331fc638dff8f0f2318d28000003fc00000000fe00f801fc11c71c7331fc7fffff8f0f3ffffffffc00003ffffffc0fe000001fc0
  | 2, 15 => 0xffffffff03c007cff87ff1fffcfc003ffc000000003801c007c0038e00e00c0e0380000070f0c0000038038030000001c00003c0701c31000000001fc6000ff8f0f2000003fffffffc0007ffc0000007fffffe00e38c0e0380700070f0dce70d7ffc003ffffffffc0fe00f801fc1
  | 3, 0 => 0xe038000fc77fcc000003fffffffc0ff81fc001fff80003f00000000fc00000fff8000000003fffffffc7f18ffffe3c3c8c637ffff1c7ff1fc7fffff8f0f231ff2c0fc0fc3c00f800c0003f3800006e38e38cce039c720070f0dce72d7ffffffff80e71c801c3c3739cb5
  | 3, 1 => 0xfffe38cce039fff0070f0dce72d7fffffffc7ff8ffffe3fff8c637fffffffffe3f9c7ee3f7f3dfe7ef4000000000000003f01ff000000000000000ffffc00fffffffce7203fffffffc7f18003fe3c3c800000fff000ccfffffff007000c0072078e3fff3380e71c801c3c37ffcbf
  | 3, 2 => 0xfffff0000000ffffffffffffc003f0003f007e03fffc007ffff8ff8ff8fce039c7e0070f0dfe7ef7fffffffff0e7fc801c3c3739cb51c01c0301fc038cff8f030318d238000000380e01c001c3c3000000e38e38cc00000700000f01ce70d400000003f007e03ffe0007fffc0
  | 3, 3 => 0xffffffff0001fff0000001fffffc00000003f0e000001c3c3000000fff00000fffffff00000000000038e38e33000071c8000000739cb5ffffffff03fe07f0007ffe0000fffffffffc0000000000000000000fffffffffc00000fff800000000000071ccc0000003fe3c3c8c634a
  | 3, 4 => 0xe38fffffe039c720070f0dce72d7f03f03c00f001f3fe1c0c7fff39fff000ff03fe07f000003e0000078e00000380e000001c3c300000000000000e039c000070f0c000003ffc003ffffffffc00000000000000000000e0380000070f0c000003f03ffffc0f001f38e1c0c7c1f39
  | 3, 5 => 0xffffffffffffffffc07fc1ff80f871c71ccc0f18037fe3c3c8c634a00000000fffe000fffffffff80000000000380e0000000000000000000000001fc6000ff8f0f2000003fffffffc00001c00003c0739c35fc7fc7f303c007ce387031f07ce78e3fffff80e71c801c3c37fffff
  | 3, 6 => 0xe38e38ccffffff2fffffffffffd78ff8ff3f80ff1cc01c3f3f39cb7ffffffffe039c72fc77fcdfff2fc003ffc0000000000003c073803400000000e039c000070f0dce720071fffccc7f18e37fe3ffcffe37e0001c7000000000fc070c031802bffc0000380e000001c3c3000000
  | 3, 7 => 0x3f0380cfc3ff830070f0c0e0213f1ff1fcc0f181f78e1c3cfc1f3b000fff000000000fc07fc1ff80f80000000000000000003c0000000ffffffff03fe07f0007ffe0000fff03ffffc0f001f38e1c0c7fffffffffffffe0380700070f0dc070c7ffff03fc0f001f38e1c0c7c1f39
  | 3, 8 => 0xe001c00e3f0001fe7e03ffc000000f001f38e1c0c0000000001c7001fc6000ff8f0f231802870071cc00f00033fe1c3c0c630a00000000fffff80fffffffffff0000000003f007e03ffe00000000000000000fffffff03f803e007f0780380303f007fc3ffe0007ffff1
  | 3, 9 => 0xe38e3800e039c720070f0dce00d38e38e3300000000000000000000000000000001fff0000001fffffc003ffffc0000000001fff80003fe3fe38cffc3fff30078f0fce73d4003ffc0380e000001c3c3738034ffffffffffffc72fffffffce72d78038030380001c001c000701c31
  | 3, 10 => 0xfff330000000ff8fff3ff8dfb8e38e30380e71c80003c0739c351c71c73303c600d00070f200002871fffccc7f18e37fe3c3c8c634afffffffffffffff0007ffe0000ffffc000000ff81fc00000000000000000000e0380000070f0c000003fffffffc7f1fffffe3c3cffffff
  | 3, 11 => 0x1fc6380ff8f0f2318d03fffffffc0007ffc0000007fffff00000000e0380000070f0c000003ffffffff8fff1fc01dffff39cbfe38e38cc00380720000f0c0000d47fc71cffffffe3ffffc3f8c63ca0000000000000000000000000003803fff0000001c3f01ff07ffc3f
  | 3, 12 => 0xe38e38ccfc39c72fff8f0dce72d400000003800700001c000739c80ffffffff0001fff0000001fffffc71c71ccfff1fe37fe3c3c8c634affffffffffc1ffcffff031ffffe78ff8ff3f80e7fcc01c3c373fcf7000fffff00000000000001fffffc71c71ccc7f18003fe3c3c800000
  | 3, 13 => 0xe38e38cce039c72fc70f0dfff2d7f0000003ff07ff3ffe0007fffc0e38fff00e039c72fc07fc1ff80fbf03f03c3ffffff3fffffffffff9fc0ffff00000000fc07fc1ff80fbffffe3f3fffffff8fdfcf7f9fbdfc0ffff0ffc1ffcffffff1fffffffe38e3338fe71f801c3c3739cb5
  | 3, 14 => 0xe38cc00000000070f0dce72d78e3fe33380e71cb81dfc37f9cbd000e3800e001c000070f01ce72d0000000000f00003fe1ffc000000ffffffff0000000e007001f000e000000003ffffffc000000000000fff00000ffffffffff800000000000000003f007e03ffe0007fffc0
  | 3, 15 => 0xe38e38cce001c000070001ce7200000000000000003f01ff07fe03e000fff0003c0000ff87ff1ff80f800000003fff8003ffffff80000000000000fc38000fff8f0c0000038e00033380e71c801c003001c81e38e38cce3f9c72e3f7f3dce72d7f03f03c3ff001f3fffc0c7c1f39
  | 4, 0 => 0xffffff00ffffffffffffc1fffff800000003f0f800071e3f3800000000fff00fc01f80fff8001ffff0000000003fff8003ffe00000000000000000fc01f8003f8000007f03fe3fe3f3ffe7ffbffffcf7ffffd000000000000000ffffffe000000003ffc03f007e03f01ff07fe03e
  | 4, 1 => 0xfc0fc0f0fffe000ffffffe000003ffc00003ffffffc01c000739c80000fff00fc00000fffffc1ff80fbfffffc000000003f01ff07fe03efffffffffffe0000000000000000000000038fe00038fdfcf000000ffffc0f0fffffffffff031ffffe40e00e03380e700801c3c3038084
  | 4, 2 => 0xfffff00000000000000000003ffff03c3ffffffffffffffc1f39fffe38ccffffffffffffffce72d78e38e333ffff1c801c3c3739cb500000000fc00000fff8001ff8003fffffffffffffffffe0007fffc0ff8ffffce3f9c7efff7ffdfffefff00003c00f001f00e000c001f01
  | 4, 3 => 0xfffe38ccffffffffff8f0dffffd7ffffff33ffffffff1dff37ffcbf00000000fffe00003f803e000003fff8e333ffffffc000000000000fc0fc0f003c007cff87ff1f07ce7f03fffc3fff81f3ffffffffff3ffff000ff000000000000000000038e38e00380e71c80003c0738034
  | 4, 4 => 0xfc00000fffffc00000038e3fff33ffff1cbfffffffffcbffff00000fc01f80fff8001ffff03f03f03c3f007e03ffe0007fffc0e38e38cce039c72000000000000000000003f007003ffe000739c80ffffffff0000000fc07fc00000000000000380e0003f1dff3000000
  | 4, 5 => 0xe38e38ccfc01f80fff8001ffff00003ffc000000003f01ff07fe03efff00000ffffffffc07fc0000003ffc00003fffffffffffffffffc0000fc000fffe000ffffffff000e3ffc00003ffffffff000007fe00000000000fffe0000070f0c0000038e38e33380e71cb8fc3c37f9fb5
  | 4, 6 => 0xe3800000fc39ff2fff8001ffff03ffffffff800700001c000739c80fc000000fffe07cffffffe000003fffffffc00000038e00007c1f0000000000fc01f801c780000f8300003ffc03ffffe03fffffffffffe00000000ffc1f80ffff031ffff00000000038007003f1c0007ffc80
  | 4, 7 => 0xe38e38cc00000000000f01ce00d00fc0fc3c0000000000000000000fffffffffffffffffffffe000000000000000000003ffe0007fffc0ff8ff8fcffffc7effffffffe7ef78e3fff300000003f01ff07fe03efffffffffffe000fffffffff80f800000003ffffe03ffe0007fffc0
  | 4, 8 => 0xffffffff0000000fc00001ff8003ffffffc3ffffffffe1ffc7fff3ffc0fff0003c007cfc07fc1ff80f800000003fff8003f01ff0000000fff00000fffe000ffffffe000000003ffc038007003f1dff07ffcbefffffffffc01f80fffffc1fffffbffc00003ffffffc000000000000
  | 4, 9 => 0xe38e38cce039c72fc77fcdce72d400000003f007e03fffff07fffc000000000ffc0000ffff0300000000038e003f007e03ffe3c07ffff4e38fffccfc39ff2fffffcdfffffffff8e003ffffffc0003c0738034000fff00fffe000fc07fc1ff80fbfffffffc00000000003c0738034
  | 4, 10 => 0xfc0000000007003f003e006000fff00fffe000ffffffe00000000000003f000003ffe0007c1f00fffffffffffff80fffffffffff03fffffc03ffffffc000000000000ffffff00ffffffffffffffff80fb8e00000380e71c801c000739c80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x249fff004892917fc27fc1ff80fbfffffffedfb5bf3cf7e6ffe5ff9924492aaf27c040b6fdfbe421047fff6daabfffffffffffffb5ad3fdb66dbffff7dfe8fffdfbfffff44926db401224a45ff089907fe02efc0fc0f027c84fce397135f07ce7fffffffe489480249322aca52c0
  | 0, 1 => 0xfffffffffffffffdb4ecebbdefbbffffffff6adec5ff9bffafff2fe82041088e07804024f1f1c421047ffedb557fffffffffe9907fffeedb6492aaff7dfe8fffdfbed6b447ffe49003fffffffffe99035ad2efff92400fffffff490244094a4b924892557f407ea3ffe0807fffc0
  | 0, 2 => 0xdb66dbff9225200924c8ab294b03fffffffedfb5bf3cf7e6ffe5ff9ffffffffb7ed6fcf3df9bff97fe76d892557fdf7fa3ffe1807fffc0db66dbffb7ed6e8f3df9bff97f47ffffffffc9f4902dbf7efdad6d1ff6fdbffb7ed6fcf3df9bff97fe76d9b6fffc9f4902dbf7efdad6d1
  | 0, 3 => 0x4802405025004a8e390001f07c03f4bf27d7c9279c2dbf4cd7bdef1fc0fc0f027484f8e395135f07cc649124aabfff8103ffffff9084114ad2765a25364abe390ccbf07c1b8e38e33381e71c893c7c7739cb5ffffffffb7ed6fcd34e8abb96fa36d8003feddb5ba00f600f801fc1
  | 0, 4 => 0xdb66dbfffffffe8fffffffffff45b6edb557f64feffffe9907fffee6dbb6d55fd93fbfdb4a441bdefb9b6edb554360fefd2408106f7bee03f03f0fd837b031c68eca0f831baeb9e77640848024922024a52c07dfbef771f87fbfdb0e0e3bdefbbf03f03c09f213f38e5c4d7c1f39
  | 0, 5 => 0x249f3c0048929176c23f41de80f924892556d405aa3cf60007e5fc0e38e38cce069c7024f1b1dce72c524924aabf407ea124166fa52911b6ddb6aaf27c852b6fdfbec610d7601b03c09f213a38e5c4d7c1f11b6ddb6aa02fe0570007dfe0000fd24892557d407aa3dfe0807fdfc0
  | 0, 6 => 0x6dbff0000000b6fdbbf6b5b47fffffc03ffffffff49ff07fe93e24992400489291748024409480badb76daabebfa55ffbffffb5a43febae79ddb5696f8f3d991df97fc504082113800708093c080739c80fc9ffff06fdadffffb7ff5fffcfc903f00000200053801c407c0038
  | 0, 7 => 0x6c9fff506d92dbfffb7fc1fffcfb8438231381271c093c4c5739cb1924492aafafe040feffffe421047ffffffff6adec5f693b3aef72ee000000006ddadff6db3754d6b4fff93f4beadfb13f3cf7e6ffc1f39aaac71991d783dadb09d1c318dd76d9b6ffffc97ea3fff2aaffffc0
  | 0, 8 => 0xfc0d80a027c84fce397134d034e7ffff93c3fffffffae5d5d7d3f3ffc09000027c84fc41020009024a249124aabffb0103fffeef90841155538e66e287c2524f62e3ce722b8e38e33281a51c0834647721cb138ee38335714a9a2729f23ce0dd3f4bf27d7ff27ff3fffccd7ffff9
  | 0, 9 => 0xffffffffff25fa8fffcaabffff0124800003f407ea1240000252900924492aab7ec040f3df9be401046db7ffeabebfa55ffbffffffe43f000492004010000b425f80420043f83f43e389e01029bd7cf58961192400000f27c040000040000000249124aaa48936fe49322aa5292e
  | 0, 10 => 0x924249aa4a6c940fc2023fff8007f03602809f213f38e5c4d340d39d806c0f027484e8e395135f07c47fff69283fffffffae5d5d352d3f249924ff48929174ada47e94dbbffffffffffffffff6d3b3aef7beeb6ddb6aafffe957ffffffed690ffffffffff6adec5ff9bffafff2fe
  | 0, 11 => 0xd926c9f5ff49fe8fffd335ffff45b6e49003f64fefd24091025292effffffffda37b039e6ceeb2fcb1a49124aab89f010093d7ef908411e388e333e079c72920c4a2a5299000000001204a40c30819001a006fe4fd2faf7fc4fcf7fffbff27ce64012028089201028a544d100411
  | 0, 12 => 0x2499240000da05700035540000fdb6fffd57f64fefffffff07ffffe000249004800900fc20201ff800124892557f407ea3fda0807ffbc0ffffffffb7ed240f3df9bf695b4649124aaa489000249322a800000ffffffffb26d240b2dd9bf695b46d27ffe81ab6a55ffadffd7fe43f
  | 0, 13 => 0xe38e38cc8da318d494284918c6289276d801224a45ff09ff035a03efc0f00c027c84fc6193115d074e7f83f43e39fe13f39fdfcf7c9f39924492aaf26c040b6fdbbe42104524892557f407ea36d20006f7bc0fc9924006fdadff490244094a4ba46d2b6949f26d0f8e5c4d1364d7
  | 0, 14 => 0xfff92400fffffff6df2640d6b4bb2c996777f5e7fa3ffe7c77fffd1924492aaff7c040fffdfbe4210476d924aabc9f7982dbf7efb18c11fc0fc9f06fc8dfcffb7335fffce524892557f407ea3ffe0807fffc04924925548936a8fc27fc0426f4249092557fff81012409104a52c0
  | 0, 15 => 0x249fff004892917fc27fc1ff80fbf03f03c1284a40e38919849b206ffffffffffff240fffffff6b5b449dbf003e4294853813c42fc00f8fbeefbff9225200924c8ab294b0000000003f400003ffe080108400924492aaf27c040b6fdfbe421045c72aa9987e1f0cb6c3838e318a4
  | 1, 0 => 0x249fff0025484e8919489529340524892557f405aa3ffe0807edfc0db66dbff02fffe80007dffbdef47a039034095213e38e44457c1f3149224955f001e20b6f8201ef7b0381f81f0ce139dc4e26475f07c734922495590db257924b555294bfc00000000360b6fd24081025292e
  | 1, 1 => 0xf000000b6f8200421003ffe49002489480092c4c51084116dbb6d550001fbf0000001bdefbb8038030081211c0824445701c3149224955d801b00fe68201ffcb009276d801224a45ff09ff035a03ecb241088fd79fe86df1f1cd6b44492649001b76b7fdb6cdd535ad3f
  | 1, 2 => 0xe38e38cce07904024f1f1d4a5247fff4d223ffffffdb7cfd735ad3fcb224955fd79fe8fff8601ffff03ffffffffc9f79cadbf7effbdef5fc0fc0f02248470a295135e078c7fe3fe3f29fa53f38f5e4f7e1fb9fffffffff27de72b6fdfbfef7bd492649003f40005fffe08010842e
  | 1, 3 => 0xdb6492aafffffe8ffffffed6b44471c71ccc7e18e376c38388c634a249fff00000000090048812900038e38c32381e71c893c7c7719c351c73cf771f8638ddb0e0e339cf2bf83f43e29fa13f38f5e4f7c1f398e355599e0783cd24f1f1c739d6ff27f93c1bf6b7ffae5d5d7d3f3f
  | 1, 4 => 0xebae79ddfd79ffafff9f1dffffd52489255640048024920004a52c0db66dbffffff240fffffff6b5b47f4bf27d6df25bf3cf7c4d7e5ff9b6ddb6aafffe057ffffffe4210fe49124aa80bf8100001f7f800011924492aafffe1cdffffffe52946e0818622381e210093c7c7738411
  | 1, 5 => 0xfc7fc7f33fce7fdfb9f1f7f1fdec700700c01e002330c18080c0308efbf7ddde079fff24f1f1dfffffc926db554000005c0000004a52ee000000000d8218d490204010842adb7ffeabfffa55fffffffffe43fe38e38cce07947024f1f1dca72c7fffffffffffffffef7f7fff7fff
  | 1, 6 => 0x92400000fffe04049024400000038e30c22381e71c893c7c7318c3503f0360ad837b031c68eca06801baeb8e333f5e7fe9b7c7c777bdb5ffffffffb7ed6e8f3df9bff97f440000000097213f1864c45340d39a28e3888e07885224f1f1dce10d400000001816010092c5c5108411
  | 1, 7 => 0x6dbb6d550001e320000001ad6b93fffffffffdf7febfff7effffff5e00e08c06048c7024b1315ce70c4410208887e180036c3838800000fc9ffff027c84fcf3979b5f97ce492649000000005c00000000002efffdb6aafffffffdb4ecea94a4bbfff6daabfffffffffffffb5ad3f
  | 1, 8 => 0xe79fffcce8fbd77fcf7fddfff2ffffe490024894800000000000000ffff3cccb7ed6fc61d391dd876e400000003800000093c080108400e38e38cce079c7224f1f1dce72d524892557f404803ffe0805ad6c0000492004892000fc27fc0420043fffffffeddb5be3cf766ffe5ff1
  | 1, 9 => 0xfdbfedf527c9fffe397135fdfffdb02d014000012f00000006c1b28924492aafffe040db4ecea000003aeb9e77781e7fe893c7c77ffff5b6dfffaa4afe957fc27fffff80fc9276d800024805c001f7000003eb6dfffaadab6917fe6ffebff80fbcf3aebbbc9f71cadbf7eff39cb5
  | 1, 10 => 0x9e75d7bb9fa638ddb4e8ea318d29b6edb557f407effffe0807fffeefffffffff26de70b6fdbbfef7bc7f03402009f213f1864c45340d398004008020480402091114401047df7efbbb89f71c893d7eff39cb5ffffffff02fffff0007dffbdefffcf3aebbbffff1cbfffffff39cb5
  | 1, 11 => 0xe20e10c8e07847024f1f1dc270c5b6fffd57f64fefffffff07ffffe03f0360f90372030048cca00031920092541b4036a3fec0807fff006dbfff554893fbffc27fc1ffeff8926db400000245c0000006f602e0360000fd837b030c6864a06831b8e38a31381e71c893c5c5739cb5
  | 1, 12 => 0x49224900fd01fa8fd20201ffa4030c18633381e718093c7c7739c911c41c2321f8608cdb0e0e2300c238238e30181631c892c7c5739c35c92649d5fd49fe8fff9315ffff44001b6fc00000002dad6ed5ad611208e380040108122421f01ce00d0618000cc5c10a200c2008800340
  | 1, 13 => 0xe38e38cc8021000004080908420061830ccc5c10a224c30288843409e75d7bbfffe3cdffffffe739d6d24892557f407ea3ffe0807fffc0ffff3cccfffffff6df3f5ddef6ff8e20800381e71c8000100210824fc0fc3f327c84fcf39f1b7f17de7f1ff1fcc7e18e376c3838cc734a
  | 1, 14 => 0xffffffffffff6fcffffffffb7fe400000000036815c000d5500003f9a64d3bbfffe3c8ffffffe739d440000000181631c892c5c5318c35fffb6d55fffffffdb4a441bdefba9a7ffe23a3ea55ff3dff77fe43f0004100040100002421f0042004001c01c0c6018c04602030806042
  | 1, 15 => 0xffffffffb26d670b2dd9bfe97bc430c514440000e340000000c634a82049288e078040b4f5f9c421047fff49203ffffffda64d55352d3ff3ccb2aaffffc72ffffffec630d7fffffffe7e9ce376d3a3ace73caffffffffffffffffbdfdfffdffffffe49002dfb5bf1040800240928
  | 2, 0 => 0x3cf9e7335f96b9fdb0e4e2b58dbbfffffffedfb5bf3cf7e6ffe5ff90000000025484e825b131442344400092554000000092c4c55ad6d1ff8ff8fce279c72a6f5f3dee7ad64d8002be49b490001200f8000c1e38e38cce079c7224f1f1dce72d7fe3fe3f39fe73fb9fdfcf7f9fbd
  | 2, 1 => 0xdb6000aab76d6e803d803e003407f23fe3c19f633fb9edfcd7f9f3d0c3145110d8238d4902040318d280d80003e40948000120028000c0a08e3880605885224b1f15ce10d7f07f1fc0bf297f7ee5c7d7c7f3b145186220f8618d49060e210842801c01c0d605ac0c70a1b081e046
  | 2, 2 => 0x1c71c7331204200920c0a2210903cf3aebbbfffc103ffffffd29491ffffffffff25fa8db4c8abbdef0124800003f407ea3ffe08035ad00ebae79ddfd79ffafff9f1dffffd7fffffffffffffffffffffffffff49220844fd01fa86df0201def6039e7fff3381e71cad3d7e77bdcb5
  | 2, 3 => 0x924492aafffe040ffffffe421046927ffe01a36a55ff2dff57fe43f6dbb6d55fd01fbf4900001bdefba49124aabdff0103dfffef908411e30e18cce079c7024f1f1dce72c649124aabfdf0103fff7ef908411ffffe4f0b7ed6fce397135f07ce78ff8ff3fc1f79c8d3e7e7f3dcf5
  | 2, 4 => 0xfdbfedf527c96fce397135f97fe649124aabfff8103ffffff908411a69fff88e078040b4f5f9d6b1047fb7fdbe89fb13f38e5e6ffc1f390000c3330d8218ddb0e0e2318d29b6fffd57624ec5ff9bff07ff2fefffb6d55fffffff4902441bdefb9b6e490000007efc00000025292e
  | 2, 5 => 0xa28c3088e07805224f1f1c4210d7c93a4babfff91c3fffffff09c31fffffffffafff77feffffffffbff0818432381e118093c7c7709c11b2cebaaafffe852fffffffce10d649104223c9f010093c7c7108411900480a027c8040e39713440104406c0b4140006c0c0000000360c6
  | 2, 6 => 0xfff924aafffffff490247e94a4bff27fb7c09f237ff8e5c4d7f7f3ffbee38fff27de7226f9f3fce7bd600100203812010093c4c5108411920490a8e278040a6f5f3c421047aeb8e37781e7be893c7c7739ff51df1ef371f87b8fdb0e0e23d8f380d806c3f60dec0071a3b283e0c0
  | 2, 7 => 0xfc9ffff06258c72b6b5fb5ef78d7f03f03c0080000208100848120049200000fd01fa86df0200d6b403fff6daabc9f79cadbf7efb18c35924000aa276c4e8019003e003407ffe79ccffffffff6c3938ad6b6e1c7104001f8638d490204010842bffffffffc9f7982dbf7effbded1
  | 2, 8 => 0x5d73cf77ff87fadfffe2e3ffff28208104447400e236c20000c6340fff9240ffffffff494a44a94a7ba00104201816010092c7c5108411e38e38cce07985224f1f1dce52d7691b4bebfff93a3fffffffc9f111ef1f73b1fb638fdb0ecea318d3975cf3dde7e1ce376d3838ce73ca
  | 2, 9 => 0xebae79ddf079e72b6f9f1def7bd5248925540007ea00000006f7bc0ffff3cccf27de7224f1f1dce72d76d9b6ffffffffa3ffffffffffd1fffffffff27da52b6fdfbfef5bd6db76daaa4bf815e493f7f80003ffe4fd2fafffe4fcffffffff27ce5248925540005aa00000004a5bc0
  | 2, 10 => 0x924492aae2fe04024f7ffe4210479e7cf33381e71dc93c7c7739cbf007007031d8638d590a0c211852b8e38e33381e77fc93c7c777bdbffc9fe4f027c84ffe397135f07cfc00000000000000092c4c5108411a28e3888e07804024f1f1d4a1044001b6d540000002dbf6e05ad6d0
  | 2, 11 => 0x1b02d054813b030c206400f831b0c18633381e410093c7c7529491249fffaa4892917fc27fffff80ffffffffffffb7ff3fffeeffffff9fff92400fffffff490244094a4b871c618887e18e376c383884210a249fffff4892917fe6ffebffcbf9248001540005aa0000000001bc0
  | 2, 12 => 0x2d0360a48369030c20eca06801bfb7fdbe89ff93ff8e5f7ffc1f3fb40d80a002c805400071340000e608104223c1e0102dbe7c7108411fff92400f27de720000400842093fffffffe489485e49322aca52eefff9e7339fa738ddb0e0e2318d2a8838422381e014093c7c7708431
  | 2, 13 => 0xc80640d025484e8e391115f07c478e38e33381e71c893c7c7739cb5e38e38cce079c6024f1f1dce7247f93f4bebc9f11c2dbf7eff89e31a28c3088e07885224f1f1cc610d7f43f23d39f273f39fdccd7f9fb903a0390dd831b021c68e080f83138638e31381671c893c7c5739cb5
  | 2, 14 => 0xfffffffff27dfffb6fdfbfffffffffffffffc9f79ca49332aeb5ae46dbb6d5500012000000001294b00927ffd55224a45ff09ff07ff2fe186000331f8638d4b0a062108d28000003fc00000000b600f8016c11c71c7331f86fbfdb0e0e2b5adbb6d800156ddb5ba00f6000001fc0
  | 2, 15 => 0xfffffffffffffffffffffffffffc927ffc000200053c01e607e4038e20e10c8e07804024f1f1d4250478038430181611c092c7c5709c31924492aa9fa6000db4e8ea000001b6edb5564007efe4920006f7beee28e38c8e078c7224f1f1dce70d5248001549525ba0064005001fc1
  | 3, 0 => 0x924492aafafe040feffffe42104649124aa809b010000166f800011924492aaff24000fffcaaa421000f3e79ccc7e18e7f6c38388c636e5d71c7771f877addb0e0e231ef280b40d82800d800c000332800006e79f3ccce8fbd776cf3f5ddef2ffbefdf77781e79c893c7c77bdef5
  | 3, 1 => 0xefbf3ccce079fff24f1f1ddef6fefbf7deec7ff8f7f6c3f7f8c637ffffffffff7fdefef7fffbfff7ff649124aab6ad8003f9bffa908010d3469aeeffffc60fffffffce7247fffffffe7e9c8036d3a3aca52c0db6000ccb76d6e801d001c0076079e7df73381e75dc93c7c77ffcbf
  | 3, 2 => 0x492aa000000024b5bbe421045b4bf2557f607ef3fffcc07ffff8ef8f78dce079cfe24f1f1dfe7ef7fffffffffdf7febfff7effffff51c21c1311f8038cdb0e020318d238830422381e11c093c7c7308c31e38e38cce079c7224f1f1dce72d72c996777f487ea3ffe2827fffc0
  | 3, 3 => 0x249924000000dbf000000094a4ba08104223f5e0101b7c7c7108411fffd3488fffffff4942c4894a4b98628a11000070c80000006318a4ffffffff92ff257924fdff294bfedb76daa8089000000122a800000ffffffffff25200fffcaab6b5b0000030ccc0000002483028884240
  | 3, 4 => 0xe38efbffe079c72b6fdfbfef7bd7f4bf27d7ff27ff3fffccd7ffff9924000aa026c040000003e0000078e30c22381e410093c7c7108411c3041088e079c6024f1f1cc63047ffe493ffffffffd2d291aa53beecb2659ddf079240b6f9f1d6b5b47f03f6ffc9f213f3cf7e6ffe5ff9
  | 3, 5 => 0xfffffffffffffffff6ffebffeff851471ccc0a1801648383888424a9246dbaafffe940fffffffff90460800000381e0100000100000000000000000d820004902040000003ffffffffc9f79cadbf7effbdef5fc7fc7f337cc6fcf39f1b7f17de78e39e77781e71c893c7c77bdef5
  | 3, 6 => 0xfbeefbffffffffafffffffffffd78f78fb3b81ff1cc93c7f7f39cb7fffffffffafff77feffffffffbfc927ffc01004204ad097e07bc034db66dbfff27de60b6fdfbfef7b44f3fffccd7e5ae7ffcbff8ffe37e0411c7000882105d8060c031802bfff4d223c9f490093c7c7108411
  | 3, 7 => 0x3f03c0cd837b030c60e480e821bf17f1bc89f393f78e5c7dfc1f3ba69fff88c8b2917fc67fc9ff80f89274d001224a45db08fd035a03eb6ddb6aa4afe9574807dfe9480fff03f27d49f213f38e5c4d7e5ff9fffffffff27d670b6fdfbfeb7bc7fdbf03fedfb5bf38f7c4ffc1ff9
  | 3, 8 => 0x49024854e501ca8e7f0201fe7e03fff6daaadfb5bf3cf7e6fb40d391451c7221f86105db0e0e231802870471cc03e086376c18380c630a000000006ddade86db3754d6b44524892557f407ea3ffe0807fffc00000000025484e80190014003407a4b92757f527fe3ffe4c57ffff1
  | 3, 9 => 0xe38e3888e079c7224f1f1dce30d7cf3aebba489400249322ac21080000000000000dbf000000094a4b800124aa8000000000166f800011e3ee38cff07de7224f9f1fce73d6db7ffeabc9f214adbf7effbc435ffffffffffffe72fffffffef7bd78038030381211c093c4c5709c31
  | 3, 10 => 0x249fff334892917fe2ffe3ff89fb8e38e30381e71c892c7c5739c3514518622028600500060e2000028f3fffccc7e18e376c3a38ce634afffdb6aafffffff4907dfe94a4fedb6490000bf815c00091000002ea69d3488e8fa9576cf3f5cd690fffffffffe7e9feff6d3a3aef7bee
  | 3, 11 => 0x1860c3331f86388db0e0e2318d01b6edb555224fefd2009106f7bee82041088e8fa0406cf3f5c421047df7efbbb8bff1dc93dffff39cbfa28c308800780520001d1c0000d47dc71cfe7e9ce376d383a8c63ca8204108880200000040808000003927fff01a36b5dff2dff57ffc3f
  | 3, 12 => 0xe38e38ccfd79c72fff9f1dce72d704182313812718093c4c5739c91ffffffff9225fbf924c8abbdefb975c71ccffe1feb76c3838ad6b4affffffffffedffcffffbbfffffe78ef8f73781e7dcc93c7c773fcf70002495500000000000001294b0071c71ccc7e188036c3838884240
  | 3, 13 => 0xe38e79cce879d72fcf1f1dfff2d7f4ad2557ff27ff3ffe8807fffe8e79fff00e8fbd77fc27fc1ffa0fbfdbf6fffffffff3fffffffffff9fc9ffff04a92917fe27fe1ffc8fbfffff3f3fffffffbfdfdf7fbfbffdbffff5ffdbfffffffff5fffffffe3ce3339fe73f997cfc7779dbd
  | 3, 14 => 0x618cc000000024f1b1d4a52479e3fe33383e71db93dfc77f9cbd618e3844e011c3224f1f01ce72d240124a81bf68103fedffd108411ffffffff92a5214f24f9abf94be000000001b76b7fd24091025292efff92400ffffffffffa640d6b4b800000001b4036a1b6c08035ad00
  | 3, 15 => 0xe38e38cce021c2024f0a09ce720000000001224a45db08dd035a03eb49fffa06fda957ffb7ff5ff90fc00000001b768101b6cdd510841182041088fd78040fff9f1c4210470c00033281a5180034007001c81f38eb8ece7f9c72e7f7f3dce72d7f03f03c3ff213f3fffccd7c9f39
  | 4, 0 => 0xffffff55ffffffffffffc1fffff80900482b60d800071a3b28080006dbfff55fd01fa8fffca81ffff0249000003fff8103ffe99010840049200055b5016a803d8000007f03febfe7f7ffe7ffbffffcf7ffffd000492aa0000000b6fdbbe421045b6fffc03f64fefff49ff07fe93e
  | 4, 1 => 0xfe4fd2fafffe040fffffff625847ffecb113ffffffdb7c99077bdae249fff00fd92917fffffc1ff90fbfffffc036adec5ff09ff07fe03effffffffffff240db4eceb294b02481242a39fe01039fdfcf108411ffffedf5fffffffffff775fffffc0e00e03300c6008118382038084
  | 4, 2 => 0x6dbff0000000924c8ab294b03ffffdbebffffffffffffffdbf3fffffbeeeffffffffffffffdef6ffcf38e333ffff1c9b7cfd7739cb500024900fd00900fff8201ff9003ffffffffffffffffffbbaffffeeff9ffffceffbdfffff7ffdfffeff600003c09d213a00e400d001f01
  | 4, 3 => 0xffff7dddffffffffffbf5dffffffffffff33ffffffff7dff77ffdbf924000aab76c04003d803e001007fffcf333ffffffd250b126739aefc0fd2f06fda4fcffb7ff5f27ce7fb7fffebfffb7ffffffffffff3fdb6000ff9225200024802a004b038e38e00381e71c89087c0738834
  | 4, 4 => 0x49200fd92000fffffc0421043df7fffbbffff5dffffffffffcbffffb6d55ff25fa8fff8201ffff03f4bf27d7fc07ea3fff0887fffc0e38e38cce079c720040c098c629104082113f407083ffe080739c80ffffffffdab7200fe6ffeb6b4b4208124a23a3e8103f3dff7108411
  | 4, 5 => 0xebae79ddfd21fa8fff8a09ffff00001b6c000000002d096e05ac010fffdb600ffffffffd27fc0d6a4fbfffffffffffffffffffffffffffb64fd2aafffe054ffffffff210e7ffedb403ffffffff489907fe92e92441088fffe0406df3f5c421047ae39e37395e73eb9fc7c77f9fb5
  | 4, 6 => 0xebaa6955fd79ffafff8601ffff93ffffffffc897882dbf2aafbdec0fe4d92aafffe4fcffffffed234e7fffffffedc95aa3cf722afe5fc001200905d801b001c682000f8303fffffffffffffffffffffffffffd926c9f5ffc9fe8ffff335ffff4504092513a007483f3c0807ffc80
  | 4, 7 => 0xe38e38ccc0318122461f09ce42d00fc0fc3e40948004122228240c0fffffffffffffffffffffffffffc000925540000002dbe0805ad6c0ffcffafeffffcfeffffffffe7ef79e7fff3322ce45ff19ff27ff0beffffffffffffb57fffffffffdbff6d892557fffffa3ffe9907fffc0
  | 4, 8 => 0xffffffffda25b00fe6caabffcb03ffffffc3ffffffffedffd7fff3ffc9fff006fdadfffd27fc1ffa4fa49124803fff8103f49ff0108010fffdb6aaffff240ffffffe421045967ffd13a24f4dff3dff07ffcbeffffffffffb7fbffffffebfffffb6d800002ddb5ba0040000000900
  | 4, 9 => 0xe38ebacce8fbc72fcf7fddce72d5249b6d57f64fea3fffff07fffd0900480a0ffc8040ffff334421045a6b9e557f447eebffe7c07ffff4efbfffddfdfbffffffffddfffffffffcf003ffffffdb48fd077a93eb6dfff00fffe957fd27fc1ff80fbffffffff48d684ad9b7eafbd2f4
  | 4, 10 => 0x240fc01204a40c7083b003e006b6dfffaafffe040fffffff6b104520090143f4012a3ffe0807c9f00fffffffffffffe8fffffffffff47fffffc03fffffff641b306f692effffffaaffffffffffffffffb4ff8e28a11381e71c893c180739ca4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 110 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 110 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 599 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 599 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 599 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 599 then wireAt i else 0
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
  | 6 => 25
  | 7 => 406
  | 8 => 336
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf9b2f612e7cdfe7fe76ba65de4f86da1d7a28ffbd37b31adccbfe827c7d97b4ac1b275fdbe67bfb38fcaaf548d81ec268b5cdbec88f1c8eb8472edc66861185365dbb6055850fe92361c6d6d2fb8a0be1661d0d6162ffba3154a8919119b2d2e0a4e036c
  | 7, 0 => 0x276fbca326bde4b6265d765726041914256d331d2564635c23f4142323283cb820c844d41f545e271e107f421c71e4881bf684ce1bcad3701b37b0251a523d9b19a372361931313f17bbf6e51720c06616db87d516aed34e1683187b15ff762c158a5a4a14a4e7c013b0aa6913a9910b132f3bae12b0971f12a98643124f981e11bc74d310b9f68f103c9300101329a20f6354fd0eda3acc0e657e930dac57240d69f8b30cd142340c51f0e90c0f1ef80bb50b650b1c7341098bc15f0975d7d209380fd407de760e07c4f17b079798d60703f3cf0653c13a05adbcb60587632c0562d82e047e33be046c56c704311bd203afe77802dd727602cd2a110285c8da
  | 7, 1 => 0x508cb81250833f634fbbe0534f9ad1f84f794c924e8b8b504cc975b84c30b8a94c0a60d849d14abc4969bd20494dc8ea491384b7477a0f9a4763d51246a7880d45d30e8d45553f8843c02be14345d1d1426a4032413e9ec74128b85840adb8bf40383abf3f4cc78b3dab0aa53c5a87423c3132a73bc32dcc3acbca7e399419c33946386538b4604b363db51235748c883550415f341521d833acb2ed32f7a62632dee43231554b2230f8a76830e893b330e2f8b830be633530166e862f4d873b2dc2dfc42d0125432ce16d0d2cdd6e902c8ff57a2ba14e5f2b6264c42acf5be02a9d29d62a97ccdf2a1f190429ffda8d29689b07295b6156287c78b027b71d74
  | 7, 2 => 0x7ee6df907e36f1407d6d98b07d0d2faf7c35fc2579fe75a079d4591d796f777578bfda4378273e6277e914aa770b5dba7708dc6a75d4d12c75ab53c2744b2fc670833a4e706079156e1219f96dc9ac696bfb4b7e6bdbbe3f6aa66de968825ff86770f194674e07506706b16a66411bde65b6472164f9180e642b931f640b0b2163e67dd563e0daa363794d076368653462fb681962d50a1d6200f11860a14ba56008f1465f7348d25f2c42f95e0d79de5d8b50955d81b6995d2251fb5c539b3d5be1c1aa5bc3d2cd5b72c7095aa9b1995a659f5159df749a58e63e395886daca586024035843081a560b7c055560122954ab2a7e5476faa353ba1c8251b27c0b
  | 7, 3 => 0xa5b5c75aa5475634a4e4364da48c7509a454e127a2b7fc6fa2a2bdaba257c8cfa20951b7a0d8e4b1a090027ba00816c69f9ed0dc9ef1b5419d3b690a9cc9803f9a9a9c9d9a018e7999f074099989058798df513a9757991a9751a6df96d51fb795ff349395100f30949f996d9127c9dc90b7a4a59064906e8f0439188eadb4b58da333cb8d4717c78c5bedf68b96d4848b313f378b00c48f8ab73a938ab5742a890870db887a3a6287f5ddf0879cb8be8698f6258676cf71862eae2a861c2e0f852758b68494356b846c584a840328a083d55b4e83cb0ce1837e504a82e8211482e59a5782649a2081ae02be81a4018580b06233809ab38380761e007fd73f5e
  | 7, 4 => 0xd165bd89d10ec562d06336b0cfa4cb5dcd88a925cd745317cd3d5fe9cd12eb77cce12fcccc57ed5fcc2a122ccb10e67ecaaacbaaca3cff01c952a32ec6ba2a7fc671ebdfc647bb61c55a2a10c55a2346c5321e52c5032ca6c3376a2fc30144a4c2ad4645c244f79fc219e298c11e067bbf70614ebf55d6cbbe5ac951be31eb63bd816734bd673ccdbace1b3bba389469b96e7122b73af671b710088cb6b87180b5c738d6b5422f97b4c678f3b398956eb34f9867b2ad6f77b2a49e13b12b8a76b0e010e0b0c05a58b0040d53aec4d780ae5f719fad269335ac65e7a8ac013418abd70eb2a8d2b317a8cdcb30a83e9595a839ef4ba7f529a7a6b6a45ca610798b
  | 7, 5 => 0xf78595cbf72cb833f6560fcef5e99d22f5cfbdb3f5aa601df53ae9b1f494a606f30e905af2426102f0f93e04f06e3af4eee682d4ee4424d3edc8dd90ed71f378ed279227eb81f638eab87239e9003228e83190e8e825346ae7d97a98e772088ce668c321e618b202e5cf861ae519b546e48d0c5be3f062c0e35afae6e2e37376e2e25028e08e32fbe02ea024e01c9ac7dfc005fcdf7e4a35dedfcd84debbf3e3debad3e1de98d7abdc16dd87db17a115dae8fa02da1fa263d9540efed9371d77d90dbaecd86bf391d7d4ee3dd7c3d7a0d70629ebd6724d8dd64c5e49d5f04245d43ee6d4d411b917d3e17c61d39c51fed33149ccd28a48fcd1f036bad1b7081d
  | 7, 6 => 0xff27f417febaaa94fde20363fdce2f63fdc0814afc792c06fbea10dbfb7b65c8fb303ff5faa106b5faa06856f9ff19d6f9deadd5f9b12052f90d54b9f905cab7f8f7ed2af88a6de2f8718d19f860be5ef85763bff85107b4
  | 8, 0 => 0x264ef7d724ebbc022337f35b22a83ace227957f7223364cd2197367120e98c7920e76f1520d53b2f2073dbac1f6c42e51f1de2f31dedaf2f1d6cc1251b5837d81b3c369e1b23c1681aea0a4d1a8a871e19d93785179e92531795e897166637bb165c071915dc6f6415c9f8f41526407d145fd9fd143b447a13753dcd12afea601203cd3d11f56dd81134d98b113370610fccaf800f3fa5900ebc67fb0e0815b50dd52f760d82bce40c0d30c80bfe0a8309d68ccf09b19a3509362f25090539cd089092cb0833f08107db97c8074f616d05dedabf0542e9eb04d926380449746d03b7b6530335e21d02aad2c502364b0c0207384501203cb5011ae94c00e490f2
  | 8, 1 => 0x610435b35ffebdc45f42f66a5dfdfb1f5cd9d49657071c3856f6dacc56cab36256bc14ea5628883b55ca6f1f54faa4b653f686ff5259d3f65169f3c24d654bd94b68370a493fdda948729a87485d335648262bfc47e83f48479eb2bf479b573f475dbbe84732c7a146710d20455186bb4518904744fac7644464ac9d43007ac441ee016441a5e6104127055140fbaa513ff68f7c3f2081f13e95daab3e8e344a3d5b38783d4653de3cecc7523b7a38d33ab903833a93fdb63a5d6d8d378e462f3674907334f24128343d60ba340a2dc331caa44b30ef0df92f2a78582eaf12402de250752d4e2c012b6edaf12b61d0852b1fd48529cf964b294fefd22946da27
  | 8, 2 => 0x92e93b1e924c0e4492271bc39222e7709073265d904481bd8fd5b8278ed83cbc8dbb17a38d7050208ca08ee28a4c21108a31c0758a1e349e8836d176878bfb778584a56f85096e7583f51b858335bccb805cdfa17fd0a08c7f4e6f717f07cb617d7af2fe7cd1c3137c493b477bf5a68f7b9511f57a915ed17a73dcc578bbf1df78684b4e76f5200b769239d87656ba3b75835276757c98e97546e97a74b531aa74a06e047432ac4a73f5bfea71ed8a39709f29e06ffb47d66fe334a96fdeeb236ecbe70b6db13d6a6a43e06669dfb6346992b6f76990f2506905f1de687be4eb686b79bd67fd978d65b7cff0652ae40364fe0ced62c0d36d61ea5a3f619d587e
  | 8, 3 => 0xc665ab70c5d12534c56e85b2c51ebd74c3c94e1ec2f82f95c28895cfc24ca125c23db30dc2054b3fc1905420c1162fb5bffa6377bf932072bf043721bcfc50b1bca76cc7bc493651bb3c7291b8d96746b87c35b6b873dd03b6c6f64cb5f3d32ab4005fd8b3a73663b2f317fab270e6dfb1b9b89cb1835a13aedf1bd4aec60e88ae13f666ac905a35ab74272caa8f5ebaaa179779a87d0737a787170ba7451c10a4219285a390573ea2856c099f665d639ea809f79e7fde839e6b37349e2ebeaa9d88b8ae9d74f3089c2db8489b2729919a6fb15599e605dd99a889eb99563c299953801d988a940b973ed5bb971576b396207c3895cf9faa95a5e40293ed392e
  | 8, 4 => 0xf0cb414af0ca0198efced22eef8f5aa1ee43f5cfed407379ec49cb77eb937f53ea6b2033e9d0a27fe9b49d18e9ac4e8ae92179cde6c9add1e6b6c017e682d354e548998ee3e7eb29e37423f2dfdc66f4df995cf2df3041e7dec9a6b6de2301cddde4342cdd4e61d9db9620ccdb1011a3da67937ed9ce1a0cd85ec19bd7202886d58cc4afd5785759d56e1b5dd5615f69d4950c5cd3803890d3360f72d2ef3c3dd2e7ae7fd2cc32a8d220727dd1300d07d12c9509d0a04b2ccee4c0d7ce88a557cdfdc547cd087d4bccaea0ebcbf8a2e1cb82b72ccb4cccc0caea6e3dcad798a1cacc134fcaada87dc9a9074bc93813c2c92832a7c88e04d1c7b2b977c74fc98c
  | 8, 5 => 0xff4ee851ff1600c5fbb07c3ffad91c3efa8ae9a3f9e8ea12f9cf5244f98822def8213c27f7e6f7f4f6775773f4985f28f4062968f3481209f1585dc2f11ca230
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x10010080080400402002010010080080400402002010010020080c004020020100100800804004020020004101800804004020020100100800804004020020100100
  | 7, 0 => 0xc00008000000000000000000004000000000200001000008000000000000000800006000040000080000c00000000030000100001000006000000000200000400000000000000100000c0000600003
  | 7, 1 => 0x20000040000000001800800000080000800002800800000100000400002000008000000000000000000020000100000000002000020000080000000001000000000000000400003000000000080000400000
  | 7, 2 => 0x1001000000100000c00008000040000180000000004000010000200000800007001000000180000c00000000040000000000c00000000030000080000c0000800001000020000000000000003
  | 7, 3 => 0x1800008000080000100001800008000040000200002000010000080000100000c004000000000000000020000080000600004000000000100000200000000008000000000400003000020000000000800002
  | 7, 4 => 0x180000c0000800001000000000000000000001000000000000000000000000018000100000600000000008000040000800003000000000100000600002000000000000000200003000000000080000800003
  | 7, 5 => 0x1000006000000000180000000000000020000000000e002000000000000000008000020000300000000000000040000400001800010000000000000001c004020020000000000000000000000800003
  | 7, 6 => 0x6000040000100000000000000040000200000c0000000000000000000000000800002000000000000000800000000024004000000800000800800000000000800002000008000040000200002
  | 7, 7 => 0x200000c00000000040000200001000000000030000200000c00000000040000180000000000000000000100000000002000010000200001000006000008008000000c0000800000000020000000000700100
  | 7, 8 => 0x8000080000000003000000000100000000004000018000080000400003000000000040000000004000018000000000000004000000000000000400003000018000080000600001000010000040000000002
  | 7, 9 => 0xc004020020000004000020000000000000003000000000000000800003800800000080000800000000008000080000000002000010000000000000000000008000000000640101000000000000000000002
  | 7, 10 => 0x20000080000200000000010000000000800003000000000000000400003000008000000000900100000000000080000800000000010000100000400000000000000000000400000000010000000000600004
  | 7, 11 => 0xe00200000020000180000c00006000010000080001000000000040000200001000000000048008000000c0000700100000008000100000200003000010000000000800000000010000000000000004
  | 7, 12 => 0x800000000018000000000400000000008000100820200002000008000100000200002000000000120020000001000010000000000400000
  | 8, 0 => 0x200000c00000000030000180000c00006000040000180001000006000010000200000800004000020000180000c0000800003000020000080000600004000020000000000600003000010000080000200004
  | 8, 1 => 0x18000040000600004000020000000000400000000010000000000200002000010000100000000004000000000100000400000000010000000000600004000020000080000000001000020000080000000001
  | 8, 2 => 0x800006000040000200000c00008000000000200000c0000600004000000000100000800003000020000080000600000000000000040000600004000000000100000000000000008000040000800004
  | 8, 3 => 0x180000800002000000000100000c00008000010000000000800006000010000000000800008000020000180000c00004000000000000000000002000000000200000c0000600004000018000100000000004
  | 8, 4 => 0x10000040000600000000000000100000000003000000000000000600004000008000080000800004000010000000000600003000020000040000400002000020000100000800004000020000080000600002
  | 8, 5 => 0x18000040000000004000000000000000400003000018000080000400000000000000100000200003000000000100000600000000010000040000400001000018000000000000002000010000000000800002
  | 8, 6 => 0x200001000006000020000180000000008000020000200000c00000000040000180000000008000020000180000800006000000000080000400008000000000000001000000000010000000000c0000600003
  | 8, 7 => 0x100001000002000000000200000800006000000000180000000000000000000200000c0000800002000010000100000800003000018000100000400004000000000080000600002000000000080000200002
  | 8, 8 => 0x80001000002000040000000000c00008000000000000000c00004000000000180001000004000020000100000c0000800003000000000040000800003000000000000000400000000008000040000600002
  | 8, 9 => 0x200000000008000010000000000c00004000030000000001000000000000000000000800004000030000000000000000000020000000000400000000020000000000c0000000001000010000000000600004
  | 8, 10 => 0x180001000006000030000180000800006000030000100000800000000040000180000c0000400003
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 1 => checkCutEntry dom_93 roots_93 6 s ws hint
  | 2 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 3 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 4 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_93 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 179 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 179 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1155 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 1152 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1155 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 (range_split z7_1056 z7_1072))) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152)))))))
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
private theorem z8_848 : ∀ i, 848 ≤ i → i < 864 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_864 : ∀ i, 864 ≤ i → i < 880 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_880 : ∀ i, 880 ≤ i → i < 896 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_896 : ∀ i, 896 ≤ i → i < 912 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_912 : ∀ i, 912 ≤ i → i < 928 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_928 : ∀ i, 928 ≤ i → i < 944 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_944 : ∀ i, 944 ≤ i → i < 960 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_960 : ∀ i, 960 ≤ i → i < 966 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 960 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 966 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896)) (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 60 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282365732516021045271658261295661056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [8, 11]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [13, 1]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [12, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_101286__k11_aux

theorem PEqualNP.Outside.V_meta_101286__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516021045271658261295661056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365732516021045271658261295661056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_101286__k11_aux.upper, PEqualNP.Outside.V_meta_101286__k11_aux.lower⟩
