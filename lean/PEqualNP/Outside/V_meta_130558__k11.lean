import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130558__k11_aux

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

def dom_22 : Nat := 0x550055
def goal_22 : Nat := 0x303c0c00303c0c00303c0c00303c0c00303c0c00303c0c00303c0c00303c0c0
def roots_22 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0xf3f3f3f3c0c0c0c0f3f3f3f3c0c0c0c0f3f3f3f3c0c0c0c0f3f3f3f3c0c0c0c0
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0fffff0f0f00000f0fffff0f0f00000f0fffff0f0f00000f0fffff0f0f0000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8383c0c08383c0c08383c0c08383c0c08383c0c08383c0c08383c0c08383c0c0
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa00f0000a00f0000a00f0000a00f0000a00f0000a00f0000a00f0000a00f0000
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0x3c0c00003c0c00003c0c00003c0c00003c0c00003c0c00003c0c00003c0c0
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0xf0f3f0f3c0c0c0c0f0f3f0f3c0c0c0c0f0f3f0f3c0c0c0c0f0f3f0f3c0c0c0c0
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x303f3f30303c0c00303f3f30303c0c00303f3f30303c0c00303f3f30303c0c0
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff0ff000f0000000ff0ff000f0000000ff0ff000f0000000ff0ff000f0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa083c0c0a083c0c0a083c0c0a083c0c0a083c0c0a083c0c0a083c0c0a083c0c0
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x8383f3f38383c0c08383f3f38383c0c08383f3f38383c0c08383f3f38383c0c0
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa00ff0ffa00f0000a00ff0ffa00f0000a00ff0ffa00f0000a00ff0ffa00f0000
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3f0f30003c0c00003f0f30003c0c00003f0f30003c0c00003f0f30003c0c0
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa083f0f3a083c0c0a083f0f3a083c0c0a083f0f3a083c0c0a083f0f3a083c0c0
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_22
def pairsG : List (Nat × Nat) := [(0, 16), (2, 6), (4, 6), (22, 6), (18, 16), (20, 16)]
def r1sG : List Nat := [0, 2, 4, 22, 18, 20]
def r2sG : List Nat := [16, 6, 6, 6, 16, 16]
def mpG : Nat := 0x3f
def pool6G : List Nat := [24284115243024]
def xsM : List Nat := roots_22.map (· &&& dom_22)
def goalM : Nat := goal_22 &&& dom_22
def NN : Nat → Nat
  | 3 => 3
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee46287e1ebf1bc1155a570a
  | 4, 0 => 0x1ebf1bc1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55a000a154000220022050005
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x330d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 23 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7b38693
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe3b13b1
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_22 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_22 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_22 == dom_22) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_22 goalM u ys) : RunD dom_22 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_22 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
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
  scr dom_22 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_22 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_22 roots_22 goal_22 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_22 goal_22 := by
    have h0 : isConstB dom_22 goal_22 = false := by decide +kernel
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

end S_22

theorem low_22 : Lower dom_22 roots_22 goal_22 5 := S_22.noCircuit

namespace S_38
def pairsG : List (Nat × Nat) := [(0, 32), (2, 6), (4, 6), (4, 36), (34, 32), (34, 38)]
def r1sG : List Nat := [0, 2, 4, 4, 34, 34]
def r2sG : List Nat := [32, 6, 6, 36, 32, 38]
def mpG : Nat := 0x3f
def pool6G : List Nat := [37529996763168]
def xsM : List Nat := roots_38.map (· &&& dom_38)
def goalM : Nat := goal_38 &&& dom_38
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x69ecf122
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154000000028000000284400000044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 39 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_38 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_38 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_38 goalM u ys) : RunD dom_38 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_38 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_38 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_38 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_38 roots_38 goal_38 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_38 goal_38 := by
    have h0 : isConstB dom_38 goal_38 = false := by decide +kernel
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

end S_38

theorem low_38 : Lower dom_38 roots_38 goal_38 4 := S_38.noCircuit

namespace S_52
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (4, 36), (20, 16), (52, 36), (52, 48)]
def r1sG : List Nat := [0, 0, 4, 20, 52, 52]
def r2sG : List Nat := [16, 32, 36, 16, 36, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [57398816411664]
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
  | 0, 0 => 0x30e3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x36a54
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

namespace S_23
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (2, 6), (3, 7), (4, 6), (5, 7), (22, 6), (18, 16), (20, 16), (19, 17), (21, 17), (19, 23), (21, 23), (22, 23)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 22, 18, 20, 19, 21, 19, 21, 22]
def r2sG : List Nat := [16, 17, 6, 7, 6, 7, 6, 16, 16, 17, 17, 23, 23, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [20972645126160]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 9
  | 5 => 8
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb762fa508c38632f87f2311b785844d04ba2125c3c6a840417eb0134160259fc13e0678d
  | 5, 0 => 0xbe8db99a9907ccfb8a1670c089d416e16de027f764332150435130c2155da402
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfc00fcc000c0f000f0aa00ffcc00ccaa00aa0f000f0000ff
  | 0, 1 => 0xf00000af00af330033ff00cccc0000cc00c0ff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x853d48534483d1482c14b5a2485924876245340432104
  | 5, 0, 0 => 0x87532585321508321485e325853205b85325053204853625
  | 6, 0, 0 => 0x85324
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff2040d5c1e3fab31e2a2a3c03f
  | 0, 1 => 0x35407abd533ff32ac0ab03fc0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1f387ce1f3e7ee1f3e2a1e0c07c
  | 0, 1 => 0x3800feac783ffff800e1f3f83
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 15 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 15 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 15 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 15 then wireAt i else 0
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
  | 4 => 12
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfb95ffa1d7d361aab98739f5b64f72af70738e5f5885da274e1002f049218211425b3f9f3f9e81e11ac74ff211c09a29
  | 5, 0 => 0xfe4b2921b98739f5b9049c2f87f6a35c71cc08d46874ab80521f5dd52c857be21475c3a9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610000002100a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x28b9e4
  | 5, 0 => 0x2aaaa
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_23 goal_23 := by
    have h0 : isConstB dom_23 goal_23 = false := by decide +kernel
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

end S_23

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (13, 29), (20, 16), (24, 16), (21, 17), (25, 17), (21, 29), (25, 29), (28, 29)]
def r1sG : List Nat := [0, 1, 13, 20, 24, 21, 25, 21, 25, 28]
def r2sG : List Nat := [16, 17, 29, 16, 16, 17, 17, 29, 29, 29]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [23180157653008]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 4 => 7
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7564fbb865805667940bfa557a08a914ea4f45b29faf0d10b4ff38e
  | 5, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc3030303c0c0c0c22220000cccc00033003300c0c000022222222
  | 0, 1 => 0x444444462002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32594325043258425074320643254432104
  | 5, 0, 0 => 0x32504
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1d53ab1e0fe354aa1e6
  | 0, 1 => 0x86544
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7be13e6fff84e13e6
  | 0, 1 => 0x6784
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_29 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_29 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_29 == dom_29) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_29 goalM u ys) : RunD dom_29 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_29 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 7 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 0 = true)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_29 goal_29 := by
    have h0 : isConstB dom_29 goal_29 = false := by decide +kernel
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

end S_29

theorem low_29 : Lower dom_29 roots_29 goal_29 6 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 16), (2, 6), (4, 6), (22, 6), (10, 14), (12, 14), (30, 14), (18, 16), (20, 16), (24, 16)]
def r1sG : List Nat := [0, 2, 4, 22, 10, 12, 30, 18, 20, 24]
def r2sG : List Nat := [16, 6, 6, 6, 14, 14, 14, 16, 16, 16]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [33114702221328]
def xsM : List Nat := roots_30.map (· &&& dom_30)
def goalM : Nat := goal_30 &&& dom_30
def NN : Nat → Nat
  | 3 => 4
  | 4 => 18
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6af217a860f868833719e3b50fe871ec
  | 4, 0 => 0xc47c7e49bd212104943eba598faa0249823c3264538e198540b450a23d4dffb63b65a3ee38a9018d389e7edf3134b7b92c89e87824531d1e0509b91903f3aa1e03cd26360301b4d1
  | 5, 0 => 0xc9b6fb73aeb30c78ad69f7798908f220586372364f658861360efcfa268f64110b530cbf
  | 6, 0 => 0xe17a4c91
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaa0a1554000022222222555455548080808155540002aaa222250505050
  | 0, 1 => 0xaaaa00140016aaaa222550055008888000155115402aa22aa250504040
  | 0, 2 => 0xaa80aa8044444446222202055005555aaa0aaa151511112aa2000005050505
  | 0, 3 => 0x54545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x125067314c441988203
  | 4, 0, 0 => 0x132d0415c054480af414c164124034130154a00af414cb041324046892041440546160f4100ae46b00b4128054110054
  | 4, 0, 1 => 0x150054133034
  | 5, 0, 0 => 0x2600af51300582804c2c104cc00aa0600af4130055a898028d5a2600aa0124054
  | 6, 0, 0 => 0x130054
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 31 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfb34836bfe123c8f696c
  | 0, 1 => 0xdc83f6a70322f8be948
  | 0, 2 => 0x9e32532277df1dab2293
  | 0, 3 => 0x1fe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc001f87e1fb811f87e
  | 0, 1 => 0x1fb81ffc70000701f87e
  | 0, 2 => 0x1fb811f87e1f87e00381
  | 0, 3 => 0x7e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 25 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 25 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 25 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 25 then wireAt i else 0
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
  | 4 => 8
  | 5 => 8
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x38093aeb
  | 4, 0 => 0xe17a4c91ce96bb23b8ae3f5ea21bc4596e0b6f4163a7ba1b2d73ec1c239d4066
  | 5, 0 => 0xecbe9476e17a4c91a757d74d5afd4e8e57ad957e571d9d083c68d64536e74ff5
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10061000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x2461
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_30 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_30 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_30 == dom_30) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_30 goalM u ys) : RunD dom_30 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_30 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 18 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 18 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_30 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_30 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_30 roots_30 goal_30 7 := by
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

theorem low_30 : Lower dom_30 roots_30 goal_30 7 := S_30.noCircuit

theorem low_46 : Lower dom_46 roots_46 goal_46 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x550000005500, 32, 40)] (by decide +kernel) (by decide +kernel) low_38

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (2, 6), (4, 6), (4, 36), (22, 6), (18, 16), (20, 16), (34, 32), (34, 38), (52, 36), (54, 38), (50, 48), (52, 48)]
def r1sG : List Nat := [0, 0, 2, 4, 4, 22, 18, 20, 34, 34, 52, 54, 50, 52]
def r2sG : List Nat := [16, 32, 6, 6, 36, 6, 16, 16, 32, 38, 36, 38, 48, 48]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [59606463156240]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 12
  | 5 => 9
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xded8652bbd32b201ad758f64a66ed4b9a3d5e39282e3eede813190c9804afdb7700c921340b6416b3fcfae59055195bd
  | 5, 0 => 0xff2f4bbff5222b96d27dd8cdd19745bb9f7c71e19f2d00d638366c1b359d7af40784a33b
  | 6, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a000a000a154015401540000280028002800280005500000055aa00aa0000000154000001540002800200028002044004400440044
  | 0, 1 => 0xaa008800aa008954014001540140000000000002ad50055005500440000000022002244004400440046a802a8022002254005400540054
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x270d4c2704270b49205432a5497044627a437a4492874620543054432104
  | 5, 0, 0 => 0x3270550320540627040370443287053f27050927040327a43e2705
  | 6, 0, 0 => 0x32704
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xb2e3fe04d1c31ffc03ce0b281b64
  | 0, 1 => 0xff93cf8007ffe4026e49bfd93ffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x38f3fd3c70cf3efc4b0c128b0a2c
  | 0, 1 => 0xebb7efd00b3fff03075d3fcf8e3c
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
  | 4 => 12
  | 5 => 14
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe6ea2417e5cc79c8c9e3a111bd9da288bad2cf8386e9c2f87d22532a59976d4f3d61d52830f78f0b1d2b5b9015e9732b
  | 5, 0 => 0xe8206d5ce1d84caccf0cd7f9a56c3aed9f5e47599ac8fd7986e9c2f885bd89af5d3dccc23870716c165a03e51198c2390ee9ea8c0b24ce3b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6100a100210000020001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 16 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5a363088
  | 5, 0 => 0x5169b6916d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_22 roots_22 5 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_22 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 12 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 0 = true)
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 7 := S_54.noCircuit

namespace S_60
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (4, 36), (12, 44), (20, 16), (24, 16), (40, 32), (52, 36), (40, 44), (60, 44), (52, 48), (56, 48)]
def r1sG : List Nat := [0, 0, 4, 12, 20, 24, 40, 52, 40, 60, 52, 56]
def r2sG : List Nat := [16, 32, 36, 44, 16, 16, 32, 36, 44, 44, 48, 48]
def mpG : Nat := 0xfff
def pool6G : List Nat := [66229403389968]
def xsM : List Nat := roots_60.map (· &&& dom_60)
def goalM : Nat := goal_60 &&& dom_60
def NN : Nat → Nat
  | 4 => 37
  | 5 => 19
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf6006b1ff48161c8e8951503e2fd5600e0a4577cd3febf1ace5726d3ba19e65eb6debdf4b5fa2707b38ea90da489255e9ef853249a30743b99859e1596281ebb93cf203792d4f9c08e3761348890cd19872987d58191c8d27f38ca4e7b30a6027b16a49378fe95df712964656c58fd7d40b32aea3bbb95d43623d6d12e5b6ebd27253feb266ab1361b72ef03194e25ad007a74cf
  | 5, 0 => 0xf07aa1cdd3febf1ad0aeebb5ce11fda890cbf55b8a6aa157872987d58191c8d27f38ca4e789b6152729331ec69d022d767c4e5854a69f4f64211f51b27253feb1b2067e019c518d4099c5c18
  | 6, 0 => 0x729331ec
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x88888888888800044440000444400022002200220000010101010101010108888888800000004444404044444042200220022002201010000010100000
  | 0, 1 => 0x88880000000000040404040404000020202000202020000001111000011110000000088888888044004400440046220222022202221010101000000000
  | 0, 2 => 0x88808880880088044440000444444462222222202000000001111000000008880880088808804444444440404040202020202020202000000000001111
  | 0, 3 => 0x8888888888008804444440044444400200020002000200001000100010001
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x19924439824419a2a43049043982e43bc2441982e41982d40918b43248b41914c43048b43988a4199284398a44188204
  | 4, 0, 1 => 0x1983143114b419898419ae44b18244091944a9824430494438480419a6441a48c43848c49182843992443062b41848c4
  | 4, 0, 2 => 0x19a394188c941862c4199314398314
  | 5, 0, 0 => 0x1e8c1228cc12014660918a01848c400cc92200e60910660916a019824419921228ccf0916433048a3304885018245a0c46091403311483304915
  | 5, 0, 1 => 0x6c66091403306287198245
  | 6, 0, 0 => 0x198244
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 61 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0eb0b6069cfc0ebcb68690
  | 0, 1 => 0xe8069069814f03f497ffc680
  | 0, 2 => 0xfe8ebffd0140ff8fdc96300f
  | 0, 3 => 0xfe8ff8960003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc3130838cfcefbd308000
  | 0, 1 => 0xc0038c3083ce031cf738c38c
  | 0, 2 => 0x38cc31fce3ce308fcec73000
  | 0, 3 => 0xfcef39000c73
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 8
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdcd60f909494ddf18edf2951729331ec5773081e340ca7d319c518d40ca88d4b
  | 5, 0 => 0xefd9b35e1edfd11c037515a8020372d9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_60 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 37 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 37 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 16), (1, 17), (2, 6), (3, 7), (4, 6), (5, 7), (22, 6), (10, 14), (11, 15), (12, 14), (13, 15), (13, 29), (30, 14), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17), (19, 23), (21, 23), (21, 29), (22, 23), (25, 29), (27, 31), (28, 29), (30, 31)]
def r1sG : List Nat := [0, 1, 2, 3, 4, 5, 22, 10, 11, 12, 13, 13, 30, 18, 20, 24, 19, 21, 25, 19, 21, 21, 22, 25, 27, 28, 30]
def r2sG : List Nat := [16, 17, 6, 7, 6, 7, 6, 14, 15, 14, 15, 29, 14, 16, 16, 16, 17, 17, 17, 23, 23, 29, 23, 29, 31, 29, 31]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [29803232104464]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 13
  | 5 => 85
  | 6 => 67
  | 7 => 10
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfedf6901d6d27602b4e54f1aabc25c0f9c4cc45d96143489950713259373172a6e976c696139b45d6134721740b392e44072978c
  | 5, 0 => 0xad6a8bd2ac73ff0aa7e602f8a5f30186a51357b4a1a53fbc9e1b2cec959935689556cb7293f241e092b56a36927d812f84970c6b81c090f67977217374525d39733005eb6a6ed7126a0382f468f51cd5671f8e17623f7186606f61c65f2912685b8117fa58dbdd6457068ed653d496e15392853a51c83e934e44373e4c06f15e4a4197594a115ac6427033683bef4cd4392a38fa38aa544638357445378c1b0b330c63c132f3ca582fdcee3c2d845f3f2d2a12b92bca215d2bc73ea828f7e97626b402b824a360c322c05eb220d08b5f1b333378176e577417428cee17371abf13db9d6b10b8ac25100db01e0b05641d095804cf025dc5c700938dd200417932
  | 5, 1 => 0xfdfac46bf61ff3e8f4605ddcecbae960e8da3e77e732d4e5e16d04f7d991c4d3d74d5214d6426e77d58f434bcfbd835ccc1e6727c9c53e46c5bbc78dc4e295d2c48378e5c36bcc95c2865f2cb18684c7ae127b2b
  | 6, 0 => 0xf8172bd0f5573c97ef362d54eea19148ee9983a6ed01b121eb523aece67ee6c5e214b9b9de666465de2a5e55dadb07f9d6950074d632fa80d1cf2b62ced2532acd39c9f0c9ea7394c9a622f1c5375be9bf55ea1abc0693beb7f6a156b066581ea4249164a3a4acb0a0d53b089d7cd1db94580ad79341a8428bf7695e8a5ce42d850e3b13839f2b3c7dad93bd7bb3048f78a547bc7863ae33776eabe0736c0bfb6e312aad6b17bd3868adf97d61b03f6d5606e48852c832a35171b7b93c94afaa39ccab94393824c02c4f215329bbdef927b9bfe122f6ed321fe940211e2551cb1ceeb5ef1c80dd311b2ce852190cd3950728aace04801f270425d2a1001d64ce
  | 6, 1 => 0xffbd0d8efdafc2a0fd9f3052
  | 7, 0 => 0xe39fa026e269044ab41bdfa3a78f0814974979bd92b4184b62f72036599be9b2564c9356412d52ea
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f3f3fffcc0000aaaaaaaa00003333ffffccccffccffccf0f0f0f0aaaaffff
  | 0, 1 => 0xff00ff00f0f00f0fcccccccc0033fffff0f0c0c00000ffff0f0f0f0fffff0000
  | 0, 2 => 0xff00fffff0f0ffff0000f0f0ffccffffafafafaf0f0ff0f000330033af8caf8c
  | 0, 3 => 0xaaaafafacfcfcfcf0f0f0c0c33333030aaaaafaf33333333ababababf0f0f3f3
  | 0, 4 => 0xf0f0000afaf0000fffcfffcf0c0f0c0cccccfcffffff0f0f0f00000f0f0f0c0
  | 0, 5 => 0xf0fccccc0c0afafaaaaffffffccff00ff33aaaabbbbff00fff0ffff0f0f
  | 0, 6 => 0xfcfccccc0f0fffffaabbaabb00330000ffccf0c0afafffffccccffffa0a0f0f0
  | 0, 7 => 0xfffffcfcfcfcfcfc03030303fcfc0000ff00ff0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3cd152420d409420b15140c62c5420135042062c543ce34540c114c408b14a40c61494202147418114440c20404
  | 5, 0, 0 => 0x31811508081785520f34575483c115c520f04d6d48081340520f05369483c1359520f60d154234524a521704d01433c134055cd149294f58d155521404d154808d4c95
  | 5, 0, 1 => 0x5c134555483c136655c115a294896434553cb345294f04d4ca520634525483c18c5520204511623e115a520f340254308184550c218115480a0345520f3451d4f04d7ca5
  | 5, 0, 2 => 0x3cd4c9294804d14c520fb8525483c101a520f04db54f15a24a5b0604d154809e149522b04d15483c136a520d1494548a4134550c808525483d368955c184d15683cd1675
  | 5, 0, 3 => 0x217045694204d00a5201345d148cc134555c134029483cdb4950c808b155404d14a520f04dc9483c135f5181345294f071340520f366254f04dc0a53e1345bd485cd1495
  | 5, 0, 4 => 0x20204dd5620a1345500808b1522181345520204b1543206045588f86e1548e013455202dc1154808135353cd009294f06e14a588f345d94804dd51504d151294308114a5
  | 5, 0, 5 => 0xf04068a520f86e1543201151520f04dc16904d14a5
  | 6, 0, 0 => 0x85c1345520f04d00a63fb04d14a620f78d149600f04568a520204d151620f04d17a60c83cd149620f84d149600804d15158883c115a6003202045520fe413456202061345620218134563c1c4d14a6
  | 6, 0, 1 => 0x20204d14a63d604d14a621704d14a600808d14950cf04d14a620204d14963c184d14a63c134529568883e1345620f07134560c83cb345620f04d16f620f06115a6b080813456a083c1345688f04d14a6
  | 6, 0, 2 => 0x83c5689520f0456896888081345620f04d16760223e1345588f06134568883c1b856f083c134560083cb34550083c1353520f04b345620f34524a620fdc134562250813456a083cd149600f04d00a5
  | 6, 0, 3 => 0xcf06134560083c1340520f05e345600f34524a520f581345620206434563c134524a620f04d17668883cd149620f04d15560083cd4c9520f04d4c9620f04568a600204d14a520fecd149601704d14a5
  | 6, 0, 4 => 0x20f3452676008181345520f04d1446
  | 7, 0, 0 => 0xc83c1345620f061345600f04d14a58883c1345620fec134560083c115a520f04d14a60083cd149520f04d14960080813455
  | 8, 0, 0 => 0x83c13455
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31b5f7ff36c100df86950000e33fffe399f36ff33392f381bf0fbf
  | 0, 1 => 0xf093f019c9473ea498e60324fbfce4a0800003efcc6d0c7ffff040
  | 0, 2 => 0xf093f7f9c97ffc0007187cdbfff37f5b5e636b8c019201998dad8c
  | 0, 3 => 0x37e1e75736c73cc6d0c62b6ce3037e1b5eadb38ccdfc695e725e73
  | 0, 4 => 0x31b40006fe8003fffffe6401e40a92639fffff9c33928206725e40
  | 0, 5 => 0x31f524c100dfd6957ffffccf093f666fc3cefc24fd87fff1cf
  | 0, 6 => 0xef6e398636befcdfa69d8324000f9b7c806febefea49fff8320e30
  | 0, 7 => 0x7fffffcef6fff8212000fbdb8207849f8f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc007fe02003ff86950000000ffffffffe07ff3fc0ffe7ff1ffe
  | 0, 1 => 0xf403f01fe02002ac0bfe007f7ffff03ff80005ff003f001fffe803
  | 0, 2 => 0xf403ff9fe07ff0000bfe7f81ffcfffda5601fdffc03f001ff80d28
  | 0, 3 => 0xffe3ffd57fdffc03f001aa7e803ffe1a54a9fa00ffff695ff81ffc
  | 0, 4 => 0xfc007fffa00ffc0ffe7f81ffcab02ff9ffffffffc04007f81ffc
  | 0, 5 => 0x15605ff3fff695ffffffff403f01ffc34abd00ffe7ffe803
  | 0, 6 => 0xff03ff801fdffffff695807e003ff03ff9ffffffeac0bfe7f81ffc
  | 0, 7 => 0x7ffffffff03ff801f800ffc04007a01f80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 16
  | 5 => 169
  | 6 => 191
  | 7 => 25
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf4f1a3eef31da3a0ee40fb1dd991c4d3cf5d0c31a894fbeea7cf660986c4bb726f203c1c59314fe639a27d8d21fdfe371c7f4a16107bdf100c0f12010314f1df
  | 5, 0 => 0x714da2de6f9e87496f1ea2956e0f4a496b906c7065463a1e61790cf9612db6235dc07b5a5cbf59ca5ab931b7599be9b25600524a55d6da1251c443dd5194ec2c50329cd94fc88c7e4f8e5b594efe2a5f4eb24a024d3ea4bb4b8a20c349f0a5c549d0dabe46e3f6b741b2d5c2412d52ea3d0f609e3ad271c939ccab943643b33a33d42fda3298b2623107ca00302d0fce2f97f2f22ee30be42da1dd652d4a82aa226867952267d2ee203054331f66a2d41f16380d1d85073f17c271a2171a6e40135dea2612b8f316124c248f103905f40ef46d2c0ed81af30caec5ce08ba4b4f08b047ae0871e9ba080a4cca04a9db7b04354a1e027c6fe10174bb5701000b96
  | 5, 1 => 0xc10406e5c0d1327cbff0a0cebf48e56fbdf0b9f7bcdf327eba1b872db9aca26cb8638d6db73b0e7eb68e57c8b5d0edebb532f956b5213178b515e3a4b41bdfa3b08cd3f2af794635ae3051bda9a4543aa9862d0aa6f4c566a57d1fdca4709bb6a4249164a3a4acb0a20823169f9c3f8d9d0ff4609b776b2699efd8c299dd644e98b3bfd598acc69097821777955267ba92b4184b91b85fb7901ebd6f8e5425cb8d938b508d62bfff8acfdfff8a5ce42d87ca789b867e554082edf79c825980d981b3d79c7f26f0c77ddddbc87cd6ad037cd46ea87c9195eb7a9031ff791d8c4f77951243768707017607224d74855a4a746268e87262329a719a6431717e4bed
  | 5, 2 => 0xfeabd778fc881907fa4be1b4fa1c357ef94e7e35f63da767f5f76117f5573c97f37b09fef333b5c6f178adaaef50e4cdede85006ed53d943ecfc55ddec90cac8eabe7e67e7bfa2fae74a74cbe46cd8a6e3fa8818e00cf3ffde2a5e55dbc3bd49db59c1c8db0eaba1d4a2087ccf792ddbcee25ed9ced2532acc3c7f4ecbfe41decbed63d6c7e7dcfdc7b9b234c63bac41c5b05e42c53cbb05c49d9a88c305114ec2992c75
  | 6, 0 => 0x4f6731104e94281c4e4c7c6e4c6898454c17dab44975830c47dfadaf47bdfd5c472e25f746261df444686d6243bf7ce843b058e043932059428d03544279bd044246da33404100bc3fd137863f63e2d239dcb74336f89a48355995d333d80d6532d3405c315e8b563134c16c30b117c62fe39c9c2f7dd14f2f7116e72e71161b2d2c60c42cde55712c0bd98a2bfe5f4f2b00d0ed28af08f327d98ae827bebc3025bdec562515df9724daf21d248a348c21c6893b1f16380d1e69702e1e50a10f1e3bac671e2ba0b81c27b8bd162c115c1495c9761463a74f142c985d105d54730f6af4200ae759fb0a03e2b50974d4bb079fc0ce05b6bb0303732ac5004cc024
  | 6, 1 => 0x9e13164a9d5a4f7297d8addb9546424991223d358d622b588d14c11b8ce78f538b2aac9d8a836d5f894af979887f5fa9867e5540840e858a825980d980abcf997f95d5887f5dffb97f2d989a7f162ddf7d809bfb7cab4ef279f17db1788001d477fc29e575cca94a73aaa0187308fdf9712a8d656f92c96d6f89a1c16f367d346c6f13c16be43cfb6add4a6469abef5a6782717166bb133665d9036665871af365168de8650d8ca26432baff63f4caac62f7203662c36fa262446dd560f1b9816011f9b35e2e0e305c2e13b05ab570fb58e6f25c58c2679458af978457f58c90573d8064564c935653b9c92352b9fb6450ce08e550b4f7954fb414b64f6aa508
  | 6, 2 => 0xfe66fc6bfd6bc8b9fb6ff64ff94e7e35f93d6d4cf75a3277f609668af4e7e3c8f414322bf2c4d105f2c3a399f1e8a254ecfb3426ec16e3e1eba23326e5f865a3e5514195dc94bc9bdba59b63d97a0b8cd96ae784d8534a6bd8344ba8cf3ca80ccb3a316aca5afc2cca3a6bcec9b67325c307d8f0c13b0927bf431b9abeb7bba7baa62ab4ba91efa4b9e3b15eb9aca26cb960949ab6ae09a1b65d4c10b60215c3b53566ecb4cb79e7b4cb3328b331484eb32f8d75b1ed5575b1ec6564b1dd415cb0a6a580af19960bade2fa2fa9e72701a99b710ca84eabcda2ce3168a25fa3a0a252f922a1751a96a13e0ba49ff48b659fd341cf9ee863539eb86ca4
  | 7, 0 => 0xf178adaaed53d943ea902df2d5d7a2ceceef2316c3e14ac6b98e8086b762f0afaacb8ff09dcd98c68fd54a877f5dffb97f26f0c7569c8b9034b0cb8f2c356191258c480e21a8620b202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6101000000e101000440a2010010406200000000610200000c510100000c41010000806200003100e200003140e20100314c4200000080e200003140620000000c81020004881200000000000100324c82010034081200002040e200000000e102002440e20000204c120000410c12000000000000003240e201003100220000420c520100000c4102003100a201c13408130081410c1300003100e201
  | 1 => 0xc5100000000210000204c5200003040e2000000048101003448120000400c52000032406201000000a1020041081200000180e2010031006200003140a2010041481200000280e201003440620000204c4200003240a20100000061000030406200001440e200001040e200000000e10000410c9201000180a201003140e200000440e20100000000020031402200000180e200003440a2010020406200
  | 2 => 0xc81010000041100000008510100000c410000000c110000000c91010000081100000000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x414104020c08204080810404080
  | 5, 0 => 0x3668c8e162ca98185cb1510502132440885202878e1a3058a1220386
  | 5, 1 => 0x2414e90204050c1c94822109482446104114484520187cf0d3a7058d
  | 5, 2 => 0x4e215aa283cf8c2a907a928794a936204282a4440a3a14e904e25320
  | 5, 3 => 0x62942320a898ad5aa421210558223abd01d5ab8d8d08b5627166048b
  | 5, 4 => 0x6a40d8810e4491182913270b501b12ddb35161068e68942331c2cc04
  | 5, 5 => 0x3d7879abb745148e
  | 6, 0 => 0x7ca61c07d016c085014ad8020fa93e7924120314c082904407e91f08
  | 6, 1 => 0x5aa60a95a7d6be48b56c18700fc48290f243f04f243c4149a109209e
  | 6, 2 => 0x2100f4510b52463efc41e531603e807d6ad18a4da448b61a42110d24
  | 6, 3 => 0x3cfd4be8022324201043e3c7d4ad3cf88087c7e14682fe0c28b1882d
  | 6, 4 => 0x48fcf1b5a914ad34a63a43c312418710d475279f0852f924148f94ad
  | 6, 5 => 0x6cd44486e32484b5f105a3239e4900441830e044869169f52a54c7
  | 7, 0 => 0x10104081048204102021208202041010204241020410
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 85 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 85 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 67 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 67 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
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

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 17), (1, 33), (2, 6), (3, 7), (4, 6), (4, 36), (5, 7), (5, 37), (22, 6), (18, 16), (20, 16), (19, 17), (21, 17), (19, 23), (21, 23), (22, 23), (34, 32), (35, 33), (34, 38), (35, 39), (52, 36), (53, 37), (54, 38), (50, 48), (52, 48), (51, 49), (53, 49), (51, 55), (53, 55), (54, 55)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 22, 18, 20, 19, 21, 19, 21, 22, 34, 35, 34, 35, 52, 53, 54, 50, 52, 51, 53, 51, 53, 54]
def r2sG : List Nat := [16, 32, 17, 33, 6, 7, 6, 36, 7, 37, 6, 16, 16, 17, 17, 23, 23, 23, 32, 33, 38, 39, 36, 37, 38, 48, 48, 49, 49, 55, 55, 55]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [56294993039376]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 8
  | 5 => 121
  | 6 => 95
  | 7 => 14
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf4264efbc34a0689abd4f091a14f574f845c07ba2ef999ff1ebf683a097593bf
  | 5, 0 => 0x83a1276a81f950868191748d808277587fe7a4ac7d662dfe7b26855a77ba877b778a0f2f71a640506d50e68b6c03ccfd69fca2f3642d26be6412f3196068daa85fdd56375fc322925fb8b8425b991b255a5d0cb553f0547b525275a44db7492346e55571452f0739451f143f402a69053ef70c803c005ce93873aed834c75437322b6e2730858230306b4e8b30570d322f5ee2712b66a2db2b43d1ba2b116dd32935cf76291e9b8d269f92f026240c7f23f26a532306d6c222f0795f22eca31d1e350de51d7f50661d781207194b4cae1936bcb9113aa25d111e2f7d10a014100f3266b10d3ebe1a0c8ccfdc0bde71b7070549800660ddc802ff7167006ffa79
  | 5, 1 => 0xffef2c77fd57b597fc792f15fad63ee9f8970279f6acfcfef544cc0bf4fa201aef50bae0ec725e63e91e897be7effbbce404825bdb35c1fbd9f00b22d7e85e40d732f5bdd718c218d191fe4fcfd37febcd21186ac9dd57eac4d5eebac4ca4addc4bbbb15c419d1f6c406fc3bc281578ac03d2479bf2de98bbe62199bbb095a28b061f4ceaa0d13c0a9c24977a9be2e05a94abf2fa8b3e2a5a6825968a5f077de9ff50bd69ff22f6e9e8743b49dd9a8f697e7985d96f3653096bb5d99943f9901942ffa699415c6c491c255c68ea8740d8ca6ec3b89cff6c5897b04f08927a57d879d8a7b
  | 6, 0 => 0x9e3895129b752a4b9519b07391a822218fd40b788f1cbef18f028b4c8dfb50e08cbfbcab89953895861e25148544b8f781ac4a317fbd10297df95a5e7b0cbde9744373fa6edab9be6d263ee765b74ec25d5db04459a8b12d5382c91852dbc00752830b714f577b814f3d47dc49a9e390479e5ac5477f15a4474baa2a44f99c163d7cca673d22f5d73d08c2323c7becc63c61b9213aa3c6ac3352dbce32d7b03e32abd2bd2c3804e72b4844bd2b43d1ba2aa13bac2a4c06a4288066f32866334e26f831bc1b58d5fa19b9edac175d026016a5b5d91616116915990630143811361415403f13d1ffbe0da71bfc0c0af405046f0bf6021182490176ab710058ac8a
  | 6, 1 => 0xff6fe744ff1c5b1cfc89fbedee25ecbee6a2e22ee25e28a0e25311a7dbfaeb30d6e07269ca141635c7af0354c5095a34c4abecbfc404e3aec1bbf05bbfb70f65bf2880febd1cf6b4ba43f2f9b757434cb73d0fa7b2fb3da0ad872943a890ca05a6bd2373a6a2efcea57c9232a3e41fb8a3ca28f5a3c9ec13a0dd3c66
  | 7, 0 => 0xf150752ed1cd36f1bf98b147bef1a836aaf622639661eed339ccfebc2932dee32659db28236d2b7b2352f7d61249c6e811927a610893e084
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33003300330033f000f000f000f0aa00ff008800cc0000ff000000ffff00ff00000000f0000f00f0000fcc00cc00cc00ccaa00aa00aa00aa
  | 0, 1 => 0x8800cc008800ccc300c300c300c3ff00ff00cc00cc8c008c008c008c0f000f000f000fcc003300cc0033ff000000ff0000bb00bb00bb0000
  | 0, 2 => 0xffaa00ff00aa00fff000f000f000c0ff00ff00ff00ccff000000cc0000af00af00af00afff00ff00ff00c0000000003f003f
  | 0, 3 => 0xff000000ccaa00bb00aa00bbb000b000b000b0ff00ff00ff0000f0000000f00000fc00cc00fc00ccc000c000c000c0aa00aa00aa00ff
  | 0, 4 => 0xbb00bb00bb00bb0f000c000f000cff00f000ff00f0f000c000f000c0aa00aa00bb00bbff000000ff00330000f0000000f0ff00ff000f0000
  | 0, 5 => 0xcc00cc00cc00ffcc000000cc0000fc00fc00fc00fcff00ff00fc00ccff00cc00ff00ccbb000000bb0000ae00ae00ae00aeff000c00ff000c
  | 0, 6 => 0x3000300030003a000f000a000f0af000000af0000ff00ff00f000c0ff000f00ff000fff00ff00c000c0000000003300ffff00ff000c000c
  | 0, 7 => 0x330033003300000f003f000f003fff00ff00ff00f0f000f000f00000ba00ba00ba00bacc00cc00cc00c0ff00c000ff00c0aa00fa00aa00fa
  | 0, 8 => 0xf0000000f000000000f00ffcf00cf00cf00cf0c000c000c000cf000f300f000f3cc00cc00cc0000ff00ff00f00000af00aa00af00aa
  | 0, 9 => 0x33000000330000000033003300000000000033ff00ff00330000ab00ab00ab00abbb00aa00bb00aaff00ff00fc00fcf000f000c000c0
  | 0, 10 => 0xfc00f000fc00f0ff00fc00ff00fc30003000300030aa00af00aa00afff00ff00cc0000aa00ee00aa00ee0f0000000f0000ff00ff000000cc
  | 0, 11 => 0xcc000000cc33000000330000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6247004121808841a2460b41218085406185004121840740c04284406080804
  | 5, 0, 0 => 0x382430130a70481242d41890c04ea8d121809653818d800ea0c49a320146890c0492890c04c1750604b0b08a50495020141800e2c229426180805060490b08a4448602014486020082830c047845
  | 5, 0, 1 => 0x6a008016a0c4a70e2d41864e1c228d1290080506240804ca0d29b001d41894804029c360400b51a2430146a8848602014e0602010aa0120400b50c040043ea704800e2d41890c04f29c0c003845
  | 5, 0, 2 => 0x642408016ac83010011448602018a9c12b4c8052818d8100ac0481002d4a090c003a890cbc080538243270ea515865c0141ad320022ac1218080506ac3012ca0c486541d418902a45a9c02005845
  | 5, 0, 3 => 0x62430176a0d5ae002d4e090ce80283726c080506243160ea0c48602e141893201ba831218907506243016ca0c4816a2d5a09480402941290080538cc08016a50481002d4a060200229c12540805
  | 5, 0, 4 => 0xc6c0802eb04486001d418903005a890c00397506252000ea343012c1144860201fa8d120038b51a1800708a0c4812c2d468902485a83120403e506ad22e00a0c301241141890c743abd12f00805
  | 5, 0, 5 => 0x62434a0eb244c80201419b02023a890c040465382520100a0c481182d4e1b026402c1120400b5062628088a24080165d418986040294121a1005069008008a24301007d4681002c229c12180925
  | 5, 0, 6 => 0x38cc30100a0d98101455a090c0402d00c04004538243014ea0c32e013d4486028e728902005ce50c040049ca344950201448602026acc12180075062430196a0c4814e2d46a5360402830c053845
  | 5, 0, 7 => 0x90c003bf50618b0708a0c4860351418602e022d3120400b506180d208a0c4920e2d418602d822831219d875
  | 6, 0, 0 => 0x62408017458189341808062834486020186890c0400460034486001d41893604c80692344860201800312180965382430184018186020058461a2431b0201800312180925000d5865c0141890c0038b6062430101558a2b12180806
  | 6, 0, 1 => 0x625686001d81ab120400b606ac301001181a5120400b60694301001181895a18c80606ac31b0201804112180805069431b020180090c04017506ac486001d8003129008050694486001d8e090c0400b60034481002d400d0c040045
  | 6, 0, 2 => 0x62431b001d818902b800b606243000f558e095a1808060626b86020180090c0404e538ac48602018e25121808067a70486020181895a0400b606b4301001181d6121808060626281002d81b312180806000c486029d41ab12900806
  | 6, 0, 3 => 0x624324020186890c0400b60624301013d80030c04b045062408016118003120038b5000c3000e11418902005c461a2430101398003120490b50624d81002d81890c0403760624301008581b91218080606243000e11805312180805
  | 6, 0, 4 => 0xd29b02014689261808063824301001d8e090c04c8060070481002d401c0c040045000c4864e1d401c0c6c0805287048602018189020038b606180800e11801c121800750624099002d8e090cf0080606180990011800302005845
  | 6, 0, 5 => 0x6890d2008060618080088581890c0490b63824301005d8014121808050618080096580321218080506243000f6186895a18080606243450201800312b4c80506cc481002d86ab121808061a94486020181890c040476
  | 7, 0, 0 => 0x6243015c0181895a18080606ac486020181a5121808060034486020141890c0400b60070486020141890c040076062430132018003120400b5000c301001141890c040046000c486001d41890c6c0806
  | 8, 0, 0 => 0x312180805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x54c153cfd5c357c078bca030003c03fffffc0000d5ff543fab3eac3078a9e32c
  | 0, 1 => 0x283ca0308102040ffffeac302a3ca8302a3ca83fab02afcfffc3fc007ce9f000
  | 0, 2 => 0x3ff78bde3ffd5c35400fffffc30ffc2ac007abdeb3ffffffc000001fbff
  | 0, 3 => 0x3c003078a9e3ef54c153c0fffffc00d5c35400fffffc308102040078a9e3ff
  | 0, 4 => 0x7ce9f3ef2a3ca830ffc3ffc0d5c3540078a9f3efffc3ffcf000003c0fffca800
  | 0, 5 => 0xab3eafffab02ac00fffffff0fffffc30fffffc307cc1f0007abdeb3cfffffc30
  | 0, 6 => 0xf508143c07a81e800ffff5400fffffc3ffffe0400000153fffffca830
  | 0, 7 => 0x54c150002a3cabffffffffc0d5c354007ce9f3ecab3eac00ffc3fc0078a9e3ec
  | 0, 8 => 0x3c003f0000abffab3eac3f2a3ca830d5c357cfab3eac00ffff54007aa9eb2c
  | 0, 9 => 0x3cf000153cf000003cffffd500078a9e32f7ce9f32cfffffff0d5c20400
  | 0, 10 => 0xffc3ffc0fffffff054c153c078bde33ffffeac0078bde33c2a00a800fffc0030
  | 0, 11 => 0x3c003054c15000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1ecc7a8fe1f387f0f9ff87fa01fc07fafffc028ae00f800ae1338570f8abe32c
  | 0, 1 => 0xe1338570ff3ffd7fffff87fae02381201e0c780fe0cf828afe03f805feeffa8f
  | 0, 2 => 0x570f9ffe7fee1f387f0fffffffffe038000feaffb2fffffffff00007805
  | 0, 3 => 0x1fc07faf8efe3aee0e383a0fffffa8fe0038000e1338570e1338570f8abe77c
  | 0, 4 => 0xfeeffbaf1e007805fff3fff5e1338570f8abfb2dfe03f80501f007f0fffc7a8f
  | 0, 5 => 0xe1338570e0038000e1f387f0ffff87faff33fd75fe03f805f8abe32cfe03f805
  | 0, 6 => 0x1e0c780fe1f387f0fe03f805ffff87fafe0ff80fffff87fa00007d75fffc028a
  | 0, 7 => 0x1ecc7a8f1ecc7a8fffffffffe1f38280f8ebe3ace1338570ff33fd75f9fbe7fc
  | 0, 8 => 0xc000a00007d75ff3ffd7f00000000e1ff87fae1338000ffff828afeabfb2d
  | 0, 9 => 0xcc028a0000780500000000fffc7a8ffeaffb2ffeabfb2dffff87fae1f387f0
  | 0, 10 => 0xe1f387f0fff3fff500c00280f8afe32effff828af9bbe77c1e007805fffc07fa
  | 0, 11 => 0x13005701e007805
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 3
  | 5 => 236
  | 6 => 245
  | 7 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0x3a2a42402e4aac010e4347e7
  | 5, 0 => 0x4da67fce4d70ec2e4cf1f2324cabd8b84c5ee5a24aafcc9e4a9598f949841e57474baa2a44f8397a4464b83a418c2a684116743f40d7d50b3d2181f839ccfebc38d1b171377df43234d058a334197b2d33c359a5324de3df3053706f2f272bab2c039fe8259239f223942cbe236d2b7b2352f7d622b2576921f623d71f126a001e2da31e1c187067163f686a1635af2f14f7bb5514381136137d3d2411c42c6311927a61115f919510f1d9f410d7a64f1081c776101b72bd0f31ae2c0e0d4c800dd5e3160dbbaf710cbe33e30c0af4050b7c1cf10b6a53980982476e09679da6075a07bd0464b750041f2e100405c90d015ba87a0107d18d00ed9de8008d45da
  | 5, 1 => 0x8a2101d689a28af68995389589565008892b897888a5ee63884c4fe3864426f982ffe98e82f3f90482d9c55f82b6a4b181c27184814496648142bedd81288b387eff06bd7ee4d3187cec9b947c883e7f7c6b585f7b7197d17b2c5b0b7b296e96786084617772a4d47676084175e8932874f45ffb7230f5347216c18f711947ea70c17eb06fce627c6f680dc36e8e4b4d6d2455a36d1db9bc6ccd4c286c9f3c956b3d15f66ac8b7f767f1133d67d6df986511c49064f790eb6056441a5f8130e85e9fce8c5e20f9345aedabc059083a8258ee06dd58836f35563f6954562535af5616622353a12736533713765141c2b9504c16a34e7be6604e1f9a374e02a51d
  | 5, 2 => 0xd4f725afd36f6b70d2d80e14d18b5db3d050c973d0366ee3ce17494acdcb7877cda3ed09cd25880eccc23eccc920c52dc55844a3c4bd4c2ac44791b8c1641ea9c099e1c8bd3895d6b99c465ab80e7918b65348bab5603584b41c433eb2fb3da0b2894c54b19ce71bb08e5dbfb047c129b02750f7ad872943ad18ecbdac3e8d38ac1b5bdeaaf62263aa3a0e87aa1fdae2a9a815d2a87a0bf3a8222907a5e2e6eba3593f6ea09b08bca05966329f205b759dc85f529d7690c99c9cae909bd98b61985923c7973cb21f96d6e572966215ff960d2c3995e2b245940885de931f477e930513d99211dbba91a8222191676dd08e3342a88de00f088a4878738a3b357b
  | 5, 3 => 0xfcc32bcffbfb31fcfba42881fa81412df9bb9f7cf9a16bd7f87cced4f7e9e132f75bdc30f737b784f6238078f52f4d4bf41bfbc0f3fbe359f2f03b16f26be284f251aedff141aa86f06dccabef93752cef2d2073ef207d5dee318f9bec9abb78ea8dcaa7e6bc515fe6a2e22ee5ab9e74e59b5ebbe5812b16e302ce6ae2111ffde1f6ec58e119dee7e1046545df003928dee60583ddc8603cdcd1d4d8db418375d998e2f4d90d3357d8cd4d32d8b3198d
  | 6, 0 => 0x37f33d3e37e28eb737d5f0f437b848e4379e153f362910ed3135faf82e461a5b2cafc9f72b6d16a02b02e9f02afc17e62afb0b6d2a3791d22a2078a2299088c12932dee3284bd6bb26e1bf172666bb4725dd97ca2485f8792182bb76216887d120430dda1c0f70781b7dc532183709d617fcb75316175111159502ee1570480014a6b23413e822e713c0a56113a671bc12c3ee3b12bc9db9128b312f1249c6e81085cab810710c501056e1ad0ffabc5e0fa80a5c0cb0f0eb0b0410e40a5e13fe09fa3b3c09493f8808a236770728131f0569b474054f4b9b049f74ca03f2196303bcd46d03b87a4d02524f20020b9a4601e5f4470174c22d0100cf5e0096414b
  | 6, 1 => 0x7fb17ead7dc654b37dac210e7ce8a7737cd87af27c315aec7a847ae579ebcb4579d197a0783eeb3e7824b79975a9ceb274e19df474e14ff774c71c527334bded7332c10f7325903172e36d2472908bda704b57ba700a69696ed249926ec086196e98fec86e01e2966d1db9bc6d0386176beba3996b70d9b56b56a61068c866b268111a2b66643a2464ee17b56486db6d63a4733163069edd62ca05e46175f49860db804460769a71604d6a645f12804e5d0008a45bfa55295bef55b95b4308a25996289b57227ddb568436f9566a0354551d18f753a251f452446ec547cf14f8459eca2344a985df416dcc4a40c6c3393f1df3553c6c177c3b01036f39f23b44
  | 6, 2 => 0xc16b656abeb385e3be98f3a0bc67f6b4bc5f6c20bc45387bbb3bf0bfb14e5d99b0102358aeadde77ad26be34ab07f9e6aa84bb06aa19ff0ea96ded2ca9108defa90bb25ea82ef62ba633deb9a5e2e6eba542467ea52812d9a46bdf47a2beff40a2103d099c7df8559bb8b2829b499c4998b523da970843d39661eed39588a9d79553dd50954c8cce942627f4941ee1eb93d1bf6e93679564928aab7392096e9e90f8bbb3904b9e868ffb421a8f79c49e8e9ebe7f8e0c0c068df1d8618cef5f288c5f2bff8c44f85a8bf2a1508a68fb8789842cd888dd23c787e8588e8603f16f853a8cff837d8cfd83437f3781d0acf6811e803b80acfaac809ef1338092c707
  | 6, 3 => 0xffc7e226ff936efeff793b59fc39995ffb661d73fb295814fa846335f8c743faf663b0a6f4a6b0a4f4129f92f365db08f31e5a74f2f9d09df04556b9edb8bde4ed58a70ced3e7367ece08e9dec090fb3ebabc705eb919360ea66ceade96d8581e8b9eea6e7878000e5da9ff9e55b1352e540dfade4c5ec90e2ec55e1e1f6ec58e114841ce0127d14df4f67d6dc354279db8af949db7df5f2d9d115ebd8b524c4d70844bdd3806238d3461684d32be2dfd27f5c15d182bf82d0edbb6acd25880eca9ba222c67a4c2cc1ead472c1d0a0cdc1975700
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ef93752cede69525d8f9f269ba2e0454a5e2e6eba3f876e6963660d182092a6e6fce627c6e21827567d0cec255bbd1f444608fe23ed5279027b801ee1081c7760ed4e76f0322b61c003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x91924041101880ca2401013448120268880404123048081407101a100620282192404000284082207101b048120201014404411008080c051018180e203648044040000000c000000100006102030144041102880e0a6090121002202649084048521080992031013240a202821024040000000000000008400a202
  | 1 => 0x1c206c92048080003081b04842024880c4050132480822031012040620240814404c11048098a62101b44842026490a4048100880982031013040a20264882404850188090a05101304022020100c4050032480882031011040a20242804404812008090a421018000210268900404410088099264101c24c1202
  | 2 => 0xc4103000802040032440c00400810000a103001082040021440c00420818008110200082204003244080060881000851026090a4040031440e1060901410c120280908404c910080a0a6490120006202001902070831480c80031011000a202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8080
  | 5, 0 => 0x2408c062e58a9426488901a3c10e0a1068c162808612200870c14203
  | 5, 1 => 0x2070d820244825488d1214004e1f3638f1d2a48e0c3608d0b166428d
  | 5, 2 => 0x1a3479e583102f4c2c2845cb56193c1d32b26a94a81e0939c2a49301
  | 5, 3 => 0x6e186346c086b502c581f06b028462c073468cc68d641c11f06c582c
  | 5, 4 => 0x46a0c07e7010d34f83bd78d1d8104e8fa62a0c6b1600cb0e2c29cb8
  | 5, 5 => 0x1cfe42304406818ef409e7a8cd1b8c062812b10d240c34e02350e11b
  | 5, 6 => 0x490f31600470d1e8cb4b1606523564c1197e3071120d8fc90235593
  | 5, 7 => 0x683dd12564c124161cf83
  | 6, 0 => 0x95346160458b16a4068bf483468c03426029b3678e9b39ece493464c
  | 6, 1 => 0x3386d47e347011a046d0a14274c493e6d07a3461602067d4a7426cc
  | 6, 2 => 0x489008e049008e8750653025aaa4483aa3f494a9d548f65561d3ead4
  | 6, 3 => 0x4830b16ae9120c2c30b019a30b4da761257055de827ef46164830b16
  | 6, 4 => 0x43673f48f4701af38b0e9c30b0e18580c3a130602053aace9f5013f
  | 6, 5 => 0x7b56b54185aaa47a0abbd48041589b4410da8fe74e180a7cd1a34602
  | 6, 6 => 0x2d386ce1a36a3f7a39f821804b43489068d7b51fd304fde810351f81
  | 6, 7 => 0x4da8fc7537a066019b381249b5de8c2c31f8c
  | 7, 0 => 0x68d1a3468e1c3468d1c3468e1c3868e1a3470d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 121 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 121 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 95 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 95 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 14 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 17), (1, 33), (4, 36), (5, 37), (12, 44), (13, 29), (13, 45), (20, 16), (24, 16), (21, 17), (25, 17), (21, 29), (25, 29), (28, 29), (40, 32), (41, 33), (52, 36), (53, 37), (40, 44), (41, 45), (60, 44), (52, 48), (56, 48), (53, 49), (57, 49), (53, 61), (57, 61), (60, 61)]
def r1sG : List Nat := [0, 0, 1, 1, 4, 5, 12, 13, 13, 20, 24, 21, 25, 21, 25, 28, 40, 41, 52, 53, 40, 41, 60, 52, 56, 53, 57, 53, 57, 60]
def r2sG : List Nat := [16, 32, 17, 33, 36, 37, 44, 29, 45, 16, 16, 17, 17, 29, 29, 29, 32, 33, 36, 37, 44, 45, 44, 48, 48, 49, 49, 61, 61, 61]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 15
  | 5 => 175
  | 6 => 144
  | 7 => 17
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdfb781f8c4b6b751c4580699b8967932b7596a71a402cfc46f20ac465b1806fb42b6134c4257629438023bde3695d52d363cd5942e4e1b1d0b781e41
  | 5, 0 => 0x4a386d484a2d69004a08f71749cb2fda491e362c490403a048a7358746ed18b745a9e69543039db142f70c7242d29a89426b12b74118eb3540fdbce53fab61433c1804d73b5baf0f39c74c7e396f392d38a1b82a36e1d29b3165f45c30f13b0130287a242f5f789f2f349eed2f0c59e62ed5ee352ce02ac32bfef5df2b755ee62b51cb632b4e90c62a2f97ce280514622670b1d1231460ce22db7bff22691fce21e2c53d2011ff711ca8e4481bd2070417fb30b616a21e3b1665bdc9158d88621435a1ab13ffe503127f3b19123c07f6115e58241155832b112719b60f2f613b0e47204e0ccd5cc40b6b2db80b48de8b0ae0e61d09c61d1309844875076c829d
  | 5, 1 => 0xbe12207eb832bab1b8143826b79335e5b76e9528b62091f0b488cbf6b20a464eb1601ca4acf3beb0ac9c7842abbcfc7ba9636205a94decc1a81217afa6acc1dda4dc2004a4869feda394194aa2249b76a1c5eabea13231499e30f3b59db7f1b39c81f91998a88e9c96045d5794a17a368e2502d58c88cb6a8b8aca6289c6920d896a89b38551f3ef84546dd47fc35f137e4549697d69c49d7906e0f77850e9d176a6b995746ede61735964f5709091936f43955569e5654468b55aec6862cdc167329c1e6621603a65dd61e265b0464a654f866164e89eda63993af0617efe5e5d5b6b0c57395e09567eb54d530d56d652aea61e4f6e9f844b77d0a24b426b99
  | 5, 2 => 0xfdc2bb0efd544cf5fbdcebb3fb692098fb19ee34f8ddaf84f66f8266f4121414f2e4ae48f15e3fc4ef5860cdef18e3f6ec30d88be9c3cb3ee6faff08e65da430e28d6eb0e2186080e0346a01dfb45692dfb3de4dde0ac5a6dae5e0dad6d46918d67029e7d611792fd4063ec3d3af844cd3070983d168bb2bd131c019d10cb2d1d10a0a73d0ae0219cec1c5d3caa7d98cca4febc8c9fb638bc941c794c7e68c08c7038bbdc5487d0cc4ec74b2c240d00fc223f3f5c1e21f57c04a595d
  | 6, 0 => 0x7dffc10e7d69c49d7c198fe07bdf91897b80e0d17a1ea62279bff56a7985f71377e32820778349ad744bcd4e70580279704f405f6fbf536a6e66862c6e0a7dd26dfe68036b5f37666685bbcb66096fec5f3e9b10546d31605001e8374af5bcab4a9ddf6a4700022045ab9a48449839e44441741443e2c35c43bf601d43008fa740bda86c3fb6bc29399ca66b393df5b3382135f537bbfe18358d480d34d6177a343d686b332976b232ebfd3a327c7d0432624a782f9ed8a72d7c684c2d299f7e25a9ce351e0f59af1bde04401aa932a11886e88916d8fd21163e719b145aaf3b0d14f4620b3dd6070afefb0508c106de05304ddc018aaa50003f100800006513
  | 6, 1 => 0xe72101e6e68852d7e5b63f85e4c76770e23bf65ce1c2782ee0a604e7dff51e1cdb02d8fad8b6a7a5d857ce59d7f91da1d614e71ed5fe33e3d5b63666d3d4dffdcee29adbce63bf5dcd133ccacc37903acc3269eecab9a254c9f4a8ffc72d62cfc3198f3ac164af82c0ca2c5ebf6964e8be12207ebdb61824b80761e7b2b79cd3b061d295aeea3562ad526f68a6e0c42ea6821376a66dc3a1a4dc2004a44567b9a05639b79ff788ff9ed5c8239de712ce9ac0860f99fbd4bb986661ce9852f4fe9816f0069435fb989360afdc93562730928b07269130054090b5a53b8ece00c98e72be008c7e9ded8b84ec7a8b7f2d768b14505d857113ac7fc35f137f346c79
  | 6, 2 => 0xff343c92fbdcfa7dfb7e49c5fb534a36f908b37af68c5e80f66f8266f64c7153f62dadc8f24fe464f22bfdbbf18ea2a4efbcbc5eebdda1e5ea6c2061e822043f
  | 7, 0 => 0xe8865fd0e335c3d3cc9e836fc7ac3e4dc50133acc2be4c71b9bca21d938a29818cff9f0a788d0285782e51cd6c6cc4666921a5eb6888f6dc66c80b7530ead96726460bbe
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc03030030330300303c0c0c0c0c0c00000033003300330000cccccccc00000003333000033330000c00cc00cc00cc00e222222222222222
  | 0, 1 => 0xc0c0c0c0c0c0c0c03033030030330300000cccc0000cccc000000033333333cc00cc00cc00cccf3333333333300008c008c008c008c00303030303030303
  | 0, 2 => 0xcc00cc00cc00ce2222222222233338800cc008800cc03030000030300000000000000000cccd0331033103310338888cccc88880003300003333000033
  | 0, 3 => 0x88cc888888cc888b333333333000000ccc0cc00ccc0cc03000300030003000cc00cc00cc00000303030333030303388cc88cc88cc88ce323232323232323
  | 0, 4 => 0xc0c0c000c0c0c000003030000030308888cccc8888cccf333030333330303c0c0c0c0c0c0ccce223222322232223cccccccc00cc0002222222223232323
  | 0, 5 => 0xc0cccce323000023230000cc00ccc0cc00ccc2020303020203030ccc0ccc0ccc0ccc33333333303000008c888c888c888c8b333300033333000
  | 0, 6 => 0x888888cc888888cc0003333000000008c8c88888c8c888a222323222223232ccccccccc0c0c0c2030203020302030ccccc0c0ccccc0c3333333333003300
  | 0, 7 => 0xcccccccc0c0c00033003333330033330000cc000000cc0303030303030300000000c0c00000c0f333330033333300cc000000cc000003030300030303000
  | 0, 8 => 0xcc000c00cc000c03300330033003000cccccccccccccc030303333000000000c0c0c0c0c0ccccf333333333333030cccc0000c0c00003330000033300000
  | 0, 9 => 0xc000c000c000e222222222332233c0c0ccccc0c0ccce23222322232223288888c8c88888c8f3330300333303000c0ccccc0c0cccce233000022330000
  | 0, 10 => 0xc0c0c0c0c0c00000000033000000338888cccc00000002323333323233333ccccccccccc00000303033303030333cccccccc0c000c00000000000333333
  | 0, 11 => 0xccccccccc000c003300333300000000cccc0000cc0000000330033003333338888cc888888cc8b3033303330333030c000c000c000c00303000003030000
  | 0, 12 => 0xccccccc0ccccccc0030003000300030cccccccc0000cccf333333303030303000000000c0c0c0c000000000330033c0c0c0c0c000c000033000000330000
  | 0, 13 => 0xccc0c0c0ccc0c0c3333333333303330
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6089084063c48d4043c48c4140878940e3c88d4041c791406407804061c00e4062440d4042440c4042c280414084884061c30040414004406080804
  | 5, 0, 0 => 0x60838f44a841071e0145020e3cb283041c7a05060879f2ea78107002141823a700283046c0085060839a00a0c119105d41821e60ba83041c7965061c7951aa1c7801a4d4380103462871e500135
  | 5, 0, 1 => 0x61d2881aa0c1071eb941870a006a8304b47805060838f58a2812b380155020e004282363c013506083a910a0d407280141820e013a8a0e3c026506083a510a292071e014502360042820e8c0135
  | 5, 0, 2 => 0x41c7a56ca0d68f003541871eb06a83041c7b55621ca0018a0c1071ed145070a006ab3041c2805060838f64a00182122101ab38006a8a0e14a00504ace0018a29887280158020e1402820e3c02f5
  | 5, 0, 3 => 0x61c7b41aa28107780145023614028a821c7805143ca002ea2a0071e015f820e00428a041c7985060838f3ea0df0f00f541820ef00283046c2805061ca0076a0c107322141ba72e00283041c7b75
  | 5, 0, 4 => 0x140a30f00a0dd39002162820e140283043d297554c439400a0858f004d43c41e006a83041c0435840838500a3c0171a3155020e1402830e3cc0d5041c79818a1c7a51ad9450f005c6a83043cc095
  | 5, 0, 5 => 0x608c082ea0838010d941820e8c028a0e3c00d5061e6804ca2838f2801418f4a5c6a83043e6175060838f96a08380104d41ca0e0042aa043c017506c438092a0c10f905d45020e021a83051c0085
  | 5, 0, 6 => 0x540838f00a0cd8f003541071e0282831e64b8d5043cc9718a281071e9541820e3e4283047004f5041c79626a1c0081ad945021e64ba8a481c0085141ca1c00a0c1071f3945020e8c028304e00175
  | 5, 0, 7 => 0x6083b800aa838f003569820e3c0283041c052506083b510a28100105d45071e946ad1041c0085000c10f1280838f4a3141820e3e628a363c00d5146c79400a0c1075c2141070a009a9e0e3c00d5
  | 5, 0, 8 => 0x61cc081aa083b800314107302062820e3d2d557e0838f00a281071e6541821e00228304604885060838fa8a2838f012545020ee0028a041cc08506004171aa087802e4d4100105c62871e9468c5
  | 5, 0, 9 => 0x1e00b8d6ca0c105005d438f4b546ac5046c780542087802ea0c10f122145020e02ba8a042c78050608380aea0c38f323541071e646283723c0565060858f00a087802ed9418770006a8a043c0045
  | 5, 0, 10 => 0x2838010356f071e006a83043d9175141ca0010ae9c8f0031455d0e3c02820e3c01351408780b8a0c38fb63541b12800ba8a74e47805060ad00b2a0d207016145020a00ba83041c4885
  | 6, 0, 0 => 0xd8872801400a041c2805000c12b380140071e006b65061c7801a998003041c280506c41072801af83041c7806060ad071e0181071e006b6606083b90021a28a041c7806060838f0099a283041c780684281071e0181a4041c7806
  | 6, 0, 1 => 0x60958700218003041c7985061c79c003581071e7000c6002810f005d4503041c0086060838fc20181821e00b8d606e810f005d8182821c780606095b91e0181821e500176060a0071e0181820e3c0606140838f380181820e004596
  | 6, 0, 2 => 0x140838f28018503041c28060608380105d81820e3c06360608780105d81820e3c0566140839b1e0185020e3c0136660c107002181820e3c0626600c107002181820e3c04f6000c7802e3540021e00b8c5060838f004d81b1041c0086
  | 6, 0, 3 => 0x6901070021800a0e3ca005041c7801a3181ba0e3c00d6740838f003181871e5000d6041c794003181ba0e3ca006061c7801af581820e50e006c80c107002185020e3c00d606083801161853a041c7806060838f700181820e3cc086
  | 6, 0, 4 => 0x79c1071e0185020ee47806600c10f005d801e041c7805061e68f00358003046c780506c410f005d8003043cc975060958f005d81821e00be66001c7801a317283041c7806060ad0700218503043c0176002838f003541820f347806
  | 6, 0, 5 => 0x60838f0125800304004175000c38f4a3541871e0040d6041c780103195020e3ca00600a81071e0141820e700086061dc8f00358107723c00c6ca0c38f003581820e3d28d6140838f00218003041c7a55002811b1e015983043c0176
  | 6, 0, 6 => 0x14c01071e0185020e3c2806140c38f00358531041c7806060958f380185030e3ca00614095871e0181820e3c2806000c1071e6541ba041dc006060838f019981a8041c7806000c10770014003041cc0850608e871e01b403041c7806
  | 6, 0, 7 => 0x608380103581ba041c0086140c11b1e0181820e500086060ae871e0181820e3c03b63c0c1071e0199830e3c00d6600c38f003581ba04e4780606c438f003598820e3c00c606ac38f003581b10e3ca00604ac38f00318533041c7806
  | 6, 0, 8 => 0x6f838f003581871e00b8d6041c7802e3181821e00be06840c1071e0180030e0040d5000838f004d7203041c78060008380103141820e3c0586540c1071e018182d21c7806140838f005d81827c1c780600281070021400374e47805
  | 7, 0, 0 => 0xc10700215983041c7806600c1071e0181b1041c780606095871e018503041c7806060838f002181820ee47806000c38f003540020e3c00c500281071e0141820e3c00d606e81071e0181820e3ca006000c10f005d41820e3ce006
  | 7, 0, 1 => 0x1820e3c0176
  | 8, 0, 0 => 0x3041c7805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd5cf5702affaa0fab32a800a8c2a00fffc0003fccfe008102073de2a79ac
  | 0, 1 => 0xab32afc150055f000cc07fc000ffffd5cf57ffffffe0054cd5601533540f
  | 0, 2 => 0x2a30a8fde2a79ff50cd4702accaa00000007feaccaa7f78ede003540d43f
  | 0, 3 => 0x7ab9eeb3fffd400ffffff0204081c0d5cf5002accabff7ab9eefdf3b7daf
  | 0, 4 => 0x54cd500000001f078ede7ffffffe0fab32affde2a79affffca801e2a7daf
  | 0, 5 => 0x157fdf087c00d5cf57c0a0829f0ffffffc3fffaa007cedf6b3fccffc0
  | 0, 6 => 0x78a9e6fc03300007ca9f6b1e2a79fcfffeafc0a8c2bb0ff33ffc3fffd5c0
  | 0, 7 => 0xfffd5003573d5ff00cc0702accabc000cc003ffffffc0d5035002accabc0
  | 0, 8 => 0xd5cf5003573d5c0ffffff02aff000054cd57ffffffff0ff32a803fccfe00
  | 0, 9 => 0x3de2a7bbfabfeaffdeae7bbc78ede6bfffffe0054cd57fde8c7a00
  | 0, 10 => 0x54cd5000000003f78ec0001f3b7dfffffff801533543ffffd50000002bff
  | 0, 11 => 0xfffe07035730000ff335000a8c2bff78ede7b3573d5cf54cd50015005400
  | 0, 12 => 0xffffffc0a8c2a30fffc07fffff540f0001503c0002a3fab320700a8c2a00
  | 0, 13 => 0xff33ffc3ffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe1c38703803e08ae1f387c078f1e3ffffc05ebf80fe85ffcfff3fe2af9ac
  | 0, 1 => 0xe1f387c07fc1f7501fc05e8000fe85e1c38703fffffffe08386007831e0f
  | 0, 2 => 0x1e3c78ffe2af9ace1c38703800e080000000007df1e7ff9ffe7fb80fe0ba
  | 0, 3 => 0xfeabfeb7fffe1fae1c38703870e1c0e1c3870387fe1fafebffefffabffaf
  | 0, 4 => 0x1e00781407c0170f9ffe7fbf83fe8fe1f387c3fabffaffffc7dffe2affad
  | 0, 5 => 0x7817f80fe85e1f387c387ce1f0e1f387c3fffe1faf8abe6b3ff0ffc5
  | 0, 6 => 0xf8bfe6f807f017afeabfeb7e7ef9fcffff87eb82ce1b0fff3ffd7fffe1fa
  | 0, 7 => 0xfffc7dff87fe1fa01c0050387ce1f0000c002bff0ffc5e0038203870e1c0
  | 0, 8 => 0xe0038203870e1c0ffffffff87f017a1e0c783fffffffffe038203800e080
  | 0, 9 => 0x1e0c783fe2affade1ff87ebe2ef9bcf8afe6bbf80fe851ffc7dfff80fe85
  | 0, 10 => 0x1e0c783c00f003af9fc05ebfffffffffff87e878f1e3ffffc05e80001e05
  | 0, 11 => 0xffff87eb87f017afe03820078f1e3ff9ebe7b3ff3ffcf000000007801e05
  | 0, 12 => 0xfff3ffd400c0030fffc05ebfff1f7f000078140001e05e1f387c07801e05
  | 0, 13 => 0xe1f387c3fffe1fa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 106 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 106 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 106 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 106 then wireAt i else 0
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
  | 4 => 4
  | 5 => 265
  | 6 => 240
  | 7 => 18
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb1601ca4977a033861b825fd2f5f789f
  | 5, 0 => 0x3b1ae6b83a9e9c543a989feb3966c50338e83da238cb9773389edeab388f9f0b383bd1dd3759eaba3671fcfd36089fba34d1d52932e08de731953ae530ead967300a6cc22fbf76342edd0eed2d8e20c52d75a4bc2c8374772c594f262afe16d029d0e716288ac710288919a6260e119125b192be2594ed48255aeae324a7c8ef23678f5e21d1645921621fbf213fdd101e7b36301e3ea0381e0f59af1dfaa2761db43f671aa932a11a09808218468d6f16f1d12816d8fd211641c397145017b211e1968a11d113600fbb749a0ce4d2f40b8311020a105bd40a0097cd083c7b05081f9eeb07ddca4d078b4f37075297f405dc2d3504e103b603a67a4b00cd5e4b
  | 5, 1 => 0x76e6845d769cd1b77517cdda74faf1c074f58bb474b91d227496dafc740efd7570fddbb06d2bd0586cd8a0e76c6cc4666b8c57c16b6954fb6b442ed368fba30d68f78fbb68d54d9567f26dc266ad7399653667d861128a2460746da45ffc3f905f0a98bf5e03e53c5de4586459dc2d9659c738c85971662d55f190995592dfe15572b6a65423737953f5cfde53c95121539142c952ea597b516e9a2e504427885042a0434c5e5f904a383da049d1527a486f876948503797478011a84712da574615ecf344afdd2a448d24da426fd70a4228ddd941ca2d2141392adb401e9a303fb6bc293f539aab3f00cc063ea21b4e3d06ba2c3ccd1dbf3c9d8fd83c166355
  | 5, 2 => 0xaf589e78af35e628ae95cdc0ae56697bad526f68acd19f27abe1ec29aa1d3045aa167e53a9a98d54a91586b6a68a230ba655fdfea5a60e5aa5893240a5475da2a50643b5a4353d8fa427ef35a37458c1a3162a9ba2e021c5a23c11a6a1dd60eea1ce60f2a12a3c9fa0102dff9fb4e36c9e9d4b659d3508ff9c9ac9099b336be79ad4bb2f9a69739a99fbd4bb9985d03b9934a1fb986661ce9833e73697e650a6961bd38795646c7b9356273091737b9891581409913005409003ac318f19e1228f132dc88ece00c98e12c7398da9384b85da19218485e9ff845371fc82bd0fd682aad4de825e5f1e7ef952d779f9b34f788d0285782e51cd77ac95e0771a58de
  | 5, 3 => 0xf78a4b70f75ea2e8f72d1440f4e5e058f35b23eef2fc7336f1296e55ef45a989ed65d124ecdbb786ea6371c6e9fdb248e9c2ef6ae7fb4921e73ae5cfe6bb8205e3e339b9e3d67993e335c3d3e28c92dce255572edf9e4d02df852577deb20695dcbb6dfddb720a32d7dfd7b4d7b95473d7735aabd717920fd5c10448d4e63ca0d4c37e0fd3b16b01cfe13581cfc23d03cd93108fcd345fd7cd290989cabd153cc9c2e27bc8866719c7828966c653a68ec5f2acfbc3198f3ac2cce36ec26e32b6c172d270c09a51e7bf4fc498bf1baabcbdc95202bdb61824bc6c2163b6aca54fb68c3c89b524fb9fb31848b7b30b7e19b05f40aaaf9496e0af858b58af77bac6
  | 5, 4 => 0xfe4ece6dfd49ac74fd0db40cfceafbbcfc1c3ce6fbf533f7fa86b4bbf9d220c4f99701bd
  | 6, 0 => 0x473ecbde466987324637ada74607d76a43bc545e438ca306437d8b7f42e5c3df42a3d95b429af5ec428713274149bbcb40a3b38640455a1f3d7edb8f3c194ee43848117737f6284336c585c03518ecbc34e41ba7327939dc31a0703c31953ae53159427d31368a2d2ff1d6852efcc05d2ed2432c2ec86fcd2e2278742de2902e2d3836de2c9b71eb2baa315927a6b25f274801a72574fcc624a78eaa241d2fd823b7f5d722ae94ed2229de4b22023a5521912f3c21232dd12100ebab207b33cc1fd043d51b8674401a81b71a183b55c517a2a6b615e1bb4f145db8a3121598db120450360ef334200b8b0e6408f8b390075297f404c36f2003b5e5e901fcf090
  | 6, 1 => 0x87dcd13a85a6bbcf856ec4e7848fb5f9827b89de8268ca73817645f381357f0280b476ad802e4f707e1ce0eb7e096c0c7d1812c87bc684d17bb833497ad1c2707aa3c0637a391361799e7086794d8385787827fa76c5ee2776ade485747577fd7445d9ac741ae38672c4da7d71d7fc4b70235e056f6675296ed843656cb46a0c6c091bb66921a5eb68d651f767f91058674d25b66711cf2a653667d8648c8d736455fb3361c1332d619ef1075f542ded5e540abd5b9ff6d759e07bb9595dcf5f58b410995842d63c56955d3e54a275ab51b16e514ecd458b4e47719d4e2ffb6d4c9261e14c65983e4c06e7864b29f2c94a751f1f499f19ae494068f648cb8ba9
  | 6, 2 => 0xd1191397ccee59c2ccb48c12cb6cbea2c9f928a4c9dab419c99fd69fc7d0788ec7a5af52c6cbd1a8c57e2f84c17980f9c13e1e8cbbb03a6fbb1f5e62ba3c75e2b8be70f9b70e598cb6aeae2bb67a6c83b61bbbcbb5810d73b4e69fc1b447dafcb3a11441b30bcff0b0b46aecaf7648c1af2a4383ad8e852dac092051abd57362ab5134f3aaf972f6aa5a2e64a9550c6ba8c1066ea7305970a5e25b97a53a4606a4d17b18a18e9830a0ffbe869fbd8aa89fb4e36c9f9677639f6683e59eafbb8f9c3dfc3398cb39c298c15e1497a00faa97443339938a2981924f73ad9132a1138ee576f98e9d0f008e58c91a8cd8e3ec8af957958a3d1f0a89de6e52896e74d7
  | 6, 3 => 0xfffcab18ff18b6cdfbf13dc3fb439ac1fa367c55f71871dff6b9c127f4e5e058f47ae760f3ab496ff34c98b7f1fa7d4df0f73589f0bb3d21f09884d1ee3f4a8eee343dd0ee1b43fded448ad2eb0c2bfdeaf833c0e9f311c7e8865fd0e7ad1545e78b0b50e7146636e708ad03e6a9fc4be6804f56e5537acfe4f948cde4d6f76ae2065f60e0048941df966d64df4e441ede4e9ff4dae86ee4daa42842da226944d95c5ad2d8d4ca31d6b15031d5faf238d55fbb98d46e68f6d3798aa9d1df93b0
  | 7, 0 => 0xe3c1d732e054aec2dda09adcd3b21256c57e2f84c2a4578bb479dde1a323d1d676e6845d653667d8433ec291390efd9136487f012f8f29321e3ea0381acbddc71944d73e145017b2
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x6490a400060388018a031003240a2000100c400c920080000640810000a10268900400000284020042900404c9200801924000001840800070813448420042908401043248010801100000c41020501c400000000000405100048c92000101c40041100801a0051002000220000000004c9018800000000094002200
  | 1 => 0x4201c4008002880100071003248420020814400410388018a0510032441200200144004003880192629003240220064880400000184000c05100144022004000c4010121080182051002040a2004081c4010532480000010802140a2004281c400121048008203100324c12002080440081200801924090010484200
  | 2 => 0x30440000628800008110000082200000384000020080000c91000010a200002004000042080304062004080c400850188002205100314022002000440051028800a24010030402200408044008500880122011002100a200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4080
  | 5, 0 => 0x2e58a94262899224445061c3008a203c70d182c509101c305080c182
  | 5, 1 => 0x4a2c51114705244688d21407cb1e3a4ce06366829918289862660880
  | 5, 2 => 0x6028b835eb87180640702388871234b459058ace2a52294272228aa6
  | 5, 3 => 0x14e04886e1db1314545086a6018168ccd8f1439481026cb8e64a589e
  | 5, 4 => 0x7a18b340a38511784c09c306491a34c851132541bb18e8bb2162dc95
  | 5, 5 => 0x881c7812d0da0c1d0854102244072088cb4143a03f143cd03022c9be
  | 5, 6 => 0x441499576e898a0a28b9026c989e706c0881ca4b022f19a111426288
  | 5, 7 => 0x32a4a9627812246040831c04113222838e911c9a21428901144c186
  | 5, 8 => 0x1c6330f34352c782
  | 6, 0 => 0xa458516a540c831544b039ea45509d40c169f381a906626a906c81b2
  | 6, 1 => 0x1406acd9f5091652ca953534284da146850064891615481cf142888a
  | 6, 2 => 0x185a81114c850114a450352a41960338883520c532525a956065a901
  | 6, 3 => 0x15581836540181aa62854534eb162d3e9839d540b20352853a829916
  | 6, 4 => 0xaa06832140eb29a2c8181060d94d524ab3252a54981551901145a94e
  | 6, 5 => 0x74c1d09b401910356951240c0d302a6696a4069a907401b202a5950
  | 6, 6 => 0x140450aa0c9916a13cb523139950a4c81d1ad40181aa46a16a34c083
  | 6, 7 => 0x6a40b2645a929a05a9012c2a903
  | 7, 0 => 0x50a142818a062850a062850a140c50a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 2 => checkCutEntry dom_29 roots_29 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 15 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 175 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 175 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 144 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 9 := by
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

theorem low_61 : Lower dom_61 roots_61 goal_61 9 := S_61.noCircuit

namespace S_62
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (2, 6), (4, 6), (4, 36), (22, 6), (10, 14), (12, 14), (12, 44), (30, 14), (18, 16), (20, 16), (24, 16), (34, 32), (40, 32), (34, 38), (52, 36), (54, 38), (40, 44), (42, 46), (60, 44), (62, 46), (50, 48), (52, 48), (56, 48)]
def r1sG : List Nat := [0, 0, 2, 4, 4, 22, 10, 12, 12, 30, 18, 20, 24, 34, 40, 34, 52, 54, 40, 42, 60, 62, 50, 52, 56]
def r2sG : List Nat := [16, 32, 6, 6, 36, 6, 14, 14, 44, 14, 16, 16, 16, 32, 32, 38, 36, 38, 44, 46, 44, 46, 48, 48, 48]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [68437050134544]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 5
  | 5 => 47
  | 6 => 38
  | 7 => 8
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7acfcab470920b8e4ae2fe3b32449bdb215fc337
  | 5, 0 => 0xffee6ca9f9f6bf98edf0d032ecd36ca7ec1fb874eb6a4318e2ef6c0dd58e6c06d56d8428d2db991eca5109adc9113045c1e4053dbbb0f730b6ec4358a8dab86da6d151d9a698f08fa510d1f9a40f8dd1a0ce4d00990d666a8e15a485871236478076b7d072c798205ccad9305af9c17250410e8d438be6704322e7623a86b0353a00af6f38ca7ae437a2ac2d359d0d1e32ddc40b2ef396962eca552c2dd2b8ff2d9675162807dbaf22d8c35c1bc24bfe1572f98d13eadaf711069834
  | 6, 0 => 0xf4d74702e84d7c5fe7de3c41dacb947acfaf19ffca011d10c56253a6b6cb362eb497dc3cad7f675faafdbb949e6b76bc9d6e51559c381cca964b65f19373b4d791405ae5904b06e985fd3e0485d4c82284dfda7981820d8779086494515e72184f8d5a5a48e9f6c23ea55e613e288b363db166953330c951316c5d4a2d5e13cc25a53f2c226651e714dac7c20ad405f20a069275087e73df
  | 7, 0 => 0xe96adfeab9f5ec8ea92b7524a213004790cbb5b285d3f3cd1a38d81418057e22
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0a0aaaaa0a0b5555555555540002aa82aa82aa82aa80000505000005050aaaaaaaa0000000154015401540154028280282a8280282c444444444444444
  | 0, 1 => 0xaaaa0000aaaa0000000000015556a2a2a2a2a2a22225554555455544444aaaaaaaaa8a888895554000155540002aaa2aa22aaa2aa25050505050505050
  | 0, 2 => 0xaaa0aa00aaa0aa015555554155555542aa800002aa8000055555555050500000a0a0a0a0a0a0a0b5401554154015542a2a22222a2a22225500550055005555
  | 0, 3 => 0xa0a0a0a0a0a000015541554155400002aaaaaaaa82800000101111101011111aaaaa0a0aaaaa0a000140014001400168280000282800000000050500000505
  | 0, 4 => 0x282aaaa8505000005050000aaa0aaa0aaa0aa015555555555400002aaa22222aaa22225555555555555050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x18a30842ca2484187140418500440c20404
  | 5, 0, 0 => 0xdb2806943282453518a1404d4608800450c2640614329701350d6548015428201350c50133d4329220052ca09121432894485290200394614800f528520039462823485
  | 5, 0, 1 => 0xca151214348800f51820133d4a0804ce518a40801602827c0519b28501436c500f518a788014328501851855480146148640574a14801461c220050c500f114328221c5
  | 5, 0, 2 => 0xa08802550c7080914609901351870804d5d28201350db15501431ca140518a8c801436c5640588a14801432850045088640394628801a50ca845214320068f5
  | 6, 0, 0 => 0x18a08800e6006088640501d28220050c22003c460ca0804cf618a088013600328801a50c22004cf6806282200600628201350db28520060030804cf50036ca14050ca155200600608800f500a08800e5
  | 6, 0, 1 => 0xca14801360db282013600328501350ca14800f60d6285200619b28220060032824485006285200500329720050db08800f600314800f50ca14801a60ca09901360ca08801860c7282013618a0887c06
  | 6, 0, 2 => 0xca14864060c728220060ca0804e460db08864060ca08800460036c26405
  | 7, 0, 0 => 0xca08864060ca088013600328201350ca08800f6006282200500308800f50db28220060032852005
  | 8, 0, 0 => 0x32822005
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff33ffff8837eb7f0000198fff0004f14f017fd4ce6aa664
  | 0, 1 => 0x670ef800077df75cc9fffe64fff7327cc7883ffffc8b30bb8
  | 0, 2 => 0xdfadf07fd7fe3663441fff400a67a23cf14f61f75cc93c53df
  | 0, 3 => 0x5985106fd6883ffd44104519bf98fdc102901d6614400ce047
  | 0, 4 => 0x2bbf401400dfadf07ffe883f77cc9ffffb8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03e01ffff44c7f07f83f83fcfff0890f00f0000c0042a82ec
  | 0, 1 => 0x1ff1ff0000bb07f07f83f83fcfff1ff70070047d07d83f83fc
  | 0, 2 => 0x1e01e07fe7ff4000001fffd13e03e018fe0ff05505d83c03ec
  | 0, 3 => 0x1fc0880fe0443ffc225d57d13ffcffef01f00c000000006002
  | 0, 4 => 0x3ddbc01c011fc1e87ff84485505d9ffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 38 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 38 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 38 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 38 then wireAt i else 0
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
  | 5 => 108
  | 6 => 174
  | 7 => 27
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x916422c290cbb5b28fe1e16187a1958d87034efd85d3f3cd81b950a280f700db7f8b7b1d7eb338177d2b198178cd5c51778221ef77453dbb75f683a575a4af116c8a600a6711c9a360c3be5b608d42d15f02f89f5d31e0e15be37f315ad6575b53b36bf75259807751a450c5515e72184e33bbb84cf4a3434963b7ea4863fee946bbf2b9467a3e5d4240cc864165e1303f12d4713eadc2b23d6c3d043d35c17a3b029a53351eac31300ad86e2e4ccf6e2e1a7eeb2b70de0b282dc8122322bd0621a0effd1de553e61a7e0499182945ff18057e2217ab18fc16a92e181622fa66141480090f8642b40cf560600c99170a091cbe2406e8d025035b6c16003e2bc0
  | 5, 1 => 0xff96b846fbbc19f3f4d1c4a8f34f8347e9a6cd2ae35a5782e340d439e233ac63e16fbc7bdb10c0ffda43c4afd7a5a397d541e516d30ba934cfe1cc20cf93c8b6ce5bb87cc8c8371dc60b17bac439fffcc106a9e1c0d02e57c07e59c3c0253bf4bf4075edbda26860b448b408aed0d5b3ab12d7dca92b7524a7ae85b2a6bd29e3a20ab96e9f55f2159c24dda89be8f4969a60d6009a4ae7099a439af5984e780d9732a1649712f7899320af9192038911
  | 6, 0 => 0x5c9b55a65c0800fe55f2e82055e2059c555538ef5520dbb94fca9d954e0866dc4d54d3a94ce1e6e64ca594904bd84eaf4b4bde274a5d770a4a4c78a8497959324968b5bc46bfb8ca41add2ab41782dc63ff088943f087e6b3db5c4253be4ac673bb55b303b0dd7453a7cbc83389af75a34c45edf3430462c33f5626831c95a622ea292302d8b32a72c5f233a29fd525228d6cd9d27dd5e9b26d2e27b26459eef259be3602343643822ae17d321100a46203b37e81e20ac6f1dec13431dd81ac619b565d918c456a217b655ee16cb009516bfa5e9154376031110d12210c692c60d93b3c00d675c530c99170a08d9e42a07715fa3058c53d105785b54048e02e5
  | 6, 1 => 0xb2360148b05236c4afb786ceaf9bf0daaf3f809fad8a966fad39bea2ac1b3a35ab1d8c6ba9e7e043a7750058a403bdbda292d48aa2130047a0ac58cb9f91547c9ef53df79eb9aac29e8d53559e703c399cef1a329a82d3de99ffdb2c99f2e1fe979de81296dfc12d95b3f9e79560467f93787a5491ff336591b556ad90f8d48d90cb0ee88fe1e1618ee57db68ede7ff18c26b56e8be7ff488b32a04a8a2be4648a016f89888f6ed781a01bba818518767b96e7e57b62296b7b4d420b7b35d1fe7a401a35786b4f7676a859d5731d2ed1725c78906db4f8616d9d7e926d738d9168cf341767ee39f266a0421165eb53236505540262a5bcad5e5d17965e17858c
  | 6, 2 => 0xff927f8efdfd34e7fbc51578fb00be6cfa9491ecfa80996ff70f6671f65de482f4d1c4a8f34f8347f2756c0eeea04230e797c824e718df22e707fc9ee640298ae59d7575e5223ad3e3655606e171decde12916b5dd789f2ddb726faadaa5b390d86d9421d70f1a9dceb91fb0ca0de3f7c995b2d9c79a7315c62e3ea9c5fa2786c5ea55e1c5cda1a8c4316041c3fae4b7c3c15dcbc3b07b47c312b038c30078b2c2a3927fbd4a6355b9f5ec8eb81aee53b6cffbabb511f2ab
  | 7, 0 => 0xfd6d7d12f9219bcdf438b0ceef945754d1229a47c872f5e8b88e7d9fb0c2758fa4e5cfac9e7b792b9c0899408159b5298145bcac7d2307bf616ad6cd5f32b75e4a8681084a759e843ee011902957f7c720b8053b1a3d9d9115a3a32e12ad22850c99170a02274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x62988402c920080000030812140620164908404d12108080000002324022000018820200038406026210084841200208044009131080602649002048020000000004c902880082649000080a20028900400412048000c071009040a2006481440412324809920310100000000030144040000000e0a649012140e201
  | 1 => 0xc51010010820400200400000508100085102001022000000840000030808000a10000082200003244080064880000851010910a402852108090a62900c04842024880c404d12008000000000848c9200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x51348f45020014f0ce34c2c808a0892070861420840c2040
  | 5, 1 => 0x26076000c5a108e8071467de0dd4dc6da40209961709654d
  | 5, 2 => 0x8508542427a22a535b61330290c3ca60b14e8080a388c08b
  | 5, 3 => 0x3cf58f9d4782882766
  | 6, 0 => 0xbad0b1c70102a6fa6ba5676eb42b2bb2c584a2b12b76aa68
  | 6, 1 => 0xcb0ae8aadad676fa6e0b1af2c6ab2da2c5d7bee3eeaeeb16
  | 6, 2 => 0xb9dbecbb1ba1b28a4f856cac0a9b0259d0acb21b6db825b2
  | 6, 3 => 0xba8c4f769d2fb2baddb2c7700adbaa128bb1baab57c42ce1
  | 6, 4 => 0xb42a96a8f5b3bb1c5da6da9dd29bacae8b16a6ec5dbac769
  | 6, 5 => 0xa9d76bc6ccd658fc8486e
  | 7, 0 => 0x484410f1213e11043c484f3c484410f3c43c4844
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_60 roots_60 7 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 7 s ws hint
  | 3 => checkCutEntry dom_46 roots_46 5 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 32 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_32 : ∀ i, 32 ≤ i → i < 38 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 38 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 9 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 9 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 17), (1, 33), (2, 6), (3, 7), (4, 6), (4, 36), (5, 7), (5, 37), (22, 6), (10, 14), (11, 15), (12, 14), (12, 44), (13, 15), (13, 29), (13, 45), (30, 14), (18, 16), (20, 16), (24, 16), (19, 17), (21, 17), (25, 17), (19, 23), (21, 23), (21, 29), (22, 23), (25, 29), (27, 31), (28, 29), (30, 31), (34, 32), (40, 32), (35, 33), (41, 33), (34, 38), (35, 39), (52, 36), (53, 37), (54, 38), (40, 44), (41, 45), (42, 46), (43, 47), (60, 44), (62, 46), (50, 48), (52, 48), (56, 48), (51, 49), (53, 49), (57, 49), (51, 55), (53, 55), (53, 61), (54, 55), (57, 61), (59, 63), (60, 61), (62, 63)]
def r1sG : List Nat := [0, 0, 1, 1, 2, 3, 4, 4, 5, 5, 22, 10, 11, 12, 12, 13, 13, 13, 30, 18, 20, 24, 19, 21, 25, 19, 21, 21, 22, 25, 27, 28, 30, 34, 40, 35, 41, 34, 35, 52, 53, 54, 40, 41, 42, 43, 60, 62, 50, 52, 56, 51, 53, 57, 51, 53, 53, 54, 57, 59, 60, 62]
def r2sG : List Nat := [16, 32, 17, 33, 6, 7, 6, 36, 7, 37, 6, 14, 15, 14, 44, 15, 29, 45, 14, 16, 16, 16, 17, 17, 17, 23, 23, 29, 23, 29, 31, 29, 31, 32, 32, 33, 33, 38, 39, 36, 37, 38, 44, 45, 46, 47, 44, 46, 48, 48, 48, 49, 49, 49, 55, 55, 61, 55, 61, 63, 61, 63]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [65125580017680]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 9
  | 6 => 157
  | 7 => 166
  | 8 => 48
  | 9 => 7
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xa2ff1743a0f055f79cc54a869547620d85cf5d4d7ec6aece784e36764482e253116a57f5
  | 6, 0 => 0x5f9f27e85f205c275d4e8f7758c95052579653b05418900852b95e4a51bee76f4fea1a544ea2b2394e1193e74af7401448ea7672442b5ba242dca33342a5c75141f2d998403bbcda3fa6c6343d5dc8673cf59fa73c81349d3a8e482c3a4139e7398aa9b833049af5312ae63d2f1bcf072c459f352be26aee2b7670872a96b8872a878b8a2a2bb7202968482a29403e27243488702261b87421bbc8601edd38f31de1db661c405d8c1bdbae4c1826d9a31470dd1313b5db361125f4070fce32ec0d6dc2720bccdd8b0b1419d909ec05400942b70107a4e7ce076e0bec0721a8ce07065e0306f342c506b6b959054e9db304da4d1c029a7e0a007cec9c005d818a
  | 6, 1 => 0xc71ce0f2c4eee10ac3e3198ebd076aedbc691f45b9b2b3f4b980104bb931e345b903f315b8cc17d3b5d749b1b2d6de2bb0d85930b0d7c3cdafb47eb2aed59378ae6248efad7ca1cda7eacc64a67bbc31a5c365efa4eb71bda2ff17439af62e3a9694e7ea955cbaea94d5eef6938dc2bc9180cfe5909d6bcf8e2636518b47032889d85e36895094e7888c133c87c27ba88622449984e597f38038a8ca7f8261f47f7a59137e1f79af7b2c80f875be51af747eb8ff740fd59d7397e2387274536971b095d97141861d710569ce6feb0bbd6f739c716eaa49506e17a4066ca861dd6c4c921d6c3efd036c2c10956a2d8b9a686695f663a748a35ffe6c125fb16502
  | 6, 2 => 0xffec1097fb480c02f9973a58f990ef44f8fd10cdf7829163f5bd6a64f4f4f012f2dfdc22efb0889aeddb106ded013a57ea2c99cae80f2674e56dbb38e5130393e4cba2f1e2bd7a94e104ab5ce07cda5be04d083edc37cbabd9548126d6f6c9f3d6672655d39abe48caa8a3e8ca5b9cd8c9683370
  | 7, 0 => 0x5a06e3f659342ccf5896ffd45813abce57562a0256aa0645544b60a44b2d11db482ca6554822f11945d1eda1457ce10243c5a5e042a5c7514222476e414e70623fc476753f9820e43f313b653c340c773aeab5b93a4139e73a2919be39b1caaf38d7945e362670f833ef4d012e93b2902c0efdf22bb261b42ad2a9b429f2bb2d2822a2ec2498dcf722a6ae642254b62c223fc74c21d283611ea65d111b653d0d1b52fff31834a2371585bdc914d0213d14ab877813fad126137541d9128e14221248963811e1a20b1168de3811465b480c4f927c0b1419d906d33f7406b6b95906974e4705f350ed04e39b7a04c9649b0181d8bf01782383009972b70053bc06
  | 7, 1 => 0xc2ddf763bfec80b1bf54dca4bf54316ebe960651be49b3e6bde1a13ebd1926ecb9720104b711908ab5ff4747b320141eb0a8c81db09ca619ae704613ab738d99ab42c7e3a8923cbda7ff01ada6081633a5f0896ca4d35194a45c0285a381cc34a084d9a59f643e339a3963a498c30bb0971329b995a984309180cfe58f006ca28e2636518c7cbb378835a44c860f74e385eb68b785bc2eb180d3e7547f6dffc67d794dc07d384bf87b13c0fb7aef27367a68cbbd7a14219077d8b58c72214a3d717d774a6f847fa16eaa49506cfa59176cdaee056bbcee7f690ee37e68ff83c268b2c1346877aed8675ce6a4657a7d48649ba7d263fffdde61e76f2761ac3cee
  | 7, 2 => 0xfe9b878afdbc5e20fd1ad84afcaa14ddfaa3a2ccfa4e962df919a8dff7c46fa3f6f3fc99f469d60ff43fe823f0666687eeb92effebffce6feb7e1f2aeaf82623e9a128cee818f2fae72fa73be6061240e507941edbace4cedb27b5cbdaef1085da2eb777d9548126d8326b5dd4ede90ed3e74363d321e6aed024b51ecf45dfa8cee071e2cb9dc8a2cb7c3922c8a12376c4ae0fa4c34137aa
  | 8, 0 => 0xfe64aba8faa3a2cced6973f8e9f6ba3be6918e0bdb27b5cbd7fb8f7bd6a4388cd51a3e9fd189d4a1cedaf033ce00b9e2bf488357b9eea521b7aa7e56ae9fb3e9aa014fa2a9bb98f1a7376a35a6bea66293a06ffc91ffdd0790c13cd38e6f710989bf9e3983b31a7d8128f3f3804dee4d7dc3c7c36d16df326430b85d6371691454aaa4ce53ad13b64b550f7145d1eda13f11611b3b5dde5d3a2919be37a8b67b36ce802a2ad2a9b4237bfe7b1ae554351780280512895f391044ef6006d33f74
  | 9, 0 => 0xd43a869fc02871deb03b1c5f8ff96af66356820c3d084ce7167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaffffaaaaffffffffffff00000000aaaaafafaaaaafaffffffffff0f00000ff00ff00ff00ff00f0f00f0ff0f00f0fccccccccccccccccaaaaaaaaaaaaaaaa
  | 0, 1 => 0xf0f0f0f0f0f00f0fffff0000ffff00000f0f0f0f0f0ff0f0afaffafaafaffafa0f0ff0f00f0ff0f0ffffffffffff0000ff00fff0ff00fff0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xf0f0f0f0f0f0f0ffffff0f0fffff0f0f0f00000f0f00000000000000000ffffffff0f0fffff0f0f0f0f00000f0f00000000ffff0000ffffaaaafafaaaaafafa
  | 0, 3 => 0xf0fffffaaaaaaaaafafffff0f0f0f0f0f0f0000ffffffffafaf0000afafafafafafafaff0f0fffff0f0ffff0000f0f00000f0f05050555550505555
  | 0, 4 => 0xafafafafafafffffffffffff0f0f0000ff00ff00ff00ffffaaaaaaaaaaaaffffafaf0000afaf0000aaaaaaaaaaaafafaafafafafafafaaaaafafaaaaafafaaaa
  | 0, 5 => 0xa0a0f0f0a0a0f0f0aaaaf0f0aaaaf0f00f0fffff0f0fffff00000f0f00000f0ff0f00000f0f0fffff0f0f0f0f0f000005f5f0f0f5f5f0f0fafafffffafafffff
  | 0, 6 => 0xf0f0afafafafafaf00005555050555550505ffffafafffffafaf0000000000000f0f00ff000f00ff000f00000000f0f0ffffffff0000fffff0f0
  | 0, 7 => 0xcccccccccccccfcfafafa0a0afafa0a0ff00ff00ff00fff0fffffffffffff0f00f0f0f0f0f0fffff0f0fffff0f0f0000ff00ff00ff00ff0ff0f0f0f0f0f0ffff
  | 0, 8 => 0xf0f0a0a0f0f0a0a0a0a0a0a0a0a0f0f0aaaaaaaaaaaaafaf0000ffff0000f0f0ffff0000ffff0f0fffffffffffff0f0f5050ffff5050ffff
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x606080805142440120a28182020147031e04028e060400d50c0c08c16a28488021d430304042a8406080805
  | 6, 0, 0 => 0xc3848802418303100808060c38188021583030280b9160c38182020187031004f1f6083818802798513060401d63838188026d8303340481960c4c1810049830e0604c176143818802158b032a040146144c1810049850910040116
  | 6, 0, 1 => 0x1439288029187031004d9460c0c4015245830e060541761438188029d850e06200a260c38181205d8188020089f64c4c18802018e0e060519761c944014851820e0604d9760c0ca81465d8703100511461438181425d830934040196
  | 6, 0, 2 => 0x140c4015e45830310057116140d501006593032a0401760018181002d418802016946140c4150291850310040196140c0872e4583032a042ac606215950201872510a80806144c195020181882a0521460c244010e45830e12040176
  | 6, 0, 3 => 0xc4c181465d850310043996140c42b020187035404033614c018802018309100481164c38181365d8303100429160c3840100c98188560401461438181465d87030200bb16600c40100518513062009b61c0c0802e7d820e06040176
  | 6, 0, 4 => 0x3838181365d83090200b9161c0c42b0201830302a0b9161c940802e518513062008061439c880201870370040376143818802d9930e060501760c381815e5d830e06200b560c0c0902e4585032a04d976260c4010051833406200a36
  | 6, 0, 5 => 0x1439e88020182030200b9164c4c181005d8503100481962c0ca81007d830e0605f1761c9440100dd85031004d91606540802e51850e4a0401761cf44010051830e06042976783818100ed851306a808060c0c10100b18503100403a6
  | 6, 0, 6 => 0x82381810075820e062009b60c38181805d850e06200a160c0c401002d85030200b996001818202014303028cb9160c200806445850e0621f8061c0c09b2e518316060400b60c0ca8100b1850910040196140ca81005d85032a0402c6
  | 6, 0, 7 => 0x140c401010d92882a0401464c0c0802e45850e060501760c0c0852e45850e1220080615081880201830302016ac60c5819502159e0354040116140c0805a5d830302bcb9160c0c4016a45850e062009064c4c181004985130604d976
  | 6, 0, 8 => 0x4c38188026d830e071809b61438181485d830e122008760c3818802a5870310062946143818803118703100403160c4c181364985130604017614381816c5d87030290b9461494415020189830200b9460cd0181465d830304540806
  | 6, 0, 9 => 0x2032a0402c6143818802bd8316060808060c3818802b98503105409b6140c40120458313060501260c4c188028d850e06043976143818803158313066808060c58195026d8503026cb916
  | 7, 0, 0 => 0xc0c4010e44cb8a1c0c0802e51c30e060401732e00516065408061438188026cbb800c3818802158316062008022e0031306040126001848802008b3c140c4010045c30e0604da32ee0072510040146001870310057b061c0c4010ebdc516062008022e18b0e0604d977
  | 7, 0, 1 => 0x1c0c401005ca38a2c38181005dc50e06200806ee18703020169770c0cd080200cb86260c4010045c004062008022c19a0e062009b70c4c703026cbb8a06215010045c3030200b9222e001882a0401460028181005c8b0e062008028ddc00a1c9440100c0130e06200806
  | 7, 0, 2 => 0x181810e5c8b0a2638181005dc0062c0c0805ac28703540401770c0c4012044cb80140c4010065830e062008058e187031004d92700287031004db062c4c181005dc50e062008058e10b0e062008070c381880280bb862c0c4010e45c3161c0c0802eef050e06040177
  | 7, 0, 3 => 0x1c0dc080200a386062009b2e45c0061c0c40140c18181005c899714392880200a3861c0c09b2e45c0061c0c0a32ec00503100402d6001818802bc8b0606200875e45c3131c0c0802ee18983100402c70c244010044cb800838181005d851306200802ee181950200b917
  | 7, 0, 4 => 0xc58181005c8b86260c4010049c00a260c40100c1898e060401270c3848802008b801c0c4014851820e06540802ee1818100b4b91714381b8100403c114381880201c503105408028e18703105409b714381880200eb861c0c4012045c30e06200872ee18b0e06200857
  | 7, 0, 5 => 0x281950200bb06260c0802e45c00a1c0c4010ec19a0e0604d9770010b032a0403000c0c40136458303100401158ef050310540807140c401005c8b804c38181005d8703105408028e287030200b91700287031005230a2c0c4150201d30e060401724e01e0e06a80806
  | 7, 0, 6 => 0x2c381880200a38606200872e45c31606200805ae18703021cb917143818802019b861c0c0802eb1c30e0604d9724e0050e0604d97614381880200cb841c0c401007dc30e062009b46e1898e065408070c581880200cb862c38188026dc006065408058c181950200b927
  | 7, 0, 7 => 0x1c0c42a0200a3800c384880201800e060401728c28b0e06a8080700187031005430a1c0c4014851c30e060501724e1870310051977001819a0200cb000c381880241830e06680802ee18703340402c70c4c7031004dbbc1c0c4010051c30e06200af22e1070310040177
  | 7, 0, 8 => 0xc4c703100403bc1c0c42a0201c313060401724e005130604017600381880200fb0a26381880201c50e062008076f0450e060401770c38195026cbb8a1c0c0802e75c00a062008722c18703100439970c589831004038a1c0c0802e49de0a1c0d50100e0030e06050176
  | 7, 0, 9 => 0x18703021cbb061c0ca8100b1c50310540802ee287032a0401770c381880240cb800c0c09b2e4582160620a8100e187031004d9170c0c0802e4563862c0ca81005dc0061c0c40146c18b032a0402c7140c4010044cba61c0c401005dc3161c0c4010ee1870310042ac7
  | 7, 0, 10 => 0x70310540803ee00303100481160c384880200cb8606680802e45c30e06540802ee181882a0402c7
  | 8, 0, 0 => 0x703100401460c3818802008998001870334200807001898e06040177000030e062009b60018703100439170018703100402c70c381880200b9280028703100401770018b0e0604017700005031054080600003030200b91600003160654080600187031004d9770028703100401170018b0310040117
  | 8, 0, 1 => 0x50310040116000030e0604d9760028703100401470018703100401970c5870310040178001819a100401170c58703100402c8000030e0620087600287031054080700181880200b91700187030200b9170018b03105408070018b0e065408070c58703100401180018703100401270c381882a040178
  | 8, 0, 2 => 0x107031054080700187032a0401770018188020089970c381880200b9180c5870310540808001898e06200807000020e0620080600181882a040117000030310043916002870310a8080700187030200b927000050e0604017600f050e062008070028b0e062008070018703100402d70c4c70310040178
  | 9, 0, 0 => 0xc38181005d83161c0c40100e00303100401160c381882a04038014381880201830e06200802ee1870310040117
  | 10, 0, 0 => 0x30e06200806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x37e0f5f9bf0fefffffffffe0000000037e0f5f9bf0e6cfffffffff9c940400f093f057849fe003392ffff9c941c3fa926c9ad493070c0df829586fc3932c
  | 0, 1 => 0xce4b0e06725070fffffc381fffc040031b4f1f98daf8f00dfd29586febf3ec31b400018daf8f03ffffffffffc0400f093f057849fef03392c3819c97e7c0
  | 0, 2 => 0x31b4f1f98da060fffffc381ffffe7c0ce4b0e067250100000000000003fbfffffffffffff070fcc6d0000636800000000f1f8000feffcdf829586fc3f3ec
  | 0, 3 => 0x18dafeffcdf829586febfbff31b4f1f98da00003ffffffe6fe8000037f4f5f9bfae6cff392ffff9c97ffff00000000000f8f03202d6a790146cd3
  | 0, 4 => 0x37f4f5f9bfafefffffffffe63680000f093f057849feffcdf829586fc3fbff37f40401bfa00000df829586fc3f3ec37f4f5f9bfae4cb0dfd29586feb932c
  | 0, 5 => 0x6400400320f8f00df801006fc3e3c031b4f1f98dafeffc0003c7e0000183fce4b0e06725fffff392c3819c940400f9bffbffcdf070fcdfd3d7e6febfbff
  | 0, 6 => 0xf8f00dfd3d7e6fe80000c81f5a9e40f0304ffffffffffff9f3f00000000000060fc3db03ea1ed8043f00000006725ffffffffc381ffffe7c0
  | 0, 7 => 0xa926c9ad493070fcdfd01006feb8300f093f057849fef03fffffffffffe7c031b4f1f98dafeffcc6d3c7e63680000f093f057849fe0ff392c3819c97ffff
  | 0, 8 => 0x3392c3819c97870006400400320f8f00df829586fc39b3f0000f1f8000f8f03fffc381fffc1c3ffffffffffff070ff202feff9017ffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe3ffffff1ffffbffffffe0002428affe0a57fff0e4cbbffffffffe03428af403f007a01fe003fc0001ffe01000aab02c9855812f5c3ff82959ffc3932c
  | 0, 1 => 0xff03ff87f80d0a03fff0001fff9000500fc007807f2f5ffffffff9fffffffd00ffff8007fbffd7ffffffffffb428ff403ff87a01fffc3fc0ffe1fe07fff0
  | 0, 2 => 0xfc007807e0003ffffffe1fffffff5ff000007f804000000000000004bd70fffc007fffe4003c03f000001f800050003fff8001bffebff8fff9ffc7fffc
  | 0, 3 => 0x7f2f5d7ff82959ffffbf7d00fc007807e0003fffffffffffb428ffffca57fffee4cbffc0fffffe07fffa0003ff80001bffc0000d6a600046cd2
  | 0, 4 => 0xfffca57ffffefdffffffffe01fa428ff403f007a01ff5c3ff82959ffc7bf7cfffc0007ffe40017ff82959ffc7bf7cfffca57fffee4cbffff2959fffb932d
  | 0, 5 => 0xff03ff87f81fffc3ff8ffe1ffc7fff400fffff807fbfffc000001e0000000aff000007f816f5c3fc0ffe1fe03428000fc007807e0003ffffffffffffffff
  | 0, 6 => 0x12f5c3fff295ffffb020f001c001800e0000ffff295ffffb932f00000000000000002ff001e17f8000f00000007f816f5c3fff0001fffdbd75
  | 0, 7 => 0xab02c9855812f5c3fff2941fffb9325f403f007a01ff5c3fffffffffffffff00fc007807f2f5fc03ffffe01fa428ff403f007a01fe003fc0ffe1fe07fff0
  | 0, 8 => 0x3fc02941fe039320ff00a507f81efdc3ff82959ffc3932c0003fff8001bffebfff0001fff90005ffffffffffed0a3c000fffe0006fffa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 71 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 71 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 71 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 71 then wireAt i else 0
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
  | 5 => 23
  | 6 => 567
  | 7 => 1081
  | 8 => 372
  | 9 => 41
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf28eb592f0b89d84e9f47ce9df092518d7a03e0bc97b9abfc178162bb90d4ba7a349af538c853df68aaf25e88022fd1e78ffad7c77c0c6b568e0a580529fc2293da9b5a73cf59fa72f85125b27818dc72293605b11b74f1902d72de4
  | 6, 0 => 0x176776c31708e8bd1603466915626a9514d0213d14bb9f6414059d5013f2ead713df9812137e5ad8137541d9128e1422127163cf126cf9ee124229c911ba09d211465b48111518fd110ea01810fabdeb10b226bb104e6d1d104494740f87f4c40f7c1f000f02e9590ee47af30e0e34920dba7f690da606f20d7fc3420d13dbfb0d0e62e50ce897ab0c4f8c920a3ea5350a0ac7b709be471009019f5308c24b1b089a6d300887558e0851456c07381659072b874506eec6d506974e4705ffaa3a05c7fc3a05a604b20540d3e7053e11260512c9a204cb16cb04c9649b040da78403d35f8b03b408c803520e6602654c0e0181d8bf01478454005a1b3b0022c824
  | 6, 1 => 0x3df477883d627d813d40948e3c5f4a453b94070e38f76ea838d7945e389f777d3895c2413866bcac3802d87a37df025237d3579a375aaf0f3742a57f35e616b8348bd78d34881d8333cba4923383d94733052c3932ccbf8e3246c6ac319e7cbc30f38899304bf6643007c74c2fcf65772db4e0fa2ce6565b2cd163d82c2b6e492b955ca92ade55a12a648fae2979fb6228e41f752877dd4e2851954727c209ac27548fac270e076726306b3325ebf19e24d7fc0923ca24ee237bfe7b2362f2cb2216559921369d992066cd151feec14d1f8da32c1e788e111e06cafd1d9058311c99f8231c93ac3c1aac31691a3b601d1a2ceee119cc001017be252717802805
  | 6, 2 => 0x5626ec9654aaa4ce54703f9a545902ea5450d488544b60a4541c9f685407c48e53cecfb753936541534791935282eadc5281193a5266612e525d331751f9fb6a51bc2eee50d0ce185098a31b4fc732c24f3b5f004e7defb94e1732894d50691d4c9087354bdad7bc4bccf6f44b9dbcee4b75e4614b7432314b2d11db4b1c01694afbeb764ab8751a48eccb7a485b20bb482ca65547f251ea47c3ae2e47952f3c46e2f9af46d32f204615bfd945f7fc1c45e1f0ef44ef28e5446ef735439ba04143978ba243857f51436bf8c24319da3543187cd542a2b398404a59fa3fc7cd203fc476753fa824323f80c9c93f313b653f11611b3ee925bc3ec3aea63e1fecc8
  | 6, 3 => 0x6e239f526e01bd8f6c5fe3526bbcee7f6b4aef256ab8d9326a74f2846a45984a6a0dc0616a0206b569904ec969635a716838838867e16b2f67dcaf1d674aec8666ea28f0666370e966427f5765da7c3e657efeed64b86675645fbf8c643b25c76434c68c6356820c632d58526304e02862e7e5c362b4c6686289a77e62650db9621db271612ec81a611245b060d5f9976065046660479a635f860c505effe1895debd60e5c84fbf55c0d382b5be933915b99bb0c5b666cfa5b5629775b002bf45aad18295a971f155a9052bb5a2b37a95a200f6f5940a4b55938e1b858e8ca3e58cda01a58b3fbb55896ffd457c6b47557ad09cc57625e2256ef620a564657a8
  | 6, 4 => 0x8f7616a88ec0d9b48e6f71098e33b0768e07d3d78de201458dbd67808d7dfcb68ceac1a68cc08d6f8c8cbe858c0d78158b392fdd8b2c3ce48b19c4cb8b1104eb8b0fcf348a583b508a42593889d0d83689a571d18922c5e78835a44c87fac02886911a9f864b0271862b975f862a6ff786044f4385eb68b785bc2eb1859fa3f785366ae18477948e847637e6845dadb3844bc732823ed4a47f9e832d7f538f417f4a45137f408fd77dfc72a17d9c1f637d384bf87cf31ec77cec619f7c9d762a7b3b493a7b24a3b87a78d31f7a68cbbd7989c70e7876d16377be13d1762723e674e8dd0b73d159eb72214a3d70a0b3687024c8f86f6d9d416efc62dd6e35fb60
  | 6, 5 => 0xaa525c08aa014fa2a9c6a53da9bb98f1a8d42302a78f0449a70fd1fca6ef9530a6508615a5beb83da5bb71f5a59a5c9ea47e6602a4346ab5a381cc34a204e6e5a16157bda15dbb88a1561c55a141ecaba13b2051a1318290a0904e8ea032c9639f41cd6a9f360f639f140f3a9e75dc689e43764e9e13f99a9dcc56609daf640f9c2c77239c18e74f9bf99d1b9abcb02a9aa465dd9a799d4d992927b59909d0f298f24b1598e6981c9866fc8498514f0f979a14f195e62c969528bd4f94c2001f94ae302394646a55943fd0909436f2ed94168c1694166f7e93c44743933cb471933b54cb93098af1923565a092225d3a9147ff5a90b4b2a3905f4d928f96905d
  | 6, 6 => 0xcb0f3c3ccaf1d239c9eabfddc9dde5adc92804bfc8d0f283c82251fec8148a1cc7b4adacc76366fcc6c734ffc64950c3c55d8f76c4d56f7fc446ecf9c43ef1e3c3b3b1e9c39dec5dc34137aac242e08ec23a1069c1f5768cc1b0e88cc123a0b5c1139953c03494a4bfec80b1bfdad07ebf1d2ea4bf10b0eabefb371cbe960651be934390be5202e6be39e79fbddd866fbcf1b555bc63cf91b9d582ffb97674c0b91fed18b85c3994b711908ab647f4c4b5a6234cb37a691cb35319efb3383447b2e6205bb267bc15b1e97466b19625b6b187c3e5b164782ab08c28c5b056d6c8af9960bbaf82b70baf31a931ae163098ad9c7c17acf41acfab2c5829aadf9422
  | 6, 7 => 0xe4cece87e487eb4ee40eee46e3b9c218e3675c11e3085b7fe2eacb24e2d744b9e1106e34e0d15bbcdf3a5626de512344ddb5d4a0dd197658dc686214dbdfbc92db7868cbdb58fdb9dab1af7ada8d15b5da6f14d9d9f17c7fd9dbd9c9d9cce2bad98b140dd9066a61d8cdd728d8969d1bd86fa25fd7fb8f7bd7d024c2d7b30cf3d727e985d667b68ad5ef2a8dd5a13e31d57b0706d51a3e9fd4b2a16dd4564108d43eede6d43a869fd3a4eef8d375b4f2d2b845abd2b39091d28831d5d24da9f0d1f5245cd1d70a7ad19460c6d0f5a816d02936c3cf2bc269cee071e2ce00b9e2cdbc84d6cd8addbacd291fc4ccc7ea47ccaf1cd9cc984796cc4a718dcbb7367d
  | 6, 8 => 0xffcabaaeff629529feb9229bfea74555fe9c1cd0fdbc5e20fd8b6ef6fd373359fd327747fccc9510fb304468fab094e9f919a8dff8c94a3df883207cf842e997f80a8e92f7dc8fccf7547ef5f736f65bf6b7afebf53cbfa8f4a63128f37aabc5f3680c83f3419e38f1b59355f13b5275f0666687eef5ff08ee409fc1ee3e9268ee225216ed9a62c6ed817abded276effec663f8bec452a34ec21f1f8eb332a45eb293398ea48bb03ea1d6cffe9a128cee991d0afe96d36eae92497e1e836f14be7bc2958e74fc394e65d7224e60b5d77e6080abae5ee6b45e51cfaec
  | 7, 0 => 0xf9362740f44cae50eeac9300ed821a60e5684bd0e39bb0b0daeef0b0d2e7db60d2488d80d0209980cd494d50cd3e9650cb035de0c8fb26f0c7d955a0c6b776b0c2d1daa0befff770bb37bde0b902f9c0b7a8be00af1588d0ad1e5480a49c2db09edd585097e4370097b206e09691cef0953e75109192b2a08a584ed0893b1490835910107c6446507a82b62073a1ca507341fce071434d606fbd0a906bfa6db06b619f8065b83bf05ab6a770564049704f2ef5804d064d104acc13e04837cc40441dcb703ace78f0347639502d17e4102bedba502a2564e0254fd1802463e4701991222013f6c9a011a424b00ea61a600d48b9a00bd3d0b00161144000aa7fb
  | 7, 1 => 0x1eb80c511ea89fbe1e85d81f1e6a8e821e5db8e11e3469b11e0cf3d91e0058df1dfb45261d9058311ce29ce51c9476741c944fa91c7504281c5a69c31bd392571bba40231ba767941b50f3c41af88cb11af56c211adb9ef91a939d131a8c330b1a70c1481a528cec1a21454a19e6935f19cc00101959ef0d1880e9fc186e66271855a92318291c50181cc8c2178561bc16d2946816a0d74d1682538b167ebc1d167e6edb1645995115dd810b15c9182815c20c211576f6e414a15b631473db821472e00c1425b19a13fda56313eebce212f1e78d128e86e212895f39120515361194d57e11369dae10b1d730109879331044ef6010449474103915950fad3606
  | 7, 2 => 0x2d8e5c692d176da32d0620322caa7b6b2c3331482b411ce62b25410d2afb3ae92adf8a5c2ab7541a2a8854e22a12469a2a0d1f35299598ba296c54402920d6ee291a0f6d28e8dcd028e13c0c28b2e1ea28ac2b7e2885da4d27e6402727a70406278b2dca26cbb34d26c958ff26bea96526ba90e62652ef7a2633d6db261e0d302615bf0825fdf79625bbaabe25b7331f25b515bc25897d4e25271dcb2519ac8b24e6eeb4245dbecd245634cc2430f65323ca24ee23a04f86237bfe7b23763cf223132faa22d3c4e022a39c5a22238fc72216559921369d99211972f020f9197320b7d6f220654c8120494a3d2016bee31fc3edc11fb5a0c21f9138c41f435ae2
  | 7, 3 => 0x3c2cf4da3bed95723b5dde5d3b22fa393b113a1f3aa0418d3a658af23a63a6cb39c6484a399ed272398a32df3982ee393980919939591bc13952aa08391f6c3e38f267cf38c4dd7b38ac10fc3872f208385a635f3829b24937c08b40373ec76e372a87ed36ce802a3690e87b36874aba36419409360a8ed035ac22d8356e1204352411a0351fe3e434f6108234db8de23457b94234321a2733dd028433c1281c33bd654d33ae28583344a17a3300852932afd13c32a701173292c57c328291a3321b134a3214bfa631b7813430f28d1230d3ff15302c87ea300a04fb2fcf65772fc5b03b2fa5ae472f1482242eee49e82ea15e5e2e97f55d2e65c3952e3e0f75
  | 7, 4 => 0x4d4ce3d44ce790e74c1e31e94c07482c4bce7e6f4b550f714aacdde34a9bb4a94a601d464a4690744a39d3684a33411b4a2a36374994a8ba497715604926880b48acad09485d290d471299ea470a823046eeb86746d41703469a2a6c4674a039462f7c8a462ee21045e42abb45e1f0ef45da7153458c1b08451b42b4450f793e44fcf7e344c331b644ad38f34487715b446637554430796e441b6e8643cbc12243a5560042dd4d49429e50b9424b72b24226eed841be98b9416944c640e06b1a40ba25193f5076ed3f11611b3edccc6f3ec264da3e362a513e294fff3dbf9a573d7b3eea3d084ce73cf912473cee63883ca6a33e3c83a7e03c6e3d413c4b2c0a
  | 7, 5 => 0x5abbfee35a9fbe915a86b4fa59da279859b332f5599cb52359825239591f80e658d6137558d34cee5874c9ef58305ca05815867957e16b4457d041b157cfcfc857a6a0135798a8b8578fd8935662ddc3563e300a5615950755eaa365557ff44155784b9c55517a75550f9dbf548cc5b5547bdef4545e03ba5450ff4653cf566e538a35da535d66b75337696853334e99532862f05316814b528cf0845288c9f25285773552551cba52477d7f52368d0152131f6c51fb152a51d37fe3517cb2de511e1db95037723c5013ea8550099d8b4fdbd8854fc3f8c04fa12c764f24ab4d4ee0f97b4ed160d14e6f394b4e22c54e4e1a81224df449f74dc2f5fc4d9502fa
  | 7, 6 => 0x6a74f2846a210a886a0ced6c6a0be5ce69ced13669c27d7569b827ee69ac093269904ec969858e9768ee9325689eda7668377a7467e16b2f67c0882367b2fdc567adb0e36799124b670fc65466ea28f066dcb78966c18c7966606e58664adcf265e93dc0659a5792655c4e5a6539ae4664df374764b7c16f64a612bc649b75b964818a936459fc476430b85d63d1eb7063b72ebb637ad3176356820c634cccd0632a33a462e6278762adb27b6272417f61f7222a61a039b760fd5a8260e5b79460d35735606504666042e57a5fd48daf5faa2c4f5f48864b5e814dab5e0fcfb95e0ef5e25dfe75a15df6eba05dc5b28a5d9e3cb25b6f09f15b60eb4b5b26af10
  | 7, 7 => 0x7a37ebe479fd2fbd79ef6f1079a458827964b67079125abc790f8a42788c2ff5785ddb12781ee0f377dfd53c7789fb06776f4b39776cef3576e2cb02766299e77633279375d2542f7599177e7590c5d17542c2f374f8aee2747aa90c743350ea7419a07b73c23b397394462073722950730b9cca72bb9bcd722b99a171fe46de71ebea7c71962e08714ed6f0713584bc70e551cc703431b16fe2dddf6fc4dd036f9d272e6f22aae46eb17b956eac48236e991aae6e5c328b6e393da86e1d09db6e07b1dc6d8386516d72199c6d655e7c6d18f8726cfdbd106cd4c4926ca0349f6c58c5776bb879b16bad69396b9ca6a46b924d1e6b54a6466b445cc16ac0491a
  | 7, 8 => 0x87d4677187b698fb87a82a1f8787c237874f8de987299de4871f3bfe8704a19986d9bf618667888c865e1e7986519f6a860fc65285a7cc838560afcf852a1194851ef252851af91e84fc591b84e9fccf84e0f7e78488066b8469de9983b31a7d83a36640832e757682d742e7827d3729823fe56f81e0a1918128f3f38128a6b180767f82806c43f77fd0335e7fca39d47f63ca097f516ba17f2619507f1e13587f1dbf9e7f1000637ec2ff147e98f4b87e49880a7e2770177df8f4c07de5e2f37de466fc7dd991d87d8c0c937c1554397c14f0b97bf919a77b8055d47b2ee3df7b0dfe0b7b0dddf37adce7bd7aa5bbb37a94f1247a77b8657a6bf5b27a624803
  | 7, 9 => 0x95618bf0954e413094bc7e7094669d52940a32c993e29c4493e2481f93d7cc4393d352ba93d1fc2793cfe379939314a6938b73e2937ec4bf93593a8c932215249307cc0b9295b592925b9ccb9228b90e91ffdd0791e1923691af5110919e26829033b524901b86268ff96af68fd938788facd3798f6f7fe28f577a9f8f3d9c358eb054938e6f71098dee36a18d9ebf6c8d89f9518ccae75c8c97eb368c6c2dc88c6c29718c0b0fa78bf9d5ff8bc6104a8ba351498b620ec88b5806898b55b5f88aeaa6c08a3238b68a0463e189bf9e3989b8b80d89885b408956cf688952d794892b69ac8917649e88fee804889adff98869664f8859f5578814125c87e29fff
  | 7, 10 => 0xa3104793a2d58b6ca2d3ea1fa2c26954a26ac316a2642b0fa23614c8a219d787a17dddd8a1607947a14a8c27a1094408a014be799fcdd29d9f7bf9f09f67cab99f608fe19f439daf9f0f5a519f0d48339edb2a369e58602e9dfb72369ddd1db89d2cc9799d1c0c8f9ccaea789caaf3c29c8dde839c89e7f89c85c6c99c7303149c35d68f9c0be2229c0945a09c029e899bb14be99b6c59759b5572649afbccdc9ae4adc09a7d7b9d9a799d4d99ad2ed59937be1a990ffb6b990e95b298a41970987e4d799867ffe7979e95799770af10976b62de9747c8749739dd529714711d971436c2970bd5bd96ab2fe3965c22b1962a53c49613053595e4b78a95afe365
  | 7, 11 => 0xb1a525d5b170b199b08e6291b08c28c5b0799eccb03b1c5fb001f993afec201eafe9653dafe06032afa72fb9af770d74af56166aaf552038ae397ecaae31a2f6adff18bead7ee47aad7290ecad5e09e2ad33fd9dacbd3eedac86f3eeabc39777ab6c3fdbab65e7feab645cefab04c9ddaadb85f3aacb1119aab832bfaaae7d83aaaa4cddaa82d705aa7cb906aa66f2ccaa0f9412a9faaec3a9f79a66a9bb98f1a9907e58a9601a0fa8fbc35ba82e2574a76b4f4da75add60a74520ada7376a35a71daad5a7096697a6bea662a697cd48a64b8413a63f4fafa574db23a561f73da4b3720da49fefe6a43a431da406231da3f3a3ffa39c9fa5a3633449a319a0d0
  | 7, 12 => 0xc44639e5c3b48241c393d79fc373b4afc3547b42c22b236ac1d9b175c13dbec6c0e8f7f2c0a7fd53c0853109c0355286c02871dec00bc7c9bfeffa82bfe054e1bfba57d8bf488357bedf663abeab9042bd3c0851bc57fc22bb93c5d6bb73d55abb3f37dbbae1aa12ba86105bb9cdd598b9bd62d6b986be7db976ee57b91fed18b8b8baf5b83cd25bb7f71baab7d2bcfab7aa7e56b7901f62b77e2effb77957f1b758a4ccb6deff47b68c65c3b662c942b58ff299b58c54ceb50a551cb4f0c84ab4d88d36b4b27f72b44ea222b3c056acb38aaa03b35aefa8b3562109b34b0235b340f723b319814bb2f698f4b2634747b22ac669b1f1e989b1ea3e9eb1bf97c7
  | 7, 13 => 0xd1903552d16ca0bed113e0a9d0da9426d0b89242d0af3177d06a6bcfcffc6687cfdd8c9ccfd785f5cf6baa1bcf65523ecef2fa75cee27a34cedaf033ced659c3ceb7a507ceaee3ebce328fcdce250aedce07748ece01d926cdefb0f9cdbc84d6cd8b4378cd536612cd34ca7cccb4cdb1cc0378cbcbc9bfe8cb975c33cb7d8f0bcb7d4e04cb0f3c3ccafc3a61caea07e8cae95889cac3da2ecabe2c2bcaac0d7dca546425c9f687e4c9bc3cfac920ec63c9026870c8f98b0cc88b6f27c7e3d975c7c6f986c78eed75c770db74c75c52b8c758fffbc746e14dc7190b10c6af14d6c64950c3c6357f08c5c0a9d5c5945edcc57d4818c56636b9c55fe387c46e9559
  | 7, 14 => 0xe11c54f4e11162d4e10cd1bde0fc3670e0c6e272e07c8c05dfb96348defbf401deb1fadbde6f3874de5592d8de49630fde162492dd61b642dc3c3c9bdc28f74adb94eee6db6b8803da7ab10fd9bbff7fd95bb36bd94f3c88d8e66b2ed8d386a4d86aed76d8428378d819ee44d7df5bc7d7db0a89d779247ad637cf4fd636a642d6267d9dd61a4d78d6087cc1d5fede1cd5ce9639d57f7a4cd5664aa2d51a3e9fd4d3b822d4a81675d4a6262ed49fd249d4625fc4d43eede6d43a869fd430d163d4182d04d3f5f589d37f1829d354d671d342b8ccd3265b1ad2f274dfd2b40351d257e8b9d21a4e1cd1fc6b68d1d61c66d1c4056bd1bc596dd1aadb8dd1a0f434
  | 7, 15 => 0xf27b317ef25261f5f1de31ecf1c9ade8f183f737f16df488f1630055f1594b19f13efbbbf0b6b375f0b437f1f047ce9cefe61ae5efa703a7ef5fc13aef08fb1fef015542eed81a63ee09c3dfede237cbed6973f8ed2597f2ecf958ccece2a26cecb26cf0ec452a34ec41d777ec2f0875ebe7f7e6eb69f210eb5bbcf8eaadd151ea48bb03e9942c9ce984f115e95d8cb8e92497e1e91ae2a5e8b32ee1e89d59bde7d6e164e7731eefe6ecc875e6e489dbe6371234e62b425de626c786e6269642e5ffadd5e58863b2e5069ed2e4e86232e4a63fcce4944709e46f9d76e44e9058e448279ee3c50175e37f5dabe355c158e2d452cfe18f7b56e1309fe6e1284933
  | 7, 16 => 0xffe23765ff945926ff86098aff63888bff2fa3bdfedb5ea8fedb56c1fea4321afe7707f4fe64aba8fe554becfe445b4ffdf6a660fdc84390fda6486cfd8e4bb2fd5810dbfd373359fd08c5effcb00e67fc8bca0cfc485e58fc20dd5afbf38323fbefdb6cfb835accfb296313fb185e60faf96fb8fac3d065fab8a211f990edf1f8de78e2f8a780b5f848f742f83dadedf82e5cddf7bad5e3f7751f32f6c70884f64e44b1f644b462f5f8b2f6f5e05daef5900312f566d85ff4f0f076f4e32894f4c930adf4888cccf4782ca3f4329316f3fbd0c7f3babd5cf39de6a9f2df8832f2a7dc72
  | 8, 0 => 0x250036df24f1d90e24ba3ed623ca24ee2209c14921f40ce021a9023c1fbe639e1f96edc61eb180c41eaec2be1df0a8231dbf2e791da0f8bb1d22f2e51d0c61251cc1ea541c7f660e1c1a73291c02e4e51ad3e37a1a6beff41a51558f1a28899f1867ad141803566017416487167ebc1d167506e1147be17a14755aa7147387c8132f5a0212b53745126ac74e11c9fc59116ab8e3111d5c6110dfc44d0fb8102d0f970d4b0f8db40e0f52f7e70f1c517e0ecd7e060e9187990de1f81f0db3a33c0d359d660d2e3d660c5bdf350b8bbf6b0ae68dfb0a9f6c0309efeca50907828d07f0d02407540f0804e56c620402104d038f05d202e9db2402c7e1c600f26ece
  | 8, 1 => 0x552f3dc753cecfb752652dd55111b384509cfade4fed6a864fc5f4ae4dcff4e94d2885244cd3f7294cae6cf64b43cfa04b36c4a04ae5bac34a93910d46f3f1d64541e84844aae86243876b2042a809fe414c6349412582f040fd5c89400015073fd89f2f3fd242ec3fc0243e3fbcbaf63eb5e2393e518b853e0da1cd3d084ce73ce7d84a3cc117773c8ae61d3c79d3023b9517d938b8fc733818317e36209e15356a86a334d1c21a34bd92e33463105d33513a6031b30d7c315f0dca313507a630c2219f30797d6f2ff1212a2fcf65772ee5f83b2cf45da32c9d909e2b5379482aa4095a29e93d17293810492877dd4e27b164f526c74c06268e2ccc25029ba3
  | 8, 2 => 0x7ac297f57ab727867a3e2a5c79fc07f6779b444e761caa9c749a204b745985b373f742fa73a4843a739f2b397391a15173793d24733d1356719204c5712a2db9700149d46fef2b266ee525036e3ca8b56d97aec66d42739e6b58cb236af4746f6ad5427669904ec96986998d69415288690b818467af13ba67360e8c660e5a6c655be55d64c1724564bb1a686448c29f6438425e63ff7f4763d8096f637ad317630363cc620d6f8d61fe340660f5b64260c081b7603fd0126013f4556001d5a75fecffb25e4f53365e471a635c6ed33a5bf8a09c5b8b47325ad310425ab5abb15a9a336258bcfd23572b3dcc567ab1f456713ef955fdc57d55daf933555e780a
  | 8, 3 => 0xa9536d8da8fc3611a6ea9da8a64e8b36a643b4c5a61c3eeda6079f5aa59a5c9ea4c92733a3ac4ce7a304b735a039bc459e34edaf9de979739d717a869b87d20b9b237b579b0132a19a80d3c49a1c14dc9a02cdee97b3be8397aac54297a2ad8896130535958aec4594ea215094dbd1b494213f9092e1305c923c76758f95124e8ed4acb68dfd48df8dbf9f568d8425078c97eb368c27a7848b9a7c8c8b3625d88ac1d328895198f18911bc24877f470c860a001b859d96c684fccbd184d2c17584d0ab2d84135e958402ce3784013fe7836a9b7e824f20f6824ebd7681f4635f811ec7de80b185227f9e832d7cc8e7197c42909f7c3a52057b9abeb87b7c8fb0
  | 8, 4 => 0xdc604a5adae1e332da70651bd9e2caf7d99ad6ebd7fdd228d7c1c93cd7b2eb4bd749a837d71460e3d6363344d20f18d0d118e234cff609b7ce63f497cdc8ba32cd52d7cdcccd458fcca5cfb7ca8c625dc9ad816cc98e47ffc8bac5fac7abb727c74aa3c2c6579413c6457565c629c73fc5825014c492f2f4c18ac36bc11b76cfc0510313be769f18be2c3e52be01f3a8bc9c95ffbc41653bbb32f41dbaa031c9ba6f74b5b96ac126b940c30cb8db3bf4b7f96484b68c65c3b5f481dbb5e0fc76b40dd47bb399a266b2e6205bb19e29acb1838f47b1295a81b110084db0316723af99e6ccaf359018aba7945fab858806ab75d046ab1ee052a99d0106a96bd003
  | 8, 5 => 0xffcabaaeff18459ffee14d72fdf4a2a0fd373359fc327fb3fba0a51cfb1f7172fabb6945fab21684fa359d84f8437cc5f8037aa5f7a272fef779aaaaf542c7dcf3c7c4c5f31b7ab4f2f404dcf1de1c4af179c596efdc7d24edacebaceda087bded71f1d3ecf3ebfdece124ddeccf062febe13684eb406b8feb1c83beeacf38b1eace13c6eaa4dc92e892c0b4e7baf5ffe78c552be7125d9fe62388c3e47a7377e2eacb24e286305de27df1c3e2760958e1c02f6ee0b0bd65e03fa7b4df890945de7c5035de139a83ddb2f137dc686214
  | 9, 0 => 0xfe971ab2f9554771f92dd199f61649e1ee12c54deab44034e92497e1e5f2c308c708d5a6c68acfd0c43bc065c0a94172bc1d1430ba47a138b91fed18b749d50ab40748eeb158ad0fa4234630a0e187959437159c8f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e46d9577144efaef6448b58423ef2c9303e51fe3b3ba45360358f846f2f71dd06242a74e0196926bf1957081117a485a0043aed2d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2326a0146080016015038c0c002a8a8071800011931006303000320b21a60600434c8028c10002a8a807181800190590d304001322a01c600000000a048808006282c62181800191500e303001320b21a6000006494048c080000228051010000043406200000006a8244040006915310c0c00000a807100000154340e3040002a0301c6060043454038c0fb06482c642027610905908402000000301c403d93101631500c000000000002f64c8058c9404eca100b212805d931016315003b06282c62200760c5058c4403
  | 1 => 0xb21a400006150d310c00008c988031800010805909302000000301c4000000108048808008a98a62180000c5058c4300002326201c6060036015028c10008c9a803180000c9454c83040030a86988606000640a038c10006c814071820000042508202001880b18a60000064d4018c0c008482c841810010d058c4300000b26a00c6000043416310c0c00868a807180000060590d3000021a6200c6000026454038c0c006c82a05182000060590d303001b24a0246040006416310c0c000c81409181000c543406300
  | 2 => 0x312869906080025494048c08000000000000800000000e101000140b21a6080051544434c0c008c9a803181801455110d3000002a6a814608006550d028c10006aa1a03180000d543406303001300a8246040031006038c00008c98807180000c4058c5303000004a024404000540a048c0800869aa031800001a454c43000018a8698860000434d5018c0c002c82c869800000035006200001880b21a6000015406038c00000002a09101000190180e303001900b192608000550d038c0c000aa1a05182000d805406303
  | 3 => 0x2a8680c606006550d018c00000d22a641820010d0180e30000000000000040031016434c0c008680c0718180000000000040021a62988600003150d310c0c000002c86902001440590d3000018a8a988600002540a048c08006aa1a0518200019058c53030018a0301c60000354d4018c00006a9a803181800990590d3030021a6200c60600434d5028c10000c9a805182000c5454c4303000320b1906080051416434c00000ca2805181000952500e30400000000000000051416434c0c000c928071820001905908302
  | 4 => 0x232640146080032416320c1000ca99005182001894340e3040021a0b190608006150d018c0000c2a1a031818010d2500e3040032a6200c600006110d038c00008c990071820001a2500e3040032a05024604006150d038c00000002c62900001854340e303000320b19260800354d4028c1000a4a9086982000c50590d300000320b2126040026015038c10006402c869820010d0280e304000342a01c6000045514028c080064a1a64182000150280e304000008681c4000052416434c10008c02a0518100000058c4200
  | 5 => 0x6281c406000009503881000002120910100000314c4203000008698a40000000c9320810000018a6210000000434c5203000008681c408000010d310800000002a05102000000540a202000000b188406000011531080c000021a6210180000434c8204000008a988400000010d028810000000009081000000540e203000008681c4060000000018400000002a031018000035406203000000b18a4060036406038c0000c4a1a05182000d91500e300003086a80c60000434c5038c0000c221a03180000c435006300
  | 6 => 0x8699240800000c501880c000021205101000000000e10000000a4a1a40800000c403880000001a805102000003200e204000006201c4060000000420408000019205102000005110d200000002a81c400000014443480c00001a8031018000043406203000000b21a40600000d502881000001aa031000000025412202000002a01c406000000000000c000022a64102000004540a202000002a81c40600000c4018800000018a03100000000540e20400000a2a1a400000000603880c000001407102000005150d203
  | 7 => 0x86881800000000a102000000021a208000000031040c00000006288000000000c41000000000014208000000031440c00000000708200000000c9104000000001c20600000003204100000000868800000000006103000000b1924080000000424408000002c84901000004200a202000006481c40800001484348100000190051020000031006203000000b19040800000c5038800000002c84101000002500e204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x206070200090802070100020102060506050403020100
  | 6, 0 => 0x24232221201f1d1e1d1c1b1a19181716050b05051514131211100f0e0d0c0b0a
  | 6, 1 => 0x3d0f3c3b3a0c39383736133534333231302f2a2e2d2c2b2a1729281e27261625
  | 6, 2 => 0x4f474e264d3f1e4c4b4a140e494847464516442c052e431042411a05403f3e2f
  | 6, 3 => 0x5e2105051205105d5c5b5a1c59405857545655495453301b5205410d22225150
  | 6, 4 => 0x551266050d0c653b580b4e646332236261055559605f1b5e3b5517053b281b44
  | 6, 5 => 0x17286d132648196b3b23276c6b6a0535143d3b691e53424b425b6844140f0567
  | 6, 6 => 0x356c5a77785977762e0c3b24450c7574732672710f22054d703d484c5a506f6e
  | 6, 7 => 0x8105373f80473b454675637f0b167f7e7b582f6a717d477c0d7b481327417a79
  | 6, 8 => 0x24222813401263195c5c454e351432833868053f455825362182301e26601e51
  | 6, 9 => 0x42380d1d8a89880b154e8721865d2344058561296c2e830a7f6e170c53393b84
  | 6, 10 => 0x1e91732c053b7b10902a146c8f1e534217477c0528730b8e42133d358d8c1c8b
  | 6, 11 => 0x4d7c053b362f948a2e709363832710406d6c892672885705054a1f4d920e854a
  | 6, 12 => 0x51455169954291b63050d444d059805104541057b7a97963240164d054c950d
  | 6, 13 => 0x9d5913569c051b3f451e980d416a4e9b2d14489a3d7358054545175a057b0b05
  | 6, 14 => 0x764b4276733b8aa13fa06844210567057e5c16706a9f8328752f5935536d849e
  | 6, 15 => 0x1837274e056e3f1e2f3650052765756b6e177a790b47157c13798113594c6c9b
  | 6, 16 => 0x18512e587f3b404c557b8a3ba593a4538d83a33f48477c631371354ca24b3b69
  | 6, 17 => 0x3b297f8d0a0d8e3a7f3571103b3f4818410542a621750f
  | 7, 0 => 0x163bb880b5b1b7b6b5b416b3a930833fb2b13bb075afae30adacabaaa93ba8a7
  | 7, 1 => 0xac3f91c3c2b7c105bdc0bfba05afbeacbd63a81005bc45baaabbba63b67bb9ae
  | 7, 2 => 0xccb5a9abbbbfcc3bb4b0cbaecab0b6a9afcac21045c9aac816c7c6bc83c5c1c4
  | 7, 3 => 0x10c1be48c2acacce4510c4d1b1a9b4c2d078cbbcc43bcdcfa9caceaf3fcd45bc
  | 7, 4 => 0x545ba75b2d9d8d0b6d705b5aa3ad645b7acd5cd4516d463a93a75d3c905c4d2
  | 7, 5 => 0xb9b7dbc7ac4fabaea9cdd6d1cf833fc1accaa8af107bb445af3fb33fab0ddab4
  | 7, 6 => 0x5cfc9cf3b45ce787548e0dfc3afc4a9c8c4b0b9deddcfdcdc3fb2c4b98316b4
  | 7, 7 => 0xe1c1dccb7bde4fb1ababb6bba9a9c4054878b5c1dba963804f10ccb7b5acc7b5
  | 7, 8 => 0xd0d4acada9e3d2cfbce2acd7b9c2cb3bd0d1aac3b44511dbb93b0db6cec4aed9
  | 7, 9 => 0xb5c9b205db05e7e6a9a883c675c2b6e57be4aec2b13fb6dfbcd6cd63c43b0505
  | 7, 10 => 0xb911057bbec6cce2b9b3c0c2ba05ac45d4100de6aaadb1d0b6bc48b6b1afcf10
  | 7, 11 => 0xcd7bae83ae45b4b275d23bc4b7c7b0b5dcc3afe2ac3f3b3fc1b0b9bfb6d6acbd
  | 7, 12 => 0xc90548ace2ad3f83d875c1e1bac4cbca3b78a983c8bab6e6b0ab05d0d04fd93a
  | 7, 13 => 0x3b4530b2ace4aad463d1b5c2b916b2b4ceb2b97bc5d305e4ba05c1bcacac4583
  | 7, 14 => 0x4f05d7b1ca05abaca983c8d5bcab103f78b216abcf0db3cb3f45bd3bcf11b0a8
  | 7, 15 => 0xc616e0b5b6c545dec1bac105d23ae3a991a8c43b83babab6bcb7a730b6aab9c2
  | 7, 16 => 0xb0d1b805ab3fe8a9c1bb8310b8b6afbce610b383ae3f0de0e0b7453fb1bbe0c5
  | 7, 17 => 0xafc516ac78e5a9b4b5e210cec930abc045a9830545d0c33bc0c4dcdb3aac3bb4
  | 7, 18 => 0xbbdcd8c2cfa9aa80ba05e305cda9acbdc9ab16d691b5b7c1e1ac7510c245cba7
  | 7, 19 => 0xcde4d1b2c330d07bd7b963a8a8dae7104fafd00d05c2d6b4d9bcda83ddd3cc75
  | 7, 20 => 0xcfb5c230b4e8adacd3d33b80cc16c7bcacb0c2c3d216d7b9adb4d4b9a9dcd2ac
  | 7, 21 => 0xb67ba91048cfd84fbfda4fa810b63b16bb63b5aec448c1b2a93bb7c4b0b5d775
  | 7, 22 => 0xc2c2acc5afd183aabcd010c9c17bbc3fbcd40dc1d4e8053fe0b13fbae148d0ab
  | 7, 23 => 0x7505cdcdac3bb016cdaed0ce3fddc0d0cbb5a9b2a9af30cf83dad00505ad63dc
  | 7, 24 => 0x63b7b5e405c7c6cdd5057b10c2b1a9a805be0548c3b2cecbb1b1af45bcbad1df
  | 7, 25 => 0xb2b6b483ae0de0afab16e4a99175b84545ea3fe9b4b9b2b4af10aab991b57b63
  | 7, 26 => 0xbcceb916d3b53b16c8c9b8afc4c1acc4d6b7c8e2b930d0ebdae5acbadecdc605
  | 7, 27 => 0xb0c2b2ab3b160583b9cc10c6e5c248a975a9ac16bcb563753fb9b2bfb945b53b
  | 7, 28 => 0xabd3ac11cf3b83dca783cbabaa3f3b3bb4e67bb63baf30c9ceb9ce45aeb5cc78
  | 7, 29 => 0xc0c9a945c2a8c7cc30dbb7c2b6bcaeace245d3a9c8b6c40da9b07bd4beb1c4b9
  | 7, 30 => 0xc6b930b163dc11b6b110e83bc9913bafc7ac83d0c1b7cfb5cf48b9c4ebd375d3
  | 7, 31 => 0xb916e9b7b5afdcdccfd9dec27b3bacaec7b4afad0db53bbcdae2b905c4c4c5d6
  | 7, 32 => 0x5d0bc05b98383b110c2b616aba93f0dc2bb3bb6b1cf3f30b0cbb5104fb2bcc4
  | 7, 33 => 0xb9c53bd3c4b1d1e7b6af05b5afdfc0acb9adb4d0c2b4b9ac10
  | 8, 0 => 0xedeaecaaf7f6f5f5eff47baaf3f0f2f1f1add6ecdcf0efaaf0efee78edecaddc
  | 8, 1 => 0xd6aaf1aaf6ecaaf6f6f3ecedeff0f0f5f2eeeaf3f5ecf8aaecaaf2dcdcd6f8f1
  | 8, 2 => 0x5f1eadc7bf9edeced63adf778f3eff3d6ecdcdcaacaadecf6aaf9edf9f8f27b
  | 8, 3 => 0xeaaaf8f1f8f2f2eff6f4f0f3caeff4ecadeaf9f3f2dc7befeff4d6f5f9edeeaa
  | 8, 4 => 0xf6edf4eeefececadaaf4d6f1f3addcadf3f1f1f9f4eef263f0f8d6aa63adf6ec
  | 8, 5 => 0xf5f1f9f1f3eff4ecf1f5eff6f1f4f7dcf5eaecf0efd6f6f4dc63dcf8adaadcdc
  | 8, 6 => 0xaaedaaadaaf5efdcecedf6f3f2efdcaaf3aaeff8f6dcf3eef46363edd6dceadc
  | 8, 7 => 0xefaaadaaefeff463f5eff1aaeef7eaf2f5adf3ecf3aaf7efdcf2f5dcecadf5f8
  | 8, 8 => 0xf7f1ecedaaadf8f4f9f8f2aaf07bf4ecedf2edecf8eff9dcecaaf8adf3f7ecf4
  | 8, 9 => 0xefdceeeff578eeecf5efdcf8dcf2f0f1ecececeedcf3f3ecf6dcadcaeaf1f8aa
  | 8, 10 => 0xdcf7aaaaeeeeaaf8efdcf3f5f1f4dcf8eff6f5f9edd6dcf3dcf4f1f47805f6f7
  | 8, 11 => 0xdcf6aaefadf5cadcf0f1aa05f1aaf2f3adf9f9ef
  | 9, 0 => 0x7863ca7b6363ca787878ca6363637863caca637bca63ca636363ca63637b78ca
  | 9, 1 => 0x7bcaca787bca637b78
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 1 => checkCutEntry dom_30 roots_30 7 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 3 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 4 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 5 => checkCutEntry dom_46 roots_46 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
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
private theorem z6_144 : ∀ i, 144 ≤ i → i < 157 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 144 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 157 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144))))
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
private theorem z7_160 : ∀ i, 160 ≤ i → i < 166 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 6 160 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 166 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 48 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 48 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 7 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (11566353197178273984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [2, 10]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [12, 14]⟩, ⟨.and, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130558__k11_aux

theorem PEqualNP.Outside.V_meta_130558__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11566353197178273984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11566353197178273984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130558__k11_aux.upper, PEqualNP.Outside.V_meta_130558__k11_aux.lower⟩
