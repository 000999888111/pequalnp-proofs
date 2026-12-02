import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130123__k11_aux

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

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x3333aaaaffffaaaa3333aaaaffffaaaa3333aaaaffffaaaa3333aaaaffffaaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x333300000f0f0000333300000f0f0000333300000f0f0000333300000f0f0000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xffaaaaffffaaaa00ffaaaaffffaaaa00ffaaaaffffaaaa00ffaaaaffffaaaa
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xff00000f0f000000ff00000f0f000000ff00000f0f000000ff00000f0f0000
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xf0f8a0a0f0f8a0a0f0f8a0a0f0f8a0a0f0f8a0a0f0f8a0a0f0f8a0a0f0f8a0a
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x3333aaaa0f0f0a0a3333aaaa0f0f0a0a3333aaaa0f0f0a0a3333aaaa0f0f0a0a
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x33aaaaffffaaaa0033aaaaffffaaaa0033aaaaffffaaaa0033aaaaffffaaaa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x3300000f0f0000003300000f0f0000003300000f0f0000003300000f0f0000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xffaaaa0f0f0a0a00ffaaaa0f0f0a0a00ffaaaa0f0f0a0a00ffaaaa0f0f0a0a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x33aaaa0f0f8a0a0033aaaa0f0f8a0a0033aaaa0f0f8a0a0033aaaa0f0f8a0a
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_51
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (2, 3), (2, 18), (50, 18), (51, 19), (32, 33), (32, 48), (34, 35), (51, 35), (50, 48), (51, 49)]
def r1sG : List Nat := [0, 0, 2, 2, 50, 51, 32, 32, 34, 51, 50, 51]
def r2sG : List Nat := [1, 16, 3, 18, 18, 19, 33, 48, 35, 35, 48, 49]
def mpG : Nat := 0xfff
def pool6G : List Nat := [56294992052481]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf6b7e47b
  | 4, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00000000c000c000c000cf0000000f0000c000c00000000a000a000a000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8984
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff0f3ce30f30a20
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc033ccba300b65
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 5 := S_51.noCircuit

namespace S_54
def pairsG : List (Nat × Nat) := [(0, 16), (2, 18), (20, 16), (22, 18), (50, 18), (20, 52), (32, 48), (36, 52), (50, 48), (54, 52)]
def r1sG : List Nat := [0, 2, 20, 22, 50, 20, 32, 36, 50, 54]
def r2sG : List Nat := [16, 18, 16, 18, 18, 52, 48, 52, 48, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [59606463156240]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf5222b96ee504f08d19745bbcc6fe53986e9c2f85330ac99359d7af430dc39482e6351430ee9ea8c
  | 5, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2200220022002310011000000002a802a8000000050000000500000aa000000aa000140014001400142200220022002200000000550055
  | 0, 1 => 0x50005000500058800000088000000015400000156a80000000000055005500500050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x531c4532b4521a439214532148531453274532645341432104
  | 5, 0, 0 => 0x53214
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x39710f422ccf2acc682f
  | 0, 1 => 0x153c60c3c43fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf9400f82a0ffea00681f
  | 0, 1 => 0x15f06800f83e0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 6 := by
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

theorem low_54 : Lower dom_54 roots_54 goal_54 6 := S_54.noCircuit

def isoMv_57 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51

def isoMv_60 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (5, 1), (2, 3), (2, 18), (7, 3), (7, 15), (8, 9), (8, 24), (13, 9), (10, 11), (10, 26), (13, 15), (14, 15), (31, 15), (20, 16), (21, 17), (22, 18), (23, 19), (28, 24), (29, 25), (30, 26), (31, 27)]
def r1sG : List Nat := [0, 0, 5, 2, 2, 7, 7, 8, 8, 13, 10, 10, 13, 14, 31, 20, 21, 22, 23, 28, 29, 30, 31]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 15, 9, 24, 9, 11, 26, 15, 15, 15, 16, 17, 18, 19, 24, 25, 26, 27]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 10
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf350dd61ccc4bc34c4bb9369c29003928bb7bfdb637db1f561ca63ca58cc9e732407a65a074a6dd9
  | 5, 0 => 0xccc4bc34c66c9accb41bdfa3b123b15892b4184b723d966c599be9b23385d7e81f16380d170d0f4214e17f6b
  | 6, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffffcc00f0f0f0f0cccccc00ffff0000cc00cc00aaaaaaaa0f0f0f0f
  | 0, 1 => 0x88888888ff00ff00cccccccc88008800ffffaaaa5555555533ff33ffc000c000
  | 0, 2 => 0xffffff0033333333f000f000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1942c419441458ca241944a419429419501428827430ca14194814188204
  | 5, 0, 0 => 0x651052432b42ae2b42751b8a20a8dc50c54658342a37342051b8a17a8dc5685563715aa3715aa5
  | 6, 0, 0 => 0x3715a15
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 29
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7fffffb003ff932666c00ff800181b002aa932000d9b
  | 0, 1 => 0x8880c1e1fe033363c404000ffa4c8aab66cfc9ffe06000
  | 0, 2 => 0x1fffe00cc9c3f87200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeddbfff54803820667c50ff122581f102abb76ff8fbf
  | 0, 1 => 0x88e8d1e1ff0333e3c407440fffffeaa2448fc1df807040
  | 0, 2 => 0x1ffff48cc1c3807040
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 7 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 7 := S_31.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (5, 1), (2, 3), (2, 18), (7, 3), (5, 37), (7, 39), (20, 16), (21, 17), (22, 18), (50, 18), (23, 19), (51, 19), (20, 52), (21, 53), (32, 33), (32, 48), (34, 35), (51, 35), (36, 37), (36, 52), (38, 39), (55, 39), (50, 48), (51, 49), (54, 52), (55, 53)]
def r1sG : List Nat := [0, 0, 5, 2, 2, 7, 5, 7, 20, 21, 22, 50, 23, 51, 20, 21, 32, 32, 34, 51, 36, 36, 38, 55, 50, 51, 54, 55]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 37, 39, 16, 17, 18, 18, 19, 19, 52, 53, 33, 48, 35, 35, 37, 52, 39, 39, 48, 49, 52, 53]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 9
  | 5 => 57
  | 6 => 20
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xff88d4b9d6a4b767c89465dcc4498f699ab8f43d86a4d0a3310a56b22e67edbc00455c22
  | 5, 0 => 0xfc89f3b2fbdd863af42d8fabec33fc03eb5a9133e991930dd06dc2c2caa27dc4c9741f9ac3fb1c85c3b49ad1c06065eabb6f0173ae954663aa4a6ff0aa303c4ba9f6f27ea542467ea52812d9a0dd3c6693b1f77a9367956492799a8c91ce5cb88f1cbef18f028b4c88c6349f83be0b2d836738277f7334ba7f5901157dfd035377d9601c76e444896d9883a06d2fac36688ac3ec5f214d135eeb8f225e5faf5b5b852baf58aaf338573a553c572021974c040eaf46bf4ad935b619eb31d366d82e297cdd273d3e8119959676170b3739126eb69912030dc7111a234f0d9e03af046f0bf6
  | 6, 0 => 0xf150752ed9b010acd8f9f269d1cd36f1bf98b147bef1a836ba2e0454902df2c467d0cec255bbd1f444608fe22cc02b602932dee327b801ee236d2b7b2352f7d61249c6e811927a610322b61c01e8f02a
  | 7, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc000000000000ff00ff00f000f0ff00aa00ff00aaf000a000f000a0ff00ff00000000f000f000f000f0cc000000cc000000005500000055
  | 0, 1 => 0x3300ff003300ffff00aa0000000000000000ff00ff0f000f000f000fff000000ff0000cc00cc00000000aa00aa00aa00aa00000000f000f0
  | 0, 2 => 0xff00ff00cc00ccff00aa00aa00aaff000000000000000000000f000fff00f000000000cc00cc00cc00cc0000ff000000ffff00cc00ff00cc
  | 0, 3 => 0xff00f000f000f033003300330033cc00cc00ff00ffcc00cc00cc0000ff00ff00ff0000fc00fc0000000033000000330000cc00ff00cc00ff
  | 0, 4 => 0xff00f000ff00f033003300ff00ffcc008800cc0088ee00aa00ee00aacc00c000cc00c0fc00fc00f000f0cc00cc00c000c033003300000000
  | 0, 5 => 0xfc00fc00fc00fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc508f414e081414204d40c504c42ca24840c5087418314140c510140c20404
  | 5, 0, 0 => 0xcb08965432c124c50c204945432c26095003142050314b08155cb08a254358b09250c554249432c21c951832ca25432d2254518b48935532c2489518348945434020495
  | 5, 0, 1 => 0xc225e454314b08a514b09235432e228950c52d2314314249151832e125432c226050df2d2254314b09e52c274935432c270956d5092254b68248950c5092054b08124d5
  | 5, 0, 2 => 0x1832c1254b48934850cb0a449432c248052c228935432ca24c50c228945432c28c952d224c354248944d50d224c45432c284952c225e35432c224f514e2c249432c978c5
  | 5, 0, 3 => 0x32e248951832c979432c2901518314b49432c274950c52c449432c226650c52c295430982515
  | 6, 0, 0 => 0xd02c248960e72c248960cb54248960060cb48956c32c248960cb09224d60cb09228960032c228950cb09225e600b09224d50032d224c500309225150cb09225160032c225e51832c2489600314b0925
  | 6, 0, 1 => 0xcb09204960032c204955c32c248960cba024896
  | 7, 0, 0 => 0x32c24895
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf882800fffffe4f88ffe4c80d7e4fff2800cf0d7e4f883c00077001b
  | 0, 1 => 0x77c3fff882800000d7ff30f281bf88ff00fcc2800a88b2e4000d7e4
  | 0, 2 => 0xfff3cb8f88bae4f882800000001bff82800fcc3cb807700fffccffb8
  | 0, 3 => 0xff8ffe4033c347fccfffffcc3c00fffff00ffc2800000c300fff3cff
  | 0, 4 => 0xff8ffe4033d7fff883ca0f88bee4fc83ca0ffcffe4fcc3ca00330000
  | 0, 5 => 0xffcfffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffc0c0fffffffcf0c0c0fffc0c0cf0c0c00003c100000000
  | 0, 1 => 0xfffc3effffc0c00003f3f30f3f3ff22ff120cc0080addb2ed0000000
  | 0, 2 => 0xffffcf8ffff2edf22c0000003f3fff2c0c00cc3cb80dd00edfeeffba
  | 0, 3 => 0xff2c0c0f33c3470cc3fbf0cc3c90fffffd2cfcc0c0f22c3020dd3cfd
  | 0, 4 => 0xff2ffd2f33ff7f0cc3cb8addbefd0c03c90cfcc0c00cc0080f33c040
  | 0, 5 => 0xcfcfcf8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 41 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 41 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 41 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 41 then wireAt i else 0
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
  | 4 => 2
  | 5 => 17
  | 6 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa24ca7cb46bf4ad9
  | 5, 0 => 0xe6ac928edae29eddc7af0354bfb70f65a5e2e6eb96f96cd5833ecb2a7e36a1b879ebcb4579d197a068111a2b4973335c45126ad241df7fce3e506641302eb07614697dc0
  | 6, 0 => 0xfc6186b5fab4a6aef7570b67ede69525a5e2e6eba3f876e69661eed3963660d182092a6e6e2182753ed527902659db280ed4e76f0893e084003c1023
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc510100001c01010e1010610102101000000a101c410080101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10
  | 5, 0 => 0x91338876524303302
  | 6, 0 => 0x888888383883838
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 57 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 57 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 20 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 20 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_59 : Lower dom_59 roots_59 goal_59 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 48, 50)] (by decide +kernel) (by decide +kernel) low_57

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 48, 50)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_61 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 16), (5, 1), (2, 3), (2, 18), (7, 3), (5, 37), (7, 15), (7, 39), (8, 9), (8, 24), (13, 9), (10, 11), (10, 26), (13, 15), (13, 45), (14, 15), (31, 15), (20, 16), (21, 17), (22, 18), (50, 18), (23, 19), (51, 19), (20, 52), (21, 53), (28, 24), (56, 24), (29, 25), (57, 25), (30, 26), (58, 26), (31, 27), (59, 27), (32, 33), (32, 48), (34, 35), (51, 35), (36, 37), (36, 52), (38, 39), (55, 39), (40, 41), (57, 41), (42, 43), (59, 43), (44, 45), (61, 45), (46, 47), (63, 47), (50, 48), (56, 48), (51, 49), (57, 49), (54, 52), (60, 52), (55, 53), (61, 53)]
def r1sG : List Nat := [0, 0, 5, 2, 2, 7, 5, 7, 7, 8, 8, 13, 10, 10, 13, 13, 14, 31, 20, 21, 22, 50, 23, 51, 20, 21, 28, 56, 29, 57, 30, 58, 31, 59, 32, 32, 34, 51, 36, 36, 38, 55, 40, 57, 42, 59, 44, 61, 46, 63, 50, 56, 51, 57, 54, 60, 55, 61]
def r2sG : List Nat := [1, 16, 1, 3, 18, 3, 37, 15, 39, 9, 24, 9, 11, 26, 15, 45, 15, 15, 16, 17, 18, 18, 19, 19, 52, 53, 24, 24, 25, 25, 26, 26, 27, 27, 33, 48, 35, 35, 37, 52, 39, 39, 41, 41, 43, 43, 45, 45, 47, 47, 48, 48, 49, 49, 52, 52, 53, 53]
def mpG : Nat := 0x3ffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 59
  | 6 => 2009
  | 7 => 2469
  | 8 => 513
  | 9 => 29
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xfb68fcd2fb078af5f9ebae8cf66b3df2ee83ca36e067d8c0de61ae49d8c5b1e6d4ab8b88d2866842cf8b4759c178162bb9fc90b1b9d1a3cdaeaf2bd9ab2b971fa2ff1743a08a055b9fa15a5d9f6eafe0974bdbea9334095490e879698f3165738c2550a98aeb9f86828214d67e6fe6df7d9601a977c0c6b575a4873774f140606ec4744965ea5bd16403262860cbe1f05b3b14875589ab1f5439c4cc430e6709384bc8f635f1b22c322910222f85125b2978dc1e27818dc725e4b5fb24fd80a61d7c95011c789d3a1bc771ce1a3c328511b74f19105dadcf0db767e10b701be305aad1f90467430001a443ad
  | 6, 0 => 0x661bc37064e55dd0621227c06071a8105cc6db205ca50b205a8e7550598a42c059658610565bc6605630936054e9db305408470053adfc3051c9d060505ecbc04fd21ad04dc8ace04d08f6604c1c42b04ad8f3d047f9442046f0e03044c50f703ecc48203ddfe9703d0493d03c1d79e03be15df039aa1c1037aeb68033dc992032627e403226dd8032159bb031121e203093f3002fb5a8202d9969402a663da020c753601ecffb601cb845101ba676601b79ac201b39b6401925d2d015f1420013248aa01236b360101a69800ec0eae00dd21ee00c91dd300bf18a7009211d3008e8e9f00781815006244bc00618ae9004c81e6002a57e4001c6bc00016f3b3
  | 6, 1 => 0xb8a6bf40b736b620b6e55100b4bb6e50b368f5c0b2f712f0b29ac780b0f9f020b0dd0070b0964110b06a3a20aeb74480aa1e3fc0a9e09980a7f4ee20a47f2fd0a34e08f0a18413f0a16a16609fcb22009f7aaac09f2d89009ec054009d3f32009cf589909a7e2cd09806107097f4255097ab81809707537094b5dce0942b701093bde92092dbadd091a5b9509145e3a08d7f62e08b4771108ad139f08a115d8089a6d30087ab52b083d8429082ee07607fd846307e8a2d707df8e7307cebc1607aa72d207965299075ff6d6073c0d49072b8745071a10740714ed340701f29306f37bbd06de6d1906ddfee206c2548306bf745106b1ddd3067c5c310661e8aa
  | 6, 2 => 0x10fabdeb10fa9a2510fa373510deba9210a224c8108cfbf11068ae40105bd1701059f24d102ef39d1017e4240ff0ac860fbe6fce0fa774f00fa66c830f8ebd750f89cf670f4905d20f256f9e0efd143c0ee048c90edb506e0ed212710ec8cd5b0e969e9a0e54c2180e4cb3250e3db7fd0e2146200e0fde780e077a7c0df71a910df1ed5a0deffcdc0de2a7dc0dc2092b0dc021750d9a77b40d8f089f0d7ee77d0d70a1550d69d37f0d397a6a0d2cb9380cf0b81f0ce0f56b0cd1ce260cc9fedd0cbfa4d10cba933c0c78e8e30c6475ab0c3b1c200c292e5b0c1d13100c16fa7d0c05a2a50be3b33b0be0e3310bd4b1ba0bccdd8b0bb2b8d70ba7f0c70b8dbacc
  | 6, 3 => 0x161fa33916159fab1603466915f2079e15ec3cf415e6266715e0cb1c15b9992415a1232d1589168715425a9615409d0315345396152ace5d1516332714dc059c14d552ba14c27d32149a9bb914409076143c44bc1431c3581425a65b141b9d7713f2ead713ecf13913eb84bc13dcac8c13dba9b613d1140213ce5d7c13ba6c2b1356be0e1351838e13426d151327e2a6131fbddc12fed45412fa564e12f9b0ba12f8368212ea1a2912e36a6512cce34e12a511cf129c2d5d12944cf01277c7db12722592126dfbbf12547a4412394fe712386523121e57ad120e9a28120d635811f3928d11e8231f11d777b411bc82c9119c3d071156809b11305f58111cdf87
  | 6, 4 => 0x1b6a5a5b1b610f3c1b529d9c1b3845b91b2342701afba9e41aef5afc1ae554351abe6de51abd9dc01aace10f1a9fb1f11a755d051a70005f1a4683fa1a31cd941a25df461a229a9c19f25a2819ba1388199ad5e7198a1b7c19862f86197535d21957ecbb194d63d01948089219467b3b191f39111916829d18fd585f18f6236a18e2944118dfaf2d18bb57c518b743ee18b14afd18a3849b189b9fe51823fdfb1808efe017ed733d17ed716c17eb03f117e9714517e9672d17e7234017b9fb31177be15d177170ee174ddd7d174afdc9173dac481739e43a1728422016f8a2b7168c9019167270b216693ee81659fc8016558cdd165037b9162fb6b41622100f
  | 6, 5 => 0x2205cd3f21f6e6a121dc168d21c875b021bf01dc21a14247215a245b214122992131479320f51a8220d921aa20d54d3220ce286120bd7cfc20a75a51206cba9520549cea205452c8204f4e97204c28ee201ccec5201c965c2014f6ab1fee67d81fec0c171fcd65b81fbd7fc51f4766ce1f4265011f3ba55b1f159e9d1eff7a931efd92dd1ef1dae41edeee741eb438f81ea7e60d1e9014ad1e6218d31e06cafd1dfc4fb01df7c4d81de18a6b1ddcc0431d4a39ee1d22afa81d13f04c1d11b6e41ce17dde1cd61edc1cc851cf1cb5070a1c9824711c551f6d1c4f8d901c44150a1c3bc2ca1c359df31c330fdf1c09f7011bbfa64d1bb9f6c01bb51d411b789a28
  | 6, 6 => 0x28499006282d00c6282951ab28232e97280fc4af27d53e6d27d00ee02791efa127630b732757262b2703085a26e9df3d269da3b0267b850c267b44e12622c219260c4b88260bdf7625f551be25c887c425b7c6e8259d9ae02591c76d25801011256e2f30255c355b251774e024f31bb524f04b4e24e7ddb024e544e824e5027224dd02a724d9109224d6e1c8249b79c9249b0d85249186d1248fac64247d37572475901f24717560244bec262422a8f7241bd60023fc7f8523f30f8223f07f6723e63f3723d7094723bacbff23a6dd1c23a0fd4e239eb01e239ac0132362f2cb2311d4112281e266227ca901227c8dde226ffe6522615647224886be222b4c91
  | 6, 7 => 0x2de165e72dbcdf002d8a3db72d897bf42d83b4092d7eac952d4ed0932d2f83de2d2570082d1c918b2cf5eb502cec9ab22cdcf1dd2ca7cc942c77f6af2c4944712c316ae32c2e4ab62c262d8b2c13b8972bf6965b2bef8f572bedc5d12bc061cd2ba257052b86667e2b83a60f2b7ecb1d2b7dae0a2b6690442b5c24492b5925ee2b2b2be02b2517102b00ed3a2af51e352ae135e92ab3b9702aafb5f92aa393332a9652ee2a9543ac2a8d50ae2a6152ea2a35a9a22a08679c29f022d229c8603b29b4513029aabd4a299412ef299160a729908a98298b61ac29711cf92950433e2930a2a52923ae002901ec2e28c6494d28c5470028b4c25b28a9b2a3288899a1
  | 6, 8 => 0x33f5da5a33f3418d33e94ae133c3e6613376b3273374eb3e33671c9633305632331c0539330ade2732fc7e7c32eec14b32eafe2c32dfb30932d17cb132bae3e132b8f346329d011732939673327ae4c03225f99e321ea84e3209c3cc3206e4bc31b490a93199e1f43190fda7317d94203165665a312ca72431215cce30e3981a30d6f4ba30bf0f1130abf60a30835c2a3061f7e43049b5013030855a3024775d30236ef03008d22f3007566a2fd8c3012f97d4682f93f6682f70ce332f5aaabf2f50fa852f36de402f0d3a472f09e2d92f08ce512eff08522efc60542eee3c9f2ee3f7182ed4dffc2e9bfc242e8ce0e52e852e2f2e5c5bab2e16df622e0e2708
  | 6, 9 => 0x394ff07039490c3439452d34393a4abb3913c7d33903749638e28d513884acd8387c8ba7386a73d9386673b238662d313859bf823845022a383ffab6383a77d1380b79f637f986d237e2ee8b37d0038637c8003637b0a89237977afc3787bd79377081623722921b3713bbb9370a929236e77bac369f127c367d643436764a253637795a363745ac36369b91361a740f360b18ff35e398a735bd9f7035b69025358d181c3588ca13357ea47c3570c4843566ee4535662f79355f0aca3535f03e351c8c793503a5e834fb811e34e7a18634de24d234d4440f34bd92e334994a313469fb293468872934484a88344709bf3445ac78343c084834193e1933fa1aef
  | 6, 10 => 0x3f24e87a3f1f806b3f198fac3ecb5c063e326b5e3e2dc00e3e2b00e53e242ad43df97c8f3df7af273df477883de7992b3dd807293dd67f2b3da0e1be3d97606b3d8229103d6089e83d545d6a3d45543c3d454e7f3d3b31793d2e60de3d1e19783d08f82f3cf59fa73cf404033cea12bf3cdff66f3cd79ce63cc8111f3c969a253c6a02683c5a21143c59c6e23c5869623c3459403c307b343be75cc83bd9ed483bcfa0093bca96b03bba35263bb548263ba7e9943b909e783b8d25ca3b6c5d693b269d983ac8a48b3ac386673aba12b83aa085ab3a7467503a6f5c953a18acd73a071de939fb5db839be48cc39bddf0e39b9036439a77766399b6110396f0236
  | 6, 11 => 0x460be9de4606896445d52d5145baa795459a6438457a8313456d4dbb45624755455fdbf3455a05144555ecb84551597b44dd5b5644c85a6844bcabd944b25ca644aedc314488fbf2446d84ea446cf9fa44690c9c446341a44459c9ea443e78e9443d1989443991984419325744180a2143f8cb6a43ef795143b44f4d438e3099438086bb43545411431e6b0d4318995042fee4d342f2322142de58b442bb7d6e4291b6b34238109542339dc541ffaa1e41be250641a2d4ff417a81cf415e89a841023b9040f8c77b40e04ea640d7a7a540cc510440b13f8240a5283e402563a640186a3a3fe41e243fddda9a3fd3881a3faeb0663f8d05f13f50f5da3f2774f6
  | 6, 12 => 0x4d3d4c124d26eda44d1d0ecc4ccf01ce4cc6026d4cb7f1b74c9ca0254c6cda4e4c3b2f7d4c13f5054c0f2eef4bfc4ffe4bee6d794bdf236a4ba196b64b98f5c64b7220a24ab2ac0f4a7d3a354a6ca5344a68e3754a5eb5434a524d514a2596724a1a73d14a09d9c249f4bbfe49c6788449bb4a5f49b88c1f4958f14d49524d674942496d49221c7848facd0148e747f048e578f548e46cb2489853df4897cd4c486d42534859b7784836b0244821d80948168a0447c7b23847c3ae2e47b1dfcc47b02abb47adb0e347a70187478bbf94473265e8471aa61d4717237b470779044701a45b46f1c95546c1c14946894df5467c1341466cddad464da80f460fd059
  | 6, 13 => 0x54bb764b54b81142547043fa546d7a0c53bc1b2253aedf2953aca3d25378cc1b536560d25335f5b3531a038452eda6df52d7ff2852d44a3c52bc22ed528bd3645279d4e35259a755523888625238667a521b612f5214e8405203cf7e51e6ac3251c2f0d551aa9dc151a014b5519e5f3b519daa92514a18ff5129f39851292c7c50e4919350a17daa509deae450717368502af9ee501b42cd5010f8d54f86e5464f85d0be4f8270bd4f7c0abf4f6b3f0c4f51e2694f4be36e4eed922d4ed95e184ed1e0234eb0c7724e5cc6ee4e3b60b84e1361c14e069c8b4ddfb92e4dd8b1e54dd089644dc98a5c4dc83d8e4da195334d9a45664d8589224d7b96584d70d439
  | 6, 14 => 0x5ca7fa535ca6155e5c56efb55c352a025b9da10e5b62a2885b45a6f85b35570b5b03973a5af169bd5ae31dc35adc90ee5ad2b0f15a75ca855a74197d5a36e39a5a3605d15a32a71a5a0869b359f0a09c59df37c559c60ea159aee04e59a9e71f5991e9c5598049a259606bb05956b6015947410d59440b56593f1a86592cb1105903102858e32f9e58c9254358bcfd2358a964c55896ffd45872094d584d05f357f8fc4457f2abcd57b0af525799168f578794ff5738c896572abc6f571d8d2d571940a05704bfe356ed28e656dde29156b2f5ad56a5c34e5697767c562206705605cc8055fba6e955e5f27055e3f0b255e0781a55ca5541559458155577274d
  | 6, 15 => 0x63eb98e06380ec72632f1ac862fa5b2662de11fd62c4e45f6263d73061fa16b761eba5da61db8c1561cc4e8f61a43c1e6175c9e861686b566143e9b4612cc1ec60e97cff60e5fe4360d3876560c8266e60a05d56607d2b75605add0760508a8760410b7f6034e912602fe574602bcfc9602b4efd6005c1b65fcdf8475fca00f05f8e164e5f72a2e65f3c4d2a5f1cb7325f039ddb5ec3f6585e9de7fa5e8bec135e702d4a5e3b08295e347aea5e3404ad5e26aef35e177c725e14491f5e13788e5dfbe1915df43f4a5df171055dec9f995db47bf95d5cf8dc5d574b1e5d538e8a5d39c2045cfeddbf5cf9b49b5ce704d55ce1f7915cd723815cd31a215cca70cf
  | 6, 16 => 0x6abaf0986ab23b246a9ddd186a7629926a6c47ed6a67f60d6a39f92e6a384ccc6a0dc0616a0153b269fd9b4b69fd9830699f4369698d51ba697aa067694d3a346930cedc6914cfb968fcbffe68ee995a68ea44c068d768d368b4beaf687a976d687724016859eedb683fb8616811ecbb67c02be067b9e1d6679bbf96679425e867801ac8677f730e677ea6c86760fb6b6743a1bd673c5c4f672fd05167024a0e66427f576628f7e5661ffd0d660f12ec65e76d9d65cd365965bc40d065a4c5d765987d756564ec67655df3e8654a3e89653d59ad6535679e65325889651d928364f831bb64dcadf464ba1bf664a4927e64754c9e641d25ff6413d3d7640d966a
  | 6, 17 => 0x71df26b871ac95c3716194007103cd7870ea460670ce6ffb70c44dfb70bde77a70938bb6706a7d4d7065cd79703b906770325ba8702388646fd7dae96fd531076fbe90086f9b13466f782d2e6f3960f16f2dc9df6f177a846eda54ef6ecee48b6ecdfc2d6e8ed3736e4d11f06e1205af6e043c1e6df3e0c26dd94f3a6dadd5f06da56f9c6d4f478d6d4c043b6d40fc7c6d2c65886d1dcb976cf519a76cdbef046cd8b94d6cd409426cc5e58d6cbe28646cac88ea6c91eb596c78d1326c3c95036c2badcb6c223d206c1e99236c15f8336be483816bd0f00a6b9c6e856b8760c46b83de286b455d496b3ae2d26b1c42f66b010e9b6af133956abf5c8e6abeca9d
  | 6, 18 => 0x79d088d279ce6f0f79a23f9e798a809f78f770c678c58a3f789a9d5b78975a6f78720226786fae3a7867791a7843981977efbb2077edb3a977a7ff5977a244617783a4897781c250778046d7774ac144770403787702b00876c0e28976ba363f76599256765293bc7637f2a27625546f76115a8275fc30f375e1abd675e14702756b25ab754c8622754b36c875350f9175319faa7529442e750a77df74bc8e9b745abfa9745170c374297a2b740f224873f21cfd73c7f73e73bf5a69739cac377397e2387387bf73737d137a73514ca9734b4dae732d678472ef6dca72e87a6872d6a9c272d0f80672b23bf772a163f17298639c721ff37671fa180571e2c010
  | 6, 19 => 0x82169e8b820c0f6581bfff12818230aa81526ad7814c867f814528db8113e1dd80fe47ff80c9db0f80b1eb7f80af71c8807fbcbe8003b4907ff2edcb7fda4eaa7f85c0f17f5a791e7f2cd48f7f28a68d7f048d187eeac84c7ed070697ecd52bf7eb1071a7ea3b1607e9b47227e907afb7e80a88a7e7cd12c7e328b0f7e0587877dfe97d97db32d8f7db0bbeb7d9246277d910eeb7d53dfa17cf729597cf064817cc958997cb0de5c7c686d067c1aa37b7bc75a0f7bbae31b7b859c1c7b59935b7b54d9d77b3832d67b271b9a7b0379b97af2ccf27aec93267ae0a11d7aaf71917aa4e8857aa4e56a7a4e015f7a409cc67a2be2bb7a0eec327a0824227a014505
  | 6, 20 => 0x8bdbf11e8bbf96208b8876158b8828ec8b7f85088b3cad508b392fdd8b3112128b26eecc8afed94a8ac502b18aa38bcc8a2228858a1c45d689ca3ca189a9d6e4899004d28981fbf488fa4db98867baf3882ea73e8818c20387e61eba87ddfdd887c0a42a875cfc09871f3f9487191cef869eca388688a830863ee25486371c0b861345c385f980f785f1430a85daf65585c45d4285b26a0b85517c9c854143ba8521c51f84fccbd184f24f0b84d94d4984d5e4b484c97243849fc7968444869b83e5ff0f83d3fa50838d808e836fb8e2836ba89e83659068833bb76a832dfa39831391d28305193682afde8a8263928282586297823172d8822e3588822df5ab
  | 6, 21 => 0x94146ab593a4ce1493a4b7de938dc2bc936b18739363b98e92b76db692a71a7992a69b2092993b0f9296e197921d236c92155681920d91f591d785fc91ca5e1e91b4079991ad40309180cfe591679000913d09c09131230d911e976b910b64ff90f0787090bf9c7290bd92a4909a3b059070b4e69036774d90235712901815b3901566f3901031508fbe19f28f9215868f5a36088f4176b68f3ed9f98f1e70e48f01c5668ec188228e9fc9268e9d47588e33b0768e2d50288e13f7218dfd058b8def485a8dcff1a48dbdfee98d9760db8d95f8c68d5005f68d4cc9dc8d42e7fa8cf5d39f8cdcd1dd8cb005158c864e638c500d2b8c1aebb88bfc27118bdcacdf
  | 6, 22 => 0x9d13f6189d03e6639cf72aa59cdd57e49cd4f7439ccb545c9c9b9f469c6a4db39c1e5c589c1a6c359c029e899bfe57e19bfd33f29bca97099bb1c6919b5c214a9b18a6099ae4a5339adb48b79ad686ad9ac6bd249aa49e809aa465dd9a59acbf9a57f30a9a4b717c9a32ae2a99bd0b2a99b553cb99ad4fc199ac2d0f99a7f3ba99428cac99179fc898f4fe9798f49bbd98d54542989179c8984c3af297a7848897a020fb978b6c3d96cbf7aa96ba5a4196aef7979678ca889668e7d0965eae439645c252960bc71b95e8281895c8393595ab1932955b9508952710f094f7c06194c4d1d494b1cd8f947d6c3c94780a0c94741734946f1f6a946dd4e894425858
  | 6, 23 => 0xa3b80509a3a4df47a390943fa3593c72a352c7e9a340c1c0a3393f65a32ce0f7a311e5c9a30fa256a303f758a2ff1743a2eee3ffa2825c71a1f0748ea1dcf61ba1ae64d0a190e44aa185439ca17b64dda1776605a168656aa14166d5a110162fa1071073a103abaaa0c67b84a0aa5402a065672ca05031c3a026d8f0a00b39469fedecd69fd77b8b9fa5a8fa9f9a5aa19f8ef0d19f7951c29f67cab99f58fd9b9f41cd6a9f4014449f3cda9b9f2c17d29efdaaf79ee96b359ecfee5e9e7b9a469e7316099e59b0a89e3839c39e302ffc9e2956589e0f4baf9e0c92009e0879879df2e2899ddab0559d7c85009d7ba7379d6d66ee9d65bf3c9d62c2819d6225b1
  | 6, 24 => 0xac59af4cac3f7c6eac29b38babfdfe7babb775b0ab8d8679ab42051eab22b002ab167f1dab117fe4aaaf064daa9d2897aa94b2c6aa8e55faaa6fdd42aa3ad4d0aa0de157aa028695a9ee8eb4a99c4bd1a98f8152a8fc3611a8a1e6fda8a1779ca89c7014a88737c8a8758606a84747dda83dd321a82373d2a8207922a8032657a7ea33e4a7d54439a779f702a764d989a719f1f1a705aa9da6fc76d8a6fa0da3a6f86785a6dfaa79a67b8ad8a6508615a64c1bada63adfd7a5e717a5a597d4cea563ffd6a557c3b6a548b590a53f7401a5363430a531daaca52d4434a51afae0a47f26fea470de5ca450fcbda43e1b6da42f1e65a407c672a3f36c29a3e6b8a7
  | 6, 25 => 0xb69eb56db68ed664b6695d9eb64a8591b626a68bb5d89775b5cfef88b5c2481ab5ac19c3b5a42555b570546eb55b4d77b5325d72b5061b72b505c4d2b4b7f768b49266e8b4565877b3fa1523b3e4cedcb3bd8432b3a1b98ab37f303db2f9edc5b2e220cdb2d18892b2c0c5c9b29955e6b29258eeb2877889b2192119b1ed975cb1be044fb1a27f24b0fc2df8b0a865c6b0a7c834b06e2521b04481dcafea7b56afabe69caf87932caf322c7daf2e51b3aec5fe5eaea238ceae79532aae6b34a4ae4cf411ae48495bae3f81c9ae1a8a93ae146348ae11317aadad17a4ad7ad9cfad59d44aad48bfd1ad3814cead165c6facd9ab42acd73aa3accacaa3acac4dbf
  | 6, 26 => 0xc285a30ec20d7555c1dcf752c1a5cde6c18d189cc18412e0c14fb300c10f87c6c10820e4c08e3b97c06e5939c0657376c00bf33ebf666da2bf53b509bef01876bed6b315bebd682ebeb73b7dbe89946dbe57b2c2be5765acbe3e6607be31d68ebce75020bcdca96dbcdc3606bc9449efbc768f73bc66544cbc4c1ab8bc0a33fdbbdc6d40bba463c7bb61a7a0bb2d04f2bb08cdcebafe038bbae3eb25ba9cea93ba6a27ffba292f7cba0755a8b9d2ff81b997d8cbb9968a82b9720104b931e345b92c82c5b8e487d1b8cac10cb8bea88db8679c3bb8576359b81845b4b7d7aa90b7d5f2deb7d2c964b79e0472b78c38dcb75776c4b748fa17b6ce55fab6a60560
  | 6, 27 => 0xcef65597cec5266ecebc8436cebc0a1ace95d0b6ce2c521acddb67d1cdd2bb5ecdcdedcecd95c2e0cce45a2ecc9a4819cc99befecc6c5de8cc4d68eccc47c16fcc2001becc0a88e6cbfc4a32cbfbcbb8cbf15fc7cb8e8251cb6c5887ca4f699fc9e681e5c9af27d2c9683370c93b1929c90fa1e4c8d01681c8c44a4ac87cce24c824c9e4c7f6f96fc7df3805c771b867c75cf385c731a74fc70a88e3c69dbb61c61228d8c60a7666c5d4054ac5bf51acc597fd4dc57fe2b8c52b7620c4a51c45c464d16cc460511ec44d7d6dc43d13bdc421849ec40aa386c3cfca56c3b3b1e9c38e5b11c37bc330c3769d6cc34137aac323322fc3131f63c2d474bfc2acfe0d
  | 6, 28 => 0xdc53f80adbe6f49ddbe2fb4adb7868cbdb19ed00daf02c62da845815da6b5653da085788d9f64fcdd9d83442d9c2dd0ad9a8f461d97d583bd9623b4cd8f8f86bd8c1f664d8b2f1a5d854acfdd83155add8121609d7dd5a60d7b2b37ed745089bd73d0c15d70bd8d1d6e90412d6b1f1d8d693a8f6d6708a27d630071ad5ed56dbd5937f38d59242b5d54814eed518c0d7d501de26d4e67982d4d1b38dd4a7d006d468895bd468242bd3333df6d3225edfd29b16a9d2555ac5d23d35acd1ec13a3d1e679ccd1e2e8bed1976897d18e0737d16fd047d15e0196d0be888ed0750a37d070e3fdd044f370d0169cf4cf71d080cf2fe06fcf1f3b3bcf04d667cefb6bc3
  | 6, 29 => 0xea2c2a3fea05381ee9dc09d1e9d63afce9455e4ae933df68e92ae060e8aa00ade86e0f64e85192bee80e99cae8063865e7d9f5f2e7a88687e751b9a9e71abdcee63c5419e639b6ece62ff6d8e62fc4a0e60cdf95e5a8788de5221eb2e4dd538be4ba162ae40b5d7ee3c99959e3b7da64e3ab4aebe3810e48e36feee2e2f2a3cee2ae4dbde2a37985e29ea881e23255e6e22ddc5fe206eee0e1dc1dfde1ce3c1de1bdc208e198ea6de1721471e14f3373e0f6a923e0e275e3e04f6a3edfed5a42dfc26d5edf9301aedf7b8128df530dcbdeb6199fde5dfc2ede3d101add9a9d75dd6699bfdd2400f6dd197658dd16a8e6dcbe414cdcb9649cdcaa29bcdc58b6b8
  | 6, 30 => 0xf8c3eeaff866464bf7a6fb8ef798a245f7792fe8f75d7286f72bb195f706d0fff7032598f640d262f63f4529f5d0c3b2f5cff88df5bd6a64f59e310bf5851674f570cbf4f56f3a87f524d58ef4c55829f469dea2f45f032ff448e76bf42c8a9bf425f4c8f41d59acf3b04063f385627df269d4a8f2637c39f25ba483f237bfbbf2304c74f1ecd2b4f1e24a06f1d1be11f1bfa95ef1bc4d7af03a4ee8eff26df1efa703a7efa15749ef81d8d4ef6fa679ef20539cef1b8df0eef998f0ee84da59ede0eb80eddb106dedc6df55ed9d7cf2ed7a1824ed2502cded1d7547ec78ce25ec6c1726ec4582deec41d777ebdca842eb967318eb84c092eb445e38eb39b573
  | 6, 31 => 0xfffd1545ffbcc5cdff7b3cefff6542a5fee742e9fee319e4fe84e949fe3290dbfd0d3a9cfcda0c41fc48bce7fc47648bfbda7836fadb9db8fab3bc12fab15c18fa8b67affa6851c8fa32c00df9eba6c6f9c4a4cff9973a58f9886105f94acfaef9092d19
  | 7, 0 => 0x5a82a2b0583d11105717a68055be94d053be41f0533fba60519782504fa6d9d04d064d1049fa28c049dd295048599360474d6a104715e16043d33b90431f9f90418f5920408974203f8197003f5a31803e863b503b92f860371beab036fa63b0361e5ad035dd96e03199a1402c7e1c6028ca67a0265ec620263fddc02572a2702463e47021a30de02157c020214de4a02038aea01ed864901dd076b01c1c6fe01bcd51601b5fa6001925d2d01770a73015f4010013c182a0118105d00fe21ef00ed4cdb00eb434700be802c00bcc88900a8eff1009978f5007e6b570074f4b80070d492006fd8870056d6c50046fbbf00204fdf001121220010041b00053ce1
  | 7, 1 => 0xb70e1e80b1e92010b0f9f020af1588d0ae4e73e0a8ec6ec0a55a7470a51d1c70a4e06c40a4a18090a49c2db0a3a77c00a3643350a2e15390a2c4ac90a2632930a200d4a0a1c88f40a0ce8610a02080a09a617b7099667a7098152de097f4255096ef7ea095537f909184f6508d775d308cb9ce108c04d1d08a714d308a115d80895d5190893c4d7086df8bb083591010828ba4707cb813407c6446507b67af807983db6078c48b20788554107850d32074e33b2072330e4071ebcc606f11f8a06dc1cba06d33f7406d1977a06cf00e606b6b95906afd4fc06a947f106a906ea06a471e5066f5b8a064a4999062cb0e00621d8240620bd3c05b2eac505ab6a77
  | 7, 2 => 0x108dfb0010873aff1082e40b107eac71107db0951059f24d1058c1c11056c74b1053415a10451f3210425b501039159510240caf0ffd599a0ffaf5b80feca8e60fe2f5fd0fcf05c80fc134c50fb172a50f7738da0f5e8c8c0f549abe0f4d50c40f4449ac0f39231c0f26a12a0ef2837c0eeac9300ec14a8e0e7ba3c10e68f5ce0e5684bd0e46c47b0dffa0f40de050250dddf39a0dc576640daeef0b0d5b5e310d4b6ee40d2e0ffc0d1a20270d16ec7b0d152e4a0d14f5cd0cfdf2310cbb9b490cba933c0c80d2490c7d955a0c3025590c2d1daa0c294f510c208e310bd38b9f0bb6ced80bae5b370ba8a9e60b9ee2060b9e8c080b8dbacc0b7a8be00b732acf
  | 7, 3 => 0x165c8fbd1621547116202697161fa33915d8c2a615bf0bfb15a59d0a159e41e5159d84ef159301331586e4e01585bdc915822a4d1571b562156abd5e15613a26155737d015557d261512820214fbc5e114afea85149a4ea114871cc5147be17a144ddb3d144090761410a821140ddc32140c94de13fa91c713df462c1370e8061357233a133bd6551332ca01132f46dc1308f5b912f5bc5712e71c2f12e6d71512d6319e129ee5fd1249a3621231c29f1229b727122391de121f887d120731931205153611fdb94911d3a26511c9fc5911b8c7831194d57e11932b79118950971182c6e9117fb2ac1157991f11319c9311227e6f10f31c5810e20b5d1099544e
  | 7, 4 => 0x1b18156c1b0cee2b1af5031e1ae554351adb9ef91ac426e21abd9dc01aa51f3a1a939d131a76b50e1a72e9c91a67ed6b1a3db4e11a1fdaad1a181d6d1a166d4c1a0a201f1a0397ba19f58fc019dd7b8f19d6e25419d6702619c9f44019ac1751198a1b7c1981400219729319196c97d419587814190748be18e348b818d23d5e18b26e2218ac6e2518917f94185ae1601840553e181b6ec8181928c2180cbd0517e17fa417e0543f17be0f8e178afc101783d36c17803e9d17802805177be15d1764400a1747ce401746a36f170706f517028266170095b516f8a2b716f4db1e16ed244d16ec058416e850db16e3f63b16a0d74d1698fc721682538b167ebc1d
  | 7, 5 => 0x21125065210f144020fb4f1320edd6ff20d54d3220cb0c8a20a75a51208cb32420805a1c2059c65c202288472016bee31ff483da1fce16b31fc1cba11fb5a0c21faca7e11f6445561f5b9cc21f3e23d61f2940421f26c67e1f2268c31eeaed8a1ed593121ecd9e481eab3bf91e8c7e6c1e85d81f1e7b3bf21e6e6ef41e4d154f1e2227861dfc4fb01df5c4f81df4cffb1de93ccb1de5e1d81ddec6001d79aa8c1d6b48681d64beba1d5d80861d25289f1d0c61251cf35bee1cc80f721cc7db6b1ca861561c9476741c8b4a7a1c6ef0421c6686f61c44150a1bb8628c1bb5a1481b88e5471b8240731b5aa7ce1b5236211b50f3c41b4f49211b34b95f1b23c71b
  | 7, 6 => 0x2591c76d25897d4e2567284e25651281255eaa50255dffbb2554eb34254920962538032f252f45e324fe889724fc8f4624e7ddb024c4e5db24bc32c92492bc23246a0b8a245dbecd24308e45242de5f524236ae32405f5cc23f30f8223efb98523e95a4623e5f4a623da46b823b0b50723aa133923a12dde236e490a2352cdb52346209c2343ced9233bab0922f64b3822d42c9422bbc0e022a39c5a2284b333227289a0223fc74c223ec96b2228c590222383cc21ea349621dc168d21d2836121a79f79219e81df2195a69b2193e1a32189589721883b572185dc37218387ed2176a61621701c68216cd56f213b8299213a6697212644542118d8ca21155e4a
  | 7, 7 => 0x2aa75ad22a8989152a81d2442a7192fc2a62b2842a20277c2a136a142a029de029ebfa5729e8be2029c9501129c7eff629b4d48e29af862a2987bad9297400f82961a8832920d6ee29067f0b28b43be128a72ff9289f0ccc2898a3ce284c9da52842aab22841347c282ec36b282e0aca28260cdb2825298d28108f71280835bf2807443f27d55db227c9dcab27c44dd527b96f1f27b43dd427a28a292791efa127872db92773f42327492699274390fb2726dd47271715f227105714270595fd2703085a26e77b1b26d0844c26c74c0626b85e4826a3f89e2676ef69265099e32613f6fd26135ace2609b8e82608b5c725fd7cc625fb5ca025d1e1fb25c5d193
  | 7, 8 => 0x2fa0d4092f903c322f6289282f36de402f244e602efe754c2ee415fd2ee11b4d2ed106232ec607ad2ec3c8822ebbfeea2ea15e5e2e80ed852e73ac012e65c3952e5faa492e46958b2e1f778a2e1d68462e19b6e22dfd8d012ddbe4da2dbd37962d7eac952d6e622a2d6b904b2d4ca52a2d3297b42d0b08af2cfde7c92cfd4cb22cf5eb502ceb62442cbfb75d2cbb319d2cab82b72c9d909e2c56f4bc2c4e3a172c46bbda2c316a892c0efdf22c0d41422c076e612bf7c72b2bdb9d0b2bd49bf52bd39e862bb167452ba8dec92b8ad2742b6d142c2b6a14522b56f6542b411ce62b3852982b08aee72ada82fe2ad80d042ad2a9b42ad101ba2ac5b9242abf74ef
  | 7, 9 => 0x34bd92e334b3dda734aeaf2434aa0c4134824e4b34779434345c48993458ac2333fb4bbf33f8bf9833f8b6f933e033d933df7b7b33ae285833ad9d7f339a4d6d3395cf30338b14573385f826337098c03355b65833536a97333fecef3322b57d331d2fe733102a5c32f5b1f632c4c0d932bea0a6328aacd0327517903251ec4f322e923b322a4df6320a74ba31f3ad7631e82b6831ce809f318e383a318a72ef316e3c87315dcac2315708a131556914314ffb3e311656bb30fab30230f8fd8130f1220030d6f4ba30c2219f30a10f1c308a8d7e303247ff302f8f99302c87ea30228a36301ff871301c9a4430141405300d73083002e9fc2fc59b482fa60ebd
  | 7, 10 => 0x39e6a09e39d4ef283992544439922abd398755ce395f96ae39423ba6393fefff391f6c3e38f9f1d038f267cf38eea17b38deb66738ddce8d3899b8e1387cf5323872f2083859bf82383ffab6382d8f773811164c3806298c37f8e3ca37c41bdf37bf22d737aba67c3787bd79376cca45376907f13754d5b5374701c6372231663715fedf37085ff93705812c3703a23e36e6415536c90eb036bc79e136727dff3668da8b3622fc1e3620a030361a740f35fccdd635e7bfcb35bd9f7035ac22d835a1263435870745358231293580c310356c3315356a9e69355a85df3532e67c3529078e3503913f35017f8434f2ac5c34ea9d8534e1759d34d3ac5d34c38519
  | 7, 11 => 0x3fc2cda53fbcee743fb29a3f3faa646c3f96f1e83f84d33a3f73c4e33f6ffd453f67eff73f6012973f4bef103f36e8fe3f313b653f02c1643ee60e733ec683df3ebb1d233e8b9a093e4cdb073e4848ff3e3f28e83e294fff3e1e6a8c3e1638a33e098a5f3e066e433e0301fa3df6acf93dd895033dd1787d3dc8296e3dbc044b3d9545a13d7b3eea3d75964e3d71fd593d292cba3ceaa2313cb7623b3c8fcec03c7bdb083c771e663c3a6aab3c30dda73c2cf4da3c119cc73c0b81023bf742e43bed95723bd23dc43bb9d7843b9f59253b7f5a3e3b7827f33b6f5c593b22fa393b02a7df3a9a5db33a8927f03a76391a3a4b0b373a2919be3a071de939f7320a
  | 7, 12 => 0x4628104a4624ced94623f110460f061b4607c98e45c9e09e45c3f60045b5059c45a4de7d459ded53458c1b08457ce1024557dcba454874e6452dec824514c0b4450fbe9044f3bbc144f278b944e9c20444dd5b5644d8eb5a44bb846044aae8624456cf9644540bb4445383ff441dffbb441217be43ff470e43f8662a43d0d33c43ce667f43bb3ff143b3b5f043734da5436960f9435b0702435368dd4340b35a433a2c4e42f9159c42a5c7fd429d17f442774b7a426118cd423d3c4e4224a1e641fc6be041db438241bbd4fa41b7690441b2163d4163e5fd414e70624133cc2040e06b1a40d524be40a1669c40587af64026f8e8400d5dbe3fddda9a3fc6f07c
  | 7, 13 => 0x4b550f714b45bfcc4b2cb8664b0721694aee95694aec655d4adbafbd4a8512674a7fa04d4a7e3c954a7819a44a5dbca74a5c2baf4a48e4f94a1b18154a058ddf4a04c69849f8371f49ee266749cc1a8349b03c2b4990e8174987d2004948608649376d6f49313e4e4922e2cf49134c5c4910e1cf490d76454909972048fdf2d748f220d548efca7f48eaf00048c4501b48c09c6248983f36489636af4887d50148667011485240da47f0f69047ef23c547e55ee647dc3ca447c2ddf347a0981e477b8fc84774e1d0473e695f47308869472efb64472615a1471f490c46f8474e46d49ae646ba482546938be5465ec409465b53c64646e00c463f6b2246346683
  | 7, 14 => 0x5101344e50fcb6f250fc017750f4e59f50e61cfa50e09ea750c6031e509cfade50927dbd508168075073a025506c24dd506a1adf5048c82e5047705c502c207450212a1450192adb4ffb3acc4fe884164f968dac4f8a3cb44f60f9854f0a1a614f09552f4f0945814f05d74d4efd8ae84eb9b44b4eb0c7724e99d6554e849a2d4e42b01a4e3716484e318b114e2a84944deb64974dd1aac44dbdc7b54d7c1ea04d699d1f4d5ffaea4d5e5d8c4d5415874d5193cd4d121f5c4d054ea84cfe8a6f4cefaf374cd3f7294cd2cb034cc3be474ca53e9f4ca43fac4c9039a14c7ff3d74c7e4bf04c73645e4c4b76954c2e2dab4bf1bf454bee6d794b5a26174b59e911
  | 7, 15 => 0x5793f505578a7e975789e6f7578794ff5785626657647e1957582310574a3c0757378c3856f73cc156f51c3656d73f1f56d3c25556b7581b5697767c565e118d565d83fa56590b9555eaa36555d43d0555784b9c556da6c7555672e15529dc49550f9dbf54cd2663548cc5b554628d2b544faa1e5431b23f54307b21542a9fec540b553a5409ad4053d8dd9253aedf29539fb7ea5396465d5387e094536d4d26535d66b7533f126353376968531f7e7b52f219fd52dfc42352bc8da3528cf084528577355271f78f525ec5b3524b30b652131f6c52083abf520551e451fb152a51e6ac3251db4f1a51ccfdab519b1c3a516d42fa5142489f511f5906510fcc31
  | 7, 16 => 0x5cf0a9455cc5a5c95cb2738c5ca7fa535ca58fc65c8c99095c52e4e05c4617e25be7e2d45bdb091e5bd98c4f5bbd4f985bb9c0fe5b6f09f15b62bd445b55415f5b45a6f85b26af105b212d615b0a164f5aff8d435ad097475aca5d735ab8a9c85aacd4df5a79a54a5a757c235a656b815a624a475a60bf715a5f46385a1effc55a06035559ddc3c659d41e1659cd3ac959c808ea59b3ce0359b0e45a5997d10e599470e759606bb0595bb8d459398c745916f36a59166efa58eb419658e4233b58c7185158c2ef5958bd7e3858bcfd2358acce9758a96eab5896ffd45874c9ef583f9659583d6cc1583c4213581ea3c15813abce58039e4a57f6a38757f655b7
  | 7, 17 => 0x62cc084362b1239c629faa9d629ec858628c736e62796e4d624695496245d479623567bb622d0e0962266e7c6205d88361d8116061d21e8961c7627361bd9d9461b0ce8d6178d6cc6178a63c6175c9e86164f40c6142791d60d6c19560d3573560c8f9b360bd331b60abf1866068a520605add07603fd01260222eeb5fefbc7d5fdd15045fd0ebe05faa2c4f5fa624535f83829a5f6459b65f3c4a0f5f1e84675f165cf25f00935f5ee9bd685e8606e95e702d4a5e6d15f35e656a0e5e61fff75e2b0c335e12ea8c5dfc82eb5df3faaf5df298bb5da62f275d99748f5d97f1e35d6ec8b85d5cf8dc5d46c5565d44ea225d3345b05d2b433d5d0c7e285cf286dd
  | 7, 18 => 0x693685706934120d6930df5d692084716914cfb968ff83c268ddca63689eda766861d45a68377a74680e0b5967d5fceb6773c1ad676ecbc26768cb396739e7116739968e672e598166f87fdc66c99f5e66c18c7966c0728d66a930f5668c08886684cbfb667cc29c66704cbc66606e586653a3d96646e30b664606fd6625159d66219e7b65e93dc065dc2b3565d1941465a72849655258d66539ae466536ca44652dff2d6526b9a26520945965152ad364bb1a6864a6aa8e648993966455bf0864343a9a6430b85d63eb98e063e43a6763d74bac63d45e7463bd00d163b72ebb639d7a8163965c2863843d7a63668026634e7c646336757d63361810630fac1d
  | 7, 19 => 0x6e5cbb9b6e25b8ac6e09f0ed6de2735a6dce963a6dcd307d6da404a86d72199c6d6cbf2a6d57c1b96d4f478d6d1b550a6d07229a6cfa59176cf066cb6cc879026c9bff746c873f416c649cd26c3d6c836c15f8336bd21ab86bce1fe76bad69396b9ca6a46b984c416b6888696b54a6466b1e54766afb3f026af2f3f26ae37d0c6ad5748f6ad542766ac5e7666ac0678d6a9ddd186a715e8c6a6bed166a6772746a5e2e496a5c608b6a55e1356a44d0bb6a41b0736a38ec4f6a1cb47d6a161b426a0ced6c6a05ecf069fd983069dd4e6969cae70769c1909169b46fdc69b06abd6998b7a96986998d697efa2a69627b6269548d2469506ea2693e0e7b693d9ecf
  | 7, 20 => 0x741f0e227415db4573ff5c9c73f21cfd73e7ee5673e5a4f873df1e5973dd654a73d47e0973a8a24c739c80e8739446207372295073609e99735bb1267357c9947353abfd7350c393734d3476732cb95172bc21e472ba824072b3325e7283f4cf72826111727d876d725e603f723ff342722b99a171faf0d171f898b371ece1b871ebea7c71cee00e71bccea571afb55271ac95c3718d17287182da9a717d774a7162bd45715da11471541dde71533ec070cd5ae470cbec127096dd27709397e4708db2d57050cc0670173424700e5ff370065eca6fc2e2136f987e2f6f7c68896f2eb18f6f2dc9df6f0e63416eec8df16ee6355d6ecf3bf56eacfb596e6dbd79
  | 7, 21 => 0x7b6d9c4b7b59935b7b28e4477b2225937a8b32977a8430347a5716df7a5520847a5120837a451b037a2be2bb7a0eec3279fd2fbd79c81d3079c53e60798d994b79717365796125a8794c9577792a76d37927b89578fb876978e0003d78c8bc00789e7b0c788c2ff5786dfc59784fc85f7844ff2278391ae977e1c31777ccf05577c56654776cef35776a2b53775c214177300fd376d0c1e376bcfd9d76bbf7e376af784d768b9554767fd4e97607a4ff760329bf75f83f6675d26a9f75c7e1937590c5d1758859847581b5ae75457c8475319faa74fb6bb774f44fdf74de029e74d7696374aa61f17482deb27480d24774730a65745ecf4774391d8f7438a398
  | 7, 22 => 0x806943d1805199b48049a7a58023b5c380039c067ff2edcb7fda735e7fda3a7f7fcb0c4b7fca39d47fbcb9d87fb81bdb7f6227847f48326a7f2619507f1dbf9e7f0d29497eeda02d7eed2fb77ed849657ec9c7b37eb814087ea3b1607e9f37be7e9e811e7e9723907e8fecf97e80a88a7e7ba7e07e78e3fe7e69f06d7e5eb0787e5944707e1e14b17e1ad5ed7df9aa907de629e77dc7732a7dc3c7c37dae6fd47daac9397d9246277d76b7087d6f894a7d6e9ad67d4a419d7d2d79607d22d1117d1b47847d1566bc7c7293537c7103737c3a52057c2e85b57c24e16b7c2395e47c14e1757bec4bb57bde17317bb4e2777bac4d1a7b902adb7b8d3a337b8055d4
  | 7, 23 => 0x874ec126874a584a8746a1cb870c485c86ec778b86d62f96869ca762866d9b3b865f7def86453eb98641a3f58628a86885f6bca685f0479f85b26a0b85a3bc0f8578a918857534288569583985517c9c84fccbd184f7cd5e84f3169584e98fb684c938228487d2a78476726283b377ea83b31a7d83a30dea838cae8a838b64088379d2b58363c3f6834c2324832f4a7a832b60bc831da5f98315c7328311168082cb64af82a31138828addea827719248257e1c4825513cd823fe56f823c15fd8232e664822a27d4819b4b08819ab9cc81975c238189d035816d22cc814c09da8147aab0814109e78128f3f38119fa028111d53c81103ad380d3e75480c51009
  | 7, 24 => 0x8f4be6f88f113da78ed4acb68ed3aa658ecc8e8d8ec7b0ec8eb6e2ca8e9d47588e9106df8e6b60fe8e5f8db58e5910f58e4b49138e26e5f78e19b6d98def742a8dd9c8fa8d96fa418d7e646a8d7b42c58d7869e68cf434858cbb13f68c7cbb378c6c2dc88c5d69f78c5c99298c4f1d258c13567c8be58ad68bdb48238bd8ba188bc200e88bbf8e4a8ba351498b6e36028b55b5f88b3dce0b8b2b7d6e8b2a91f28ac502b18a9de2f18a85a9318a7a9db889fc41b189ca3ca1899d86de8931b317891ffe99891d077b89031c77888b0dc6887b0991886c175a884f57a2883d2e4d88320b9e880b8fbe87f02f0b87e29fff87c248c387b698fb87a82a1f875780d2
  | 7, 25 => 0x9714e87596ed6b4b96e8f12f96ddb8a796793360966c0182965c9589964c72dd95c7433b959bf2999553881e94ea215094a45f03946f1f6a94463319941f261e9413414f940883e793eae51593e29c4493de559c93d697b493d352ba937ec4bf935a14d49340ec70933784ad92fb6e8992eed31492ce46f592b76db692b6846892a481c992a4556692646ea39231eb739228b90e91ffdd0791f0135a9180cfe59167487391290a2b91109a51910a122a91068cda90dec3a290c227579066b45d904a09fe903b5a439033b524901160249007e3a18ff8af158ff3586c8fcefffc8fbe19f28fb464b68facd3798f72c5288f6f7fe28f69047f8f5a36088f577a9f
  | 7, 26 => 0x9d66305e9d1c0c8f9d12b9ba9cd4d4749ca1e3d89c926e6c9c8009d79c6d66999c5e13cd9c44bee19c0945a09c0841379c029e899bd4a9df9bd1dc449ba011c39b6f9ad19b6c59759b6995939b0132a19ace43989abae1599a9d4eb79a91b62d9a8d7d6a9a7d7b9d9a78a26b9a67f3379a43ff869a030f4099c997e499a4bb029994f8869964093a99487aa899428cac993a663299386a069937be1a993244bd99179fc8990ffb6b990e95b298f5fe4c98e8341898ce462898a4197098a20661989179c8987d3917985e3987985d5dc99837c2d69836ef26982a83cc9804a48897b7e58a97b2375997a1e2c9977c6217974a5a399747c874972d7be9972d7091
  | 7, 27 => 0xa3ec86a5a3b74bbea39c9fa5a38e18eda375a935a352c7e9a33be304a32013a5a307e057a2ebb8d5a2d4e431a2d4afa7a293f09fa28a69a4a28911d2a2613c84a219d787a190e44aa18ed7a9a15b6acfa14a8c27a13bd84ba12ba838a10dc0fea0fdb8f1a0c6aa12a0ba2447a0b1fca3a0b0d0eba0a58af5a09e7462a0809e73a06a0ba9a065672ca05bb1f0a0573ceca05583c1a03a73baa039bc45a006866a9fd626419fb4079d9fab6f719fa032739f9d3cf39f7bf9f09f67cab99f4d72d69f487e6f9f365fc19f18498f9efdaaf79ee83a579eab00239e99c5e79e58602e9e56811f9e2dbe589daa7bcd9da3ed7a9d8462029d78660b9d77d2899d70dda5
  | 7, 28 => 0xac475efdac3c988dac2a5629abbf31c3abbf0712abba98c9ab857edeab7b52adab65e7feab49c28aab42051eab117fe4ab0e0fa3ab04c9ddaafbc1dbaaf7e2b6aadb85f3aab955c8aa619f79aa618094aa25f412a9f37281a9ed684ba987160ea96554f9a95b1408a944cd73a930a090a8fc3611a8efb302a8aceb64a8aba0e2a87ecf47a8758606a85ec4d6a85b9c23a84315e6a8255610a7f0bf8ea7b3d415a78974f5a73deb49a7352dc1a72eb4baa7153f15a6ea9da8a697cd48a6768364a6762452a672a7b1a5f6f302a59a240ca5948afea574db23a5669223a54b1580a54714f0a531daaca51700eda5054da7a4e8469ca4d35194a4737199a4686f44
  | 7, 29 => 0xb3156a73b2c54ebab2a00218b274a0a9b26acb3eb2671e31b24ac316b2466a4cb226fdd4b1fcd682b1ea3e9eb1a60c98b1804b3ab177f412b177d426b165918ab13f29c4b1200722b1190ff9b0fc2df8b0ec7e09b0e3b6cab0ce6252b0b379bab0a865c6b075b182b052bcabb03b1c5fb0316723afec201eafe9653dafbef88aaf9eea97af6ef3e1af6a54ceaf552038af34bfbaaf196d51aee9412baedbeef0ae95e098ae7a07f8ae5dedc6ae448bcfae40f7faae1a8a93adf95653add8ad7dadbb5be8adb23f2dad7136f2ad6167e4ad5c62cbad4c0a1bad4bb7c5ad433354ad3be70cad21d1fcad09eef0ad0806d3acebc603accc6c11ac9c6f7cac8550d0
  | 7, 30 => 0xbaaab35ebaa9ed0cba7f4b9fba64e0c5ba606b29ba535459b9f8020cb9dd9279b9ca7d3ab9c6ad7bb9720104b954389eb91cd535b8ff8213b8f9db6bb8eef05cb8c773f3b8ba750fb8b4c543b89f0619b899fb9eb88ec8b7b8679c3bb82ebfcdb80decfdb80d583cb80648e2b802dc33b7d7aa90b7b71e71b77e8dbab77e2effb7536befb7491c53b7469ef1b7401fceb72bfc32b714a43db70a572cb6376367b627361fb6238b00b60a28a2b60754e6b5ff4747b5e1844eb5b930d7b558942eb5449823b541d441b528746bb4f6f692b4bc33c1b4734b87b45b5809b3fa1523b3bd8432b3a7d289b39b3461b3686ebfb34d8d02b34c3be7b3401d68b320141e
  | 7, 31 => 0xc2f087e7c2e7a497c2daf057c2d474bfc24efd74c2417fb2c22b236ac2024609c1fec366c1fd94bec1fb3cc6c1a1f633c18ac36bc18412e0c146ed24c10c93d2c105e4e9c10593c9c0d37634c0a7fd53c095bb45c091d8acc0324461c02871debfbf0420bfb3622ebf851e63bf7654e6bf7262babf6dea7dbf653cc4bf12365abf11ad0dbee9f73abeb770adbeab9042be4929dbbdf304ffbde1a13ebdd6b894bd44aaf8bd35eecabcfe4169bcf80b4bbcdb163abcc92f26bcc7e982bcbe24a3bc92439cbc8a5d97bc7ca571bc7b5a4ebc795ddbbc6f13e9bc55a6dcbc41995bbc2ec8febc1d4022bbf2c6b6bb6edc1fbb61a7a0bb49c479baecd58bbab4727a
  | 7, 32 => 0xcb3f2c4dcb16b70bcb11b533caff0947cafc3a61caea07e8cae7dc61cae24f8acabe2c2bcaac0d7dca91b59aca86cefdca546425ca4f699fca466c84ca33ecfcca2f389ec9c03996c928a34fc90c165fc90a77fcc8da031cc8bad58ec8a0763fc854f1bac85246a6c807f97ec7fa49fcc7b969a6c75c52b8c758fffbc746e14dc73df392c72eeda1c6efaa1ec6d9a3e1c6d90c65c6ce8359c6b414d7c66f5291c66b071dc6607e11c64687dbc62abf24c614d73bc5c435aec597fd4dc58dfe2bc5825014c575c09bc53b428bc4b85152c4a909ccc46e9559c46975e9c464d16cc449940cc413c02bc405f0aac3cfca56c3c6151ac368bb42c34137aac3248b03
  | 7, 33 => 0xd475a5e5d43a869fd430d163d414519bd4105bced3cbe778d3bd1fd5d3b9c8cad3b4ff11d39eec29d342b7c3d3425127d30a9d9dd2f50777d2f274dfd2e4209ed2d4b27bd2b34ed9d29b16a9d281ea23d234e197d21a4e1cd1f4f67fd1e29601d1aafba8d179f51ed1793065d17926fdd1566dadd1256833d0e17cd6d092ef60cfd785f5cf65523ecf586f77cf18bc20cf0ecb8ecf00b319cef74cf6cef65597cedaf033ced1b316ce978d00ce470eaecdebb28ecdd100f8cd9feb18cd95c2e0cd6cb131cd4ee83fcd197cd1ccec718bcce560caccb8af21cc7a28d9cc684041cc634454cc5b0663cc4e89a5cc4309eccbcde1f3cb8e8251cb8e127bcb7d8f0b
  | 7, 34 => 0xdd93bec5dd06e3d7dcf62fb8dccf3521dcbfe345dca985b1dca11a45dc791a0bdc67067bdc4190f6dbff3966dbebde8cdb94eee6daf3b57ddaf02c62dae3d806da7ab10fda26a05fda1a3f7ed9fa4268d9e0ee8ed9bf6d1bd9b89b17d9a98532d9a4f755d998a153d916fe0bd8d69c0bd8d386a4d8b2ad0ad88dcbbed854acfdd847fa4bd823951fd7fb9027d7de06fad7899138d7806269d76f21ded7473aaed73f0427d6fafcddd6e7a459d6a4388cd69eb6ddd66922b6d654e205d6363344d61d0dd5d61a4d78d5fede1cd5ed56dbd5de48edd5cae496d5a576d8d58552ccd57fac65d57f7a4cd5791cf1d557c3d7d5220327d51f7162d4c51439d4a7d006
  | 7, 35 => 0xe818f2fae7deeac6e7d1bbc0e7bd6f55e77177a8e749ad08e71abdcee7091277e6e489dbe6600c6fe65c737ae6563d07e63c5419e6334511e62fc4a0e62b425de626c786e58e566ae50f8a4be4e7511ee4e27e5ee4c24696e4ae5858e4966ad9e46f4b18e429f21ce414a759e3d77857e398d376e38d9811e38b94d5e37f5dabe35d3fd8e32ad76de2f9a903e2dcb27ae2cbffe1e24adf59e16004fee15d6829e150abc4e12a70d7e1284933e112bdb2e0e2a67ce0e275e3e0addcd6e06f8279e0528bf0e01f1c9bdf604d6adf36f406df138139df0bc77bded0b868deb1fadbde8d3599de644b05de3d101ade1a07a6ddff65f2ddde2f58ddcbebbeddadcb11
  | 7, 36 => 0xf1ce1097f172dd4ff0f73096f0da96b2f0be3d76f0ba83bff09b91cef08b0e3ff0799319f04df3e5eff24528efdaafc1efafc2ddefa703a7ef95be8def7db586ef6fa679ef57b8faef335fc1eeea3911eed5f57aeec1657feebc63c2ee769129ee1f42e4ee1ced85ee091011ee0296c1edecc577ed6973f8ed41d782ed35b18eed2d3eceed115675ed105b43ec83f7cfec6e369fec41d777ec38359dec19f343ebaed3bfeb7e1f2aeb711ad1eb5bbcf8eb584f55eb51059deb406b8feb21899beae06abcea734c37ea698b8eea5edef2ea38e683e9cd159ce9cae13be93d90ece935373ae8cf8ba4e8c0b413e8b32ee1e85192bee843e245e8436f09e8354fca
  | 7, 37 => 0xfa4e962dfa359d84f9fa5aa8f9c44b15f9ab8732f9985f69f91c22e6f9008fb6f84a8b11f83c89b3f82e5cddf7ee8ceff7c46fa3f7c43d1bf795dc06f76b0da0f75cf226f74545f0f708134df7032598f6fd8a41f6f4ac3ff6e2d052f6a2564ef670f085f67021e0f63f4529f601b9b0f5d4c644f5471d38f53d07daf524d273f4d2a7daf4c930adf4b3391bf4a14400f488d54ef46611c7f45d5697f41c0488f3fedf0df3f6855bf3ee0630f3e6b4a2f3a1c7bcf396896af390d9c5f36d449cf3305146f3031826f2f22c93f2e0c010f2afb1f4f2a525acf2a07572f2a038e7f29b222af29309e1f25261f5f237bfbbf2372064f221e390f2091ed0f1de31ec
  | 7, 38 => 0xffff0634ffdf9257ff945926ff86098aff7d42b4ff77816dff63888bff0a3806fee319e4fedd3cb7fed51986fe69f639fe554becfe40e902fdf38ce9fdb34b4efdaefc54fd93ab53fd61c393fd3ce5b2fcaa14ddfc8f5eb8fc47648bfc20dd5afbec75b6fbd85bc6fb88fb78fb4fa3f6fb3e6e67fb31eed1fb26bad0fb1b61d4fb06259ffacfb439fac3d065fab3bc12fa6851c8
  | 8, 0 => 0x179ba5681780280516ed244d16c885cc167ebc1d167506e1161ad83315303b881512820214b7efae147be17a14755aa7147387c814352eb4141f8fdd140ddc3213b478a2131d3b5412b53745126ac74e11c9fc5911b6e00f111d5c611106cdc710dfc44d10af5719109989db108cbea2108a262d0feca8e60f1c517e0ecd7e060e9187990de1f81f0d4c5b2b0d2e3d660d2c2e290cd4669f0cc27f900c5bdf350bedd9ed0b5d6d290af1fed60af04ea40ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a7109aaf7d8093db6800907828d0769545206d33f7406a906ea06940e5504be9b5d02c7e1c601dd076b01c0cf2f01a7734401737d8800f26ece
  | 8, 1 => 0x323532a731c32ec3315f0dca30c2219f30797d6f3069bd2d30452eee2f21b87a2ee5f83b2db401b12d7c3bfb2cfdd4b62c9d909e2c8995d12ad2a9b42aa950482a5066c52a136a1429e93d1729ac83962900b4f728a5bcb427928aca26dddbc726c74c06265c55042595651924f1d90e24ba3ed624923197242a74e023f30f822327cbea22d42c942232fccd21f40ce021a9023c2085ba6f1f28e87e1eb180c41e75c6c31ddec6001db36f6a1d3ebfa81d291e511d0c61251c8b4a7a1c7f660e1c3bd1d81c1a73291c1160c61b9b06e31b96e8611b2750f31ae554351ad3e37a1a51558f1a28899f196939d218ed5c0818b98c20186b8f5c180f157b17c2485d
  | 8, 2 => 0x4bba97004b550f714a93910d4a7e3c954a258bc54924326649134c5c48be36e947c093684716cec646f3f1d646cd9c5045d1eda14541e8484514c0b444aae86243fdcee443cfd02243cb072843a4cbbe4307780a41e4c453414c6349412582f0409f8ab4409e34a43fd89f2f3fd242ec3fc0243e3f521ef63eca17bc3e51fe3b3d7b1e3a3d41059b3d084ce73ce83b323ce7d84a3cc117773c8ae61d3c847ce43c79d3023bcc4b8e3aefec363a9cdd1a3a2919be3a1aa6c2392a12193889bf72387f886f382614fb37f8e3ca37bf22d737a8b67b36fa74a836aa1577358f846f3578c84e34bd92e333c0c90033ac494933641e9c3354954532c6a5cf3265f799
  | 8, 3 => 0x67108e526640f86d655be55d64ede01564bb1a68644d15206438425e6430b85d63e033f763d8096f630363cc620d6f8d61b0ce8d608a602b603fd0126013f4556001d5a75fecffb25f938c875ebd6c475ca7fa535c5597f65bf8a09c5b8a9b545a910ab55a0f56b159ba9996595bb8d459428c4e58bcfd23583d6cc1574ecf15572b3dcc560409b255fdc57d55da7180555e780a552f3dc755270eae5514da2a53fb90b353ebb6ee53e9ff7853ad13b65325690852b235145287772752652dd551e6ac3251d26b8151bfab7251a2f1b55111b384509f8ca3509cfade50429db54fc5f4ae4f4e6d214f3901574f1c75a54d2885244cd3f7294c8d80f44c50a0f3
  | 8, 4 => 0x84d2c17584135e9584013fe783b31a7d836a9b7e83490ab082fc963681f5a8a98128f3f3804dee4d7fbb0c1d7eed2fb77dc3c7c37db0481d7d24fcc07c3a52057b9abeb87b7c8fb07ac297f57ab727867a5ac6337985c09778ba6f2e76b73a47764d3db5759045d8749a204b740279ad73e927a173be14ec73ba132f73a4843a733d135671e3fb2171bccea571801e4471631f67712a2db970962d48700149d46fef2b266f7c68896f36b6b86f0e63416e04382c6d7b8cdc6d6ed5cb6d42739e6d16df326cf066cb6cd46e566bf5ec266bd02c766afb3f026ad542766a75398c6a0e5a8069fd98306986998d6952e2d969415288690b818467360e8c6716b473
  | 8, 5 => 0xa3bebdf8a3ac4ce7a38e18eda32013a5a184c90da0c6aa12a08ce91fa06ff038a065672ca039bc459fab6f719deb9d439ddb52d89d717a869cee05e09c31e4e49c0a3ca09ba011c39b0132a19a7af97c98e639c89825ead297b3be8397a2ad8896ccd29d95feb81b95cb9afe958aec45955b050b95546bd094ea215094dbd1b49492ddb293a06ffc92e1305c91ffdd07919d2cb5917f8e9790dec3a290c13cd390970119909436918ff96af68fbe19f28f95124e8f8b65ae8ed4acb68d8425078d452c7b8d29a2818c27a7848c0b847c8ac1d3288a7a9a9d8969c355881c49d687abe5728726336286ac8c4885cf5b4385b3ccb185a3bc0f859d96c684fccbd1
  | 8, 6 => 0xcfb1c227cedaf033cddc3d11cdc8ba32cd95c2e0cc3c097fcb78c448ca86cefdca373dc7c92fe007c88323f1c7fd48dcc6579413c6457565c5825014c575c09bc3cfca56c2d474bfc2c42a54c18ac36bc11b76cfc02871debf75efa6be2c3e52bdf4d4f6bd880469bc41653bbc1d1430bae78f97bab4727aba11faf3b9a45e1db96ac126b9653685b93140c9b8db3bf4b7f96484b7aa7e56b6b375dab5f481dbb45b5809b3bd8432b1f1f8aeb1838f47b03b1c5fb0316723ae6ff2a8ad7136f2acd99b96aba7945fab858806aaea7c7ea8fc3611a8e919c7a8aceb64a888922ba7cbc393a7787976a77550a7a6ea9da8a6bea662a558841ea54e664ba4c92733
  | 8, 7 => 0xff0a3806fee14d72fe48ee2bfd733225fc8f5eb8fb1f7172faa3a2ccfa359d84f8ec2452f8da05a4f8437cc5f7a272fef6b22f67f601b9b0f3c7c4c5f029aa86ef6fa679ee18b783ee12c54ded6973f8ece124ddece046c1eccf062fec4ae460eb406b8feacf38b1eac36ef1eaac3b0beaa4dc92e9f6ba3be7baf5ffe6c3db03e6918e0be6527f1ce62388c3e5f2c308e286305de27df1c3e2182b15e1c02f6edf1b03fdde8d3599de53bb01de1a1845dcf66048db27b5cbdae1e332d916fe0bd7d06e5cd7cf11d9d7c3a15ed7a6873cd749a837d6a4388cd6494dafd6363344d5be2d13d43a869fd3f12e28d3bd1fd5d358ca24d2c7c583d1c37e0ed118e234
  | 8, 8 => 0xfffdfc59
  | 9, 0 => 0xfe971ab2ee12c54deab44034e5f2c308d43a869fc43bc065c02871debc1d1430b749d50ab03b1c5f9437159c8ff96af68f8b65ae7d24fcc077cbd18269904ec95d017f514e31041e49134c5c46d957713ef2c9303e51fe3b3d084ce73ba45360358f846f242a74e0196926bf19570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccaaaaaaaa555555550f0f0f0f0f0f0f0fffffffff00000000ff00ff00ff00ff00f0f00f0ff0f00f0fcccccfcfcccccfcfaaaaaaaaaaaaaaaa
  | 0, 1 => 0xaaaa5555aaaa5555ffffaaaaffffaaaaffff0000f0f0000000000000f0f0f0f0ffccccccff00cc00f0f0f0f0f0f0f0f0fffff0f000000000ffff0000ffff0000
  | 0, 2 => 0xffffaaaaf0f0a0a0ff00ff00f000f000ffff00000000ffff00ff00ff00ff00fff0f0f0f00f0f0f0f55555555555555550f0ff0f00f0ff0f0f0f0a0a0f0f0a0a0
  | 0, 3 => 0xf0f0a0a0f0f0a0affffaaaa0f0f0a0a00000000ffffaaaaffffaaaa00000000f0f0f5f5f0f0f5f5cccc8888cccc888800000000ffffffffffffffff00005555
  | 0, 4 => 0xfffffffff0f0f0f0f0f0a5a5f0f0a5a5ccccccccc0c0c0c0ff00ff00ff55ff550000ffff0f0ff0f0cccc00000000ccccccccc0c0ccccc0c0ffff5555ffff5555
  | 0, 5 => 0xfafaaaaafafaaaaaa5a5a5a5a5a5a5a5cccccccccfcfcfcf3333333333333333ccccddddccccddddffffffff0f0f0f0f0000ffff0000ffffffff0000f0f00f0f
  | 0, 6 => 0x3333333333003300ffffa0a0000000000000aaaa0000aaaaaaaaaaaaa5a5a5a50f0f5a5a0f0f5a5a00000000fffff0f0ffffffff00000f0fffffaaaa00005555
  | 0, 7 => 0xff00ff55ff00ff550000555500005555ffff0f0f0f0f0f0ff0f0f0f000000000ff00ff00ff0fff0f000000000f0f0f0fff00ff33ff00ff33ff00cc00ff00cc00
  | 0, 8 => 0x505ffff0505fffffffff0f0f0f0f0f0ffffaaaaaaaaaaaaccccccffccccccff00ff00fa00ff00faff00f000ff00f000fffffffff0f00000ffff000000000000
  | 0, 9 => 0xffffeeee00000000f0f0e0e0f0f0e0e0ffff555555555555cccccccc88888888ff00ff00aa00aa00ccccccccccc0ccc0ff00ff00ff00aa00f0f0fffff0f0f0f0
  | 0, 10 => 0xff00f000f000f000ccccc0c0c0c0c0c0fffffffa00000000aaa0aaaaaaa0aaaa333333333322332200ff00ff00f000f0ff00ffffff00ffffcccccc00cccccc00
  | 0, 11 => 0xfffffffffffff0f0ff00ff00ff00f00050505555505055553333333330303030aaaaaaaabbbbaaaaf0f0f0f0fffff0f03333333333332222aaaa0000aaaa0000
  | 0, 12 => 0xffffffffccccccccffccffcc00000000ccccccccccccccffffeeaaaaffeeaaaaff00ff00cc00ff00ccccccccffffccccffffffffffff0000ffff0000cccc0000
  | 0, 13 => 0xccccdcdcccccdcdcff00ff000000f000ffffaaaafafaaaaaff00ff5fff00ff5ffffff0f0fffff0f0f0f00000f0f00000fffffefef0f0f0f0ffffaaaaffaaaaaa
  | 0, 14 => 0xccccffffccccccccccccccc0ccccccc0ff00ff00fff0ff000505050505050505f0f0fffff0f0ffff0000f0f00000f0f0ff00ff0fff00ff0faaaaffffaaaaffff
  | 0, 15 => 0xfffff5f55555f5f55555afafafaf0f0f0f0fa0a0aaaaa0a0aaaa00000000333333333333330033333300fefeaaaafefeaaaaffffffffaaaaaaaa
  | 1, 0 => 0xa0a0a0a0a0a0a0afffffcfc00000000fffffafaf0f0f0f0ff00aa00ff00aa00fffffafafffffafacccccc88cccccc88ff00ff00cc00cc0000ff00aa00ff00aa
  | 1, 1 => 0xccccccccc0c08080ffffffffaaaa0000fcfcfcfc00000000ccccffff00000000ffcc0000ffcc0000cccccccccccccc00afafaaaaafafaaaaafafafafafafafaf
  | 1, 2 => 0xffffffffff00ff00ffffccccffffccccefefaaaaefefaaaacccc88888888888855555555ffff5555fffffff0f0f0f0f03333333333303330ccccc8c8c8c8c8c8
  | 1, 3 => 0xff00f000ff00f0000000000f0f5f5ffffffffff0f0a0a08888aaaa8888aaaafffffafaffffaaaaff00fa00f000f000cccccdcdcccccdcdccccccccc8c8c8c8
  | 1, 4 => 0xffccffccffccffccff00ee00ff00ee00a0a0a0a0f0f0a0a0aa00aaaaaa00aaaaf0f0f0a0f0f0f0a0ff00ff55ff55ff55ccccccccddddddddff00cc00fc00cc00
  | 1, 5 => 0xff00ff00ff00ff555500555555005555050505050f0f0f0f00001111ffffffffaaaaaaaaffffaaaa00000000ffff00000000555555555555ffffff00cccccc00
  | 1, 6 => 0xccccccffccffccffff00fa00ff00fa0000ff00ee00ff00eeffff0000ffff0a0affff0000ff000000aaaaaaaa0000aaaaffff0000aaaa00003333333332323232
  | 1, 7 => 0xff00ff00fe00fe000f0fffff0f0fffffcccccccccccc8888fafaf0f0fafaf0f0fffffcfcf0f0f0f000ff00ff00aa00aa0000ffff0000aaaaffffffff0a0a0a0a
  | 1, 8 => 0xa0a0a0a0a0a0a0a0fffffafa00000000ff00ffffff00ff000f0f5f5f0f0f5f5fff00ff0fff0fff0f000055550f0f5f5ff0f0f0f0f0f0a0a000000f0f0f0f0f0f
  | 1, 9 => 0xffffff00ffffff00ffffaaaaeeeeaaaa3333222233332222fafafafafafafafaffffcccc0000000000000f0f00000f0ffffffffffafafafafafafafa00000000
  | 1, 10 => 0xff00ff55ff00ff00ffffffffffffaaaacccccccccc00cc00aabbaaaaaabbaaaaff00ff00ff33ff33ffffffaa00000000ff00fc00ff00fc0000000000fffffff0
  | 1, 11 => 0xfffffff000000000f5f5f5f5f5f5f5f5ffffaaaafefeaaaa00000000f0f0a0a00f0f0f5f0f0f0f5ffffffffff0f0fffffafaaaaaaaaaaaaaaaaaaaaa8888aaaa
  | 1, 12 => 0xff00ff000000ff00cccccccc8888ccccffffffff0000ffff0000ffff00000000f0f0f0f5f0f0f0f5ffffffff00005050ccccc8c8ccccc8c8ff00aa00f000a000
  | 1, 13 => 0xaaaaaaaaa0a0a0a0cccccccccc88cc8800005555000000003333303033333030aaaaaaaa00000000000000005555555500ff00ff00ff00ccffff0000fafa0000
  | 1, 14 => 0xffffa0a0ffffa0a0ffffafaf00000000ff00ff00ff00fc00ff00ff00fa00fa00aaaaaaaaaaaa0000050555550505555500000f0fffffffffff00a000ff00a000
  | 1, 15 => 0xffffeeeeccccccddccccccddfffffffff0f0f5f5fffffffffffffafaffffaaaaafafaaaacccccccc0000ccccfffcfffc00000000000000000f0f0a0a
  | 2, 0 => 0xff00ff00ffffff00ff00ff05ff00ff05fafa0000fafa000000ff00ff00cc00ccccccccccccccc0c0ffffffff0f0f0000ffafaaaaffafaaaaccccccccdfdfdfdf
  | 2, 1 => 0xf0f0aaaaf0f0aaaaff00ff00ff0fff003333333300003333f5f5f5f5f0f0f0f0ff00ff00ff03ff03ccccffffccccffffff00fa00fa00fa0000ff00f000f000f0
  | 2, 2 => 0xffffffff00030003ff000000ff00f00000000000fafafafa00000000ffffff00ff00ff00fc00fc00ccccccccccffccffff00ff00ee00ee00cccccc00cc00cc00
  | 2, 3 => 0xcccc8888cc888888a0a0aaaa0000aaaacccccc88cc88cc883333333322222222ffff0000ffffaaaaffffffff00000303000000ff000000ff00ff00aa00aa00aa
  | 2, 4 => 0xaaafaaaaaaafaaaaffff0000fffff0f000000000f0f00000aaaaaaaafafafafa00000000a0a0a0a00f0f0e0e0f0f0e0eff00ff00ff33ff00fafafafaf0f0f0f0
  | 2, 5 => 0x55551111555500005555ffffffffcccccc88cc00cc000000fafa0000fafaf0f0a0a000000000afaf0000afaf0000ff00aa00aa00aa000000aaaa0a0aaaaa
  | 2, 6 => 0x44445555444455550000ffff0000f0f0fafaaaaa000000000a0aaaaa0a0aaaaaff00ff00ff55ff000f0f0f0f000000000033ffff0033fffffffcfffcf0f0f0f0
  | 2, 7 => 0xf0f0f0e0f0f0f0e0aa88aaaaaa88aaaacccccfcfcfcfcfcf0011555500115555f0f0ffff00000000000050500000505000000000ffffa0a000ff00ff00ff00aa
  | 2, 8 => 0xf0faaaa0f0faaaa00ff00fc00ff00fc3333333333333030cccc8888c8c88888ffff0000ffaa0000fffaaaaafffaaaaa0000ffff00ffffffffccffffcccccccc
  | 2, 9 => 0xff00ff00f000ff00ffffffff0f0f0a0a0000ffff0000ff00fcfcfffff0f0f0f000ff00cc00cc00ccff00ff03ff00ff03ff00ff00ff05ff0500000505ffffffff
  | 2, 10 => 0x5555555500005555ffffaaaa0000aaaaffffaaaaffeeaaaa00000000fffcfffcffff0000fff000000f0f00000f0f0f0faaaaaaaafafaaaaaffffffff55555555
  | 2, 11 => 0xffffafafffffafafccccddddccccccccf0f0f0f0a0a0a0a0ffff0000ffff5555ffff0000ffff0f0faaaaaaaaafafaaaaccccccccccccc8c80f0f0f0f0f0f0a0a
  | 2, 12 => 0xf0f00000f0f000000ff00ff000000ffffff5555f5f55555ff00ff00ff00ff0fffff0000ffff00ffffffffffffcc0000ffffffff0f0f5f5f00000000aaaaaaaa
  | 2, 13 => 0xffff0f0fffff0f0f00ff000000ff00ffccccfcfcccccccccffffafaf0f0f0f0ffafa0000f0f00000ff00af00ff00af000000000005050505ffff0a0affff0a0a
  | 2, 14 => 0xfffffffffafaaaaa0f0f000000000000f0f00000f0f0a0a0f0f0f0f0f0f0f5f5fffffafafafafafaaaaaa0a0a0a0a0a0cccc0000ccccc0c000000000fffffafa
  | 2, 15 => 0xf0f0f5f5f0f0f0f0f0f0f0f0f0f0f0a0ffffeeeef0f0e0e05f5f5f5f0f0f0f0f0000000000005555fefe0000fefe00000a0a0a0a0f0f0f0fff00ff00ff0aff0a
  | 3, 0 => 0x3333323233333232ffee0000ffee0000f0f0f0f0f0f00000ffffffff0000005500ff00ff00fa00fafafafffff0f0f0f0ffffffff00000505f0f05555f0f05555
  | 3, 1 => 0xaaaaaaaaa0a0aaaafafaaaaaf0f0a0a00000050500000505ffff0505ffff0505010155550101555500000000ffccffccff00fc00fc00fc00ffffffee00000000
  | 3, 2 => 0xf0fffff0f0f0f0fffffaaaaffffa0a0ccccccccccddccddfffffffff0f0f0a03333303030303030ffff5555ffff0000fffeaaaafffeaaaaaaaaa0a0aaaaa0a0
  | 3, 3 => 0xf0fafafaaaaaaaaaaaaf5f5f0f0f0f0f0f0000000000f0f00000f0f0f0f0f0f5f5fffffa0a0f0f0a0a0ccccc8c8c0c0c0c000005f5f00005f5f
  | 3, 4 => 0xffcc0000ffcc000005050f0f0f0fffffffff050505055f5f55555f5f5555ffff0000a0a00000ffff5050ffff50500000ffff0f0fffffffff555500005555
  | 3, 5 => 0xfffc0000fffc0000aaaaaaaaafafafaf000000000a0a0a0afffffafafffff0f0ffffffff00005f5ffafa0000aaaa00000000555505055555ffff0000ffcc0000
  | 3, 6 => 0x101010101010101ffffffffffffff0000330033003300330000ffff5555ffffffffa0a0a0a0a0a0ffffffffa0a0a0a0f0f0a0a0a0a0a0a0ffff0033ffff0033
  | 3, 7 => 0xffffeeeeffffeeeefffffcfcfffffcfcffffffffffffcccceeeeeeeeeeeeeeeef0f0f0f0f5f5f5f50f0f0c0c0f0f0c0cffffffff55550000ffffffffffffffaa
  | 3, 8 => 0xfcfc0000fcfc0000fcfcfcfcfcfcfcfcff0fff0fff0fff0ffffffffffcfcfcfcffffffccffffffccffaaffaaffaaffaaffffffffccccfffffffffff0fffffff0
  | 3, 9 => 0xf0f0000000000000ffffff00aaaaaa00ffffffaaffffffaafff0fffffff0fffffff0fff0fff0fff00000000000ff00ffffff0000ffff33335555000055550000
  | 3, 10 => 0xfff00000fff00000ffffaaaaffff0000fffff0f0aaaaa0a0fffcfffcfffcfffcffffcccceeeeccccffffffffeeeeeeeeffff0f0f000000000f0c0f0c0f0c0f0c
  | 3, 11 => 0x5050000050500000fffffffffff0fff0ffffffffffccffccfafaaaaaf0f00000ffffffffffaaffaaffffffffffeeffeefffffffffafaf0f0aaaaaaaa0a0a0a0a
  | 3, 12 => 0xeeeeffffeeeefffffffcf0f0fffcf0f0fefefefeeeeeeeeefffffffffffcfffc00000000000000ff0303030303030303cfcfcfcfcfcfcfcfccccfcfcccccfcfc
  | 3, 13 => 0xa0a0f0f0a0a0f0f0ccccccccfcfcfcfcfcfcccccfcfcccccfafafaaafafafaaafff0ff00fff0ff00ffaaffffffaafffff0f0f0f0f000f000fffff0f0ccccc0c0
  | 3, 14 => 0xfefefefefefefefefff0ffa0fff0ffa0fffffffffcfcccccfffcff00fffcff00ff0fff00ff0fff00aabbaabbaabbaabbfffffffff0f0f000fffff0f0ffff0000
  | 3, 15 => 0xff00cc00cc00cc00f0c0f0c0f0c0f0c0f0f0f0f0c0c0c0c05050505000000000f0f0f000f0f0f000ffff00000f0f0000f0f0c0c0f0f0c0c00505050555555555
  | 4, 0 => 0xf0fffffffeeffeeffeeffee0000333300003333000f000f000f000fffff0000fcfc000000000000ffffccccfffff0f0fafaf0f0ffffcccccccccccc
  | 4, 1 => 0x5555ffff00330000003300005555555550505050fffffefefffffefefffffcfcfcfcfcfcfffffffffffffff0ffccaa88ffccaa880000fff00000fff0
  | 4, 2 => 0xffff0000eeee0000ffffffaaffaaffaafffafffafffafffa0f0f0f000f0f0f00fff0fff000000000fcfcfffffcfcfffffffffffffafa00005555555500000000
  | 4, 3 => 0xff05ff05ff05ff050f0f0f0f0f000f00f0f0ffff0000ffffff0fff0f00000000ffffffffaaaafffffffffffffffafffaff00ff00fff0fff0a0a0ffffa0a0ffff
  | 4, 4 => 0x330033cfcfcfcfccccccccccccccccccccfffffafafafafa00fa0000000000000f000f00030003000300030000ffff3333ffffffffffff50505050
  | 4, 5 => 0xffffff00fff0ff00fafafafaaaaaaaaafff0fff0ff00ff00ffccffccffcc0000ffffff0000000000fffff0f0fffff000aaaaaaaaaaaaa0a05555505055555050
  | 4, 6 => 0xfffffffffff000000000003300000033ffccffccaa88aa880f0f0f0f0a0a0a0afafafafaeaeaeaeafcfcfcfcccccccccf0f3f0f3f0f3f0f3ffccffffffccffff
  | 4, 7 => 0xf0f0f0fff0f0f0fffffffcfcffffcccc0000005500000055ffffffccffccffccaaaaaaaaaaaaffffffffffff0000f0f0ff0f0000ff0f00005050505050505050
  | 4, 8 => 0xf0f0f0f0f0f0000fffaffaafffaffaaffffff00ff00ff00f0f0f0f0fafafafafffff0f0fcfcf0f000000000fcfcfcfcfffaff00fffaff000f0f0f0f0c0c0c0c
  | 4, 9 => 0xaaaaaaffaaaaaafffafafafafafa0000ffff0f0fffff00000000000011111111f0f0f0f0f0f0fffff0f0f0f00000f0f0fffcffccfffcffcc000f0000000f0000
  | 4, 10 => 0xfafafa00fafafa005555000000000000f0f0fafaf0f0fafa0000000033330000fffff0f0ffffa0a0ffffccccf0f0c0c0aaaaffff0000ffffcfcf0000cfcf0000
  | 4, 11 => 0xff00ff00ff00cc00fafafffffafaffffaaaa0a0aaaaa0a0affffeeeecccccccc0000000f0000000ffaeafaeafaeafaeaaaaaaaaaaaffaaff000000ff00ff00ff
  | 4, 12 => 0xffffffffffffffcc0000f0f00000000000ff00cc00ff00ccfac8fac8fac8fac8f5f5f0f0f5f5f0f0ffffccccffccccccafafafaf00000000aaaafafaaaaafafa
  | 4, 13 => 0xf0f0f0f0f0fff0fffafafafafafaaaaafffffffcfffffffcffffffffffffa0a0fffffff0fff0fff0fff0aaa0fff0aaa00505000005050000fffff0c0fffff0c0
  | 4, 14 => 0xffffccccff00cc00aaaaffffaaaaaaaaffccf0c0ffccf0c005050f0f05050f0ff000f0f0f000f0f0ffffaaaacccc88885555555555550000ffffeeeeeeeeeeee
  | 4, 15 => 0x5555000000000f0f0000ffffffccffccf0c0f0c0ffffffeeffffffeeffffffff00330033ffffffff000000fffffefffefffefffefafaf0f0aaaa0000
  | 5, 0 => 0xfffffffff0c0f0c0afafafafaaaaaaaa000055550000ffff000000005f5f5f5faaaaffff00000000ffffffff0000aaaaaaaaafafaaaaafaffffcfffcffccffcc
  | 5, 1 => 0x11001100110011
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x100201c0005141c0200306c1a500c0201c0006541805c0800c0750380800c1301d4080581301c0050100e00c07045415028070001450200304c0704940400c07048115010030400703d40e0340301c0c50100802c0a00140900c0201c0050200301c0601540400c02004005
  | 5, 0, 1 => 0x102800c070014270100301c0f5010030080704940402003098075020160940003140e05403028075020240280701941500c0a01c1250100306c0703d40400c07000235054030282200140400c020840050702000c1b01d41c020030681f50101e020030694170200301c1d5
  | 5, 0, 2 => 0xc070001106540d00c070003250c40d00c0700143002003028075010030bc0201d40400c0201c0050100301c2e0a540900c07000115060030280703d40800c130b40050200304c000b14040800306c2b50a80e0340301d40304c07000295070030280703d40403803008075
  | 5, 0, 3 => 0x40200301c3450100800c070cd41500c070000550a808058250014030280703c19500c0a01c060a540800c070b8195010030282b03d40400c0703c0550c40300807001418080030282b5
  | 6, 0, 0 => 0x10080280700043601008108000b00561040e10003028076010080fc0a0b03e609c0e0700800c1a60103d0200301c1260203c01c000503a609c0e0200301c0c6010080ec2d0003a60380804007050196020390280700019601020020030282b601038028070482960100e020030283760d803028070002960100800c1001c356
  | 6, 0, 1 => 0xc07000290643a6010081080a01c3e609c040200308412602403028070a435601003130000142960204b028000b019609c0400c4a000296010081240a068006010030282d0002960100e020031200760600e020030281a60100e00c0a01c476010460200704814609c0400c2c0a43560104500c0a01c2960100e02003028446
  | 6, 0, 2 => 0x100800c250483a602003168070000c60100800c0a0005960381c00c1001c58601046020571580061540e0200302807601003028071502960100800c0a0005360200301c00014326020490280700019601008028250005260c40800c07000056010081440a14000613c0e020031380760104d0200301c056010460380800c1a6
  | 6, 0, 3 => 0x9c040201608400619c0819803000056010030bc0a0b02960100800c0a19400609c040206400c076070080e00a01c00601063028070002960700800c1001c1260380800c0a188196184271800301c00617c040345e01c0060100800c0717405602003068000640c60100e020490400760100e020030285c60100800c0a01c5b6
  | 6, 0, 4 => 0x106b00c6a01c35601003028760002960207501c000640c60100800c070b8746010031cc000b072609c0e0700d00c0760100e0207102807609c0400c071c03560100800c0a1bc3e60106e028070002960381c080030280760106d0200301c3a6010081b00a01c0061ac091a8070001461a44f0380800c0760106800c0a01c296
  | 6, 0, 5 => 0x20c1c020030400760381c0200302882609c040208101c1260381c0200a01c8061000301c000147f609c04020031f80760100301c7d00029601045020030282c6010031cc071f07260206600c0a0007b601008058250003a601003028001e8296010031e40a01c2961e01c0200a01c1460100a1dc0005029605c0800c3c01c006
  | 6, 0, 6 => 0x20030002c0643a609c0e0700801c146010850200301c3e60240802821000146020030840001419609c04020032280060100301c8901429609c0800c2f01c1960100301c8821c2960600800c070000562180800c0700005600c0a01c120a4196010460380d00c0760100800c0a1dc12601085038082100760100800c0201c006
  | 6, 0, 7 => 0x100e0f40800c07601045020030289060100e020030408f60100e020840284c609c0800c3c0b40062380e1000302807601007000140a43a60100301c050a43560100e0e00a01c29613c0e00c0a01c2960600e0200a01c146070082101001c00602003234070003a619c030288c000296010080900a01c1260100e22c03040076
  | 6, 0, 8 => 0x580a01c000a41960100800c070483a6010460380801c14609c040203f01c0060100800c620000560100800c9501c05601003140000142960100800c0a1303e601045020032500560100e00c071603a6010030280724c2960109200c07000296010030280201c0060100800c0a0009160240800c070480560100802807000526
  | 6, 0, 9 => 0x274040380301c58609c04020030485c609c040380800c2160600800c0a0ac0060600e0203f028076010840281a00029609c04020420840060100301c9c01429601068020030282c60109b020030400760205e028070001960381c0209a0280760100800c0a26400609c0400c980002960380800c4e01c19625c9602066028006
  | 6, 0, 10 => 0x9c040201601c3e61046b1000301c0060100306c071603e6028000b0140a419601003028010002960380d00c0a0f00762100a01c000a4196274040200301c126010080580a0941260100800ca1000056020030b4000643a609c04020a001c00618440028070481460380800c0a0681d60100a01c0027c2960100800c070009e6
  | 6, 0, 11 => 0x100800c890b00560200301cab2a80c601003040070a43e601003028070a4a96010a8020a702800609c04038082980760200301c002941960106d020160280760381c020030400760100e2101001c2960100800c072900560208101c000141960100e020030943a61840e100030281a60381c0200328c076010082880a01c006
  | 6, 0, 12 => 0x9c0402003000b060100e020af02807603808210070141960101700c07000296010080002c0503a60100800c2c0143560c40800c7301c00601008210070003a601003028072b82960100800c1a0143e609c040202f01c1460100301c002b429609c040208401c3e60380800c0a01cac609c04020160005c60100e02084068056
  | 6, 0, 13 => 0x9c0402007000ba60a80400c000b02960100e00c0a01cb9601003094000142960200301c050f819609cb80200301c0060100800c0a2dc00609c04038082d807609c0400c071f02960100e0200a01cb5601092020030002c6010b400c070003a60100e2cc030281a600c0a01cb20a41960100800c4801c35609c04038b100c076
  | 6, 0, 14 => 0x100e0204e01c1461844000cc101c0060100815c07000c0603803028070a41960103f028070482960100e0200302877609c04020bf01c006274040208401c0060106b00c07048be61080a01c000a419609c040380800cbd6038b300c0a01c19609c04038082040760100e00cbc1a807602016028000b0196010bb0203801c006
  | 6, 0, 15 => 0x800800c0a01c196024081080700005600c6a01c003281960a8080340301c0060200301c000141d63240800cc801cc7602084028000b01963180e00c0a01c29609c0400c2d000296010c501c000142960100301c003102960100e020240280760100830c0a01c0060100800c0a1403e601008028000b09f60100800c07000c26
  | 6, 1, 0 => 0x100e0200301c3a60200302807000d0609c0433c8b01c00603808028070501d60100e020840402c6020030282b0f819601008108070003a6010ce02003028076020030280033419601017020033300760240e0200301c05600c000b0290640c60a8cb0200301c006010080b4000503a60200301cab0141960100e02049028bd6
  | 6, 1, 1 => 0x1840e1000a01c1460100301c120a40c60100e00c070143563581c0200330407609c040380800c5c60100e02003040d560100800c0a01cd4601003304070002960100800c100b03e60100800c0a0b0a961ac0e070031a80760100834c070000560100e02003040cd63480800c0a208006024083440a01c006020030401a000196
  | 6, 1, 2 => 0x218080e00a01c0060100800c2f3780760100e0208406c076070080fc0a01c006010dd02003028076274040380800c0760200301c00074dc60100e0200301cdb60100e0201602825609c2a0203b01c00601017020030002c6368310200301c006010033640a01c2960109622c0300005601003028073602960100e020d7028076
  | 6, 1, 3 => 0x100e020840282560600e080030280760381c00c070142960381c020030282160100801c050503e602042028000b01960100e0200338c0760100301c000142963880e020030280760100800c1b01c3e609c080f0070481460100a01cb205029601003028e10002960100800c07224c760100e05c0838007637c0800c0a01c126
  | 6, 1, 4 => 0xc0a130000a41960a8e50200301c0063180e020030282c60100e3a0030280760a84000c0700029609c0402003208006020e7028070001960100e0280705029609c04020070008060100800c0a0943e609c0e020030f01a601003028e6000296010460203801c0063940302807048e4601038028070a43563581c0200301c056
  | 6, 1, 5 => 0x100e0fc0a01c296070082100a01c3e607003028000b02960106b0380301cbe60380800c070740c601008028003341463480800ca301c0060106a01c00050ca60100800c0a000ec60100e02003384056010080900a130006010080fc070143e60200301ceb014ea61ac0d00c3c01c00609c0301c120a41960100802807000e96
  | 6, 1, 6 => 0x100e034030282c609c1601c000a41960381c020b60280760100e020f00400760100800c4c0003a601003330073bc29601003028ee0002960100800c120b00c60204b01c000141960381c2c403028076010080401a00014609c040200300091601003028560002960600800c0a01ced63480800c1001c006010030282b000296
  | 6, 1, 7 => 0x3d80e02003028076010080fc0a0ac3e60100800c0a11000609c04020f501c0061e01c02003040076020f40280700019609c1c020030680060381c02003028bd60381c020810280760201001c000501963584000c0a01cf360100800c0a01cf2609c08178070001960200302807048f160100800c0a0003761e00800c0a284eb6
  | 6, 1, 8 => 0x100e0200301cf8609c040380812c07601046020030680060a808100030002c60100e00c070a40c6010850380301c5863dc031a8070001960100800c071f0056010030bc070142960100e020030ac0561141c00c0a01c29617c0d00c3c01c00609c0e034030f00760381c020030b00560600800c0a06800609c0402016094126
  | 6, 1, 9 => 0x600e020030400760100800c0a1dc35639403028072c8e460100e00c0a01c0f63f4040200301c3e63f00405c0800c07609c0800c8d01c126010fb0200301c056010850200301c12609c04020033e8006010080e00704805609c0800c120b01960d80800c07000056020f900c070000560100800c0a01c3e609c041b408058076
  | 6, 1, 10 => 0x100e0203f0282c60100800c2d00005600c0a140000a41960200a01c0005032601008404030280760c40802807000146010450200301c056010200200301c0c609c0e0203c01c1460100800c0a40000609c0401c1205029637c0e020030280760380800c0a01cff600c0a01c290d41960100e02003028fe60100a13000050296
  | 6, 1, 11 => 0x200301c122a80c602003028a1000196184400e00a01c0060100800c070d43a60100a01c0041029609c0e00c070a419609c080588d01c006010081c40a01c00609c08058000b019600c0a01c9c0a41960100800c0a01cab60100800d030003a609c040380306829609c0900c070002963940e00c0a01ce4609d020200301c006
  | 6, 1, 12 => 0x9c200200301c1960700800c0a208006010810290a00029607008028070008060100800c0707c3e61141c020030282c625c6602807000296010460210901c0060100800c500003a601046020070010860100812c0a0940060100841c0a1880060100e0208401c1f60100e021060280760100e00d050282c61ac6a01c00050196
  | 6, 1, 13 => 0x204202807000f1601003028004342962141c0200301c3e6038082100a0681960240800c0a0040061000a01c000507f60100e020030b00c601003430070002960100842c0a01c00609c1c0200700014609c043380800c076010680200301c0562140e0700821007602408028070009f60200302807290196010850208401c006
  | 6, 1, 14 => 0x10e7028000b02960100800c001e805609c04020120b01460100e020030286f6020030282c0d419609c0400c071603e601c00014140a4196020030281a0f819601008438070003a613c030280700029606008028070001460380800c0a01cf160102000c070143e61ac0900c6a08400621808028070001460100304007048296
  | 6, 1, 15 => 0x10450200a250146010cf2588b02800609c09020030002c6010030291000029602408028070481460200301c12014196020031380700019609c043740800c0760200301c000c80c6020030284a000196010460200700014609c04038080582560100800c0a43c0760380301c5801419609c040204b13000601003028fa048296
  | 6, 2, 0 => 0x9c0e02003234076010850380800c0760100e0203801c0560240e020030281a613c0e0200301c05609c04038082102560108300c1001c2960100e00c0a20829609c0e020030b01960100e028072002960106b034030002c6020030281a0001d609c08320070001460100e05c0800c1a60100802862000146010080ec0a0002c6
  | 6, 2, 1 => 0x700800c1001c0060201601c000141960108404007000296010080580a40c0060200301c004500c609c04038e800c07601008028a10001461844000c0a0680060700800ca301c00601113028070002960100800c0a44812609c04038070502960102000c0a0ac3e6038170200301c19609c040211101c0060100a01c9c050296
  | 6, 2, 2 => 0x1840e100030400760380800c0731019603803028070d419645c0800c0a01c006010080ec0a0b40060a80800c070483a60200302807018ea60100801c000149f60211602807000196010082101a00005609c0402003000ec609c0800c070011560100e02003068c460381c0204b0280760380800c1001c1d6010081080a130006
  | 6, 2, 3 => 0x17c04034030002c60381c00c0a06829609c040380d00c2c6010080281a0503e609c04020b601c006060082100a01c3e60100802807000b5602003084000640c63480800c0a01c3e60380800c072a80c6020000b0050501962588b00c0a000196010082bc0a01c0060100800c010000560208401c0001419602107028072ac196
  | 6, 2, 4 => 0x100800c1b01c1260100a094000502960200a01c140f819601008028070011860100800c07014a960104600c000b029600c0a01c000a41960100e05c0d00c07609c040200301cf2609c04020032f40060100301c290d40c60100e020033041a60100e00c1b01c58609c04020030003763581c020030281a6010080282c050356
  | 6, 2, 5 => 0x100302821048296010450203802807631803028070002960100e00c1001c29601083020030402c60100e0200a0b0806010080900a01c0060100e2cc030400760108b02807001196274040380800c8f60380800cc101c19609c04020031100060100e00ca301c29601003028fa2c82960a808058070003a609c083d007000196
  | 6, 2, 6 => 0x200a01cab05019601020020030400763381c020030280760380800c0a3841960200a01c000501d6010081080a40c0060100e05c0801c14609c040200301c3e601107028070002963940302807390356010961908b00c0a60100e00c0a3e829609c04038080b0146010081240a2f4006010080fc0a0683e60240800c0a384006
  | 6, 2, 7 => 0xa8040200301c3e63180e02003028e1607003028071603e646c0302807000aa60100800c100ac3e60700800c2f0400760106400c0a01c2960a8040380821007609c0301c290d41961ac1c00c6a01c0060100800c10000cd60381c0200301c3a60106d020030280760240e0200a01c1460380800c070141964680800c0a01c006
  | 6, 2, 8 => 0x9c040207101c0060100e0200302912601017020e001c00601068020030291f60100e020073101462740e0700800c076010082101b01c0060100302807478296274040200301c0060106b00c6a0482c6010081240a01c3e6020d1028070001963180e0200301c0561844000c0a22800601045020030291d60100812c0a0011c6
  | 6, 2, 9 => 0x100e0200301d2260380800c0a0ac196010084840a01c0060200301c3e0640c60100e020a61380760108102807048296010082100a0940060380800c07064dc60700301c00014296010031f80a01c296010081440a3540060700800c0a0840060700800c1b01c3e60100800d200bc07603808210070640c60100800ce301c006
  | 6, 2, 10 => 0x100e020c101c146010030482c0142963581c0200a01c1463180800c0a0002c60100e0340301c05602003028071f01960381c028070502960100800c0a01d276010030288a0002960000400c0700011520c1c0208402807600c2f028070a41960a80e0200301c3a64980301c000652560200301d2406523609c040204b094006
  | 6, 2, 11 => 0x200301c000740c609c040e0070002960100839c0a3e80060108b00c0a01c3e601045020030281a609c080f02500014609c040210b01c006020380280704819609c0e020034ac0760100e00c0a01d2a600c7301c001c8196010084a40a25000609c040200301d286010031200704829625c042588b0280060601c02003028076
  | 6, 2, 12 => 0x10081080a0940060100e00c0a0842960381c020030292d609c040200340c126070082d80a01c00609c0800c4a00019601042028210002960100800c2f01c3a601046038031a8076020030282d0001960100e0200306c0760100e0200a3841460100e00c0a01d2c60106b080031a807603836020030400760100802898000146
  | 6, 2, 13 => 0x113000c070002960100800c0a01d2f609c04020031401260100e00c071601f60100800c2b0000560102000c070142960700800c000b0056010031a821000ca61e01c0204b0280760100e1800301c05627404020030bc0760381c020160280760700800c0a2f400609c040203b0002c600ccc01cc70a419603803028070a52e6
  | 6, 2, 14 => 0x100800c072201f62140e0700301c58609c040200301d346010084cc0a01c0060106b1086a0002c60100800c07000f860100301cc71d02960a80301c004c82960381c0200a0b01461a00800c0a01c196010033540001429609c040201640c006020030bc0a0b01960100800c070481f6010cf028070013161ac090340301c006
  | 6, 2, 15 => 0x9c0800c2f4d407602003028001e8196020031e40a01c19609c040203b0b40060100e00d0501c0560000800c1301c0050200302807000ff60100800c0a3f80062141c0200301c1260600800c1001c00608003028070f819609c040201601c3560700800c0a01c3e60a80800c07000c060106b038031a82c601084028070a43e6
  | 6, 3, 0 => 0x700800c0a01cea60100800c0a01d3760200301c8821c196024080e00a01c0061ac031a80700032609c0400c1a0002960100e0203f0282b60c46b00c6a01c0060100e00c0a2f42960100e2040a01c29601003040070a4356010080fc0a0002c61141c0200301c0560100a01c002e8296010031cc070013660100e2d80a01c296
  | 6, 3, 1 => 0x1008210070001f6010e701c00014296020030f0070483a60200301c050d4196038080e00a01c196010081300001414609c04094000502960100e00c4801c2960380800c0a0b12e60100800c1b01d3a602003028070013960100e00c2c0142960100e0200a01d3864980301c002a80c60200301c8901419601003028fa0a4356
  | 6, 3, 2 => 0x20840281a0001962141c0208401c00602003028210003260c40301c0001429601051028500002960100800c0a01d3c60c40800c0a08400609c034ec070002960a80301c000a4196021070280704819602003140000141961180900c070002963f4040380800c076020030280724c1960100800c072aca5609c040202401c006
  | 6, 3, 3 => 0x1ac031a8210001960100800c0a3543e6010030287c0b02960100e020840401a62186b00c6a01c00602003028010001960100e2c4030282c60100800c0a3343e6020160f0070003a601046020c301c0060100801c00015046010080bc0a0b014609c041b40800c0760200a01c0027c1960100e02084028cd609c040380800d036
  | 6, 3, 4 => 0x2003040070f81960100e0200301c1f60100e00c0a01d4161e00800cc101ceb60114000c0a000296038082101001c19609c040380800c506010081e40a01c1460100e020034fc07609c030f0000b029606003028071603e601003028074f82960100800c100683e63680400c0700136601008028000b0ba60100800d3d000c06
  | 6, 3, 5 => 0x13c0e0200a01c146010080e40a01c1260100e0800301c0560381c020030289460600800c1b01c3e6010030287704829605c0800c070001960240800c0a06800613c0800c07000056010711a807000ca609c040208409400601003028820002960100a01c002002960104500c0a0b02961ac0900c6a01c1260101702003068006
  | 6, 3, 6 => 0x100800c0a01d4763180e020030281a60100a01c001482960240800c0a0841260240e0200304007601008028070014660100800c0a00145609c040200301c1260100e020030291c6010460200308400601003028210a435602003040070001d60106d020030294460100e50c0302807609c040214200c0760a80800c000b0196
  | 6, 3, 7 => 0x1008028010001460100e080030282b6070030281a0002960100e00c1001c3560380800c3c01c3a60a8040200301c1260380800c0a01d48609c0800c2d0001960100301c120a43a61844000c1001c0060200301c003101960100e020032080560a8040380301c5860100e0200701480609c04020980001460108302003040e16
  | 6, 3, 8 => 0xc4081c40a01c0060381c00c1001c2960100e12c0a01c296020031a8070003260c40800c6a01c0060101601c000a43a601003040070002960104600c56000296274040200323c00602003304070001960100e034030281a60100328c070002960380301c580640c62740e020030f007609c0e070080580761e01c02084028076
  | 6, 3, 9 => 0x1008094000141460700800c070003a6010030b0050a43560200301c000141960700800ccc0281a60100800c0a01c89609c1c0200301c3e602003028e100019609c042d00301c0060381c02003068056010085240a01c00601081028070a435601003028fa00029600c0a0482c0a41963581c020030400760380d00c0a01c196
  | 6, 3, 10 => 0x3180800c0700005601051028070014d63f4180200301c3e60100353007000296000040200301c2e53180800c0a3840061ac09038031a80760100e02003040e160100e00d2001c29601008028070014b60600800c0a01c3e6010085280a01c00601008028000b05261b41c0200302807601003120070a43560a804020000b0146
  | 6, 3, 11 => 0x9c040380800c076024081080a0840060200301c00064dc6020000b0140640c60100e0203f0281a609c080f0070005260100800c0a4480060381c0200302850609c040200301cb262741c0200301c0060100d00c07000ca60100e00c0a1dc296010460200301c3e6538040380800c0760100800c120b03a60100800c21048056
  | 6, 3, 12 => 0x100e0204b0282c602003330073bc19600c0a354000a419602003028ee00019601008058000b03a60a80800c070003a60106d0200301cef609c04020160bc076010084380a01c00601016028070482960240e020030282160100800c07001226010081900301c056020030282b00019602003320070003a608003028070a4196
  | 6, 3, 13 => 0x104b0284c000296038034140a01c1960100a0482c0502961141c020030281a60100800c0a188ab6010030bc1001c29609c040214f01c0060100800c2d0483a60a8040380800c0760100e00d050281a60100800c072241f60100e020030402b60100e00c070a43a60100301c700143561844000c0a0840060381c020030402c6
  | 6, 3, 14 => 0x20030bc0701419601045020a20280760100800c073bc7460381c0200306c07602403028000b02960200301d510640c60100800c1b01c00601008028e10001460100e020030680c6274040380301c2960100820407048056540450200302807613c080e00a01c006010200200301c3a60d80800c1001c0060100800c7e01c056
  | 6, 3, 15 => 0x100e22c030280760a8e500c070002960100800c4e01c3e639c0a01c000a419602003028070015460100e54c030280760100e02084138076038030282c0a41960100800c073101f600c0a01c000a52e6010080582d0003a60100301c0054829601003028210002960100306c070a43e601045020030400760100800cd50003a6
  | 6, 4, 0 => 0x9c04020030014561ac0d00c070001960380800c070152e601155020030280761844000c000b00560100e020030b03a609c041b40800d44601008028560001460100e020030840560200301d2431c19607008028000b0146010081082100005609c0e020030681961844000c0a2f40060100e1800a01c146010080580a0482c6
  | 6, 4, 1 => 0x1003028073c8296010081240a13000601003028bd0002960100e0200301d586274040380800c2c61844000c0a01c3e60102000c1001c3e60100800c0a01d576010031a807048ca609c080583c01c12601156020030280760100301c000a4c060200a01c0041019609c0401c001482961e00800c0a01c06602003028070f81d6
  | 6, 4, 2 => 0x200304007048196010031200700029602003028004341960a8081980301c00602003028000b12e60106b114031a807602003028072ac1d6010f70340301c0060100800c1b0b03e603803040071601960100e02003304bd63581c02003028bd60100e0580a01c29609c0301c000a40c609c040380800d596010080fc0a0ac006
  | 6, 4, 3 => 0x13c0e0200304007609c0e0340301c19601003028070a43e60382000c0a01c1960100801c00014ba6010460205701c126010b300c0a01c3e63f4040200301c0060100301c7c0142960000400c0a01c0f50100e0282c0502960381c020030280760100e020b6028e160100e2c40301c05609c040380d00c1a60100e020030b43a6
  | 6, 4, 4 => 0x9c040200301c8960104502003028216010082100a000cd609c040200340c0060240e00c0a1a807609cd20380800c07601083020030401a6010083d0070003a601003028770a435609c040214901c006010081080a0482c609c0400cfa0002960100e020032f40560100e0208101c0560100e0203804007617c0d00c07000196
  | 6, 4, 5 => 0x100e56c0301c3a609c040200301c35601008210100680060100e0780800c076010bb0200301c1260100800c000b0c0609c180200301c3e609c04020000b052609c6d0700800c07620c0800c1001c1960380800c0a20819600c0a188000a419603808028072001960100800c075683a609c04038080681460104500c07014296
  | 6, 4, 6 => 0x9c040200301c9c60381c0200301c1f65400800c0a01ca96010461b40800c0760100800c070001f60a8040200301c35609c04020034480060100e020160282c60100301c290d43a60100800c0a0b0f2620cc6020030400760100e5700302807602003028070483260a8040200301c8960c40800c0a01c12601003028072ac296
  | 6, 4, 7 => 0x584040380800c0760100800c0a0b03e613c08028070001460100e00c6a01cca609c0e020160f007609c040210e01c0061ac031a80704819602003028072ad60609c04058070482960115f0200301c1f619c08198030281260100800c0a5783e6010082880a01ca960100800c480002c6010080900a2840063240800d5d01ceb6
  | 6, 4, 8 => 0x100300807000ca6010030290f01c29602075028070001960100801c0001480601045020030b005602003140000640c610003028070487f60600e00c0a01c5863180800c0a06800609c1c0200301c1260103d00c0700029600c0a0b0290d41960240800c1001c0060200301c350640c609c0e0700301c586588270200301c006
  | 6, 4, 9 => 0x3180e020030400760106b1a8070009f60600e0200306c076394e702807000e46010460200301c126010460380815c07609c0400c210002960100800c0a2ac2c6010460380301c586010085900a01c00600c07048050a419602003028210481960380800c1001c19609c0800c3c01c3e60600800c0a01c1260100e58c03028076
  | 6, 4, 10 => 0x1003028074d0296070030400700029609c040388b00c07609c2a0200301c12601008028070016660100800c4a0003a609c0800cc801c1260206400c0a01c19609c040395300c0760100800c0a1881260100801c000145260106b00c6a00400609c1c0201601c0060100e020420282c6010850380301c29609c045940800c076
  | 6, 4, 11 => 0x100812c0a2600060381c0200a068146020031f80a01c19601003004000142960100e034030400760380800c0a01c3260c40e0200302807601008028210009f6010460201601c0060700800c1a00005601016028070a435613c0e020a602807600c0a01c700d4196010bb0380800c076010081780a40c00609c04020160482c6
  | 6, 4, 12 => 0x9c040381601c296020030482c01419619c0e0206600c0a609c0420407000296538040200301c0060100e0204b01c056020030288a00019601046020000b01460100a0b0140a43560700800c0a01c3560106b038031a81a6010030bc0731c2961ac0900c6a01c0060100348007000296020810280704819609c08058c801c006
  | 6, 4, 13 => 0x380800c0a0692e60100e00c1a0142960384000c0a01c7f609c0e0700800c0760240301c000142960116800c0700167609c080e007000196010850380800c2c625c2719c0829c0060200304c070003a60102402807000296010080fc0a0680060100306c070482960700800ccc0400761ac0e00c6a01c1960100302877000296
  | 6, 4, 14 => 0x17c0900c6a01c0060a80e0700800c07603803028071601d63f4180380800c0760106d00c0a01c2960380301c050a41960380800c0a08419602024028073acea60100800c100ac0060100301c000a43a60100e3dc031a80760700800c100002c60600e02003028076020420282100019609c0400c070a43e6218081080a01c006
  | 6, 4, 15 => 0x10450204b02807609c2a0380800c0760100e0216a01c05609c0e02003320076010082100a0683e60100e00d050400760700800c1b01c0060100e0200302862601008058070480560800800c070141962740400c070002960100800c073bd696010160282500029602003028070481d6010460380800c0760100800ccc01c2e6
  | 6, 5, 0 => 0xc0a01c7c0a41960100e00c100b02960100812c4c000056024082040a01c0060100e00d205ac076038b100c0a01c196010080482c0141460109622c030281260100e05c080580760100301c580143e60100e020b60281a609c04038080582c61ac0900c2f1a80760200301cc71d01961141c020030400760100e2c4030281a6
  | 6, 5, 1 => 0x106d020030282c60380800c2c014196010170200301c3e60200301c000152e6010e7028fa0002960100800c000b03a609c04020030bc07609c04020030b03e609c040380800ccd6010030280704829609c0800c1a0001960380800c0a2f41960381c22c03028076038082040a01c1960240800c000b00560200a01c002e8196
  | 6, 5, 2 => 0x10030296d0002960100800c1b0ac3e60100800c073103e6010200200306c07609c6d020030f007609c040200356400609c040216401c0060100800c0700158627404020030002c60116c0380800c076010030282b1603e618440028000b01460240800c0a01c3e60100e00c1b01c296010450200a01d186010081c40a004006
  | 6, 5, 3 => 0x100800cc101c3e60100e0201601c05602003188002a80c607003028070a43e60100800c07014f2609c040205e40c0065bc0301c0059c196010690380800c0760100a01c005b829609c0412c070002960380800c0a01c1d6010080580a260006020030bc070640c6010082d80a3840060100800c2d0003a609c080583c094006
  | 6, 5, 4 => 0x10960388b00c0a60100e020035d00760101e0200301c0060100e0200306c2c6011730200301d72609c0e00c3c01c586020035c4000640c6020030288200019609c040201a0001460100e0200a2f41463d80e0200301c0560100800c440000560100e0800304007637c030280700029609c04058070a43560380800c0a01d706
  | 6, 5, 5 => 0xa80800c070017660200a01c001481960100e00c0a01c29600c07014290d41960100e2cc030280760001500c0a01c0050104502129028946020035d40700019602024028070481960100e180810280760100e020030408260100800c070143e6010031cc070487260100800c0a3843e6020f900c0a01c1260100e0202c014146
  | 6, 5, 6 => 0x114f028070002960100800c072ac056010031a807000ca6010085e0070003a60200301c120643a63240405c0800c0765dc0800d3502807609c090200308400609c04020031281260100e00c0a01d4d60200318800014196010460200301c3563240800c3c01cef609c04038083d00760100800c0a0b41260700800c070001f6
  | 6, 5, 7 => 0x9c04058250002960381c020030401a609c080f0000b01460106b00c070001160240812c0a01c006010080580a0b40060100800c0a0ac3e60700800c2f02807600c0a01c000a4f1609c041b40301c2960700800c0a0b03e60106b0340308400609c180380800c07609c040204b0002c6010030002c0a40c60100800c07049796
  | 6, 5, 8 => 0x100800c0a0487a609c030002c0a41963180800c1001c0060600800c1b01c0060108300d0501cc760100e00c0707c296010450200a0b01460100e00d7a0280760380812c0a01c19639403028000b0e460201601c000643a60200d00c070000c60100e0340301cc7602003040070001960100800c1b0400761e06b00c6a01ceb6
  | 6, 5, 9 => 0x2003028070003260c40800c0a01c0060100e00c7301c7260383602003028076038083e40302807609c0400c070482960100800c075f01261e00301ceb0142960700800c0a01d7b6038030281a0a41962140e0700301c2960100800c2f01cef6010030289400029609c032340700029609c04020035100060108500c07000296
  | 6, 5, 10 => 0x100e020035f80760100e020030282d63240400c073bc29602016028070481960100e020030683a60240800c070003a60100800c0a01c5d60a80400c070482960106d05c0800c076070080281a00014600c07000292a80c60000800c0a01c06502003028000b0f16010030bc6a01cca60117d0380800c07609c041b40800c2c6
  | 6, 5, 11 => 0x200a0482c0501961844000c0a01c3560100800c0a00412600c0a01c580f8196274040380800c1a637c0800c0a1d8006020030bc1001c1960100e020030b01f601008028070489f6011730200301cc761ac031a8070001960380800c070643a601046020560001461844000c0a40c00609c040380800c4a63940800c070000c6
  | 6, 5, 12 => 0x13c0e0208402807609c0e0200301c1d609c040201626000601003068000142960100800c0a01d5a609c040002c0502962740e0200301c1960100800c1b0683e60100800d7f01c3e62140e0700800c2c60106b00c6a0841263186b00c6a01c00601085020030002c60204b0284c00019601008028fa00014600c07048290640c6
  | 6, 5, 13 => 0x498031a8070001960a81c0200301c0063f4180200301c00601003608070002960100e0281a0502960100e05c0301c58600c07000050a41960100800c7700005601003028072242960200306c070f81960100e56c0302807601003029030002960600800c0a01c0066040e020030280760100800c0a600076020030281a0012e6
  | 6, 5, 14 => 0x9c0400c072c82960100800c0a1880060100e0200301c7d6010033301001c29601008028070018360a804020030482c6020030002c2a80c60380800c1001d2e60100e020030287a60100e0340301c3a63180800c0a0840060100e0200304021601003028070a4356010170200301c1260240e00c0a01c58606003028070a43e6
  | 6, 5, 15 => 0x9c04020030b412609c0801c00148196010170201601c0060100800c07048c4609c040380301c2960100800c1001c1f60100800c07000116010082d80a068006274040380d00c0760106b00c7e1a80760106d0200301c0560000400c0201c00509c04038b300c0760100e00c07160c4601003029120002961ac0900c07000be6
  | 6, 6, 0 => 0x100e00cc101c58602003028073c819609c0453c070002960100e2c4030400763581c00c0a01c58609c040800800c076010084a40a0002c60a8040380301c2960100805825000056020030482c0640c601003040000b0296024080580a01c0061ac030bc6a01c1960a80301c000a43a60108305c0800c0760100e00c0a01d316
  | 6, 6, 1 => 0x106b1086a084006038080282c0501966100e02003028076010081080a0040060600800c0a0b03e60100306c07000296010830200301cc460a8040800800c07609c04020160b40060100e0200a01c9f602408028000b01460100800c0a2242c609c04020030ac3e60100800cc101c1260700302807048296038080580a01c196
  | 6, 6, 2 => 0x9c04020420002c60800800c070640c63180800c0a01c3e6010031cc071c835609c0800c3c01c3560100800c070480560100e00c074a80560100e0200302987601046020030bc0760600800c0a01ceb602003028070f81965b00e0700800c0760106b038031a82160380301c290640c60100e618030280760384000c0a614076
  | 6, 6, 3 => 0x2003028070017060100e00c0a0ac5860a8040380800c2c619c040388b00c0a60100800c0a01d8b60100e020420281a602003028070001d60200301c006280c60a80800c000b03a60100e05c0800c0760a8081000301c1260100e034160280760100e0200301cad6020030b400014196010460218901c0066200e02003028076
  | 6, 6, 4 => 0x100800d7401c006020030281301c0060100e020036380760100e0200301cc460100800c1b0002c60100800c1001d8d6010030280755c2960100d00c0a01c3e601008028bd00014602107028620001960100e630030280760100800c0a0ac1260100e00c0a01d36609c0800c070003260115600c0a01c29609c310200301c006
  | 6, 6, 5 => 0x9c040200301d5a63940301c00014e460100e020033040760381c00c0a01c2960100800c0a250a960108300c6a01d9060381c2cc030280760100800c1b01cc760106b1b40d00c0760700800c070143e60380800c2c0640c60a80800c2d0003a609c040200301d8f60100e0200306c2b609c040380800c2d609c0805807048196
  | 6, 6, 6 => 0x9c090200301c126118090200308400609c0400c070a43564980302807000aa60100e0200301c0560700800c0a0ac3e60100864403028076010081080a38400609c0800c2100019609c040395b00c07609c0400d030002960200a1880005019609c180200301c00607020020030280760100800c072c8056010083140a0002c6
  | 6, 6, 7 => 0x100e0204b040076650040380800c07609c0400c072702961ac4000d8501c00601008028070490460100301c0007c296010034140a01c3e60a80400c070a43560100800c0a0019360106b0340301c1260a80e0204000c07602003028074d0196214c60380800c0761844000c2f02807617c041b40d00c0760119200c0a01c3e6
  | 6, 6, 8 => 0x9c0e0201601c1960106b0341601c00600c070a4350640c6010850380d00c076010030bc0a01c296010030282c0a43e6020030bc0731c1960100e020030282b60100800c070f80c609c090201601c0060102000c1b01c3e60100e00c6a01d9060100e0200301cdc62141c00c0700029601003120000b02960200301c00014f16
  | 6, 6, 9 => 0x104600c0704829617c4000d8501c0060100800c0a0b40060240800c0a40c00609c04020030b035617c040340301c12600c3c01c000a43a603803040070a419606003028070482960117d0200301c00609c04038082101a6010fb020030280760100e00d6b0280761844000ccc01cc76010031cc070007260100301c002f8ca6
  | 6, 6, 10 => 0x9c0800c070001d60100800c0731c1f601003040071603e62740800c070001962141c020030002c6020160282500019617c040341601c00609c040380d0580760100800c000b01f60100301c0065c2961b40800c0a01c196011960340301c0061e00405c0800c0760240800c0a01c3560100800c0a65400609c0800c070f8196
  | 6, 6, 11 => 0x10850380800d9961e01c00c0a01c29609c0800c1301c00609c040380301c35602003040070012e60100800c0a0007a607003028070a435609c040340301c3e60c4031a807000ca6010031a80700198609c040380301d3660106b0380d00c0760100a068000502966040800c0a01c00609c090380800c07613c082100a01c006
  | 6, 6, 12 => 0x100800c070143560380800c1b01c1963180800c0a01c12609c0e0700301c29602403028210002960600800c070143e609c0400c070002961ac0301c002f81960100e0201a0141460100e020034300763180e00c0a01c5860100800c072240560100800c0a2083e60100e020035fc07602003028070481960100800c0a01c2e6
  | 6, 6, 13 => 0x600800c0a0ac3e66100800c0a01c0060106b00d6b01c0060100e020160400760381c020840281a60100800c1001cf260602002003028076010460380301c2960100e2c44b028076020030f02d0003a60a8460200301c00617c040380d00c0760a80400c070002960100e0200301d9b60600e00c0a01c2960100e6680800c076
  | 6, 6, 14 => 0x100308400014296010081080a06800609c0400c2f01c296038170700800c07602003028072c8196010170200301c00609c040380800c2b60100800c1001c3e60700800c070480560100e020100b0146010030086a01c0060100800cde01cf260381c00c0716005609c04020d101c0065b01c0200301c006010460800800c076
  | 6, 6, 15 => 0x9c04020030b40060106b00c6a01cf260100800d8e01c006010081080a0841260100e22c0301c056010ce020810280760200301cab2941962e00800c070003a60100815c0a1580060380800c0a01c1960100d00c070019f602003028075441960100800c076780560100800d9d01c12609c040200301c7c60a80800c070019c6
  | 6, 7, 0 => 0x381c020033040760106b00c6a01c3e6010084c00301c126358b100c0a01ceb603803028070a41d60100e00c071600c60a804020030b4006010030b4000a43a609c6d0200301c1960100800c0a01c0f60100e00c0a01da16011a0020030280760a8043ec0800c0760100800c1b0ac0060381c0200301cc460381c00c0a01c356
  | 6, 7, 1 => 0x2003028074b83e609c0e00c071601960100301c050a43e609c04020030007a60a80800c07000aa6184201000302807609c030f0070482960381c0200301c0560240800c2f02807609c040800301c3e60380800c0707c19605403028070007f60100e034030280760a80800c07049326011a200c0a01c3e609c0805825000196
  | 6, 7, 2 => 0x381c020030282b63240800c073bc1960100800c0a0ac0060a80800c0704819609c160f007000296118090200301c126010080002c0500c60104600c070a435609da50200301c006650040200301c0060100800c2f638076010030280769029609c040217801c006010081780a0002c60100e68c030280760a8081000301c006
  | 6, 7, 3 => 0x9c082340700014609c080002c0501960200301c000303a60116f00c0704967600c1001c000a41960100e00d0502807609c04020840680060100e02084028bd60384000c0a01cf360100801c001483a60100e64803028076010b100c0a01c3e62140e0700d00c0760100e02042028216010030282b0a43e60240800ccc01cc76
  | 6, 7, 4 => 0xc4030280700029609c0e00c3c01c2960104d00c0a01c296020033301001c1960106d020030400760106b00c07001a1602003028070d41960100e0200301da66038080281a05019601042028000b029602003028072241960a80e0200301d3260100e0800306c0760108300c1001c5860100800c072248760100e0213000c076
  | 6, 7, 5 => 0x100800c0731cf2609cc60380800c076118090380800c0760100800c1001c7460100301c054d02963940301c000a40c6010030280763c2961841500c0a01c0060702000c0a01c3e60a8090200301c00609c20020030f007601003028071742964080800c070003a60106b0340301c006010080280704852600c0a01c000a4326
  | 6, 7, 6 => 0x17c040340301c0060100e5bc0301d676010083d00a26000609c040380d00c0761e01c0200301c05606003028070002960119a0200301c0060200306c0700019609c1c00c070002960100806800014146010f40280700029617c0400c07001a1609c040380301da160100e00c0a01da762140e0700800d9960a80e0200301c196
  | 6, 7, 7 => 0x1008040000b014609c040205e0002c66ac0800c0a01c0060100e00daa0280760100800c0a01da9609c2a00c070002960600e0200301c05609c03320070002960388b00c0a01c19601083020030400760100e6a0030280760104500c0a250296070082100a068006024030280704829603817020030f00760104600c07000296
  | 6, 7, 8 => 0x1173020036c40760116f00c7301c0060100800d2001c3e60100800c070d40c60100e0200301c9e60100e6c0030280760100e2100a06829605c1c0200301c0060100e6bc030280761844000c070480560106b00c6a01c12609c040800301c2960100800c076b9ad6020030280755c196011ac00d6b01c0060700800c1001c3e6
  | 6, 7, 9 => 0xc0a01cab0a419600c0a01c000a41d63580405c0800c07609c0800c070d41960106b1a8000b01460100e05c0301c29609c030f0070a435602003028070492e60100301c120142966c804020030bc0760700800c07000c460100e0200304007600c0a01c290f819603803028071612e63dc3600c6a01c00609c0403803414076
  | 6, 7, 10 => 0x9c0400c0763c2960380800c070141d6010000b0050502960100e00c07310296274040200301c3e60100e0200301cc260242002003028076024031a807000ca60100800c07048c06011b3020033300760200301c0007c1960381c034030280760240e00c0a01c2960700800cc101c0060100800c070f83a60100819003028076
  | 6, 7, 11 => 0x100301cb20142960100e0204b0284c60100e00cc101c2960100e0340301cef63581c00c0a01c2960100e688030280760100800c4801c1261840e1000301c0560106b038031a80760602000c0a01c3e6020030bc0a01c19609c0800c070480c60100800c2f01c8760116f00c072256763880800c0a01c3e60201500c0a01c006
  | 6, 7, 12 => 0x9c040200301da963180800ccc01cc76010200200301c0560381c00d050280762740e020034ac0760380800c0a01d2e60100800c076900560100e00c0a01db460100e00c070142960106d0200301cc761ac031a807000f1609c04020f42600060106b00c0201c00609c040382000c07600c0a01ceb0a4ea60380800c07074dc6
  | 6, 7, 13 => 0x3e403028070002960600800c1001c3e6010030280703c3e601003430070482960100e0200301cc060100e2c4030280760381c0200301da66010080282c0503e60115b00c070019c6
  | 7, 0, 0 => 0x10960e00a01c000a5c0403803331050280776e0040380800c0a01dc7800c0a01c000a4197010450200301c00015c040200302807001b776d804020a702807001c270100800c07001b570100e0208402807065c0009c0402003068006000040380800c0a2f58000100e020810280760a80800c0700019031c2a0100829c0301c0070002700c3c01c000a580433c0800c50000057
  | 7, 0, 1 => 0x1ac0800c6a01c00065c0402003028072ac00709c040201601c000a5c270100800c000b03a71ac090204202807001c0009c04020250001460100800c0a01c003a9cd60100e02003028bd71e0040202402807001c270380800c0a0f00770000411403028070a58000100e020030b005609c0400c0a01c120a5c0402003028070f819701096020030290a001c270100301c000a4727
  | 7, 0, 2 => 0x100800c2f028073c9c0402003028070001d71e0040200301c000e9c040200302807001ba71e00800c0a574073adc00010cf22c0a01c0061846b1000302807001c000a80800c070001966e4040200302807001c670100800c1001c007020a700c0700019031c610100302807000297324040200302825001c78020b100c0a01ceb7184042cc0302807001c6b0240e02003028077
  | 7, 0, 3 => 0x11bf0200313807001c410100800c0a01c12709c0433c0800c000b1c043dc0800c6a01c0076f8860200302807001c0800c0a01c0064019709c040205e02807001dbd02003028070001971ac030286a01c00065c2701016028070002970105100c0a01c290d5c040240e020030280770100e020036f007015c0810003028070007f70100800dbb02807001c04024081080a01c007
  | 7, 0, 4 => 0x100800d2001c00015c041ac0302807000297708030280700029065ccf0240800c0a01c007000045bc0301c0059d8045cc4502003028077704040200302807001c0402003028070a43570100800c0a44807001c041acb300c0a01c007184040380800c07015c270100800c2d0003a7010960204b02807001c0429c0302807048297011c002003028000b1c0800c07000050a4197
  | 7, 0, 5 => 0x200301c0004805065c0402003028073ac3e709c0402003028120b1c0302807000050a419733c0e0200302807065c7802003028000b01970100301c00014870a5c0402003028500002970200301c00014192a9ce50100800c0a3e800719c04020a700c0a049c61100030280700058771027020030f007001c0470c8b00c0a01c00700027020030f0000b180433c0e020030281a7
  | 7, 0, 6 => 0x258030280700029065c27020030f1bc01c007010087080301c000e9c041ac0810807000057010081440302807291c270100e0200301c2970100810003028070d5c0000c0a01c120a41960100e07003028070a5c0800c07220000141970100800c0a01c9c0a5c27010087140301c00717c611000302807001c780100a01c00050297000040200a01c0020180001045020030282c6
  | 7, 0, 7 => 0x100800c07000050e9c040200302912001ca70000400c07014290d58670106b00c6a01c007011c90200302807001c040204000c0a1400070106b0380800c07015c0800c0a01c00720197010850380800c07001cc90100800c0a01c0070106b0206a01c00051c040200371c0a01c127021c60280700014065c9701068020030280770100800d205ac07001c082c40302807000197
  | 7, 0, 8 => 0x40200301c120e98270100e0200301c127010087300302807001c0472c03028000b029717c0400c0a01c000a5c040380800c0a01d3a709c0403803028070a5c041ac083440a01c007010ce0206000c0a01dc27010080580a0002c7020030295d01c00065c041140800c0a6f00770700829c0302807001c000100802807000526010031cc0a1a807001c000a80402007000146
  | 7, 0, 9 => 0x19c0400c07000050a5c9709c0400c0700029709c040800800c0a01dc0870803028000b01976c804020031a807001c000700800c0a0680060100801c00014140a5c042580800c070003a725c0800c0a01c12065c04020031cc07000c770100302807000294b1c046fc0302807000297011ce0200302807001c047340800c0a01c3e76f4040200a01c00051c78020030286a01ceb7
  | 7, 0, 10 => 0x9c0872c0301c00065c7801008028000b014709c040380805807001c0402003028070019c7000041180800c560019b60100800c0a01c127011c00200302876001c67010084440a01c00702003028000b005065c000100800ca301c00609c0402003028d5001dbd0106000c0a01c0070100800c0a01c12329c0402003028250002970000801c00050190318040380800c07160057
  | 7, 0, 11 => 0x800c0a0482c0658040204001c000141470100302807000291edc040200302807001d070100e0700800c0a0b1c000381c02003040076010030290a01c9c0a5c0402003029cf01c12709c780100812c07001c410100e02003028077000040380812c0a01d804028070000505029709c0420c0e0200301dc271ac0800c3c01c007000040201601c000e98000100800c1001c006
  | 7, 0, 12 => 0x11d10200301c00015c0800c07490000640c709c040380821007001c040200302807048057710270100301c000a5ce50100301c00014297020037180700019031c0009c0400c000b02960000402807048140a58041ac4502003028077358040200304007001c040380304007000297010083140a01c000a5c0403803028071600570100e29c03028070a5c046fc0e0200301c057
  | 7, 0, 13 => 0x380800c0700005065c5f0100800c0a0002c7010087500301c00015c270100e020030282c700004038030281a0a580474c0800c0a01c007000040380800d2001d8000240302807000296748040211102807001c270100800c070003e719c040380829c03029c610200302807000aa7010082c40a01c00051c042580a01c000502970100e0200306800015c046cc0800c0a01c007
  | 7, 0, 14 => 0x17c27020030f007001c9709c04020030002c71e0040380800c0a01dc040380800dc7028077010960208b00c0a001c0400dc60280704829709c0400dbc01c000a5c0800c0a1a807000197011d50200302807001c0003803028070a419609c0800c3c01c00161c0800ccc028070001970100800c6a01c0021dc180380800c0a01c3e70100e05c0800c0a01dc041b40800c0a01c007
  | 7, 0, 15 => 0x184270100301c000a5cc909c0402003094007764040200302807001c000800800c0a01c1960100e020030406a01dc0402003028070493270a8040200301c00761c0875c0302807000197039d60700800c0a01dc041140800c0a01c5873180800ccc02807001c0400c070000559c297010081808102807001c270100800c07000ea70100e020033301001dc610200302807048197
  | 7, 1, 0 => 0x19c0402003028070f9c040200a0002c0141470000800c0a354000658c90100800ccc01cc77010081980301c00015c000700802807000146000043380800c0a01d804258080580a01c0070100800c0a01c001d1c0e0700800c0a01c2970100e0200302807311c042580800c0a001b57011be00c0a01c000a5c670100e0208402807700c730280700029065c040200302807000297
  | 7, 1, 1 => 0x76c040200301c00015c040214200c0a01c007000040200a0482c05180001003028071603e60100e02003040000b1c040200301c000147f700004020030bc1001d8970380800c0a01c197768040200302807001dbd32c0800c0a01c007748040208102807001c040203b028070003a7000611000301c0001580402003028070014d7000041ac031a8070018000100e0200301c3a6
  | 7, 1, 2 => 0x100a01c0005029065c0400c0a0f0070482970000902003028000b18cf02003028500001977780800c0a01c00065c0e0700800c0a01c1270100e02003028c101dc040380800c0a01cca70009d0100e0200301d827010083d00a01c0077740400c0a01c000a5c6b0200302807048197010081080a01c00329c04258082100a01c007000040204b0284c001804020037700a01c007
  | 7, 1, 3 => 0x100e02003029cf01dc61100030298501c0070100e0200306c07001c000100301c000142960100301c70000050a5c040380302807160197000040200306c070f99c00240800c0a01c0070116f0200301c12015c0400c0a01c120a43e7238040380800c0a01dc270106b00c0700029709c040200301c290d5db60100e020030280770700800dc602807001c040380800c1001cc77
  | 7, 1, 4 => 0x20030bc0a1a807065c04020030002c0156770100e0200302807015da50100800c0a01c0070200302807001e2065c000100e028070502960100800d7a02807001c0402003029e101c1270100800c7e0286a01dc040205100c0a0002c70100e0200700005051c0400c0a2300700029701003029e001c000a5c000380800c0a0b0196010080340301c0031dc040200302807049df7
  | 7, 1, 5 => 0x10960204202807001c000100800c0a000ec6790040200302807001c041ac08028070009f70100800c0a01c0078dc271e0040200301c127324270100800c07001c830381c02003028077184270100800c000b1c61010080280704814709c040200301c003cdc0413c0e02003028077010830200302807001c0902003029bc01c00719c0829c6600c0a001c2701003028070a4357
  | 7, 1, 6 => 0x41ac030bc6a01d8000100800c07000c060100e00dc6028070a5c04021e600c0a01c0070381c0208402807001c670100800c0a428007000270100801c001498610100e020030281a70100800de502807001c041ac0800c0a0040070100800c2f028070a5c410106b0200301c0070107302807000140a5c270100301c00160297010030298501c000a5c0e02003029bc01c197
  | 7, 1, 7 => 0x100800c0a0f0120b1c0009c0800c070000c6011ea00c0a01c000a5c0402084028070001970000402003028073c98d6010b100c0a01c0070000402003028000dd80800c0a7a4070001970100e02003028074c9c047a00800c0a01c0071840e0200302807065c04020031cc0a01c1270700800c0a01c000f9c0402003029e701c00717c270100301c000a5c04020031cc07000727
  | 7, 1, 8 => 0x109b0380800c0a01dc04020037b00a01c0070100800c2f02807049c041180829c0301c007010a700c0a01c290d5c04020034300a01c127010082340a01c00051c040204000c2f02807709c041ac0800c000b1c041ac0802807048147010087aca702807001db80100800c0a01c0076fc4f0380800c0a01dc271e0040201601c00701008028000b014065c000100e02016028076
  | 7, 1, 9 => 0x9c040200301c00671c0400c0a01c007bc2970100800ccc01cc70a5c041ac0e020030281a71ac090200302807001c0800dee01c000640c7011c00200301c00015c04114080280700014725c410200302807001c0400c73028070007273580402003028bd001c040380800c070141f7710040200301c00015c04020037b40a01c1270000402003028440018045bc0302807000297
  | 7, 1, 10 => 0x100802807001e2051c0400c0a1a8000b029719c040204b02807001c6b0380800c0a01c1970210702807000192a9c610100800cc101c0070000402003028070f980400ccc028000b02970100800c0a01c700f9c9701003028d50002971ac081080a01c00065c0402003028000b11970100800ccc01cc71d1c0400cbc028070002970100800ccc01c00031c000100e0200a0b0146
  | 7, 1, 11 => 0x41140800c07015804021f300c0a01c0070115f0380800c0a01dc0402003028077c800709c040200301c12015cd60100800c0a01c3e70100e5bc0800c07015c0800c0a01c000643a70100e00c0a01c290f9df10100800c0a01c007011f000c0a01c000a5c270100800c0a12800700003028070a435065804038030283c01c2971e00800c0700005065cd60100e02084028077
  | 7, 1, 12 => 0x402003028072ad809020030280700058717c270100800c000b1c610100800c07000057010030287701c000a5c040800800c0a0f00770100e02003029e101dc0403808029bc01c14701008100033300731dc0002003028620001960100800c07000c759dc0402042028070001970115b0200302807001df50100800c0a01c007010087d00302807001c0400ccc0280731c297
  | 7, 1, 13 => 0x100800c0a01c007e1c043180e0200302807709c670100820407001c040200d00c070003a7748040204b02807001c270100800df701c00709c0800ccc01c00065c00010081c40a01c0060200a01c0005029065c270100e05c0800c07709c042580800c07049c04038f7020030280770a8040200301c12015c040800800c0a01c3e70100e021f600c0a01dc270106d0200301c007
  | 7, 1, 14 => 0x10087e80301c00015c0472c0301c000142970100872c0302821001c9d0100e0200304007709c780100e0200301dc27010080580700005701003029f901c000a5c2701096020a700c00700004038081080a01d80e020030280716019719c030280700029065c5f0240800c0a01c007184040380802807051c041b4080340302807709c0800c6a01c00065c270105100c07000297
  | 7, 1, 15 => 0x100800c0a01c004c5c27010960201601c00709c040200301c001d1dbf0380800c0a01c1970106b02003028e1001c04020a700c0704805709c040200301c000a5c0433c0e020030400770101c00c0a01c000a5c0009c040201601c12601083020033300731dc040380800c070001f7764270100800c07001c27010082cc0301c0070100e020030412b01dc080280700014064aa7
  | 7, 2, 0 => 0x100e020030283c0b1c04800087fc0a01c007010cf0206602807001c000103802807000296394030280700029065c670100800c070003a709c04020037f807001c0800c0a01c001c81972140e0700800c07001c0400c0a7f4070002970100800c0a01c127f1c040380800c730280770106b0200301c00015c087080301c000141970100800c0a7ec07049c0400c0a01c120a4e47
  | 7, 2, 1 => 0x41180801c000518000100a01c140a43561e0040200700005051c048040800c0a01c0070100e020037b40a01dc2701003028070002970100e020030bc0a01dc270200301c0031c1970100e020030282c0f9c041ac0e0200a01c1470100800c0a01c89015c047c00800c0a0002c7000040f40800c0700180e020030281a0001970a8040200301c000a5db60100800c0a140007
  | 7, 2, 2 => 0x270100800c210018040220300c0a01c0072580800c0700005065c040200d00c0a01c1270100800c0a01c00809c61100a700c0a01c007010033200a01c000a5c270100800c072200070000800c07048050658040381c0200301c057778270200301c00065c040200a01c000503a70100800c0a01c050d5c08750030280700019709c040200301c00729c001e003028073ac296
  | 7, 2, 3 => 0x100800c0a42800815c04258a722c030280070100800c074a800015c00010850380800c0763240800cc802807001c041ac0800c6a0840070200301c000a419031c040218600c0a01c0070100800c0a01c12811c2a0100800c070001270204000c0a61407001c270100e021c200c0770106b00c6a01c00641c0432c0800c0a01c1272180800dc602807001c2a0100302807000297
  | 7, 2, 4 => 0x10cf020030288a001c000700800c1001c006104040200302807001c27010830200301c0070210700c0a01c00065c670100a01c000502970100872c030002c015c5f0100800c070000570100e0220600c0a01dc270100e0200301c0573580402003028073cdc27010081a807000147010460200371807001c0400dc6028070a43576c8040380800c0a01dc270100833007000147
  | 7, 2, 5 => 0x100872c03028070f9cd60100812c0a01c00709c042580e0200301dc0800c0a01c000647f70a8040380800c07015c0800c07000120640c7010030280700029821de409c040200301c00700c0a01c000a419031c040200d0580a01c0070108b00c0a01c000a5c040380800c6a01cc770100e02003028075edc046fc0800c070000570101c02003028000b1c040200302807002077
  | 7, 2, 6 => 0x4020030bc0731d80400c0a01c006d42970000400c0a068000a58e50100a01c000502970120b1180800c07001cd20380800c0a01c007828040200302807001c0403808824030280770100800c0a040070f9c040206000c0a01c127011c300c0a01c000a5ce500c0a01c003ac29719c040208b00c0a001ddb0200302807000197011bf0380802807051c04038082100a040077
  | 7, 2, 7 => 0x30280700029065803028071c0000a4197010087140301c12015c0009c04038080580760100800c07000051edc1802003028070003e7010170200302807001c0009c040208101c0060100e0200a06800051c0402003028070020e70118c0200302807001c04020030280704a0d70100800c0a01c002b5c0402003028072240070120c0380800c0a01dc040200302807001367
  | 7, 2, 8 => 0x844040200302807001c040380800c0a7ec07700004020070480505180403803028070a4e47010030283c01c290d5c040380800c0a01e107011920200302807049c0e0200a01c000501970100800c2d01c000e9c67010080580a01c007394040200302807049c670100800c0a001b570100800cc8028000b1c040380829c0301c0570100800c0a01c0083dc041000302807048297
  | 7, 2, 9 => 0x19c040208402807001c000100e020030680560121300c0a01c000a5c0402003028070d4197000090200301c000158040200302807001697000270100e0208401d804020034140a01c12709c6b0240800c07001c042580801c00014147020037840700005065c000100e00c1001c2961e00e0700800c0a01dc04020033301001c00700004020240280700180400e1202807000297
  | 7, 2, 10 => 0x10081440301c00015c000106d020030280760000e0200301c0506580402007000054c81470100800c0a14000065c0433c0800c070000c7000040200301c000e98270100800c0a0b400709c040380800c07001dbd010082040a01c007000270100800c070f9861010080e00a01c0070700800c0a01c000a5c041140800c0a6c4077710040211302807001c040203900c0a01c007
  | 7, 2, 11 => 0x25c040380800c1001dc00010080580a0940060100e0200302807811c270115b0200301c0070a8040380800c07001c001844002807000146010cb0380800c0a01dc040200301c000161470106b020031cc07001c0402003028120b02970100800c0a01c1259dc410100800c2f0280770100e0200d00c0a01dc270200301c000643a70100800dc601c12015c0800c0a0002c0640c7
  | 7, 2, 12 => 0x11c500c0a01c000a5c040204000c0a0482c709c041b4080340301dc047000800dfb01c0070100800c73028070d5c041ac080e00a01c007012161140800c0a01dc0400c0a0002c0a47270100800c0a01c12031c04038088540302807709c0829c030f007001c083e4a700c0a01c007000040380800c0a1418040200302807000ca70009d0100800c070018040200a01c000507f7
  | 7, 2, 13 => 0x40214200c0a01d8041ac033306a01c0070381c0200302807015ddd0100800c07000057000040380800c100b18781ac0800c0a01ceb70100a01c70000140a5c0e0200301c000640c77000800c0a01c00065c61100037180a01c00709ccf0200301c00065c67010081080a01c0070200302807000be065c0e070087080302807701045020a700c0a01dc0402003028a1000ea7
  | 7, 2, 14 => 0xa8081000302807001c040800800c0a01c2970100800c6a01c00641c0402003028071c01271e0040200302800471c040200301c000157673940402003028072c9c04020030282b01c3e70100801c0001414065c0400c0a01c003bc2970100800c3c01c12015c830700800c0a01c00732404020f402807001c0403808180030280770100885c0302807001c780100800c2f028077
  | 7, 2, 15 => 0x394040380800c0a01dcd60100800c0a01c1270100800c0a354000a5e1a0100800c0a01c0070100e00c0a01c120a5c040384000c0a01c2970221900c0a01c00065c04038087140301c05718404020030281a001c960381c020030280770100800c0a01c00861c270200302807048197000041ac0301c002f98040388b00c0a01c007358040380302807161c0433c0829c0a01c127
  | 7, 3, 0 => 0x184040380800c1001dc270100880c0301c007011bf0203802807001dbf13c0800c0a01c00709c040200d00c07049c040800810003028077010031a807000050a5c040380800d050280770100333007000050a5c970100800c0a2280070100800c0700005465c04020035ac0a01c0070100e02003041bc01ddd20100e02003028077000040380800c1b01da1b0100302807000297
  | 7, 3, 1 => 0x106b020037ec07001c040380800c0a0b02970100e020030280759dc041ac0800c0a0680071e00412c0a01c000a5c040380800dc601c057010cf0200302882001c04020a700c0a0020570108303803028070a5dcb00c0a01c000a41970100800c070000507dc0402003028d5001ca709c080580a01c00065c040221c00c070000570100800c0a01c12815c0426c0800c0a01c007
  | 7, 3, 2 => 0x358040208402807001c27010a700c0700029709c040200d05807001c0403884028070002970001c02003028070f9804020d17180a01c0070100839c0a01c000a5c6b020030280700019709c410100800c07001c0009c040204b01c0060100800ccc57407001c000100301c000a40c60000e070082100a01d9c40100802807000147020a700c0a01c12065c04021c200c2f028077
  | 7, 3, 3 => 0x1003028070a4e40d5c041ac0800c0a0841273186b0200302807001c040381c020030281a70106b0380800c1001dc27011cd0380800c0770100e0200302807031c0400c0a01c000a43e7184040340302807001c0800c070000521c1970100301c0031c050a5c045bc0302807000ca709c670100800c07049c0800c07000190312570100800e1d02807001c0e0700800c0a01c007
  | 7, 3, 4 => 0x9c04021c200c25001c270100800c0704a0d70100800c0a1a8073c9c27020030f007000ef709c040200301c004d9c041ac080340301c00701096020030bc0a01dc003940302807000e46828270100800c07001e200100800c0a01c1270100e0204000c0a0b1c04800030280700029709c670100829c03001c040221f00c0a01c0070100800c0a01c00879c04021cb00c070003a7
  | 7, 3, 5 => 0x100800c0a01c00889c083e4037180a01c00718404020030288a001c040380800c3c01c05709c040380800c0a069c2719c040201601c0074980800c0a01c00065c0400c0a01c000a4ea709c040200301c000d5c0009c0301c000a419609c0405c0800c07001c0402003330000b005725c040200335400015c0402003028070022170109600c0a428000a5c04020032f007000057
  | 7, 3, 6 => 0x17c0800c0a01c00065c270380800c0a01c1970100800ccc028070f9c0433c0800ca301c0070106b0340302807001c04038082100a1a8077010cf0380829c0a01dc04020038900a01c0070100e0200301c050f9c9d0100800c1001c0070100e020843300a01dc000100e020030280760100800c0a01c0088dc270100800dc701c0070100e02003028071c1c047c00800c07000057
  | 7, 3, 7 => 0x100800c7302807001c046f8080e00a01c00700004020030002c03180402003898070000576fc0800c0a01c00065c780a8040200301c007710270100844c07001c041140800dc6028077010cf0200304007001cd60100e020030280771e0040204b028000b1c270100800c070016970100800c0a1a8070f9c0420c0e020030282c70100e0200304007161c040200302a2501c007
  | 7, 3, 8 => 0x100800c0a18807001c04020030bc0a01c007010082c44b02807001c0402003028000b03e70100e00c0a04007161c040380800c0a000cd70122a0200302807001c5f010080340301c00709c040200301c008a5c270100e0200d00c077011bf0380800c1001dc670200301c000141970100800c0a01c128a1c0009c041b40800c0763940800c0a01c001fdc040200302807002277
  | 7, 3, 9 => 0x20031680a01c00065ce501003028fa0002976d8270100800c07001c04020036f0070000c70101c0200301c00015c040380800c1006800709c040200301c00329c04020030281001c127000270100805825001809020a700c0a01c007010460200301c000a5dc101003028070002970100e020030282b0f9c611000302807000f370122b0200302850001c040380800c0a01e057
  | 7, 3, 10 => 0x850381c0200301d82719c040380800c077258080280700014065c0411803028070002970100800c0a0002c3a9c00010080e00700005600027020030002c06585f0100d00c0a01c0070100800c0a28407001c0e02003040070001970100800c2f02807065c270100e034030280770380829c0302807065c000100e0200301c1f60100800c0a01cc70f9c27238040200301c007
  | 7, 3, 11 => 0xa804021c200c07001c001e00800c073ac0561e00400c0a01c120a5cc901003028070002970106b0380800c0a085c000380800c0a068196010088b4a702807001c270100800c070000570106b0204202821001c6101003028000b02970100302807000f30a5c040200302862000aa73940402003028070d5c041180800c07000127010088b00302807001c0410003028070a4357
  | 7, 3, 12 => 0x106b020031a807049c0800dc60280704819709c0800dbc01c00065c081440302807000197010cf1ac031a807001c0400e2e028070002970106b00d0502807001c041ac0800c07001677000270100800c0704980402003320070000570100800c0a01c005edc270100301c003bc29732427010083d007001c04258080e40a01c00701083020030281001dc0009c040380301c586
  | 7, 3, 13 => 0x106b0200301c00031c087080301c000640c7010031cc07000c70a5c000a8040200301c126010088240302807001c04020033300731c1970000800c07000aa03182701003718070002970200301c0001567065e1a09c040200301c0070100800c0a01c8959ddcd0381c02003028077011bf0200a01c00051c046880800c0a01c127010030280700029581cda0100800c0a01c007
  | 7, 3, 14 => 0x100800c2f028073adc040200301c120147470100800c07048050a5c270100800ccc01cef7010cf00c07000050a5c0800c07000050640c70100822c0301c00015c040223000c0a01c0070106b00c0a1a807049c048bc0800c0a01c0070106b00c0a0002c0a5c04020030282c0a43570a8042580800c07001c670100801c00014147000c90100800c073bd8048300800c0a01c007
  | 7, 3, 15 => 0x710270100801c00051c040200301c00015b570100e02003028a301dc0001003028fa00029600004020030680001580009c04020000b01462580800c0700019031ddd0200302807000197010038c80a01c000a5c041180800c0a0002c7011c30200301c00015c040200302807001a170100800e3102807001c000200301c120640c60000400c1001c000a58040200a01c000507b7
  | 7, 4, 0 => 0x100800c0a01c008d9c040204000c07048057010088d40302807001c000200301c000141960100800c07000058d1c270381c0200301c00700004020030280722580400c0a01c1201429709c6b0200301c00065c040380800c0a040077000d20380800c0a01d8040200301c001600c70100301c00014291c9cc90100800c0a0002c7011260200301c00031c04020038cc0a01c007
  | 7, 4, 1 => 0x184e50200302807001c040380800c0a01e387011bf038082980a01dc04020034806a01c0071844000c0a01c000a5c6b118090200301c0070100800c0a01c700d5c180380800c0a01c0070100800c0722012015c000600800c0a01c3e6010080340302807001c6109c040340301c0070100800e2e028000b1c0420c0800c0a01d9078dc040200302807001c000100e0200a068146
  | 7, 4, 2 => 0x402003029120018030286a01c000a41970200302807048193a9c041180e0200301c0070100e00c0a01c290d5c000100800ccc040076010037dc0a01c000a5c033300a01c000a4197010088e40301c00015c0800c0a01c00464197010087180a01c12051c04020b100c0a01c12709c04021bc01c00051c0800c0a01cab064aa70109600c0a01c120a5cc909c0800c3c01c007
  | 7, 4, 3 => 0x100868c0302807001c042cc03028070002971844000c0a01c00049c0009c040380800c07609c040200301c0088dc048f00800c0a01c00709c0800c0700058065c0800c0a614070001970100800c0a57407049c0475803028070002970240800dc602807001c780100e00c0a01c2970100800c0a01e3b001e3a0100800c0a01c0070109629c03028000a5c27010f70200301c007
  | 7, 4, 4 => 0x10030280700029535cd609c040380800c0770100800e3f02807001c0402003330070003a70700800c0a01c00015c000100800c100002c617c270200301c00065c0400c0a01c001d029719c0e0700800c0a01dc000a80800c070003a60106b0380800c6a01dc270106b0340301c0070380800dc602807065c048f80800c0a01c0070100800c0a0002c391c040380800c0a01e3d7
  | 7, 4, 5 => 0x2581c0200302807001c041ac0e00c0a1a80775bc0800c0a01c00065c040222d00c0a01c1270100800c0a0482c015c0302807000c70a41970001c020030280704980402003028070020d70100302807000292a9dde0100800de901c00709c04020031cc07001c0433c0800c0a01c3e70002a0100e0200301d80400c0a7f8070002970000e0700302807161804020031a8070003a7
  | 7, 4, 6 => 0x100800d0502807001c0800cbc028070001970000e0200301c1903180001003028210002960100e020030283c069c27010080e00a01c0071840810003028000b1c0400c0a01c880002970204000c0a01c003cdc270100800ded01c0070100e0200301c050a5c270100800c2f01c007000040200306c070018e50100800c0a01c00709c04021cb00c07049c04021cb00c0a130007
  | 7, 4, 7 => 0x1e0040380800c0a0b1c270100800c0704a3870100800c07000c70e9c5f09c040340301c0070100800c0700005901c610100800c1001c00725c2719c0800c07001c0400c0a01c120a4197020030286a0002c065c0414403028000b02970200302807000aa581c040200301c003bc0570100e020030281a0f9c04039c200c0a01c297020033300a0002c065c9702003028d5000197
  | 7, 4, 8 => 0x9c040220600c07001c040200302807001677000040388b00c0a01d804038030286a01c58709db20100800c07001c04020b300c0a0002c7778040200301c000e9c0420c0302807000297020033300a01cc7065c040380800c070480570100e0204000c07015c040380800c4e01c007010089040302807001c040380800c0a0ac0770100e00c0a01c050a5c0e02003028070f8197
  | 7, 4, 9 => 0x368270100800c07001c047006b00c6a01c0070380800c0a01c00075c67010030290a0002970100800c0a01c7c0a5c040380800c0a01dc87000041ac031a8000b1804038087180a01c14719c04020030bc0a01dc04038082c4030280770109603803028070a5c040800800c0a01c0570100800c0a1a807049c0402003028000b0747324270100301c000a5c040380800c07220057
  | 7, 4, 10 => 0x10830380800c07015c0490c0800c0a01c007021cb00c0700005065c0420c0e02003028e17010031cc0a01c120a5c04020030282d01c0070100e020030295d01dc040700800c0a0680070106b0200304007001c04020030280731c74702003029f901c00065c0400c7301c000a472709c0800c3c01c000a5c27011cd0200301c007020030280700019909c0402003028000b0aa7
  | 7, 4, 11 => 0x100800c0a01c00661c047000800c0a0840070100302807000b20a5c040381c020030400770000400c4801c000a580400c07000be01429709c030283c01c000a5c00010030002c01429609c048bc0800c07001c041ac031a9bc01c0070380800c0a01c19075c041140800c0a01c2971840e1000302807001c0001081028070002961e0040204b01c00015c0800e4402807000197
  | 7, 4, 12 => 0x184041ac031a807001c270100800c070008770000e0700800c0a01d804020030bd05028077010083300a0002c051c04020032340a01c1270100800c07000050f9c310200302807000ca709c04020037ec07001c0402003028071c00071ac0900c0a01c000a5c0002038028070001960100800c0a0482c065c049140800c0a0002c709c0800c3c01c00049c270100800c0a068007
  | 7, 4, 13 => 0x100800c0a01c0091dc0403803028070002970108302003028000b1c041140800c0a01c1270000400c0a01c290f9804038b300c0a01c00709c040200301c00685c04038088b403028077012000200301c00015c6109c670200301c007010089180302807001c040380800c0a0b00570100800c0a01c0069dc040200a1a8000b0147010cf0200302850049dde0100800c0a01c127
  | 7, 4, 14 => 0x1083020030280731dc040200301c00014ea71e00400c0a01c290d5c2a0200302807000197000270100800d030018270100e020030400770a8040200301c0021dc040240302807000297010036f007000050a5cc909c04020030002c73580e0700800c0a01dd020100800c0a01c00725c0402003028000ddcd60100800c0a01c0070100800c07001d8015c270100e021cb00c077
  | 7, 4, 15 => 0x270100800c500018270100800c07049c8719c080280700014065c0400c0a928070002970100800c0a0ac000f9c042ec960200301c00709c040200301c00811c610100301c00014297010089240302807001c610100800c0a084007000270100800c070d580402003028070024870100e00c0a01c29065c045bc0800c0700167709c040200d00c07001c046fc0800c1001c007
  | 7, 5, 0 => 0x1ac0902003028000b1c049340800c070000570380800c0a01c19581c04021cb00c0a0940070100800c0a01c00629c0800c0a01c120a41970100800c0a01c00931c040380800c0a1a80770208b00c0a01c00065c000100800c070001f60100e020033300a01dc040200392c0a01c007010200200302807065c04021a800c0a01c007710040208102807001c04020033310501cc77
  | 7, 5, 1 => 0xc0a01c000a472065c04020039380a01c00700004020030bc0a01d80800c0a01c12064aa700004020030282c0f98000100e02003028cd60100e00c73028070a5c041ac0301c000142970200302807001b5065c00020030281a000196010030280704a100a5c040200301c050a435770c0800c0a01c00065c0402003029e901c1270100800daa02807001c040380829c03040077
  | 7, 5, 2 => 0x10081908b00c0a01dc61010082040a01c0070100800c0a01e51001c04021af00c0a01c0070100902003028000b1c000100e020030401a609c040200301c00835c04118087080301c00701008918030bc0a01dc040200302a5001c00719c2a0100800c07001c000100800c0a0011c60106b00c6a01c00161c04020030280793c007880040200302807001c61010b100c0a01c007
  | 7, 5, 3 => 0x9dd20100800c07001c040380800c0a0b019709c0e020030f007001c000380800c1001c196010460200301c00015c046c00800c0a01c0070100e02084029bc01dc0400c0a01c050a435709ce50100800c07001c270100301c000482977341c0200302807001c04020030280101c00717c041ac031a807001c610100800c0a2f400701008190a700c0a01dc049480800c0a01c007
  | 7, 5, 4 => 0x100301c00160050a5c0402003028070483a70100e1140800c0a01dc270100800d0501c007000041180800c070498780100800c07048057324040200301c00015c0433c0e02003028507778040380800c0a01dc0402003029bc01c3e70100e020032340a01dc610100800c000b00570100800c07000f3015c0403803028073ac2970000800c3c01c000e98862580800c0a01c007
  | 7, 5, 5 => 0x9c040200301c0059dc4101003028070002970000412c0a01c000a58041ac082040a01c0070100800c0a01c008a1c04020030280700254717c040200302821001c040200301c000156070100800c0a01c00455c0800c0a01c000643271840402003028070f9c04020038b807000057012530200302807001c041acb100c0a01c007010462580800c07001c0425803028070a4357
  | 7, 5, 6 => 0x19c0429c03028000a5c00010080281a0001460100e020030281a0a5c0902003028070002970381c020030281001dc04021137180a01c007011cd03803028070a5c0402016028070003a700c0a01c000a4191fdc041ac0800c000b005719c0400c0a01c120a5c270100800c6a01c127010460200302856001c0e0700872c0302807709c040200333007049c270100800c000b0297
  | 7, 5, 7 => 0x100e08003028070f9c0001003028770002960100800c0700005741c2701008058cc01c0070106b02003028070f9c0e02003028070a419709c0400c0a0002c0a5c270100800c2d01c007011bf020a602807001c0400c0a01c000a53670006b024031a80700180001003480070002960100800c0700005391c0800c0a01c00065147021c500c0a01c00065c2a0100800c07001677
  | 7, 5, 8 => 0x9c040200301c70001c040200301c000e9ad7010450200302894001c0e0200302807064aa71e00400c0a01c000a5c04020030280704a5670100e0204000c0a069c0400dc7028070002970240800c0a01c00049c0400e55028070a43570200302807000ef065c040380800d200280773940400c0a01c120a5c27010080586a01c0070100e02003029e901dc040200302807048727
  | 7, 5, 9 => 0x10080340301c003bdc046880800c0a01c007020030280749000065c040213029c0301c0076d8611000302807001c610204000c070000570106b020031a807001c0400c0a01c290d4197778270100800c07049c0009c0e0700800c07600009020030282100180402003028070023d70380800c0a01c12065c04021d400c0a01c1273f0040380800c0a01dc040200395c0a01c007
  | 7, 5, 10 => 0x100e020037181001dc61101c200c0a01c0070002a0100800c0700180402003028070025870100800df701c00015c0800ccc01c000141970000400c07000290e987802003028073acea70100800c0a01c580f9c04020a700c070000c7358270100800c07001c000600e020030280761040402003028000b1c000100812c0a0002c609c040380301c000a5c042580800c07048057
  | 7, 5, 11 => 0x100800c07048054c9c6110003028070000570100e02003028070e9c04020030286a01c357011bf038082100a01dc00010460380800c076011d60200301c00015c0420c0e020030281a7010080e40a01c00815c041ac031cc070002971e0040380800c07015c830240800c0a01c00701096020a700c00015c0402003028070f8ed7020031a80700005065c041440301c00014297
  | 7, 5, 12 => 0x100800c0a01c121fdc0400c73028070a435700061100030280704988e01003028070002970100800c07000051d1c04038082100a0680070100800c0a01e59001c040200302807001b476d80400c0a01c000a5c780204b028070001970100800c07000050a5c040206600c0a01c12720c0e0200302807065c270100800c07002057010030280700029329c04020b300c07000057
  | 7, 5, 13 => 0x100800e5a02807001c0800c07000c7014197184040204b02807001c670100e00c0a01c2970100e020030292b01dc5f0100800c6a01c0070100800c07000052a9c270100e020031a807709c0829c0301c00065c270100e0200333007720cc60380800c0a01dc0000c0a0002c0a4196274040380800c0a01dc04020030281a0003e701003029cf01c000a5c612584000c0a01c007
  | 7, 5, 14 => 0x9c040380800c000b1c000100800c210000560100800c0a01c0096dc0009c04020030bc0760000400c0a01c120a58270106b0200308400701003028071c0120a5c040380800c1001c3e73940400c0a01cb20a5c0800c07000190312370100e020030f01001dc04020030282b01c0070100302807000050a5c270100872c0309400702003028070003e065c040200306c0a01c3e7
  | 7, 5, 15 => 0x9c040380800c0731dc6100c0a01c000a41970108302003028e1001cc91e00800c0a01ceb709c049480800c07001c090380800c0a01c00702003028072ac00065ce50100e00c0a01c2970200302807000193a9c040200301c120141970100e02003028071c9c04038170200301c0070100302807002180a5c041ac0800c2f1a807700004020030002c0e9804020b100c0a01c007
  | 7, 6, 0 => 0x10960380800c07015c270100800c070483a70125c0380800c0a01dc0800c0a01c000641d70100800c0a01c0011ddde09c040380800c077000040380800c4e01d80001016028070002960100800c0a01c00301c04038087500302807709c040200a01c00149c0402003028000b0ca7104081000302807001c0420c0800c070000570100302807001320a5c041ac0812c0a01c007
  | 7, 6, 1 => 0x10039540a01c000a5c0e07003028070002970100800c070025d015c0001008204070000561ac030280700029065c04020030bd3502807702003028070a435065c040380800c070153270000e0200302807075804258083440a01c007184040200301c000e9c000100a0002c0502960106b0200348007001c000100800c2d0003a60101c0200304007001c040380800c07000c47
  | 7, 6, 2 => 0x9c0400c07000294d9dde0100800c0a0940071ac090200301c00015c040200301d240000c70100a6f007000140a5c040380800c0a01c7f7011c00200302807049c045bc0301c000142970100800c0a01c122f9c2701008058070003a7000610384000c0a01d8270100800c1001c0070100e0200330407001cd60700800c0a01c0070100e0206600c0a01dc0400e1d02807000297
  | 7, 6, 3 => 0x402016028000b18270100301c000a43570100e0200301c00015c7802003028070481973240800c0a01c00065c272580800c3c01c0070100800c0a0002c4c9c000100800c070143e60106b0200301c000e9c043dc0302807000297010450200302807015c6102003028000b01970200302807000f3065c0009c0800c3c01c1260000400c0a01cb20a58270100800c07002387
  | 7, 6, 4 => 0x10961140800c0a01dc04118080340301c007010087cc0301c00015c0457c0e0200301c057184040380302807161c0e0700800ccc0280770200301c00014190e9c271e00400c070002970000403803028070a580403803028071c0297010090200301c00015c270200301c003bc1970100800e5e02807001c0302807000580a419700004038b300c0a01d80400d3b02807000297
  | 7, 6, 5 => 0x10f7020033300a01dc040200301c001603a71ac0800c0a0002c065c040200301e610000570100800c0a01e60001c0400c7302807000297238081000302807001c00010031a807000ca600027020160f0070018d60100e00c0a01c2970100829c0304007001dbd0100897c0a01c0070100e0200301c05065c610100800c0a01c1273f0270100e0200301dc0e0700800c0a1a8077
  | 7, 6, 6 => 0x106b0380302807161c0433c96020a702800717c040200301c000e9c270106b00c6a01c00709c040380800c070e9c6701003028070a4357010037b40a01c000a5c0400c2f02807000297012620200302807001c7802003028073ac29700004020030401a00180400c0a0f0000b02970100e020030282b001c0e0700800c0a0002c700004020030282b0f9827010080580a01c127
  | 7, 6, 7 => 0x3940400c0a01c290d5db201003028070002970100800c0a01c720d5c271e004020030002c70000402042028000b180e1141c02003028077184040200a0002c051c0800c0a01c12014197010030280704a380a5c08034030283c01c0070100800c0704a10015c041ac0800c0a01c1270381c020030280731dc00020030400700019609c040200301c00641c61010080580a01c007
  | 7, 6, 8 => 0x270100301c120a580400c6a01c0031c2970100e0200301ceb015c780100e020030281a7358040380800c0a0b1c9602003028070481970106b0201602807001c042140e020030280770100800ccc0bc0a01dc040200398c0a01c1273dc360200302807001c047000e020030280770120600c0a01c000a5c270100301c000142970100e02003028072f9c270100800c0a084007
  | 7, 6, 9 => 0x1e00e0200302807065c270100800c07001c8709c04021c601c00051c0002003028070003262580829c0302800065c27010082c40301c0073680400c0a01c000a5c270109600c0700029700031020030280700182a0100301c000142970100800c73028000b1c5100c0a01c000a4197000270380800c3c01d8040200302801000ca70106b29c031a807001c0800df702807000197
  | 7, 6, 10 => 0x20030280700074065c410100800c07000057000040204b01c0001580800c0a01c000a4197010680200302807001c270100800d5d01c007020b300c0a01c00065c04020032f06a01c0070100800c2f028000b1c04020031cc0a01c7c70100800e6402807001c041ac08028000b014717c040200302807049c040200302807000b970100800c0a068000a5c1c020030281001c007
  | 7, 6, 11 => 0x10960200a01c00995c0400c0a01c0021c297010088c80a01c00051c090200302807000ca701008100030281a001c0400c0a01c008402973940800c0a0f007001c670100800c070480570100e02003040070a5c0800c0a7f807000197010a700c07000050a5cdf1ac0800c0a01c0070006b00c6a01c000658048c00302807000297000270101601c000a58610100e02003028077
  | 7, 6, 12 => 0x100e0200304007049c040380810003040077000043dc031a8070018000600800c0a01c0060100e00c0a040070a5c0800c0a01c880001970100800c0a01c121edc040200301c8900005709c04020030002c015c0010003028070007f63f0040200302807001c040700800c0a01c3e717c040201602807001c780100800cc101c00709c04038080580a01dc670100829c03000057
  | 7, 6, 13 => 0x10cb00c0a01c000a5c0001003028070a435601003028071c0290d5c0420c0800c0a06800709c0402003028070f9c0425808028070481471e0040200301c00015c0403403028070002970100e020030281a015c0902003028070000570106b0380800c0a01dc0009c04020030482c60100829c03028001edc040200301c000143570000301c00014290658000200302821000196
  | 7, 6, 14 => 0x8e80400c0a01c000a5c000100800c0a18800620c0800c0a01c00065c000104502003028946010030280700029999c0400c0a01c12720297778270100800c25001c0e020030280701419700009020030280704980402003028070003a70100302807002040a5c670100834c0a01c007184e500c0a01c000a5c04021f7028070001470100e0200301c0521dc046fc082100a01c007
  | 7, 6, 15 => 0x25c042580829c0a001c0400c0a0002c0a4e470100800c070480559dc270100800c6a01c007010083a00302807001c0009c040380301c29699c040200302807001c270100800ccc01c00720cc60200302807001c0420c0e02003040077274040200302807001c0001003028072702961ac0800c0a01c003c5c040205100c0a01c127000270a80800c070018c909c0800c07000197
  | 7, 7, 0 => 0x12680200302807001c000100e020840281a60100e02003028100b1c8e0100800c0700005709c0400c7301c000a5c041ac0800c07000be70100800c1001c000f9c040200302807000a976d8040200301c00015c0009c040800800c0760100829c03028070f9c5f0100e020030280770a8040200333007001c040200301c00014ca7184270100800c07049c040380800c0a01ced7
  | 7, 7, 1 => 0x9c041ac0800c07049c0002003028070f8196020031a80700019031c0400d05028070002970100800c0a01c009a5c000100e00c07160056020033300700019031c6109c040201601c007774040200302807049c000100800c0a0683e67480400c0a01c000a5c670100e0200301c0570100803403028000b1ce50100302807000297011c500c07000050a5c00020030002c014196
  | 7, 7, 2 => 0x100302807001670a5c049ac0800c0a01c0070100800c0700029031c0009c040380800c2c63180e0200302807001c04038089a8030280779700e0700800c0a01dc048ac0800c0a0002c70a8081000301c00015c040380800c0a01c7b7010087ac03028000b1c270200d00c3c01c007000040200301c12015827010cf020031400070380800c0a01c00065c040380800c1b028077
  | 7, 7, 3 => 0x1840402003028070d5c0001008058070000560100800c0a01c0067dc270106b0201601c007000090380800c0a01d8270100800c2f1a80770000800c0a01cab0659770100800c0a01c007010030286a01c120a5c610200301c000141970000800c0a01c000758000100e05c0800c076184040200302903001c0400c6a01c000a4727010960380802807051c0400ccc02807048297
  | 7, 7, 4 => 0x104000c0a0002c0a5c040380d00c0a01c0070100800c0a01c001fdc046b00800d2001c0070100800e6f02807001c040200301c000480c70100e0205100c0a01dc04020039b80a01c0073940800c0a01c00391c270100812c0a01c0070126d0200302807001e6c0100800c0a01c007010030280700029031cda09c0400c070002970200301c0031c19031c04020030298501c127
  | 7, 7, 5 => 0x9c04020037a407001c27011960200301c0070100800d05028000b1c6b0200301c00014197184270100e0200301dc041ac0800c0a40c0070108300d0502807001c04020030280704a71709c0800c0700029065c00010080002c0141460100e0200301c0559dcd61844000c0a01c007012700200302807001c000100e0200301cc463940402003028000b1c5f09c040200301c127
  | 7, 7, 6 => 0x3f0270100800c07001c2700c0a01c000a419717c270100805807001c000100e0200330407601003028070002969dc1c020030286a01c007000d60700800c0a01d80009c04020f401c0060000e07003028070a581c020033300a01c0070106b02003028070d5c00010030280700029601003028071c0000a5c0400c3c01c000142970116f0200302807049c0e0700800c07000057
  | 7, 7, 7 => 0x11f00200302807049c0403808211c60280770000800c0a01ceb3a9804020030286a0482c7010f70200301c00015cd60100e02003304077774040380800c0a01dc0400c0a9cc070002970600402003028070f9c970100800c0a3541270100800c0a0002c59dcd6010030280700029709c0800c0700012065c0403a7202003028077010086f00700005051c0800c0a01c00065257
  | 7, 7, 8 => 0x1040800c0a01c00065c000204b02807000196358040380800c07015c04020031a807000ef709c041b40800c0a01dc5f0100800c0a40c00709c040200301c000e9c0009c0400c070a4356000040380800c070159770100800c2f02807709c040340301c000a5c0800c0700058014197000040380800c0a3858d233c0800c0a01c00709c041ac0e0200301dc04020031cc07000ca7
  | 7, 7, 9 => 0x9c040380800c07161c67020a700c0a0001970100e020030298501dc0402003028700002c70100e0700302807161d620100800c0a01c00709c04020e800c07001c27010080580a0940070100e00c0a1a8070a5c2a0100800c070003a70100800c0a01c009d1c04038034140a01c0070100800c7301c00015ca700c0a01c000a41970100e00ccc028070a5c045cc0800c0a01c007
  | 7, 7, 10 => 0x100800c076b8000e9c000100800d0c01c1263580402003028000b1c040227500c0a01c00717c270100e0200301dc0403803028000b02970000400c2f028070a582702003028000b01970106b00c0a084000a5c040380800c070000c701020020030286a01dc040700800c0a01c127000040380800c0a0ad8000381c020030282c60100e020030280707dc04020030bc07000057
  | 7, 7, 11 => 0x100e5bc0800c0a01dc2701008034030002c709ce50100301c000a5c04038030280731c29701003028079d8000a5c270100800c070007270100302807944000a5c270100e00c0a01c5871e00800c0a01ceb015c040200301c128e00570000400c7301c001c980800c0a01c000d41970100829c0301c000e9c040384000c0a1a80770100800c0a0f0070f9c850381c02003028077
  | 7, 7, 12 => 0x10460200301c005c9c610381c020030280770a8040200302807049c000200301c000643a60100e020032f00a01dc045a00800c070000570200302807000aa031c270380800c07000197000270100800c4a001827010087500301c0070100800cc802807049c780100e0200304007700004020030282d0018040220600c070000576c8040200301c00015c270100800c0a01c127
  | 7, 7, 13 => 0x10460200301c00301c049dc0800c0a01c007010087e80302807001c0800c0a01c0032819719c040200a01c12051c040205100c0a01c3570100800c072240559dc047c00e020030280770100e0200304007311c040380800c0a1a82c73240402003028073bdc00010033300731c2960100800c1001c000a5ddd0206600c0a01c0070100e020033300a0b1c970100e02003028d57
  | 7, 7, 14 => 0x9c040200301c001fdc0400c0a01c008e02970000408003028070f980400c07000050a4e471ac0e0700800c0a01dc040200301c0084005709c040200a0002c051c041ac0800c0a01c00709c040200301c0067dc040204000c1001c007020030280704819031c000100800c2f0282c62380800c0a01c00065c040208b00c0a01c127010030281001c000a5cc90100800d5d01c007
  | 7, 7, 15 => 0x100800e6302807001c040380800c1001c0572e0040200301c00015c0002003028070481960100e0200302807635c270100800c07001ad70100302807048291c9c000100800c071f40060100871c0a01c00051c00038030280716019625c670100829c0a001c040200302807049b57020030280700005065c000100800c0a0007a609c040380d00c07001c0470c0800c0a01c127
  | 7, 8, 0 => 0x17c040200302807001c270100e020030280770100800c07049c8015c0402003028074a80070381c0200302807161c041ac031a807000297010cb0200301c00015c000100800c0701435618404020030bc0a01dc044980800c0a01c007010080340301c00015c0009c0400c0700029609c0400c071c0000a5c0420c0800c1001c007000040200301c890158000100800c07220876
  | 7, 8, 1 => 0xa8040380800c0a01dc04020030285000119700004020840281a0018040227900c0a01c00701046020031a807001c0400c0a1a8070a43570100e020033200a01dc0402003028070012c7010460200333007001c0400ccc028070a43570100800e7802807001c2a02003028070003a7000080580a01c000658040200301c003bc3a70002a0100301c000a58041ac0800d8501c007
  | 7, 8, 2 => 0x100e0208b00c0a01dc04020031680a01c0070100800c1b02807001c040204b02807000ea719c040380802807051c610100800ccc01cc77000041ac031a82100180000c07000290640c60106b020030bc0a01dc000200a0002c05019617c270100800d03001c2702003330c801c0070100800c0a084000a5c0400c0a01c006402970106b00c6a01c00049c041ac4000c6a01c007
  | 7, 8, 3 => 0x9c040200301c002f9c041180800c07000c77000040200301c002b58670100e18003028077010831ac031a807001ce50100800c0700005717c040200361407001c780100e2c4030280770100301c00048050a5c041000301c00014297010081000302821001c040380800c1001c0075bc0800c0700005065c000100800c1001c3e60380800c0a01c19031c000100800c0a01ca96
  | 7, 8, 4 => 0x100e021f600c1001dc040206400c0a01c0079e8040200302807001c0403803028070a47270106b020033300731dc040380800c1001c1970100302807001c80a5c04020030bc0a01c5870100e02003028076d5c040200341407000057010b100c0a01c000a5cf70200302807000197011c30380800c0a01dc00010170200301c00609c047000800c07001c0400c0722000014297
  | 7, 8, 5 => 0x20031cc0a01c00065c04020031a8070480570100800c4801c000a5c049f00e02003028077000c60380800c0a01d8d60380800c0a01c1970100800ccc01c12015c0009c04020030b40060100800c070000559de7b0100800c0a01c007000040200301c0031180420c0800c0a08400746c0800c0a01c00065c0400c0a574070002970100e3dc0800c1001dc000380800c0a01c196
  | 7, 8, 6 => 0x1844000ccc02807001c040380800c2f040077000040380d00c0a01d804038030283c01c587000040200301c120318041ac0e00c6a01c007012720200302807001c0400c4802807000297020037b40a01c00065c610a8040200301c0070000402003304070018c90100812c0a01c007020030bc0a01c00065c0007003028070002960100800c0a01c290f9cc909c040200301cef7
  | 7, 8, 7 => 0x12000200302807049c000100800c070000560100800c071c000015c2a010087e80301c0070100e02003040073adc0402003028070483e709c041ac0800c07001c040204000c0a01c3e7010089f40302807001c0800c0a01c128e01971844000c0a1a807001c04020847180a01c00709c04020a700c07049c0403803028071603e70106b024031a807001cd60100800cc101c007
  | 7, 8, 8 => 0x9c0402003028070d5c0400e5e02807000297408040200301c00015c000a8081000301c0060100800c0a01cab2a9c0e02003028070012e7358040200301c00015c2a0106b0200301c0070100800c070000591dc040380301c0001429701200020a700c0a001c040380800c1b01c3e70220600c0a01c00065c270200301c000141976c80800c0a01c00065c000381c0200301c056
  | 7, 8, 9 => 0x408003028070a59b90100800c0a01c1270100800c0a01c0007dc047340e0200328c0771840400c0a01c120a5c611000302807000c770108302003028070f9c180100e0200302807700c0a01c000a419581c04114082c4030280770a80800c0700005065c0400c0a1a8070002970100800c0a01c123a9c0009c0800c07048196020031a807000c7065c0400ccc02807000297
  | 7, 8, 10 => 0x1003028070007c0a5c040380800c6a01c0570100800c0a01c009c5c04038b100c0a01c007020a700c0700005065c270a80800c070003a70100e0200333007015c0009c08058070001960100800c0a01c009f9c2a0100800c0700058717c270100800c07001c040200a0f0000b01470100302807980000a5cc90100800c070003a71ac0800c0700019031c000100800c0a0ac006
  | 7, 8, 11 => 0x1003028070a4720d5c0800c0a0f0070003a7000040380800c070318670100844c0a01c0070380800c0a04007065c0411403028070002970200301c0016019031d260200301c000640c700004020030bc070158780100e0204b0280777780400c0a01c000a5c780100800c1001c0070106b00c0a01c120a5c0800c0a01c0021c19700004038034140a01d80402003028070027f7
  | 7, 8, 12 => 0x100800d2001c000a5c04020038b80a01c12709c0800ccc0f007001c048000e020030280770200302807049c8065cc90100800c0a01c127010030bc0a1a8070a5c410106b00c6a01c0070100e02003028070f9c040380800c0731c0570000800c0a01c350658040200301c000e99c7010460200302807049c08034030280700019709c040380829c0301dc040204b02807000297
  | 7, 8, 13 => 0x240800c0a01c00641ce500c0a0f0070002971ac0900c0a1a807001c0400d20028070002970100800c0a01c00635c610100e00c0a01c2970100e02003028073a9c27010081440301c00701045020030286a01dc0009c0e0200301c196010031cc0a01c7c0a5c6b0700800c0a01c00701045020033300a01dc000106b0340301c0060100302807000292e5c6b0240800c6a01c007
  | 7, 8, 14 => 0x100301c00014290d5c041140800c0a01cc770100e29c8b00c0a01dc040200301c000a43a71e0040204b0284c001ce5020030280700019700004020030400704980302807000120a419701008a000302807001c6101020020030280770100800c0a01c12391c000100e00c1001c58600c0a01c000a4192a9c046b00800c0a01c0070100e0200302807075c780106b00c6a01c007
  | 7, 8, 15 => 0x106b00c6a01c00329c610204000c0a01c1270100800c07000120e9cd61e00800c0a01ceb70100302807000290e9c27010089f40301c007000041180301c000a580402003028070f93a71e00400c07000050a5c270381c02003028077774270100800c07001c041ac0e00c0a01c2970005f0100d00c0700180800d0502807000197000270100e0340301d8040200302807a04007
  | 7, 9, 0 => 0x100e020038b80a01dc270100e0200301cef70100e00c0a01c580a5c0402003028076b800709c0400c6a01c000a5cc90100e0200302807709c0400ccc01c000a5c0800c0a1a8070481970105100c0a01c120a5c0800ccc02807048197010460380800c0a01dc0800c0a01c0059c1970000420c0800c1001d8040200301c0059c877000040380800c0a2098041ac2002003028077
  | 7, 9, 1 => 0x100800c0a01c122a9c041ac081080a0002c7748040200a01c00051c0402003029fe01c1270100800c0a01c881d1c000106b00c6a01c126011731180800c07001ce50200302807000eb70100800c0a01c121d1c0400c07000050a4ca70381c0200304007001c040200301c0064005709c040200361407001e8201003028070a43570100800c0a01c120a5c0e0700829c03028077
  | 7, 9, 2 => 0x40380800c1001d80e00c0a01c000a4197011d400c0a01c000a5c0402003028072201270100e0200302807391c04020030283c01c35709c045bc0800c07001c270100301c0031c29709c04020030bc0a01dc043dc0800c1001c00702003028071c000065c04020030280700234701008750037f807001c0400c0a01c000a47270100e1000302807161c040200304007000197
  | 7, 9, 3 => 0x10830200302807049c270200d00c07000197010830380302807161cd60100e0200304007701008028000b0140a5c6110003028070007f709c0800c3c01c000e9c270100800cbc01c0070100800c07001c8015c04020b100c070000571e00402003028070f9c6b02003028070003270c46b0200302807001c000100301c120142960127c0200302807001cd60200302807000197
  | 7, 9, 4 => 0x100800c2f04007001c0419803028070002971840400c0a01c290d5c04020a700c2f02807709c04020033300731dc09020030286a01c007324270100800c07049c610380810003028077104040200301c0031dc040380800c070003a70100301c00015320a5c0001008190030280760240800ccc02807001c270100e0200301c3e70100800c0a01c000c9c310100800c0a01c007
  | 7, 9, 5 => 0x115c0200302807001c041ac031a8070001970100e7580800c0a01dc9d0100e0200301c007020030280700019629c0456c0800c070003a70100800c0a01cb20a5c0400c0a01c000a47f70380800c0a1a807065c040385100c0a01c2970100800ccc3200731dce500c0a01c000a4e470100302807a0c000a5c0402040028000b01470380800ccc02807065c0001003028071c0356
  | 7, 9, 6 => 0xa1c040200302807001c040380800c0a7f80770106b1180800c07001c000106b038031a80760106b00c0a01c290d5c27020030283c01c1270240800c0a01c0031dc041140800c0a01ca970100800c07a1800015c040380800c0a01c7470000800c2f028070658040380800c0a01c2970100800c1b01c000f9c0402003028070028570100800c0a01c00a11c000700800c07000056
  | 7, 9, 7 => 0x10030286a01c00329c0402003330070000570000402042028210018040240800c0a01c1270100e0200302807221c04020030280749000786c040200302807001c040200302807002887021d43e40302807001c0e020030280731c1970100301c0001429065c040380800c0a01caa70100800c6a01c00329c180100800c0a01c0071ac090200302807049c0402003028070143e7
  | 7, 9, 8 => 0x10830380800c0a01dc00010200200301c0560106b00c6a01c003adc040200302807000f2709c780100800c073bdc610100800c0704805709c2a0100800c07001c0800c0700005065607020030280700019455e820100302807000297010460200301c00161c270100301c000a43a70000800ccc01cc70658041ac030bc6a01c0070000e02003028074b98000100e00c07014296
  | 7, 9, 9 => 0x381c02003028070f9c0001003028071f02960100800c0a01c000f9c000100e2c403028076020030280700238065c270100800c070482970100e0200a0002c051c0400c0a01c002f829709c040208b00c07001c270100800c076b80070100800d2001c002b5c000100800c0731c7460002a0200301c004c98c909c040380800c077020030281001c00065c0400c7301c00014297
  | 7, 9, 10 => 0x302807000290d419709c0470c0800c07001c041ac0800c070480570100301c003ac050a5c040200302807390357
  | 8, 0, 0 => 0x19c040200302807000298000610100800c0a0002c70000009c0402007000146000041180800c0a01c0071e00402003028070000580100872c037180a01c008000041ac03028070002970000402003028070a4357184970100800c0a01c00825c0402003029bc01c008000610100302807000297000040200302807000ea7000970100800c0a0002c70000009c0800c070001960100e02003028070001980000400c0a6f007000297
  | 8, 0, 1 => 0x11c01ac0800c0a01c008000041ac0800c0a0002c7011cd0380800c0a01c0083940402003028070002980100800ccc3200a01c0081840402003029bc01c008000270100800dc601c00709c04020030286a01c00809c04020033300a01c00800004020038b80a01c0071e0042580800c0a01c008000270100800c07000ef70000400c0a01c0016029725c041ac0800c0a01c008000780100800c0a01c127000c90100800c0a01c007
  | 8, 0, 2 => 0x42580800c0a01c127000610204000c0a01c007184041ac0800c0a01c008010960200302807000058000040200302807048057778270100800c0a01c0080100829c030286a01c00801096021c200c0a01c0080106b02003029bc01c0080100829c033300a01c00809c040200302807000c7800004020038c80a01c007010cf0200302807001198000000100800c1001c0060100870803028070000580000433c0800c07000057
  | 8, 0, 3 => 0x19c040380800c0a01c008000000106b00c6a01c0060000402003028070007471840402003028070005880000402003028070002970100800c0a01c7000029800004020b300c0a01c007000047580800c0a01c007000780100e02003028077000042580829c030280070000800c0a1a8070001970100800c0a01c0001532800004144030280700029700067010082040a01c00700004020037dc0a01c0070000800ccc02807000197
  | 8, 0, 4 => 0x1096020030280700019817c041ac0800c0a01c00800004020cc02807000147000040200302807048197000049140800c0a01c007000040380870803028077000000100301c000142960106b02003028070005880100800c0a01c00014198000040200302807220007000040200302807001ca70100870803028070001980000800c0a01c0031c197000040200302807000aa717c610100800c0a01c0080000402003029fe01c007
  | 8, 0, 5 => 0x100e020840280760006b0240800c0a01c00700027020030283c01c007000000100800c000b00560100800c0a01c003ac05809c0433c0800c0a01c0080100800dc63300a01c008000970100800c07000057000042580e02003028077000c909c040200301c007000780100800c0a130007774970100800c0a01c00809c0402003028070003a80000420c0800c0a01c007000040380800c0a01c057000040200a1a807000147
  | 8, 0, 6 => 0x18404020030298501c008000270100800c070002970100800c0a01c0001487801008750a700c0a01c00819c780100800c0a01c008000cf020030280700019701008101cb00c0a01c008011c333c0800c0a01c008000610100800c07000057000040380800c0a01c197358040380800c0a01c00800004020036f0070000570100872c03028070002980100800ccc0283c01c008000040380800c0a01c007000000100800c0a01c3e6
  | 8, 0, 7 => 0x47340e02003028077000670100800c0a01c1270000429c0302807000297000410100800c0a01c00719c04020030280700005825c270100800c0a01c00832404020033300a01c0080109632c0800c0a01c008000040200301c00160057000040380800c0a01ceb70100829c6600c0a01c008000270100800c07000127000270100302807000297748780100800c0a01c008000041ac0800c0700005700004020030280704a107
  | 8, 0, 8 => 0x184270100800c0a01c00801008750037180a01c008000000100800c070003a6000270100e0200301c0070100800c0a01c00015678358780100800c0a01c00809c0402003029bc01c008000780100800c0a01c007000040200371c0a01c0070000000c0a01c000a4196010cf020037180a01c008000270100800c0a0002c7000000100800d2001c0060100e020030281001c008000670100829c030280070100e021cb00c0a01c008
  | 8, 0, 9 => 0x100e00c0a01c58618404020a700c0a01c0080000402003028070000570100800ccc028070007480100800c0a1a807000298000000100a01c0005029609c041ac0800c0a01c008000670100e020030280770100800ccc028070002980000002003028000b01960008e0100800c0a01c007001b60100800c0a01c007000040200302807000ca70100800df73300a01c008010cf020030283c01c008000970200302807000197
  | 8, 0, 10 => 0x10081000302807000c780000001008028000b01461e004021cb00c0a01c00825c04020037180a01c00801083020033300a01c00817c270100800c0a01c0080106b020a700c0a01c0080100800c0a01c0031c29800061020030280700019709c0402003028070005880000400dc6028070002970100800c0a1a80700012801008100030286a01c00801008100033300a01c0080000800c0a6f007000197000000100800c0a01c126
  | 8, 0, 11 => 0x18404020037180a01c00800004020031cc0a01c0070100e020030286a01c008000d60100e020030280770100e020033300a01c008000271e0040200301c007000000100e020030280760000800c0a01c00160197000043dc0800c0a01c00771004020037180a01c0080000402003029e101c007000040200a6f007000147000045bc0800c070000570000400c0a0f0070002970000e0700800c0a01c0070006b0200302807000197
  | 8, 0, 12 => 0x9c040200301c12600004020031a807000c7719c040206000c0a01c0081e004020b100c0a01c008010cf0200302807000298000040220600c0a01c007000270100800c07000057001b20100800c0a01c0070106b020037180a01c0080100800c0a0f1bc01c00800027010087080301c00700004020030280704a38700004020037b40a01c00700004020030bc0a01c00700004021cb00c0a01c12700004020030283c0002c7
  | 8, 0, 13 => 0x10404020030286a01c0080000402003029fb01c0070000400c0a01c000a4e476f4042580800c0a01c00800004020a700c070000570106b020030283c01c0080000009c040201601c0060100872c0302807000198748670100800c0a01c00877404020a700c0a01c008010cf0204000c0a01c0080100800c0a01c000a47281e004020030295d01c008000047340800c0a01c00700027010960200301c0070002a0100800c07000057
  | 8, 0, 14 => 0x4100030280700029700004021c500c07000057011be020037180a01c008010cf0380800c0a01c0080000009c040380800c076184040200302807000f381e004020030286a01c0081e004020033300a01c008000040200302807049c87000040200302807002047000000100800c0a01c356000040200d00c0a01c0070100800c0a0f007000588000000200301c00014196000040380800c0a040077000040380872c03028077
  | 8, 0, 15 => 0x40204000c0a0002c70000402003028070000c701096020030286a01c00801096020033300a01c00800004020030286a01c12700004020033300a01c1270000402003028000b029700004020030280700167725c040200302807001ca80000402003718070000570100800ccc0280700005801008708030286a01c00800004020034140a01c007001d20100800c0a01c007000e50100800c0a01c0070000400c0a01c00048297
  | 8, 1, 0 => 0x106b020030280700029800027010080340301c0070100800ccc028070001981840402003028070001280100829c8b00c0a01c008000d60100800c0a01c0070000403803028070002970002702003028070001970100810003029bc01c008000000381c020030280760000402003028071c000701008855cb00c0a01c00800004020030f0070000571840402003028070002980100800c0a6f00700029809c04020a700c0a01c008
  | 8, 1, 1 => 0x100800c2f0286a01c008000040380800c0a0002c7000000100800c2f0280760100800c0a01c0031c198000041ac0800c0a0840070100800c0a01c001602980002719c040200301c0070106b02003028070001280106b0204000c0a01c008000040380800c0a1a80770000829c0302807000197000040380800ccc0280770100829c0302807001b58000040200302807002057011c3020a700c0a01c0080100800c0a1a807000198
  | 8, 1, 2 => 0x106b0240800c0a01c0080000400c0a01c000a43570106b0380800c0a01c008010081440302807000298000040200302807002387010cf2580800c0a01c00800004020030281001c007184040380800c0a01c008000000100800ccc01cc7609c04020037180a01c0080100800c0a1a807000eb80100810003028070005886f4670100800c0a01c00809c040200302807000ef8000040380800c0a01cc77010831ac0800c0a01c008
  | 8, 1, 3 => 0x40200301c88000057000040200301c00048057000040204000c070000570000400c0a01c0001429719c04020030286a01c008000780100800c0a0002c719c04020033300a01c008000000200301c000640c6000040200301c00014297000041ac030286a01c0070100829c030283c01c008000000a8040200301c006000041ac0800c6a01c0070000800dc6028070001970000009c040200301c006000780100302807000297
  | 8, 1, 4 => 0x11cd33c0800c0a01c0086d8610100800c0a01c0081e0041ac0800c0a01c008000000100800c0a0482c60000402003028000b0057000000700800c0a01c00625c042580800c0a01c008184780100800c0a01c0080100800ccc4140a01c00800004020030295d01c007324270100800c0a01c008000040200302807001c8700004021c60280700014700004020b100c0a01c007000042580302807000297000000100302807048296
  | 8, 1, 5 => 0x402003028000b01970106b020030280700005809c0402003028070002980000400c7302807000297000000102002003028076184042580800c0a01c008000610100800c0a01c1270106b0200302807000ca8010cf02003029fb01c0080000800c0a01c0006560700004020030286a01c007000000100e00c0a01c29618404020030280700005800004020033300a01c007000040380800c070000570000400c0a01c000a4197
  | 8, 1, 6 => 0x402003029e901c007000610100e020030280770000800c0a01c000a419701008100a700c0a01c0080100829c03029fe01c00800004020030bc0a1a80770100800c0a01c001600580100829c0302807000298000000100e020030282c6000041140800c0a01c00709c0402003028070001280106b2580800c0a01c0080000433c0800c0a140007001de0100800c0a01c007000041ac0800c0a01c1270000400c0a01c003ac297
  | 8, 1, 7 => 0x40380800c0a01c587000670100302807000297000270100800c6a01c007000270100800ccc01c0070100800c0a01c001601980000402003028070003a709c040380800c0a01c00800000010460200301c0060000001003028070a4356000780100800c07000057000041ac0e020030280770000800c0a01c000481970100e0700800c0a01c0080106b02003028070001980000800c0a01c00064aa700004020034800a01c007
  | 8, 1, 8 => 0x1844000c0a01c006000040200301c000153270100800c0a0f007000298710670100800c0a01c008000000100800c07048056001de09c040200301c0070000e020030280700019700004021d400c0a01c007000270100800c07000c7725c670100800c0a01c008000040380800c0a068007000e50100302807000297000040200302807000727011be2580800c0a01c0080100e020a700c0a01c0080106b0200302807000eb8
  | 8, 1, 9 => 0x9c0402003028070000580000009c0800c3c01c0060100e020030283c01c008000040200301c003ac057000047000800c0a01c007000040200302807000be71e004020a700c0a01c0080100800ccc0286a01c008000270100800c070003a7000000100e0200301c05609c780100800c0a01c008000040200301c000141970000001003028070002960000400c0a01c700002970100800c0a0f0070001280000402003028070007f7
  | 8, 1, 10 => 0x9c0400c07000296000000200302807048196000040381c020030280770000800c0a01c00014197000040200301c00014877000041ac0800c0a01c00700004020a700c0a01c1270100829c030280700005800027010080580a01c007358610100800c0a01c0080100800c0a01c000a4e48000610100800c0a01c007000000104502003028076000270100800c0a01c1270007802003028070001970100e02003028070003e8
  | 8, 1, 11 => 0x6109c040200301c007000040200301c000156771e0040200302807000ea8000040205100c0a01c007000000380800c0a01c196000000240800c0a01c006000042580802807000147000040380800c1001c007000040380829c030280770100810003028070001280100872c03029bc01c0080100829c03028070001980100800c0a01c000482980100810003028070002980005f0100800c0a01c007000270100e02003028077
  | 8, 1, 12 => 0x270100800c0700058719c0402003029fd01c00800004020030298501c007010830380800c0a01c0080106b02003028070019080000400c0a1a807000297324780100800c0a01c0080000400ccc0280700029709c040200d00c0a01c008000000100800c070000560100e0204000c0a01c008000270106b0200301c00700004020030283c01c127001dd0100800c0a01c00701008818a700c0a01c0080100e0200302807000298
  | 8, 1, 13 => 0x106b020030286a01c008000001e00800c0a01ceb60106b020033300a01c008000270100800c0a01c00718404020030286a01c0081e004020030280700029818404020033300a01c0080100800c0a01c000a435800004020033300a01cc77000040380800c0a01c3e7000047c00800c0a01c007000040380800c0a0f007700004020032f00a01c007000045bc0800c0a01c0070000400c0a01c0031c2970005f09c040200301c007
  | 8, 1, 14 => 0x100e02003040076000040204000c0a01c1270000002003028070001960000400c0a01c000a47270100800c0a01c00048058000040200302807001b570100810003028070000580000470c0800c0a01c0070000402003028070482970106b0200302807000c780000800c0a01c000640c7000040208b00c0a01c0070100800c0a1a8070005880100800c0a01c000142980002a0100800c0a01c007184040200302807000c78
  | 8, 1, 15 => 0x402003028070003e7000040200301c0031c057000270100829c0301c007000000100800c070000c60000420c0e020030280770100800c0a01c003ac29800004020031a807000057000040200333007000057000040380800c0a01c1270000403808100030280770100800c73028070002980100e02003028070000580100800c0a01c00048198000040380800c0a01c2970100800c0a01c000a41981e0040380800c0a01c008
  | 8, 2, 0 => 0x1840402003028070007f8
  | 9, 0, 0 => 0x270100800c07001804021cb00c0a01c0070000402003028070018670100800c0a01c0070100800c0a01c003adc000100e020030280760100800c0a01c00065c042580800c0a01c0070000402003028070498040200302807000057010087080302807001c780100800c0a01c0070100e0200302807001c040200302807000127010081000302807001c040200302807000297
  | 9, 0, 1 => 0x4020030283c01c0070000800c0a01c00065804020a700c0a01c00709c040200302807001c000100800c070000560100800c0a01c00161c041ac0800c0a01c007184040200302807001c000100800c0a0002c60000400c0a01c000a58040200302807000c770100800c0a1a807001c04020033300a01c007
  | 10, 0, 0 => 0x100800c0a01c006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
  | 8 => 84
  | 9 => 74
  | 10 => 64
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 10 0) :: stateWires n (ids >>> 10)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55ccccf03ccc6e332aa226595361b0f0f0faa280d86ffffffea8a00000aaff00ff00ff803c2961d575e361b55cdcff03ccdeef32aa2332cac9e4
  | 0, 1 => 0xccffffccb2cd86ffeaa23fffec9e4ffaa88ffff80000000001575fc9e4ffeeccff28cc003c3c3c1575fc9e4fffaf8aa2800003feaa23fffe0000
  | 0, 2 => 0xffaa88ffffb2792abfc03fc03c800ffaa88aa287fffd5403fc03fc01fff0f0f000000d86ccd55dccd35361b0f5a78aa2872793c28201575ec9e4
  | 0, 3 => 0xf0a08aa2800003feaa22a8a0000000000055d7b2793feaa22a8a00000f0f5f755d7ffffd562223c0f201a000000055d7ffffffffffea8a1361b
  | 0, 4 => 0xfffffffffff2793c2961d575effff55ccccf03cc0682abfc03fd17fe1b00557700007279156222280a131b855c8c8f03cc0683ffffffffff361b
  | 0, 5 => 0xfcaa88ddf7b27930e961d9a6affff55ccccf03ccdeeea8cccc3f0cce4755ddfff03ccdeeffffffea8a0361b00557700007fffffeaa23fffe361b
  | 0, 6 => 0xaa33330f0033803feaa22a8a0000000000000003279332aa2332caffff0f5a78aa2840000000001575fc9e4ffffffaa280d86ffeaa22a8a1361b
  | 0, 7 => 0xaaff77ff00ff86c0155dc0001361bffaf8faa280d86fc3c3c000000000aaff00ff00ff86c0000000000361baaff33ff00ff91eabb803fc033000
  | 0, 8 => 0x3557722087ffffffebe3ffffc9e4ffaa88eebab27915733ffc0f331ff5500f800ff00792abe803fc03c800ffffffffff80003feaa22a8a00000
  | 0, 9 => 0xffeeccaa2800003c38301575fc9e4ffffffbb6d4d86d57333380e201a0aaff00ee00b2001573333c0f331a0aaff00ff00b2003c3d7dd575fc9e4
  | 0, 10 => 0xaafa00ff00f2001572323c0f301a0fffff8aa280000322aa03324ac9e4aa33330f82339115403fc03fc01e4aaff77ff00ffffd573223c0f33000
  | 0, 11 => 0xfffffffffff2792abfc03fc03c80030557711454d86ea8cccc3f0cc844ccaa88cdf3b2793c3c3c1575fc9e4aa33330fc33211332aa2332ca0000
  | 0, 12 => 0xfffffffa3ccc6e3ffff32a8a0000055ccccf03ccc7fffeaa23fefac9e4aaff00fa00ff801573333d7ff31b8ffffffffff80003feaa23e8f20000
  | 0, 13 => 0x55dcfcf03ccc6e2abfc02a801c800ffaa88ffffb2792abfddffc03fe1bfffaf8fffff2793c28201575e0000fffefcfffff2793feaa23feeac9e4
  | 0, 14 => 0x55ddfff03ccc6e1573323c0f331a0aaff00ffd7ff8000c141c8820361bf0f5f755d7ffffc0141c00001c9e4aaff07ff00ff86f33ffff32cbffff
  | 0, 15 => 0x7ffffcfd7dddf7f361bcfaf8faa280d86f028201124ac9e400000005c33391ea8cc003f0cce00fdaa88fdffb2793ffffffbaeac9e4
  | 1, 0 => 0xc0a08882000003fffbf2a8a00000fffaf8fffff2792aaa803fc02c800fffaf8fffff2791573223c0f331a0aaff00fa00cc00154022003fc01e4
  | 1, 1 => 0x55ccccf03c80683ffffffbaea0000f5fcfca028000015777fe80a00000ffaa88ff3c80001573333c0f33000cfaa88eebab27933ebe3fbaeaffff
  | 1, 2 => 0xffffffff28ff803ffbb33ffff31b8dfaa88febeb279156222380e201a033557777dfcd86fffffe3ffffc9e4aa33330fc333911572323c0f301a0
  | 1, 3 => 0x5500f800ff007900000000001361bffffffffffb279112222300c2c9e4fffaf8ffffb2792abe803fc03c80055cdcff03ccdeed573333c0f301a0
  | 1, 4 => 0xffffccff3cffee2abb803fc03f800c0a08055d7b279222a8033002c9e4f0f08055d7f2792abfddffd17fe1b55ccccf17dcdeeeabb803fc033000
  | 1, 5 => 0xaaff00ff00ff86c8955dccc01361b03050722080d86c0044cd575fffffccaa88ddf7b2790000001575e000000557711454d86ffffe23e8f33000
  | 1, 6 => 0x55ccfff0ffcc7feabe803fc03c8005500cc00ff007f3feaa23fffe0000ffaa88ff288000332aa222080c9e4ffaa88eeba80002a8cccc3f0cc844
  | 1, 7 => 0xaaff00ff00fe0003d7dfea8a1ffff55ccccf03c80683f3ebe377dfc9e4fffefcfffff27915403fc02e801e4005577000032793fffffea8a00000
  | 1, 8 => 0xc0a0804492b2793ffebe2a8a00000aaff77ff00ff8003d7dfea8a1361baaff07ff00ff86c0155dc0001361bf0f0f055d7b279000141c0000361b
  | 1, 9 => 0xffff88ffffff803feaa23fafac9e4aa22000fc332113f3ebe377dfc9e4ffeeccaa280000000141c0000361bfffffffffff2793f3ebe220800000
  | 1, 10 => 0xaaff77ff00ff803fffffffffec9e455ccccf028cc00332aa2333cec9e4aaff00ffc3ff91ffffe22a8a00000aafe00ff00fe000000001575fffe4
  | 1, 11 => 0xfffff8aa2800003cfd7dddf7fffffffaa88ffffb2790000001575ec9e40f0f7faa280d86ffffffffffffffffcaa88ccb2b279332aa2320c2c9e4
  | 1, 12 => 0xaaff00aa007f80157333380e331b8ffffffaa287fffc0155dc00000000f0f0f755d7f27fffffffea8a1000055c8c8f03cc0682aaa803fc02c800
  | 1, 13 => 0xccaa88ccb2b2791573333c0e331a0005577000000002a8c8c03f0cc844ccaa888820000000000004515361b5500ff00ff006e3feaa23fffe0000
  | 1, 14 => 0xffaa88ffffb2793febe3ea8a00000aaff00ff00fe002abfc03fc03c800ccaa88ccb2800000d55dc8821361b00050755d7ffffeaaa803fc02c800
  | 1, 15 => 0x55d7fe7f15733ffc0f331bbfffffffffffffffffffffffffc9e4ffaa88eebab279157333280a131b8fffffcaa280000000000000000000
  | 2, 0 => 0xaaff00ffd7ff802abfc1ffc03fe1bfcaa88ddf7800015403fc00f001b855ccccf03cc0683fffffea8a00000efaa88ffbab2791573333c5f737bb
  | 2, 1 => 0xf0a08055d7b2792abfc03fc03fe00aa33330a003391fcfd7dddf7fc9e4aaff00ff00ff80d5777ffc0f3ffffaafa00ff00f20015403e003fc01e4
  | 2, 2 => 0xffffffaa280000eaaa803fc03c80000000055d7f2790000001575ffe00aaff00ff00fe001573333c3ff31ffaaff00fe00fe001573223c0a33000
  | 2, 3 => 0x558888f038806830282000000c9e455cc88f038cc682a8cccc3a08c844ffaa88ffffb2793fffffea8a006030000770000007fd54022002e801e4
  | 2, 4 => 0xcdaa88ccbab2793feaa23ffffc9e400000055d78000332aa2377dfc9e40000004492b27903c3832a8a03018aaff00ffc3ff803f3ebe377dfc9e4
  | 2, 5 => 0x557701414d86c0155dd575fffff55cc88f028cc0000141c00001c9e4f0a0800000000033eaa23baea0000aaaa00ee00b20000000000000c9e4
  | 2, 6 => 0x115577300c4d86c0155dc0001c9e4fcaa888820000003028222080c9e4aaff00ff45ff8003c3c3ea8a0000000557700c37fffffffff3ffffc9e4
  | 2, 7 => 0xf0f0c055d7f279332aa2330c2c9e455cdcff03ccdeec0155dc0105361bf0f5f70000000000141c00001000000000055d7b27915403fc03fc01e4
  | 2, 8 => 0xf0a08aa28327915403f003fc01fcaa33330fc332111562223c0f201a0ffaa88ffba80003faaa23ffdec9e400557700d77ffffffffffe8f331b8
  | 2, 9 => 0xaaff00ff00ff803fffffea8a0000000557700007f803d7f7ffd7ffc9e45500cc003c006e2abfc0ffc03fe03aaff00ff00ff86c00141d575fffff
  | 2, 10 => 0x33557722084d86ffeaa22a8a0c9e4ffaa88ffbeb2790000001575ffffcffaa88ffff800003c2822a8a0361bccaa88ddf7b2793fffffeedb5361b
  | 2, 11 => 0xffaf8fffffbfffd5777ffc0f331b8f0f0f04492b2793feaa23ffff361bffaa88ffff8d86f32aa2332cac9e455ccccf03cc06803c3c3ea8a00000
  | 2, 12 => 0xf0a08aa28000015403fc00a001ffffffffffffcd86eabfc03fc03fe1bffaa88ffff807fffffffffcf20000ffffffaa284d86c000001124ac9e4
  | 2, 13 => 0xffaf8fffff8d86d54022003fc01ff55dcfcf03ccc6e3febe3ea8a0361bfcaa88ddf780002aabc03fc02fe0000000000000d86ffeaa23fffe0000
  | 2, 14 => 0xffffffffffb27903c2822a8a00000f0a08055d7b2793c3c3c1575ffffffffaf8fffff279332aa2332cac9e4558888f03cc0680000001575fc9e4
  | 2, 15 => 0xf0f5f755d7f2793c3c3c1575fc9e4ffeeccfffff2790fd7dfea8a0361b00000000004d86ff6aa23f7fe00000c0a0888200d86eabfc03fc03fe00
  | 3, 0 => 0xaa32300fc332113feaa23fefa0000f0f0f055d780003fffffea8a0001b5500ff00ff00793f3ffff77dfc9e4ffffffaa280d86fc3d7dd575f361b
  | 3, 1 => 0xccaa88ccb2b2793f2aa2377dec9e400050700000d86ffebe3ffffe361b02557702004d86c0000015453ffb8aafe00ff00fe003ffff32a8a00000
  | 3, 2 => 0xf5f7faa280d86ffeaa23fffec9e455ccccf07dcc6efffffffffffc9e4aa32300fc332113fffffffffe0000ffaa88ffffb279332aa2332cac9e4
  | 3, 3 => 0xd86f3eaa23baeac9e4f3f0f077dff2790000000000000000f0f0faa284d86ffeaa23fffec9e455c8c8f03cc06800155dc0001361b
  | 3, 4 => 0x554400007fee000141c0000361bffffffaa280d86cfd7dfeedb5361bffaa88eeba80003ffebe3ffff000000557700007fffffffffea8a1361b
  | 3, 5 => 0xffaa88ffff8000332aa2332caffff000000000000003ffebe3ffffc9e4ffffffaa284d86ff2aa2332ca000000557700004d86ffeaa23fcf20000
  | 3, 6 => 0x2010302000180ffffffffffffe0000003300c30011c0155dc4515ffffffaa88eebab2793ffffffbaeac9e4f0a0804492b2793feaaeffffe0047
  | 3, 7 => 0xffeeccfffffe7f3fffbf3fffff9fcffffffffffcc6e377bb33f2fbf9fcf0f0f055d7ffffc3c3832a8a03018ffffffbb6d00003ffffffffffffe4
  | 3, 8 => 0xf5a888f5ff80003d7f3f3d7fff9fcafff0fff28ff86ffffffffffff9fcffffccffffffee3bbfe23fecbffe4fffffffa3cfffffffffe3ffffffe4
  | 3, 9 => 0xf0a080000000003fffe23baeac800ffff88fffffff93ebffdfff5ffffffafff0ffd7fff90000000035c01ffffaa88ffffb391ccc0000cd340000
  | 3, 10 => 0xfaaa80ffd780003feaa23fffe0000fffaf8eebab2793fffff3fffffffcffeeccfebecc6e3fffffffafbf9fcffaf8faa28000003c3c32a8a03618
  | 3, 11 => 0x300000114500003ffffffffffffe4ffffffff3cffee3f2aa2377de0000ffffffffbafff93fffffffefbfffcfffffffffff279332aa2220800000
  | 3, 12 => 0xddfffffcbefffffffebe3ffffc9e4fdfefcfcbefe7f3fffffffffffffc0000000000007fc280c0c280006035fcfcffa3ccdeed5773f3c0f3f9fc
  | 3, 13 => 0xc0f0f04492f2791573333d7fff9fcf5ecccf5ffcc6e3f3ea2377dfc9e4faff80ffd7ff803bbfffffecbfffff0f0f05500f2003ffebe3e8f301a0
  | 3, 14 => 0xfdfefcfdfffe7f3ebfe03ff5fffe4ffffffffffcc6e3fffe23fffffe00afff08ff28ff80332aaef33cec9e7fffffffffff2003ffebe3fffe0000
  | 3, 15 => 0xaaee00fa00cc003c3c3015453c9a0f0f0f05014c0680c141c000000000f0f08055d7f2003feaa22a8a00000f0e0c055d7c06800c141ccd35361b
  | 4, 0 => 0x7ffffffff33fefbfffc00113300003391c14003c00a0001bffaa88ffff80000000001575f31b8fffaf8fffff2793ffbb33e8f331b8
  | 4, 1 => 0x11457fffc000000030c0000335577334d40003fffbf3fffff9fcfffefcfffffe7f3ffffffffffffe4ffaa88ff3cb26800155c00001ffe4
  | 4, 2 => 0xffaa88febe80003fffe23feebffe4fefff8fff7fff903c3c22a8a03600fafff0aa0000003d7f7ffd7ffffffffffffffff80000cd55dc88200000
  | 4, 3 => 0xabff07ff08ff86c3c3c3ea8a03600f0f5f700007fffebffc3ea8a00000ffffffeebafffffffffffffffffe4aaff00ffd7fff9303d7dd124bffff
  | 4, 4 => 0xc30011d7f3f3fe8f331b855ccccf03cffffff3ebe37483c80000000000000006c00000c0000000300557705c37fffffffffeedb50000
  | 4, 5 => 0xffff88ffffff803f3ebe332cac9e4fafff0ff00ff803ffff33fcf20000ffff88aa2800003ffebe3ffffc800ccaa88ccb2b2790cd41c0cd350000
  | 4, 6 => 0xffffffffff800000000cc00000047ffffccee38b26803c3c3ea8a00000fcfaf8dcb6f2793d7f3f3c0f331b8f0f0f355d7f279ffffffffcf3ffff
  | 4, 7 => 0xf0f0f755d7f27fffffbf3ffff31b800007700000006fffff33fcf3ffb8ccaa88ccb2ffffffffffea8a1c9e4afaa08ff2880000c141c045150000
  | 4, 8 => 0xf0f0faa2800003fbfe23ffdfffe4ffff88ff28ff803c3c3c1575fc9e4fffaf8fffff2790000001575ff9fcfeff88fff7ff8003c3c3ea8a03018
  | 4, 9 => 0xccaaffccb2b27fff3ebe377de0000ffaf8fffff8000000000005040603f0f0f055d7fffffc3c3c00001c9e4ffffccffffffee014002000a00000
  | 4, 10 => 0xfcfa88ddf7f2000cc000088200000f0f0f055d7f2790000000170c0000fffaf8ffffb2793ffbb33ffff01a0ccffff88207fffd7e2a23e8f20000
  | 4, 11 => 0xaaff00ff00cc003f3ffff77dfffffccaa88ccb280003ffbb33e8f331b800000700000006ff3eb2376dbc9e4ccaa88ccf7b27fc0001dc035c01ff
  | 4, 12 => 0xffffffffffffee00141c0000000005500cc00ff006e3f3eb2374d3c9a0f3f0f077dff2793ffbb33fcf331b8cfaf8faa280000333ebe332cbc9e4
  | 4, 13 => 0xf0f0f055d7f27fff3ebe377dec9e4fffffcffffffff3fffffffffec9e4fffff8fffffff93eaaa03ff5ec9e4030000220800003ffeb23ffffc9a0
  | 4, 14 => 0xffeeccff28cc00333ffff32cac9e4fffac8ff3cf26800c141c8820361ba0f0705500f2793feaa23e8f201a0335577334d00003ffbb33fafbf9fc
  | 4, 15 => 0x11450000000141c0001ffffffffccff3cf2683ffff33fffffffcffffffaaeb0011ffffffea8a001fffffffcffffffff3f3ebe332ca0000
  | 5, 0 => 0xffffffff3cf26833ebe3fbaeac9e400557700007fffc0000004515361bccffff882000003fffffea8a0c9e4ccaf8fccb2bfffffffff3fcf3ffb8
  | 5, 1 => 0xcc01040003
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccccf03cdc6e333ff74ce34a5520f0f0fff3f0f8fffffffc0300814000ff00ff00ffa03c03cb403001a2d00cfcdf03cdeef733ff7732cbdbed
  | 0, 1 => 0xcc0000ccb200003ffffffffffffffff002200c0000000000000003408000ccccff00dd603c3c3c00303c1c0fff0f200c020503fc008bfffc2412
  | 0, 2 => 0xffffff00c0f070003fc000003c080ff002200c0d6ab7fc03fc03fc017ff0f0f0ffff2fdfccc0088cd3424120ff0d2ff3ff974bc3c3c00303c1c0
  | 0, 3 => 0xf0f0fff3f0f8fffffffffffcbf7f000000ff3fdfafffffffc03008140f0f0f000c0f0700033333c0f371b8000000ff3fdfafffffffc03008140
  | 0, 4 => 0xffffff00c0f0703c3c3c00303c1c000cccc0000d060003fc03fc37fe9200ffddff3ff9748000000000350a800c0c0f03cd8643fc008bfffc2412
  | 0, 5 => 0xfcfffdccf2f6fb70fc348ce37e5d200ccccff3fdfefffccccc3f0c8e4700ccccf03cdc6e3fffffffffcbf7f00ffdd0000f6fb7fc008803001a2d
  | 0, 6 => 0xff33330fc023903ffc3c80300814000ffdd0000f6fb733ff74ce37e5d20f0f0fff3f0f8fc000003fcff6492ffffff00c026db7fffffc03008140
  | 0, 7 => 0xff00ff00ffa0000000000000000ff0f2fffff0f8ffc3c3c00300814000ff00ff3fffafc000003fcfc3e3f00ff11ff00ffb14033003fc037480
  | 0, 8 => 0x3ffdf330dfffffffc3c80303c1c0ffffffccf2f6fb4033377c0f371fdff00ff00ff005fc03c003fc03e480ffffff00c020503fc008803000000
  | 0, 9 => 0xffffff00c020503c3c3c00303c1c0ff002233cd0904803333300c351a800ff00cc00f6a00033333c003718000ff00ff00ffa03c3fff40303c1c0
  | 0, 10 => 0xf0000000f020003030000034180ffffff00c02050303ff773203dbedff33330fc223917fc03fc0300014000ffddff00fffb4033003c0f37090
  | 0, 11 => 0xfffffffffff974803fc03fc03e480300020004000003fccccc03008040ccffddcfb3f7fbfc3c3c3ffffe5d2ff33330fc32391f30000332c80000
  | 0, 12 => 0xfffffff0fcfc7e003ff300000810000ccccf03cdc6f733ff77fefbfffd00ff00f000fea00033333fcff75baffffffffff2954bfc008bc3f02010
  | 0, 13 => 0xccccf03cdc6e003fc000003c080ffffffccf2f6fb403fc37fc03feadfff0f2fffff974bc0008003000000ffffff00c0f0703ffffffffcbffed
  | 0, 14 => 0xffddf03cfc7e0033303c0f3719000ff00ff00ffa000c0008cc342412f0fffd00c0f6fb403c3400003c1c000ff0dff00ffab733ff7732cbdbed
  | 0, 15 => 0xd6ab7cc0088cf342412cfffdfffbf2fdff03ff740203dbed0000000f030381ffccc883f0c8e02fcfffdfcfefeff7ffffff33cbdbed
  | 1, 0 => 0xc0f0dcc32068b7fff3f803008140ffffff00c0f070003fc03fc03fe80ffffffffffffffc033333c0f371b800ff00f000fc203fc03fc03fc017f
  | 1, 1 => 0xcccc0000d0603ffffff33c88140f0fcfc00c02050003ff7400008140000000ff3c09040033333c0f37190cfffdfffbffffff3fff7ffeffffff
  | 1, 2 => 0xffffffffc0fff03ff33bbffff75bacfffdfffbfffffc03333300c351a8330022ff7f0904bffffc80303c1c0ff33330fc02390003333300c351a8
  | 1, 3 => 0xff00f200ff00548000003fcfc3e3fffffff00c0f070003ff7700c3dbedffffffffffffffc03fc000003c08000ccccf03cdc6e003333300c351a8
  | 1, 4 => 0xffccff3cffee003fc03fc03fe80c0f0d00080f070003ff773003dbedf0f0f000c0f070003fc03fc37fe9200ccccf33ddd6e8033003c0037080
  | 1, 5 => 0xff00ff00ffa00000000cc002400030002ff3f0f8fc000003fcff7ebfccffddffbfffffc000003fcfc2412000000330d0904bfffc8bc3f3f090
  | 1, 6 => 0xccddf03fdc7fc03fc03fc03fe80ff00ff00ff005fffc008bfffc3e3fff0022ffc00900333ff740203dbedff0022ccf200003fccccc33088a45
  | 1, 7 => 0xff00fc00fea003fff7ffcffffff00ccccf03cdc6e3f3c3c333cbc1c0fffcfe00c0f0703fc03fc03c8016d00ffdd0000f6fb7ffffff33c89b6d
  | 1, 8 => 0xc0f0d00080f0703fffffc0300814000ffddff00fff003c3c3ffcfc3e3f00ff0dff3fffafc000003fcfc3e3ff0f0f000c0f0700003c37fcfc3e3f
  | 1, 9 => 0xffff22ffffffa4bfffffff3fbfbfdff33330fc32391ff3fff733cbdbedffccee00c000400003c3400001a2dffffffccf2f6fb7f3fff403008140
  | 1, 10 => 0xff00ff00ffa03ffffffffffffff00ccccf000dc603ffffff33cfdbef00ff00ff03ffa1ffffffc0300814000fc00ff00fd200000003fcff7e92
  | 1, 11 => 0xfffff200c020503cfc3c8cf37e5d2fffffffcfefeff4000000000340800f0f0fff3f0f8fffffffc0303dbedfcfffdccf2f6fb733ff7702c3dbed
  | 1, 12 => 0xff000000f6a0003333300c351a8ffffff00c0f6fb403ff7400008140f0f0f000c0f0703fffffc0300814000ccccf03cdc6e003fc000003c080
  | 1, 13 => 0xccffdd0080f0700033333c0c371a8000000000000003fcc0c83f0c8442ccffdd008020500000000cc342412ff00ff00ff005ebfc008b33c80000
  | 1, 14 => 0xfff0f2fffff974bfffffc0300814000ff00ff00fd20003fc033003da80ccffddccb2205000c0008cc342412000f0dff3fdfafc03c003fc03e480
  | 1, 15 => 0xff3fdfafc033333c0f371b8ffffff00c0f0703ffffffffffffffffffffffffffffc033330000351a8f0fffc00c020500000003fcfc3e3f
  | 2, 0 => 0xff00ff3fffa4803fc03fc03fe80fc0020ccf200003fc03fc03f0017800ccccf03cd8643fffffffffca552cfffdfffbfffffc033333fcff7fbf
  | 2, 1 => 0xf0fffd00c0f6fb403fc03fcfffe92ff333300c022917cfc3c80303c1c000ff00ff03ffa1c03ff77c0f3fbfd00ff00cc00f6a03fc03c803000140
  | 2, 2 => 0xffffff00c32051c000003fc036480000000cc32d6ab4000003fcff7e9200ff00f000fc200033333c0ff71bf00ff00fc00fea00033003c0037080
  | 2, 3 => 0xccccf030dc6a303ff740203dbed00ccccf030dc6a3fccccc33088a45ff0022ffffdfafffffffc03008b450000dd0000005b7fc03fc03c8016d
  | 2, 4 => 0xcfffdfccbff6ffffc008bffff649200000000000000333ff7732cbdbed0000000000d02003c3c3ffcfc3e3f00ff00ff03ffa0bf3fff40303c1c0
  | 2, 5 => 0x30101008000003fcff7ebf00ccccf000dc60003ff740003dbedf0f0f000c0205033c000bfefc241200ff00cc00f6a0003ff7730cbdbed
  | 2, 6 => 0x300c0804003ff740003c1c0fcfffd00c02050033ff7730cbdbed00ff00ff0dffa483c3c3c00000000ffffff00c3f6fbfc3fff00303c1c0
  | 2, 7 => 0xf0f0f000c0f070003ff7730c3dbed00cfcdff3fdfefccc008801040002f0fffd00c02050000000000000000000000ff3fd924bfc03fc03fc017f
  | 2, 8 => 0xfffdfff3fffffffc03f803fc017aff33330fc32110803333300c351a8ff0022fff209003f3fff7ffcbffed00ffdd003ff6ffc03ff77c0f3f1f8
  | 2, 9 => 0xff000000f6a03fffffffffcbf7f00ffdd0000f6f03c3fff40303c1c0ff00ee00fc004e003fc07fc03fe8500ff00ff0dffa48000003fcff7ebf
  | 2, 10 => 0x330022004000003fffffc0303dbedfffffffffeffff4000003fcf37eb8ff0022ffc0090003c000bfcfc3e3fccffddccb2f6fb7fffffccf34a552
  | 2, 11 => 0xffffffffffffffc033333c0f371b8f0f0f000c0f0703fc008bfffc2412ff0022ffff0f8ff33ff77feffffff00ccccf03cdc6e03c3c3ffcfc3e3f
  | 2, 12 => 0xf0002ff3f0904bfc03fc0300016dff002233cd0904803fc03fc03feadff0022ffff090fffffffffff0a550ffffffffff2fdfc00000330cb5aad
  | 2, 13 => 0xff0f2fffff0f8fffc008803fc003f00fcdcf03cfc7e3fffffffffcbf7ffc002000c00000003fc03fc03fe80000000330d0904bfc3cbffffc3e3f
  | 2, 14 => 0xffffffccf2f6fb43c000800000000f0002000c0d0203c3c3c00303c1c0ffffffccf2f6fb733c3400203c1c0000000f03cd8240000003fcff7ebf
  | 2, 15 => 0xf0f0f000c0f0703c3c3c00303c1c0ffffff00c0f0700fc3cbffdfc3e3f000000000000003f00083f3f820100c0f0dff3f0f8fc03fc03fccbfead
  | 3, 0 => 0xff33330fc32391f300003fef82410f0f0f000c020503fffffc03008140ff00ff00f2005b7f3fff40303c1c0ffffff00c020503c0008003000000
  | 3, 1 => 0xccffdd0080f6fb7f3fff40303c1c0000000000000003fc008bfffc2412030002030101008000003fcf37eb800fc00f000fc203fffffc03008140
  | 3, 2 => 0xfffdfff3f2fdffffffffffffe5d200ccccf03ddc6ebfffffc0303c1c0ff303200c020103fc008bfffc2412fcfffdfffeffff733c34332cbc1c0
  | 3, 3 => 0x68b73fff7f32cbdbedf3f0f200c0f0700000003fcfc24120f0f0fff3f0f8ffffc3c80303c1c000cccc0000d0600003c3400001a2d
  | 3, 4 => 0xffcc0000f6ea0000003fcfc3e3fffffff33cd29548fc008bfdfc2412ff002200c000003fc008bfffc241200ffddff3fffffffc008803000000
  | 3, 5 => 0xf00020fffc0904333ff77feffffff000000cc32068b7ffffffffffe5d2ffffff00c026db7f0008333c80000000000330d0904bfc008bfff02410
  | 3, 6 => 0x3000203010100bffffffffffffd2ff003300c30011c03ff74cc37fffffff0f200c0f0703fffffc0303c1c0f0f0f000c0f0703fc00cffffc2457
  | 3, 7 => 0xffffffffffffffffff3fbfffff5fafffffffffffd7eb33ff77f2fbfbfdf0f0f033cdf97483c303bfcfc343affffff33cd2954bffffffffffffff
  | 3, 8 => 0xf00020f0fc08043c3f3f3c3f3f1f80fff0fff3fffaffffffffc3f3f1f8ffffeeffffffeeb33ff77fecbffedfffffff0fcfeff7ffffcbffffffd2
  | 3, 9 => 0xf0002000c000003fffc8b33cbda80fffffffffffffffc3fff7ff03ffedf0fff0ffc0fff0000000000fc003fff0022ffff0b85ccc0088cd342412
  | 3, 10 => 0xf00020ffc009003fffffffffca552fff0f2ccf2f0703c3fff3fff3fff8ffcceefcfedc6e3fffffff3fbfbfdff0f2f00c000000003c33fcf03e38
  | 3, 11 => 0x300020004000003ffffffff03ffc0fffffffffcfffe3f3fff403008140fffffffff2fffb7fffffffffbfffdffffffccf2f070333ff7732c89b6d
  | 3, 12 => 0xccffddfcbefeff7c3c3c3fff3e5d0fcfffdfcfefeff7fffffffff3fff80000000000000b43c0c0c3c0c0e070fcfcfff3fdfefc03f373c0f3f1f8
  | 3, 13 => 0xc0f0d00080f0700033333c0f371b8f0ccecf0fcdc6e3f3fff733cbdbedf0ff20ffc0ffa0333ff77fecbffedf0f0f000c0f0703ffc3cbc3f3e1d0
  | 3, 14 => 0xfcfffdfcfefeff7c3ffc3ff03ffc0fffffff0fcfc7e3c3fc83fff3fe900fff02ff3fffa4bffffff33cfdbefffffff00c0f0703ffc3cbfffca552
  | 3, 15 => 0xcc00f000dc20003c3000003c180f0f0f000c0f0700c0008001000000f0f02000c0f0203fc008bfffc2412f0c0e000c0d06000c0008cc342412
  | 4, 0 => 0xff3fdfaff33ff77fefbfffd0033110000229143c003c00fc003fff0022f0fc08040000003fcff74bafff0f2ccf2f0703ff33bbc3f371b8
  | 4, 1 => 0x330ddfafffc0088030c0002330022004000003fffffffffffffffffcfef0fcfc7e3ffffffffffffd200ffccff3cffee003ff400003dbc0
  | 4, 2 => 0xff0022fcfe08043ffffffffcbffedfcfffdfff2fffb43c3c0bfcfc3e12f0fff000c020503c3fff7c3f3fbfdffffffccf220500cc008801000000
  | 4, 3 => 0x3ff02ff0dffa483c3c3ffc003e00f0fffd00c0f6fb43ffc3c00008000ffffffccf2f6fb7ffffffffcbffed00ff00ff00ffa0303ff740203dbed
  | 4, 4 => 0x30001c3f3f3fc0f371b800ccccf03cdeef7f3fff73303dbc0000000003f000fc3c000c000c000700ffdd0f03f7fbffffffc03008140
  | 4, 5 => 0xffff22ffc0ffa03f3fff733cbdbedf0fff0ffc0fff0003ff33fcf0a510ffff2200c020003ffc3cbffffe5d2ccffddccb2f0700cc0088cd342412
  | 4, 6 => 0xffffffffc0295000000440000004500ffcccc30f6ea03c3c3f30c81a2dfcfffdccf2f6fb7c3f3f3c3f3f1f8fff0f300c3f071c03ff77fcf3fffd
  | 4, 7 => 0xf0f0fd00c0f07b7fff3fbfffff5fa000000000000003ffffbbfff3ffb8ccffddccb2f6fb7fffffc0303c1c00f0002ff3f09048c0008001000000
  | 4, 8 => 0xf0f0fff3f0904bf3fff7ffcbffedffff22ffc0ffa03c3c3c333cbdbedfff0f2f0fcf8740000003c0f370b8fcff20fff2ffa003c3c3fc0f03038
  | 4, 9 => 0xccffddccb2f6fb7f3fff733c88140ff0f2fffff090480000000c040402f0f0f000c0f6fb7c3c3c00303c1c0f0ffecfffcffee03c000800fc0012
  | 4, 10 => 0xfcff20ccf2f6a00cc008801000000f0fffd00c0f6fb40000003c0c0402fff0f2fffff974bff33b803034180ccffdd0080f6fb43c000bfcfc2412
  | 4, 11 => 0xff00ff00fd203f3fff733cbdbedcc0f0dccb2068b7ffffffc3f3f1f800000d0000000b733ff7732cbdbedccffddccbff6ffc00037400fc017f
  | 4, 12 => 0xfffffffffffffe803c34000008140ff00ee00ff004e803ff3330c3dba8f3f0f233cdf974bff33bbfff375b8cfffdf00802050333ff7732cbdbed
  | 4, 13 => 0xf0f0f000fff07fff3fff733cbdbedfffffefffffffebffffffffffe5d2fffff2ffc0fff03c3ffc3ff03ffc0030002330d0904bffc38bffffe592
  | 4, 14 => 0xffcceeffc0dd60333ff7732cbdbed00f0c0ff3cf96400c3c3ccc343e3f00f0d00000f0703ffffffc3f3f1f8330022334d0904bfffffff3fbfbfd
  | 4, 15 => 0x330d09048003c3400035aad00ffcc0000f0603ffffffffffffffffffff00c32051ffffffc0300816dfcfffdfffeffff7f3c3c333c88140
  | 5, 0 => 0xffffff00c0f07033fff7f32cbdbed0000000000d6ab4000003fcfc3e3fccffdd008020503fffffc0303dbedccffddccb2f6fb7c3fff3fff3fff8
  | 5, 1 => 0xcc008801040002
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 58 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 58 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 649 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 649 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 649 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 649 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 13 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 33
  | 6 => 1437
  | 7 => 2698
  | 8 => 517
  | 9 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfc06e84cfabfb78bfa210620d8e5d3f2bf0d9544b7bad9f3a798be06945e7d35917655ee8aaf25e8754da9426fc07d566d35993f67f80b65636fdc4260ec1a1e59665de8561a3e6554635d6e4b5bb5a64415d3403cf59fa73bbaa82833dc840832dec133318376f82f432094264306421d6553941c24fdfd1a077bf206f786ca02e354b5
  | 6, 0 => 0x77adf60077a46f407428c9606f9e5f606f6c79d06b6b9590694e74a0679c38f0673fb500672413606712378066ef7a7062db62e05fcea2e05ecc2ee05eabb9705d0877405a3b6b905a35a55059fb201052a2be70520d23a051709140475644f045a61c3045676180434619d03a9ed5e039208d6037ac8dc036fa63b03207bf2031baaee02ed76e002af9743029b3eb602774ee20276619a02380b7e020d69e102067988020121c801ed864901bca7c401a7734401770a73016c3689016b00350159cfeb014ff8f2012467c10107123600e3cfa400b8d94c0090f864008a5a4f007821f90070e1f7006fd887005988590056d6c50037f771002c99740010041b
  | 6, 1 => 0xfe685b60fcca3cd0fc2b6760fbbcc4a0fb71aff0fb606520fa5c09c0f39231c0f0c3d0e0ede12fd0e99da950e9214770e8cfc750e7ba3c10e6c97fb0e55a1430e486a090e33c7b90e27cfce0e1640f20dc576640d6c81c10d587b960d26bcb40d2510460cea3ee90ce5e7ff0cd8ec7f0c9c4ca60c9149740c05a3890bd60cf30b9a33690b732acf0b66308a0b1cef790af5471f0acb4f9b0ab8031e0ab1918c0a2e31d80a1dd2a10a18771809fa4f0909d61b6709aaf7d809a9f761094e16e1092b0dac08d7ae9808cfbd6108ca535808c070ee08b7e6e008a714d3086059e60847a798082f37570825ce0e08115f4d0802035c07e5f04507c9039907bd5a3e
  | 6, 2 => 0x17802805177c24c61765a2f81760a3e11715c73c170095b516d657d816c0d6f216a36f1716597d23165410291636356e160cb2bc160be53615bd3c38157d30281565397d155c002a152894da15270b24152137ad14fc2c4514e8087c14ceb3b514bd723b14bb9d2a147d4e2d1461d137145f8ac5144f83d314408789143b60e913e23a6c138fa7f91384026d1361e3c9134452dd1308f5b912e8e21d12e71c2f12e6d71512d3bb6712937cf2121c88b212181cbc1216be4a120ba63112011d2511ccb994118950971182c6e910ee48f910de114410dcc769109cdc0a1098a0271092df4a108dfb001088607c10425b500ffb10dc0ffaf5b80ff1002f0feca8e6
  | 6, 3 => 0x1e6099bb1e5d7df91e5d01b71e2327cd1e0626e51daf23d21d934a4d1d815c911cc9c8a81caa7c901ca505a11c70d18a1c660f9a1c58ba521c5113411c3f04a91c35c3cf1c22b9e11be031201bafc3911b88be5b1b6b76521b58a0251b4f49211b45c8371b32c92d1b30be7f1b1f1f601aec66b11ad12a751acafc521a97ec0a1a2c019b1a28bd1f19f58fc019e0fc1619b9c86819b22305198da5dc197b7b611965356b1951a2b11915bb261907d78419068c9d1903b81e19026d2d18fca84818e3578118d5651618cb3b7418bed9de185ae160183ccb26182bc5e6181ef209181928c217f2837817ba9f9317a9c52f17a19b70178b6cac1783d36c178380e1
  | 6, 4 => 0x2556aeaa254f633225441cd72529416124f266bc24e339e424c5d973249f7c7824708426245572472429982e2402d8e523c925a523b042f323a4a5a2239a7a0b2396d923238e6969235d45e1235af7932356c7972340c1b82327cbea22f77c2e22e53cb322d5a26e22cb4d0d2284d3c62273ea78226a022321f40ce021d3fe4721cecd2f21a84b1b2168e771215a0dca2147442b211acb4421155e4a210f144020fabc0620e9a88a20d3d93220c3fe2c20a196b820694b02200b60f31ff602d21ff2102c1fe5a0601fe205301fde28751fd528dc1fc111e31faca7e11f775f081f32b6a61f2679551f231f581f2268c31ef0260d1eef47c21ec4a87f1e75518f
  | 6, 5 => 0x2d676a9a2d4e765f2d42f9ae2d358e002d1cdee02cfd4cb22ceb62442c9ef41c2c9b3a942c8345902c7eb9a02c6d27da2c69993c2c4711d82c328d0f2c1735d62c076e612bfceea32bfb2bc02beb577d2be72b2d2b9e44a72b7031d72b4fd7bb2b244bbf2b1e6b032b00ec7e2aedfda82adb51662ad8b4fe2ab35e4d2a69b03e2a4359322a208cbc29e8be2029bc00dc299b7177293508bb291e4fd82911de1f28f4088c28f07e0828a813722884ead12842aab2283cea142787eb3e2776e8632758d89b274497a927321120272b4f07272455f026be26ad2684ecf6267111b2266b6f6a26135ace260914242601808c25dde15325b7e230257bcddb25593a2b
  | 6, 6 => 0x35234fcb351e06e534e516d534cc864034c2c5b634b4ec9a34aec5c534ab512834aa0c4134702ab834549d70344bf2dc343e49d8340104da33ffa54533f656dc33f06a6f33d88edc33d1680333cf192433b9c4c633ad394f3395cf303390e8573388549e3385f8263365e48a33641e9c330786df32ded5fa32ca1f923267de993250c1a132124cbd31c3429f31bcab8431b7d5c431ad60fd3190fe983187159a3172c346315bfbb6311ec38230d6a99130bf5dbd30b17a1b3048041b3027dd402f8727942f7a85f22f6155352f3a0e742f1e7d5a2f16d6662f0f0cea2efc2e882ece18e22e8f47ec2e79d33e2e5faa492df8d6522df341852de0d1bd2daaeabe
  | 6, 7 => 0x3dd7bf783dc87bbd3d95aefa3d9545a13d7b1e3a3d3ceb933d33f2403d292cba3ce2c1c13cd3051b3cccca933cc117773cb0124c3c8fd4093c88b6833c4c29263c07c4dd3bcc4b8e3b69691e3b4352213af245df3aea59d53aa4143c3a97b6513a971b073a80a80b3a3f66923a10059539f76bfa39f2383f39ba7a3d397eae7a3950c99d3932ec553929580c3920870838ebdd9938ddf9f738bcdc7b3879e99c3860a14c3828b8bb380e9b89380447cf37f8e3ca379a7acf37471223372b043d37085ff936e6415536bc79e136b72ec83689b5293648c71f3632d9b63620df1a3617435735e23bea35a3a0cb35823129357de6ed356b804f35525527352b8bd8
  | 6, 8 => 0x460e5b09460912a145fe877545ce376f45ac58af45a9678b45a1a0d745701e22456aa7414559780a45487085451a7cea441e51fb441dffbb44177c78441460eb441217be43cfd02243aebfc643a8fee943a4ce57439283b44341cf4142f4aedd42d94f5b42d7da3e4285906e42792c7f425bc8f0421e5f3742086044419260b741848634418260784138cc794126cadd40e30ec940c92b5b40c8f13b40bf34ea40b46f8240b406274091faa9403676c5402e5661401367973ff145fc3fb9c1a73f6a061b3f68623a3f3178d93f313b653f27a1e03f082ffe3ef14cd93ec4765c3ebb78923e99dcfd3e74c7453e51fe3b3e49a2bf3e1d34483e00186e3ddf6a02
  | 6, 9 => 0x4e709a064e4f4fa34e3658614e22d51a4e1749ec4e0082004ddac1024dc8a91d4d699d1f4d4bf5194d135c714ca413f14ca1b94b4c5baa0c4c3d162c4c30a26d4c2bdac54bfbcd8a4bea62a54bd4f97d4bd14e334bb7729f4b6882954b4d31944b33850c4b2cb8664b212daf4b093a034afff4054af258714ac5524f4ab1d43b4a901bc54a595fbe4a10db684a00eacc49dbba9249c4d82d49bee0934976e9e1493542c64924b79d4917a2bf4916d3fb49134c5c48b4c41648b451b6488efe9148893a7a485240da4802432547b74cd347a40fe247a0b3544794533c476ee943475dbb414701a2b446f8474e4684bc8d465ecd89462e3916461f5086461c3eab
  | 6, 10 => 0x58d6bd3a589db5ff58814a3c583c421357b6560657856266575c6a005706f11f56f7ea7e56ef41a556d4513656b7581b564852af5629f485560e102d560bac7c55a052385586a070553fc823552c7ba855270eae54c40c2c547ca7b25473594954703f9a54635d6e54307b21541d37855407119f53bd218c5385a21753465784533a93705321809252cdc40e52a0101752951b29528de05d52423db7523a41205214eb3151f8409251e268c7519bc5ef51309079510fcc3150fcb6f250f83a8950e09ea750d5312f50c056b7508cbf0e505686415055705050212a144fe790584fb3e0ad4f942bb74f2f5d584f02fe524ee4194c4ed09ba44eb663804e8a104e
  | 6, 11 => 0x63cb708b6371b14a6370f75a635e23ba632b41c662f48d80628562b1624c990b61f0d69c61da81d36196194f6178a63c613d71a961335c80612e8f44610b5c726108626f60eb42a660d881d560a4abb060a1bfe560a0a27060753ef7601eecdb5fa6761d5f3c4a0f5f31b6b85ecdbfed5ec6a52c5ebcb30a5e9e8e0d5e95f00d5e767efc5e656a0e5e46b5315e0f6fd55dac241e5da858db5da62f275d6449345d5982035d30003c5cc4fdb75cb15bad5c29e2115ba47f1b5b8bf63e5b2d47685b1f2c0e5b18a40e5afc652f5ad8b4865ad1c1b55ad097475ac80da45a8d08025a8cf5455a3a758f59fbb0e759f7ba9759ba999659a5676d5904cc1958e4233b
  | 6, 12 => 0x6e716f1e6e4d8bd16d96c7aa6d905ede6d662e226d601cda6d5586316d11b7626cfc08266cf483566cad05f76c8ec67e6bde72d76bdcae0e6bd07f406b9d34526b7718056b52e6196b18e9cc6a9fe40e6a4f6f0d6a41da9a6a3936ff6a113049699f3ea369904ec969462ebf693e8ed568db143a689eda766886e423687aeb27682f6cfa68259755681155a967f9341f67c8ca4667af10ea67ae2a0667a8692967947620679433d967911b8a67353b4c6722541e66cbc90766bf861a66761613662dedaa661467a166117be765f4f59965f4e90665d2af0365443a156539ae46652901cc6518fe276511faf364771382640d4af963f12c2a63d9297a63d375b4
  | 6, 13 => 0x76c4582a76acd44e768f5272764d3db5764757ae7631dbd7761a10a8761528ed7603a2dd75abb18675829b827568d67d7510bd2e75078a7574e76ffc74ca074b7484140c74391d8f7408aa8a73d9f90173a0196773903bd3736c3eab736aa94c736719c47343293d7318f06a730ae2ca72ba824072abecfd7299d7f27283d8ef725b5323723ff3427222f39071fb3d7371f38b4171e07b3571bccea57191be90718d1728715da11471260be670fa58cb70ee75d570df2fcd70d272bd709e2c817098e5e87096fac47030e995702b45057024ee927020915d701d6163701232276fd463bd6f700aa16f5cb9626f50bb2e6f0ee81e6efc0a396ec89a816e944c59
  | 6, 14 => 0x82f225d882e0d99d82d439d982771924821ba2508210000c81f5a8a981ba68ab819b4b0881885edf8180a7d7814f5571814c7800811da4dd80be0dec809c2cf580944579804329c180107d407fa291497f46c20c7f39b5777eed2fb77e5dc07f7dcaccc77d8e09817d76b7087d5bca797d33ec9a7d24fcc07cb729807ca1c9567c8d09807c84406a7c73d1eb7c530cb17c4fbf917c4935b87c19adc17be36d2d7bcc9cb17ba51e307b6f985a7b62a7bf7b4230977b421bc77b0b9b2e7ab6d2f37a8b23c07a26e98c79efced179cf110c79c0f4a27953bfa778c2e83a78b94480789e74fc7883b875782415f17820fc0e777817e6776a2b537750149f771097c8
  | 6, 15 => 0x8c9370cc8c848aed8c810a2e8c5c99298c4df2778c4c6e6d8c4b0f768c4048388c0ca97f8c0b847c8bfcfc598bf2842f8be637bc8b7e11088b7dec2e8b5eeeed8b0fcf348abef05a8abd3d158a7a9a9d8a44b6498a0383b389fd17fc89f45fd989ea70d589cf2dc8899850d48989ed48895f2e50891bddfe890b2dfa88f7ed9488f0e31588c5b79a88bcbace885b30ab884f57a2883d2e4d881d189a87f7c53687bef81b878faf85875d8dfa8719af93869f90c1869a78f5868dead28614d3b1858efd60858ef5c1857534288575292c84dc3cd984dbad84848956fd8485fe988464003e84437937839bc22b8388f0c183742a3d8349beaa83497ae783450696
  | 6, 16 => 0x9b1e26df9ada798f9acb03cc99cb9aa299bbffa199529a3699279b8698f04cfc98e8341898caae1398a83f5998705b7b986ab6169862b27f985a59b4978d2ca5976992b3973789899729d6bb96f1f43696ccd29d96c3f57b9669206d9631f7f6960fd95295a5790b958ec57b952ff8ff95286f849516b0fa94fcf30a94db8f4b94be661d947b3909944d2fc194334ce19430daec94050b5b93f2830e9387d76c935d7ebd933784ad925c2925919d2cb5919631ea9154f07190b22092900724428f66dace8f04c7588ef755b68eee41528e666b998e54373c8e26e5f78e19b6d98d7584e38d6c805e8d25c1bc8d238c5c8ceac1a68ce86d9e8caed9398c95f86c
  | 6, 17 => 0xa87024eaa85631f8a8255610a7d9fe76a7b55ee0a79973e6a7741fd7a747bb54a744c96ba73deb49a6768364a672a7b1a66baf7aa65948dca5c1ad00a54be240a46b4488a4518f6ea3ed7c7fa3e6bbdaa3d1f1d9a3cc9e87a28911d2a22cdf8aa21229d8a2064d0fa1ff3317a1ea0162a1ca3707a0fdb8f1a0eb2bcba0e7686aa0dd399fa08c73c0a06ff038a03654319ff147209fd364a59fa032739f69125f9f4d72d69f18498f9f16e6979ec952729eb63d339e3c3eec9e2dbe589e0f48949d9609859d1ecbc39cc92ced9c44b5839c41c8d19bfaf9099bd1dc449bbf1e349bb159909ba5bd279b736eb39b6995939b6404899b39f1949b3150679b277548
  | 6, 18 => 0xb87aec77b8552662b8459a9bb8452d75b7e69520b7b71e71b788427ab4f018c6b4cb91efb4c3bfc2b4bb141db4458a1bb3b954c4b34d8d02b3353031b2dd2b8bb2a00218b242d147b2420302b219bac1b1c26c4fb1a51f21b1a43eeeb173dab4b171d96fb16bea9eb123727ab0ce6252b0b379bab089e4e5b03b1c5fafe5af0baf936b06af38cbfeaf1ccb93af0b9965aebc233faeaddfaeae933ffaae6211a5ae111fefade9db15addbdd6ead95a238ad6e446fad40f3b4acf5d050acd99b96ac3c988dac1ef04fabe9b57dabbf0712ab857edeab6e7098aa618094aa4ba25eaa143df1a9f75cbaa9dbbaafa9bda3b4a99499c3a916caa7a88c3ee1a88a1d88
  | 6, 19 => 0xc54a268fc536159bc4acc54ec4631049c42cc39fc407cf48c3f33c02c3dbc40fc38a8b80c382622bc33c3a98c32b8212c2de0ff6c2a8e49bc24af241c245b6a3c2367c84c2024609c1fd94bec191b661c15a3c0cc127566fc1163c07c0d37634c0920075c06e498dc0339f83c0162285bfde62f7bf7654e6bf26df88bf2420eebd88520bbd7f55ebbd6bbc9bbd38b7f0bd2705c6bcf80b4bbcdb08e2bc7b5a4ebc59c3f4bc332790bc2ef832bc0704cbbbf07120bb95a876bb2e21ddbae78f97baae61d7baa6fd2cba64b26eba39020eba1c2a94ba170c41b9b5b060b99daaaeb9719e2ab9653685b95f9dceb95247afb91a75eeb8ed26a8b8ba750fb8b8baf5
  | 6, 20 => 0xd847fa4bd7d47931d7c17196d71bb7dad6ff4474d6e3f43cd6c40cdcd6a29ec2d69761b5d66922b6d65a4e6ed63202a2d5ce2eafd5ace93ed5874ed9d50d5fc7d4ba737cd43a869fd3ddd85ed29d51c5d2746b7bd2528ac9d24da9f0d234e197d1e93f01d1a73e77d1a074e7d1793065d1511f9cd1256833d11d0002d0e7556ad0447085cf64d69ccf104267cf0ecb8ece978d00ce7c3d8ece43b04cce12a4a5cdcdb005cd5adfe6cd45468bcd064c21cce6f5a6cc3c097fcc2be02acc22a61bcc1b0ff5cab7d73dca946923ca617ebbca58b31cc947d362c9329a1fc8d68238c8bad58ec8a0763fc813bd00c81312a9c8123e71c6c95cefc634b00fc5627f99
  | 6, 21 => 0xf088e5b0ef8bcdfbef84ff26eeb8ad90ee12c54dedb5bad5eda4f82aed97463ded587069ecf50c61ec127ce9eb1e38d0ea68e89cea5457abe9fc37f0e9f1943be8afdd29e7cba210e7b5e042e78b4176e7772d12e7749bc8e6527f1ce603a49ee5fce525e5f3b30ee56fc081e4ae5858e458c67ce41e0267e3f8c59de3d77857e37adcb4e358849ee1a7529ce18424fce12a70d7e0d74df6e0b33483e0addab3e08f7cd0e06154ace05a3770dff1c629dfd0b776dfc1c5eedf3410b5deaf36f9de648a05de167681ddc89af3dcf62fb8dcb029fddc67067bdc62112adc1a005fdbd1db6bdb994e29da91de74da814efcd9a5b041d971c8c6d8ff1e36d8886d67
  | 6, 22 => 0xffd1faa8ff63888bff4e5314ff240698fe9162b6fde905a2fde07b8cfdaefc54fd733225fd33df85fcd5b925fc165096fbaf600afacfb439f9e72d13f9b4162ef79af572f7560a7bf6d11c85f69881caf524d273f51fc91af4c73773f4998b8ef3915ea2f36ddf41f36d449cf0f66ff4f0ecb946
  | 7, 0 => 0x405c082040486150402104d03f28e3f03ef618d03e0152903ddb4b703dc30aa03d42f3f03cd24f803afd08103ad58cf03a7a7ad039d177a0359d3360342ee7a0332dd150331cac6031baaee02e65fec02e42d5302dbf47e02db817802d7e51b02d338cd02d022a802c3490602b9842102afeddd028e4848028c367e025ed6e90240acc70229321f02232361020343d901e1719001dfe0b301be086c01b60d1501ad657a01a77344019f51af019520ef0181c74d016d7b82015a5175012d94cb01271ba70122554d01189fc6010c7f3d00f26ece00d64fc30098762e0095b9cd004953b10048bc1c00400e4700252651001c45a100161144001528ba00055c23
  | 7, 1 => 0x7fc058607f8a01807e60fd707ced06d07c8813f07a1618d07a09209078c515207852a5a076e1a6407540f080750f592074e4c28074a9e19073f35800735b008073325e00714f623070b6e2706e3a3cb06e0c14b06dd0edc06d133fa06c39a8e06b4747606b09f6f0694c2350674bcee0672c3e8065df0bb065b88aa064820340630a778061848aa0613f4820612365d05f6b71805ecc2ee05eac08505dba0bf05b8ad5a05a02dba05810d2f057823330573298d056af0ba0567fa5105640497055e89bc05406a460532d237050cdc2205050e0104ffe6a404edc7f604e6fbac04d417550488b776047e8d15046f3483046cf47e0442ee2804375bdb04297839
  | 7, 2 => 0xb24a2690b236e970b2284d00b0d46330afaed940af04ea40ae68dfb0adb1bc30ad79ab60ad676db0accf95f0acc9fe20abc312a0ab1ebd10a9fa8ca0a9cd3050a75aa570a6e571a0a668a080a61674a0a5db90d0a5667000a5133e10a4e56090a2e00560a2d480b0a0f27a80a0eeb570a01adfb09e0494209d69a7109d41c9d09c8d28f09baeccb09aaf7d809980d660994f4760993718c098a34cd097b206e097a53e009691cef09646595094a91aa093db6800931d2630904fa14090422d808e20b8608c6990308c0717608bd92c008b1646c08ac004d08a59c0c08a584ed088ec9d50883b66b087d4564082cefe80825ce0e0814753608028ac807fe17d1
  | 7, 3 => 0xeacf7b40eabbbcd0e8ab2870e86711a0e68bc0a0e61175a0e6105210e5f28150e5b61820e499dbe0e4468b30e41de8b0e3c2cda0dfa82c30de9e3720de1f81f0dda1f680db3a33c0db338d30d91965d0d7874cc0d7454fe0d6fee520d6a41550d37803a0d359d660d31a8270d2f75e70d20e65f0d16f4070cf1ef4c0cea80400ce9f5680cd494d50cd3e9650cc27f900cb2e1170c9328990c8fcf4b0c775b360c76b2fc0c7515ce0c6eb39b0c6a64f80c4e5fdb0c4d96010c49b2350c3b0d7b0c1b94cd0c11c00d0bf1fbec0befff770bd00f4f0bb355150bb2af070baeb4de0b98289c0b8bbf6b0b66943c0b5d6d290b56d81a0b54099e0b49210b0b2d9dd9
  | 7, 4 => 0x1238304e123727b5122bc8a91227f09d1218d9d31200824011baa15111abb530119a2057119004a51183546d117ddf401168de381158bc8d1149f2221147ead511360b0f112ec5f5112b6c90110fc782110b88701100bba210eed49110dcc76910c7913810b8053910ad274410ab151e10a7b2a8109959ad10987933108cbea2107e292e106971dc104dd56b103477ae102c3edb101cf3100fe3bfab0fdb63180fd8b3870fcc143d0fb89c5c0fb19ba80fa403fd0fa21c940f9f8c4e0f7d0cdf0f730a2f0f66eb650f52f7e70f42a8300f3553130f27162b0f250b2c0f232de10ee047db0edabba70ed778d70ed51c0e0ed4fd100ecd7e060ec37ec90eb2285f
  | 7, 5 => 0x1635ced616295c7e161b6076161ad83315e4bcb815e3d4b915c5698315c20c211589847715653d68156233bb155e212615554fd0154ef3781541ec7215303b88152b3c71151d51991515e261150a5ed514e6f9fa14d1b9a314c1c47914bee2c5147387c8146dd678146907d91454bfad142686691425b19a1425a526141f8fdd140467c513fda56313f695b113f3fba013d0d22a13c3f61e13b478a213ad7a4213ac2e7a13a6654e139e8f96138fa7f9138bc72e1383ce79135843f71348a46a1345c7c5134446bd131d3b54131968a613181fe312f3ed4312e4a74a12dd98a112d6417512c11e2012b621211288b046127bdf7c125667471255565b12500195
  | 7, 6 => 0x19ed676819e4b47719d3606619c4517819bfab7f19bb868819b9c86819b45c2419b15e68198257a3196926bf1968ee0f195e4838195708111934dbb119324a891929eff6191c880718f4e10a18f4153718da7e6718d97bed18c7802e18bc18ae18b98c20189246be18885f4d186b8f5c18667dc918601674184e84e3182e60b8182077a41811cf071804d3f117f0c40817ec8ed517e67a9117e2109e17dd0a3d17d58bc317bee38a17a485a01796be4417919cb6178f9dc81774c320176a6ff91769b970176707ad171ccc7516e5973216df301f16c4ecbb16b303a416a7a1ad16a13f01169ad4dc168aabd2168319a41674e95d165fb78c1656f99b16541029
  | 7, 7 => 0x1d815c911d7fe65b1d3526381d2535041d1ea8701d1a31a91d157a921d134ea11d0b60b01d0839f91ce0dc011cd264771cc6805a1cbc6c011cb918541cb356241ca711891ca1fc5c1c99991f1c8242da1c7f660e1c7c854d1c6d03511c54452b1c37ab3d1c1160c61c0377111c02e4e51bff47e41bf4b44a1bf318101be597ef1bdc203c1bbe412a1ba9074c1ba767941b9b06e31b96e8611b95d5701b8f4bc21b88df591b77905d1b67bfdb1b30be7f1b2750f31b1b19511b19d8511b0f238c1ae8bcff1ad3b1b61acafc521ab4d5741aacd04b1aa077081a8db47d1a812e9f1a758b3e1a528cec1a4879971a3f93451a28899f1a2448241a20e8d41a09085a
  | 7, 8 => 0x2161cccc214d3e85214b5c5a21485133213aaf852125b167211c3c79210940e42102b3f420f9197320eaaa9f20e5768320dc7ec920d3d93220ca4b5d20b6d82820b45b6820b14afe20a99be120814bc4206d00e32051b98a204cfb9c202b40b22014b884201041991ff874121fe205301fd17d591fcef5c61fc1b3651fa9b9161f90ec081f904b671f83129a1f8166861f72fc451ef21b201ec8cee61ec8b1a91ec8714f1ebc9cbe1eb906901eb1f0a11eb180c41ea89fbe1e9a33da1e82e74f1e75c6c31e56cbc31e282b9f1e2327cd1e2098c81e1b2e8b1e194d2d1e0c97d61e0058df1df400891dc7c5df1db36f6a1daf8ff81da5f56b1da432d71da1c679
  | 7, 9 => 0x2514fcae25044d2725029ba324fce11724f858f224f266bc24f1d90e24d5ba0324cde72424c4815c24bff09524be376824b28a9424aeb58924abe5ea24a4de90247719ed2472ac892465f4e2245634cc242a74e024216c99241fc99b240e55d523fab0c923dff6a623dc4e5223b62f2b2399309c2389cf18237bc208237b121b23786da22371f15e2363757d2354fc2823450ca42327cbea22f2103122eebb1f22e7a5de22da5f5622b12ef022b0f35f228611c722804cc52272c853226708832261afbb22616537225b5e8e2254b62c224a07432232fccd222b079122272e9b21f5914321f40ce021e938f621d8db4c21d6d25821c06e8b216708632162255d
  | 7, 10 => 0x29368a862930049d28e13c0c28e07b2128d581f528c4e97f28c3a7c328b7dffc28a5bcb4289b7f93289b697328997e9b289037b82885da4d2875c10e2870857728673fa6285eafc8285709de28208b3e2819f8f827fbf90d27d9040827d6d48b27bf8f032787b39d2780b82a2773e48627685faa273b13452737a5c42716b42b2715934c270999bf26ebfa1426d54f2426c7434a26c65b7f26c0df4526c0bb6226b6092926b1e94b26aab89b269d048526941af3266a556d265c550426144d3625dc677225ce8def25cd4ba525c5372925bbaabe25b9cf3c25b75869259918d02597e2692589f49d257d279f2579079a2572009525613c1525271dcb2525ce5d
  | 7, 11 => 0x2d1a98902d1928f62d189d522d07311a2cfdd4b62cf45da32cebb6082ce31b062ce1b5ab2cd48a3e2cc6b4a22ca651be2ca5acfa2ca409f32c9c92ba2c9c3fd02c81bcac2c7c6fca2c60eef42c50c6a52c35d6762c26f4b52c13df762c003d532c002f4b2bf2514b2bce9e2d2bb7e6892b77caf02b6692a32b5b931b2b5a1f912b55b7142b5379482b3e9fc02b351a482b32ee6b2b32a9b92b3290202b2a190d2aff1c0f2ae3339f2ad00c512aca669f2ab9c2332aafe6892aa950482a9043e72a7f6c962a71ab6e2a71985b2a5f79ad2a5af2ea2a58f1482a335b0a2a0ae5db29eba79229d6af0029676491295f0df32958a92a29443570293c0fd5293af780
  | 7, 12 => 0x311134f83107d3ae30f28d1230ec4ec230e763cc30dd2abe30dac11430da716d30d8d6f330d59b5730d3ff1530d0e93c30c9794130bf5dbd309c69a1308ead5a30866edb307c57413074800e3059308a3044b9103034e8e0302a5fd4302a0ae3302218272ff39f242ff270ac2ff00c9c2fd90f922fb9a7132fa75c792f9ebac62f89bd162f856a8d2f775b232f56ff032f4cd03b2f47a3a52f3d7c162f2fb4da2f2664432f1d13fd2ef590472eee210f2ee5f83b2eb3e8ff2ea07b222e49836b2e400bc22e2cb24b2e28a2bd2e1add622e11824d2de52cb72dd5e4112dba570b2db8ca292db401b12d9502332d7241802d6eb0c32d6062742d4f25f52d460c5f
  | 7, 13 => 0x35907712358f846f358f6ee53578c84e3576bc213574f68835747c403564cd083553e225354c0f9d35417e1f353ffe8935389f973535d36d351a3f693519f9c3350e8d43350555963502d30834f985a834d1c21a34c730bd34c46af134986d8f348ee9a33465f32b3457b9423451beab343e0ef5341c5d50340c055d340164af33e6e1d133b8069c33b3dc6c33addc9633ac4949338c9ad233641e9c335cc5393344a17a3326806b33036e713302747932dfb21b32d4864e32d3e93a32c69f3432ac8e813270175632681bf432469e98323532a731f242ee31ec32ab31c427d731c32ec331b7265a318eb2df31889bd631634ea3315f0dca3146060b313507a6
  | 7, 14 => 0x3aefec363aa1aa6a3a9deb413a9cdd1a3a99cd023a936fb93a8e31643a6372fa3a5731083a5372933a46f6ad3a4153e53a38a9443a1fbb533a046aa139f5ae2a39f102fb39c7c40339c2e4c239bb472c39ad638a39956045397c92923977cb6c3946c7173928b26a38e99df938df448338c12eb93897499a3893beba3865c14c385f36ed38075a803805db1037f131a537c08b4037ba5ddd37a303cc379128ba376a4f6937655348374a03d637410a95374100aa373804bf373557a13729f273371fff31371be02136eda4e236936f683687618736817d763655c513362670f8361a875c360686e435f43c8c35db239335d968a535ccf2f835c06a30359ae37e
  | 7, 15 => 0x40677ecd4053abe3403e3552400015073fdd96333fd8ec833fd89f2f3fcfecc43f9fabee3f6a061b3f4ff09c3f1911403efae0763ef2c9303eca17bc3eadf8b13e964f9a3e9204e53e8244ef3e6f2ab73e5fb8d73e5b4eeb3e51fe3b3e4480d63e4085f23e40604f3e3dfe3f3e313e683e2a98cc3e2424c43de6cc3b3da22b0c3d7b1e3a3d6b71c53d65748f3d5db2783d4d12c53d35d18c3d1bf2473d1bc8603d084ce73cc1d84a3cc117773ca233863c9e943e3c9a30f73c847ce43c6977bf3c5fea2a3c5cd0913c4b2c0a3c33c6be3c2865463c1fe1e43c05e1c63bcc4b8e3bc01a9d3ba453603b9517d93b8ce1873b6671ed3b1fa0fa3b1437703b0ed6ec
  | 7, 16 => 0x455cf85d4541e848453b906b4534ccc3452bb7f645256a4c451526ee450d58f64508ab2444f8a1a944efaef644e1097444c1894744b0b53e44af6d2d4488eff6446609b644637b7c44462812443def3f44333198442c5ec64421a80f43c197b543c11da543a70ae543a4ce5743a4a4f943827cda437f917b434d0023433fa33f43327a6c42fd434042fc4e1d42b870d042a809fe429bb670426dd9344266f78e4258c7cf424c735b423f8f0e422b9d8a4226eed841eec1fc41d34391419fa1554197cdb1419260b7417604ab4173da3e4167ad0c41588a44415532464148afa84134187f40ff75b740fd5c8940c6133740b04b79409f8ab440890b9a40811af0
  | 7, 17 => 0x492a2f2d4926880b49243266491466ee4902b95548d5dd5b48be36e948ae4b2648acad0948a98b88489e7dbe48976cda4869a69c4860daab485d290d4852601f4804f0f947f71fad47ea2c4a47cd22e347c0936847b9f59247a969a647989971479295b9478d5981478cd288478a6e5d477bc1ae476ee943475adaba4746a0d8474343c4473de1b2473bc88d472f49f7472d1a594721384b471e1eb246f3f1d646da15bd46d9577146cfadf846c1b2c846bf151146b17d4546b0993046a5aa9346889922466217a9465969df462698db461d2a6645f4fb8345e42abb45dd1c1545d63c9845d1eda145cd2be04591ff1b458bc1a6457df0454571c32545701e22
  | 7, 18 => 0x4dce92bd4dbfc3b94d82198e4d6d7cb44d5e53024d5b6d054d40c8184d2bca1e4d2885244d1c2ed24cfebf194ce69ba94cd1a6274cba35bc4cb7f0c94cb7d81e4cacc4fc4ca9aba14c9ad3b34c980e0e4c8d80f44c87034d4c74d9df4c6a27804c3752cc4c1e6d694c19d8654c1021324c07482c4c02746c4bfbcd8a4bef9b8c4bb6a0f34bafb81c4b9c124d4b9779ef4b71999a4b5abdb94b4480574b4269114b36c4a04b2460544b0d46544afefd604afcfe734afc9a304af0e0834aca05984ac781234aac883f4aac3dc34a9c663a4a8e4a264a4cbebc4a4137134a40b0044a04bd4649fcdcc349e592db49c53bd349c137dd499b5245496fd18a495faea7
  | 7, 19 => 0x52652dd5525ccee852368d01521c2316520b52db51e1ba9751e0511051d54e5151d26b8151d1729e51bb968e51b7a5cf51af8c1e51ac9de2516466395152a00250f73d0950e8a9c950d632f750d022c950c6eb5e50af841c50a37433508bf315506f73195047ce8950429db5503e3f225036a9805013ea855008758d50042a0150039fe04ffff78c4ff17e884fee5b804fcdfcf24fcde3704fbcef414f961a4d4f85907a4f67ad934f3901574f29c5d04f20d3f04f1c75a54ee29ddf4ee201a54edbdb8e4ed431bb4ed160d14eb6e6384eafe4014e9e4d854e6859064e5a8cf94e5542564e3f5fdc4e31041e4e2e2ce84df4de4f4df19fb44deb11244de11f5a
  | 7, 20 => 0x5679d04356713ef9565a3d7756381351562ecd415618d38c560409b255fdc57d55f8209255e7a0d655e3586255d9162255ca845455c913fe55c04b8155af346c5582580355733494555e780a5555050055440dc2553eb09b55270eae550ab2a255073dee54fc5b0354f2807b54b2151054abc92154920a80548c24ce547d825454735949546b3ba654617bf9545cd279543438ab5421f1fd540efd8e53f8e5f453c3f8a453bbb74d539e25065394c2fe5387857053857156537a4e3653761a16535def0f5359b3fb534c3a7b53272c7c532228cc530f7a3a530dd69552d2eac452d27e1452ceeebc52bed35b52b2351452adbf37529cb63652996d6752877727
  | 7, 21 => 0x5b04eb6c5aed0b785ab5abb15a9fbe915a96d7c95a910ab55a799ce85a6e05685a6db32c5a69bac65a64b4d15a4c8fe45a46de9b5a3cffa559feeb5d59ee17d659e8393059d8d2e559cb464e59cb15b459bf3e1359ba999659a1e079599d706c597460c8595f35815943b16558f9f4ac58d6963f58c7437a58c065ed58b5a95e58a9d4e558a7d39958a5bb2858a0143c58871ddb58845ced58814a3c58612ef158200639580cf400580aba2257e75d9a57db40a857c7df8f57c41e7d578e79015789f01b578258d0576b3227574ecf15572879ea571a96485718f8f757143f725710d06856fb2fd856ba74a256ac910056abf8c1569e151f5685805356810ba1
  | 7, 22 => 0x6001d5a75ffed7895ff7d54a5fecffb25fe54eea5fcd3a315fae7b465faaa4325fa4cf295f8feac15f66e6445f16df6a5f13a1b05f0fe0325f0d19ab5ed1d7c75ecff8945ecb72975ec6a52c5ec362915ebaaa545eb355125eafa1875eac57ef5ea1f44b5e7bfcba5e22f81d5e0ae56f5dee6b6b5de69a595dc6878a5dbac3515db7a25f5da496675d9c625b5d5abb885d55e5d45d5508d65d1815015d017f515cff8ca15cf0b2225cdea0065c90af7e5c8e9f345c8048ac5c4850ef5c47f1045c46243c5c36385f5c2c90b25c29e2115c2320cb5c0102275be23d125b7a100e5b6d297d5b56f5935b4c7f215b44484e5b3c93485b3254e55b2743b05b1b4a61
  | 7, 23 => 0x659a5792657bce9e6575a416656b230a6555e6036520c239650c780064f1b51d64ef0a7e64e74bbb64b7656c64747c226459fc47644d15206438425e63ff7f4763d8096f63c9760663ae5c0963a5592a6397fc72638de50c6376351f631a3e716315e95e62fec6b962eca59c62e9c1c962e22b8d62ddcc1362d8cb5d62d6318562b4f35b629c8ec9628562b1627d29de6272417f626faee761eeb4f561eea8e661ebcadd61d9161e61c5b215615fa30a6142d568612e0d7f60fd5a8260fb4c5660f003c160e5b79460a3fb55609ba7106093a58e60936d10608a602b6088d7de607ce25b6061a65e605c2bfe603482b5602ebcf1602bde886013f45560060e93
  | 7, 24 => 0x6b3af8516b1d7a1f6aefe1a56ad963c86ad51fd36ab9236b6ab557686aae48df6a981a826a7bb2e16a75398c6a03c48169da458569d21a9469be6e3d69acb950699f49ad699d81266992737469904ec9697e6e45697d941d697c4ecd6954d60169415288691e016968d8bbb968c3f13e68badc8d684fbf596821124f681155a967fb7ce467f8c41b67f61c4f67e20fe067c3a345679b211f679a9a75678d93eb678d779c6785dc5d677efbbb6776708767729a9d676e5419673d759c6722ad0067059b8f66ffa71c66e46e6666ae5133667312616661719b6658320f66549dcd66531f0b664bccff6640f86d663c2b09660dcd426603f35265d9faca65af630c
  | 7, 25 => 0x70be6121709e2c817098f8c170962d487084376f70827fab707653cd704a65907032d0ab6fec830e6fb0589f6fa45a446f847fa16f658ee36f4a1c966f43ea976f36b6b86f2d2a5a6f1b4ff26efc04706eb17b956e991aae6e83e6036e7696f56e73d1506e4a59a86e07b1dc6dff1bfb6de044176da3d86c6d9ec60f6d567dbe6d53ec0a6d2479296d025b646cfc8ce26cfba4ef6ce729ed6cdf4af96cdc10756cd4c4926cb4bf456cb455396c6f25de6c4a57556c4a4ff06c39278a6c383a706c3062ac6c24c4ee6c2278c76c0ecbaf6bf616126bf5dce86bef5ba06bee9c076be971366bcc8d236bb6c94b6bb38dc86bab9a0f6b9b9cb66b78b4ba6b504f2a
  | 7, 26 => 0x7862d6897860e639782d5275780580e577dfd53c77cbd18277c708b577bcf31077af7d44779e2a90776b577577540ede76e3013076a6eed2766a83c47669dadc764d3db5763d4dee761777c47603a2dd76010ff075f001ec75e78e8a75a337077579e84875766dee7566d931753c1a0574ebb28b74e4177e74df0af474d9759b74cc57067484cbd3747aa90c74653a0474649a0a7440dbf17419a07b73e7dc1673ba132f73b11193739f2b397396839e736c3eab734c9f767328641772e7f18d72ba3b11729b2e077280092672796bc372629fb7724e750b724243a37216aeb77206812871fe46de71e3fb2171d3a02871631f677114f9d670f3945670e3dc69
  | 7, 27 => 0x7e151cff7df47ec27debd82b7debcb257dd7bdf57db8f8e07db6488a7db0481d7da917f67d6ef37c7d5c7c287d291a647d24fcc07cb55eb97ca027e27c9f7e7c7c8d73057c3700197c1ebfe47c08d0117c02c2c77bd6da417bcf50657bc4c7597b9dd95b7b7c8fb07b6d87f27b6af9b17b62a7bf7b6070a57b36f6787b32e8af7b2fcf167b2ee3df7b103aa87b0df9d77b0c022b7ac3e1087ab75af77aa53c497a9173177a8d2c777a725efa7a5ac6337a372d217a2269da7a0792cf79f2dab479e6d0c779dedc4479d5a664799d720a79837ee1795b686a7953bfa778f2b9d878ebe05e78db4aa878d8d13c78ba6f2e78b94480789d15dd7881ab0478684e62
  | 7, 28 => 0x850e5d3d85061c8184fab69684eb872d84d2c17584c8f40284b428d584a9a7cd84a52c19846160698453f5e784366cf784135e95840e5c8384013fe783f73f8a83cbd3c083bf71ac8392ebcb835f36d78352a48683490ab0833c7e9483114e2f83079e2782af94f8828b485b826c80338236f38f81f5a8a981e1f67981c8c2f481a296648168cc8a8168451381573a698130b740811da4dd810ac0a180ed908980eb2bb580e6ef0a80b1852280648528804dee4d80490330803bcb2f803070bd7ffd68267ff0659e7fcdd5817fb5b07b7fa5659f7f8349fe7f714abf7f6c93bd7f4a638f7f349f217f2d59fd7f295a5c7f18940b7ef306807ede64a67e37c5be
  | 7, 29 => 0x8ac1d3288ab57de38a9730b78a7d11458a7a9a9d8a304b448a224c288a1656d289fb74e689f6175689eea81e89dea0d689dd480289dcda88895dfe568952d794894e9e1a8937e4fe89284873891c294589148cd388d66b2088d4431e88c3bb4f88bc1abb88b6d63c88a9727788a299c28898b694887a6e298833f551882cd8b48820d241881a721688127aa287ef3f0887d4a50f878389bf87693cd58761760387596f2b8738119c8733d930872633628700b65a86e6c53d8682ca86865a602686519f6a8618a37a860c2be685f0e40385d0d02a85cf5b4385c3ded685b2a22d85b1d8b385a4cbd1859d96c6857f37778577d88585646c2b855f0d4a8510a58d
  | 7, 30 => 0x91f26bdb91ecb7d9919d2cb5916c6bec910d719d910bd26290f6a7ae90cd7a0790943691906c057390408598903926a6900e35ef8ff96af68fdfe3ad8faa2cc78f8b65ae8f667a3a8f533e868f2f8aec8f11d6738f006ca28ef1cae28ee6b5b58edc10498ed0cc8d8ec351418eb88dab8e902fad8e8d21e18e666b998e64b5868e588eff8e1bc87c8e0f90388dff31bb8dc02d048db72a9c8d9ceb668d943de08d8425078d3aeff68d382acd8d145d498d0a84aa8ce0caf98cdd34a38cd297818ccad26d8cb5433f8c8d50fe8c82d77a8c78477a8c6c29718c0b847c8c0b0fa78bd6858c8ba664528b69ff958b51a1078b3625d88b34a47b8af2be0a8addff2e
  | 7, 31 => 0x983b3f259839f57d9830983f9825ead2980f33cf97fd6b5a97e859e2979e95799781008d9778eb8b971329b996e1771696ccd29d969c89219677bd2a96305e1095ff77d895feb81b95e2991095dd264195dce18f95cc8b0495c62ad9958dbf9b957a4427957a19a9956af0e4955a7cc09556175c95546bd0954d6df6954c91e49530276094ffe11f94ebe86094e19c7794dbd1b494d534a994b701b294acc952949a1183949410e39492ddb2947cc7b29475b1e394726a8694603ffe9437159c941f7fc4941d293b93f9331f93e120c093d7cc4393d56e6b93cfe37993a98caf93a239f6938b73e2935cf7b592c207f492bde5f69279fe0e923924e792352ad9
  | 7, 32 => 0x9ed2f5449ecf60d39ecad3cf9ebc2c829e8fb9389e7b41be9e7937709e5912e49e3bb3879e36b0469e0f48949e0665df9dfc23f69df02fc19deb9d439dcf7e389d4e037f9d3f16bb9d3df8079d1ecbc39d185a189d14bd429cf729b79cee05e09ce2885c9cd5fbe69cb659e29c6395789c420f6c9c3dd2539c3461a49c31e4e49c0a3ca09c0635639beeedbd9bea9eb89bdd22859ba8ca2e9ba41e079b9190b49b53791e9aeb76b19ae20b659ab8455a9a1f7da69a0569ad99c5d28899b2b20c99ad2ed5999e2244999ca1e999884166997db85a9976ff8e9972845b995097ba9944d26b991cfe92991a12f19913e56e98d0b39298c30bb098a73ee4985348ae
  | 7, 33 => 0xa73369e3a72b3a68a721479da715035ca70aed3fa7070867a6bea662a6a2fb5ea699bdbfa672bf8ba63f4fafa6375980a5f1ecc4a5acc4d2a5695ebba5592595a5564be4a54213c6a511c71ca4f8a110a4f374cfa4d4300ea4c294cea4a63807a445b28da42ac53aa428e488a415ac90a3bebdf8a3ac4ce7a3a86329a3a3d1d9a3896d9ca3569a00a350c817a31cb54da317fe4ba2a0d34ba26ac316a267a41fa214873fa1ff3317a1607947a14ed0fca13deac6a118d2fea0eca533a07a6a93a072054ba06ff038a04acc1ea02c3f05a028cb9ca0230024a01eb416a017657da00de0059fbed9729fb1a18e9f8bf1c29f8844ec9f33b8a79f31eb719f1dec7a
  | 7, 34 => 0xae45eeb5ae111fefadf473f8addc392fadd35f78adcd7a96ada0ece6ad9e7681ad818e10ad690336ad4fc582ad39eb6dad1aed5facfdeca1acf6fa26acf4fbe3acd99b96acd5d560acb8c3fdac921dceac86f3eeac203c81ac08d977abf9e0bdaba7945fab7f6013aaaa4cddaa4ba25eaa00588ba9e96c6ba9c34916a9c2e99ca993f68aa9936612a9851227a96f6c7fa9536d8da90e0771a8ff9edba8e919c7a8e7bc38a89a1b07a890cc59a888922ba8866956a8707faba86f31f2a84a90f6a8278ba9a80feb7fa807e656a7ff4628a7ff01ada7cbc393a7b877d8a7ad4c0ba77550a7a7752a14a7741fd7a76cd643a75d1072a75add60a74520ada73712f8
  | 7, 35 => 0xb6e903efb6c4937ab657f013b63e6883b5df9bc7b53b688ab5216170b4b27f72b488f14ab4881007b476358cb4660b32b41f3c63b40f188ab3fa7eaeb3c0ecfcb3b8082ab3aebd22b3842a74b35f22cfb35e9826b33dffa7b313de72b299699db26a3914b2367835b2069b61b1f4b804b1e34f28b1b80fbab1838f47b176d427b1591675b104e717b0f8a7a1b0e12fb9b0dcbed4b0d38c3fb0ca1b50b08e6291b082b3d7b0772feeb04a1743b03f37aab0264eefb00c731fafedb434afdef203afd5efccafd2804aafd1c83bafc692dbafa392a4af957413af81c9c5af7f3856af7dea3faf359018af2bc6ccaedd696eaeacd1bbaea402e0ae732135ae49084e
  | 7, 36 => 0xbf75efa6bf52f044bf4ca0e7bf1361a9bef99761beeea0dbbebb2dbfbe9f0fa5be9b4843be07c7babdff4dc8bdf4d4f6bdad5056bd78731bbd411f91bd197d31bcf03cf9bca06b93bc8cd216bc885194bc4e049dbc1d1430bc1b174dbbfcd59abbf07120bbe6e79bbb806acdbb732667bb5675ffbb1266bebaff5e98bae78f97bacdc140baaf0255ba3f3860ba2fc850ba11faf3b9b21282b9a82248b9858bbbb985498cb9719e2ab9653685b96455b7b9645222b95247afb8db3bf4b8b8baf5b899e362b8997bc3b87a7005b8750d6ab867cf20b7f96484b7e69520b7d2bcfab7aa7e56b7a8f6efb79ae05fb798439ab791368db749d50ab73008afb6fad8c9
  | 7, 37 => 0xcaa3d448ca6a6ab8ca373dc7c9c45eccc9bf1062c97267cbc8ee6581c8d5c14ec87c4895c86aea85c8357a45c8250038c7e4a5b2c7bddc72c722d832c71fc81ac70f52bec6ca0f67c6303997c5f87b2fc57fd30dc57c39f0c55fe387c53eb494c532c1fdc524134fc4e571b1c492aefdc4828b8bc44c184fc44253a6c44213a5c43bc065c3f04a81c39e5d8fc3782a9ec35a978dc3291744c319e2a8c2f94b2ac2c42a54c2b65222c23b429cc16eae9ec169a7a0c12f7080c11b76cfc1168ad9c10adb92c0df4715c0c5fe62c0c3705dc08bbe84c08ae272c06e498dc04efcebc04179acc0178e5dbfecf887bfd6fe32bfcca165bfcb1aa4bfc580dcbfb0bb14
  | 7, 38 => 0xd64732f5d6062260d5e6dcbdd5e404bfd558a97bd55880b5d4fe5597d4f26931d4eb7512d4826e10d43def69d42939e3d41f9069d40a27d4d40806fed3c51035d3a2fce4d39a4900d37f1829d358ca24d2c7c583d2a80fa0d271ba71d248728ed24558f5d1967357d18042d5d10ba971d0f46623d0eb3043d0df1bf1d036f19ed00cfab9d00843b7cff4101ecfed907acfb6afd6cfb1c227cf69ee5ecf5db29bcf104267ceb198a2ce846d20ce7c3d8ece16f6e3cdefb0f9cdeda824cdc8ba32cda6a8eacd6d5593cd66305ecd43454dcd4016e2cd359d45ccffafb3cc3c097fcc231894cc1d501fcb957383cb84be7ecb7c3922cb3d58e6cb0c2dffcac05273
  | 7, 39 => 0xde8a8201de7c5035de53bb01de49630fde41b497de1a1845ddc1ad65dd580b4fdd2b9c24dd076004dcf66048dcb029fddc990143dc6b0dd0dc57c178dc47429bdc1cc0e6dc15be7adc054a56dc018a2adbd1db6bdbce27a9dbca283cdb8d1a85db61cf48db4ac3addb27b5cbdb23ff99dae1e332dade8b01dad3c4a1dabc3acddaa45531da803c01da6a175ada61dd2cda4f6143da2eb777da211020d971c8c6d96bf2c9d95bb36bd95b6233d94804e8d91af303d90e9b52d8df48fdd8d84504d8c624d8d8bf10e2d81614f4d7f17e9ad7d06e5cd7c3a15ed7c12904d7b69ff8d799948dd75e8d0fd6f1bbdfd6de9e40d6b13ff8d698d3ddd658d84bd64b0019
  | 7, 40 => 0xeacca4d1eac36ef1eab44034ea659074ea51b237e9f1eafae9a376e3e984f115e94bd022e8b61f5ee8989c70e8988455e843adcfe7e7ce24e7bf9d12e7baf5ffe7311744e7253829e6ed781be6d70c9be6527f1ce6066868e5fd94e7e5f3b30ee5f2c308e5d08d30e59d96b3e56e18dee533ba15e52b214ee5260c39e5232b4de504fe09e493496fe4844c2be458c67ce450e80ee437c9cfe40bfd58e3c6fa69e3b93d05e37b7f5ae3764d97e364a704e3412cc1e33cf692e32ad7e4e2405f3ae213e77ae1ed1bc9e1acba96e1aba4dae1938d46e0e1a275e0d36f7fe0a552e0e0750ed4e03bd2b0dfd0b776dfce52b2dfb1fe16dfa83d6ddf382235df1b03fd
  | 7, 41 => 0xfde6602efdb57673fd733225fc36b09cfbfc5270fb9c1d90fb10d8c8fac5c53bfab0dfb1faa3a2ccfa2bdd19f9e72d13f99367bcf8ec2452f8da05a4f833943df821a1bdf788e2e1f787d184f782419cf77e59d5f7717167f7712f20f75ba0adf6f4507cf6d5dab8f68e4a3df51fc91af48d5e3bf3a8a818f37209e4f2fcb59ff2f55546f1e868f8f1d06b38f1aec63cf136cbbdf0a4ef4bf08496b9f071128bf04f03a7f041e202efae6c75ef8bcdfbef2e9b0feec0b2b9eea09446ee459ecdee18b783ee12c54dedfe44b3edf00c4cedc3c90ced7b3b92ec72facaec4ae460ec20b13cec1d97a3ec01c0ebebdbf8d8eb94bda0eb706397eaf82623eae36aa4
  | 7, 42 => 0xffb86463ff7f6c7fff635442ff46578cff046419fee14d72fe971ab2fe581ce8fe48ee2bfe30dc64
  | 8, 0 => 0x14f312d414c25be71444561113ec0a33133606d912d88d1712a036a6128177ed126f593f122bc8a911f546a6117fcfcb116093e11101c9f510eee49c108a8de8106971dc106602d20f970d4b0f52f7e70eccb7400eb2ba8a0db6ae630db3a33c0d359d660d31a8270cf6d6570ce9f5680cda57470cd29d6b0cc838990c11c00d0c041eab0b8bbf6b0b203b970b15b62809c8d28f0970372308cb2a350801277907f0d02407a389060790ca2a07852a5a075d3abb07540f080626d89105c078cc05a02dba0544cdf604e56c620499b2c10451cc9a0426a5410402104d03e5727602f5fddb020fff7e019bcd0d0132a60a0122554d011dc737009cec3f002f4827
  | 8, 1 => 0x249d63ef248349f22472ac89240e55d523fc0e4423d4986c23937e852358f6eb22f2b39022b3913a2238b79e2205790021d460ea21b447422136416c20c3fe2c20bd10b4204508b51feb40ca1fbe639e1f96edc61f505e561eaec2be1da0f8bb1d43fbd41d42c60e1d22f2e51cc1ea541c91f0b51c8d2d2f1c02e4e51b54b30e1b36540e1acafc521ab4d5741a6beff41a507ec01a3039c419edd2a919b15e6819959b0d1983ef5b19728323196926bf19570811194eea6e194d07b41917953718bc18ae189246be1867ad1418097fbf1804d3f11803566017c0281517a485a01773f91517416487172371541703b38d16ff67ae169f5cd9159b56a6155b0707
  | 8, 2 => 0x40b9cff8408d4406400015073ff1a89f3f643da43f1911403ef2c9303eb72f933e22f7d83d9cd9ed3d88f5423d0bb5b13c5cd0913c05e1c63ba453603b9517d93b8c25f93b6b92a33a4a87f9386dc675380b1a5e37fc88ca37a1d1e4376a4f69375c328c3661bf2536209e1535e8537e35db239335a83339352b3a5934d1c21a33e83ed832db8bcc32c96d1e327c9e7a3263f9b8313507a630bf5dbd30b17a1b30a94148307f0a652ff1212a2ea7d59d2dbb214e2d2b64b72cf45da32cebb6082c33b3742b7a0cc62b5379482b384c952a9cb8fe2a339e292990644b293de185292c0d9727a4a9782781934225e008592563fe192547379b25029ba3250036df
  | 8, 3 => 0x559741d65516b86d54bb11625400b90d53fc1e2653d94335532b31af52d41b94526f455b52377d075164663951529dc45123e01950d632f750ba5f8b50a840dd5046c4425036a9804fed6a864f85907a4ed13bb34e31041e4def43ed4dcff4e94d476b1d4cfebf194be20cd84b43cfa04b36c4a04b0d46544a0c99e049dfd61949c137dd4937a4af490e14d747e5621747aec13b479295b94749554c46d95771465f78f8465969df45c57163455fb1d0452bb7f644efaef644ea4890449d41de448b584244333198440fed9243a4ce57438a0115434d744142ed440f42a809fe422b9d8a41cd32dd41a234a6419260b7417604ab4167ad0c40fd5c8940f62fdf
  | 8, 4 => 0x72675a3b71cfa26f70821968706ffaba705b213270519bba6f9675c96f653f376f321f156d97aec66ce0bd3b6cb455396c96dad26bee9c076be3cd786bbf6b7e6b58cb236af4746f6aeac5db6aae48df6a866f276a20792e6999900369904ec968f8c50e6874221a685bd80f67af13ba679e3ab8679b211f6722ad00664b1a33664a2e4d6608c413655e0be163ff7f476371691462a89ff7621b7fc561fe340661c5b215619f6a4560965ffb60364b425eec2d245d017f515c6c86d75b919bb95b7badac5ac80da45ab5abb15a6e05685a44828159bf3e1358845ced58652e3d5820063956a6587656713ef9567057c4563d6c9d5619d07f55e7a0d655b00d5b
  | 8, 5 => 0x948431fc9437159c94213f90913e368f90761323903af60b902d5b0c8f66a91b8e5c135a8d4f66ca8ca877188c5ba5cf8b3625d88911bc2488a3b6dc8899f1fd87a8462486bb2776868acfaf861b4d8585823cea857f3777855c7284836cb1a6831991368124f5e7811ec7de80d29a3980b1852280648528801c3ae37f82a65d7f2d59fd7ed5e67c7e2a903d7dd7bdf57b4367897af98ef17ae964887ac3e1087a7938dc7a51c30479ff8fe97937382478d7caf177cbd18277bcf310770282c076abcfae7673e45e7663a7c676518918763d4dee76374ac775b7bbb075a3370774e1c74f745985b3742c1b037414985b739f2b397391a15173793d24735a86ea
  | 8, 6 => 0xbf942fc8bb32f41dbaa031c9ba7a062eba322c81b9046fc8b800f691b749d50ab5611d4db476358cb3ef6d88b25ec8e9b0b62913afe37ca7af7aafbbaf359018ae9fb3e9ae5dd3faac584a90aa7319c3a9536d8da92e1f67a91c00b9a8dc75baa7de7870a77db8c7a643b4c5a5c5513da549f6c7a5312b42a52b97c7a4c9dd97a3dc3944a1a94993a0e18795a0bdc985a07a6a93a0643912a02c3f059f574e1a9f36c9de9df24a1a9dd97e959cf9c3bc9c6b500d9c4dfd449bea8a5f9b237b579a8d182a99d4553f999e3acc99661cd8991cda3d98fd6fd79839f57d97de4ccf97181da996292136960bbbd995b97c5095a70165959b5dd2956af0e494ffe11f
  | 8, 7 => 0xf75ba0adf6a010b9f5b49804f2dc4118f071128bef2e9b0feee28738eda087bdec01c0ebeb5bd121eb500845eab44034ea36d74ae95ac8b5e8a202a5e76e1fb8e7311744e7125d9fe6a45857e5f93c5de5685c65e5563db7e3412cc1e337d007de7c5035de139a83ddf5fcc6dbe0235adb4ac3addb2c04c2dabc3acdda8a437ad9e2caf7d8d84504d69e5019d48d31c6d43def69d4034cd6d2b37aa2d271ba71d20f18d0d0bc3a17d09be3c2cf54f589ce16f6e3cccd458fcb884e68ca965058ca93785dc87c4895c8357a45c74aa3c2c6dc9e7ac5547d17c43bc065c33bcbb0c242cba7c169a7a0c0edcc81c0a94172c09467eac08ae272bfeb7902bfb0bb14
  | 8, 8 => 0xfe971ab2fe09dc14fdf7bd66fb25dc2ff9d0f0dd
  | 9, 0 => 0xc0a94172a0e1879562a89ff744efaef6448b584217a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20a6090000000038410000000000800304c92000000009082b2144304c018264024600c132006300000000508200000008411820b19060000415092000000000003c60c1320c01828298860748310c130360a0a64180450c8304c022a8400c600c1321053006ca8264180304c4048c0c000001420400000000080019264100000c13208018262014606000000e1026402c609800000000001800000000020000000005
  | 1 => 0x21209101800c530480c008400c40000424c12030000006882000c141080c0003014400004141220300282641018010c420800008a182400000000610200000808828000034441400a2182400004310d20000000050828000604880c00a2a18400005050c2030021a861018000000000000828144000030406200001826210180016304800006081c400003140e2030020a071018000000000c00622184060045085203
  | 2 => 0x407101800c442480c000102440000404c12030029082900000c803880000a09884000042508203001280910180141430800000702440000320022000020a0910000105410800006281440600314c4203002286490180000144404008221a40600350122000022a609000010542480c0082024406000081220300000070800001642480c000000c20a005110920300290629000000000000800a2192406004500a200
  | 3 => 0xaa0710180002018800000011820a003210d20000000628810010903880c00a220240600421052000000007080800c141480c000000c208005310520500014091018000003841400001082080042402203001a8051000000a03880000a2982406003240e20000182091018010430480c000101440600310c120300228609018000031041c00a218240600304122000022a05101800c8304800000a01c400004140e200
  | 4 => 0x828828010941480c000000820a004140a2030022a03100000c103880c000b20a400003240a200002906090000109018800000302440000504c82000018284901800c43148000084024400004240620300004031018000a048800008a18a400001501220000182051018000042440c00a4182406004350c2000000405100000c900880c00648144060042002200001828610180105008800000b190400003040a200
  | 5 => 0x1886490180000130414006480c40000000c810200182849000001630480c006482440600424c42030019282900000c8018800000018820200411092030012a0910000000018404000010020800000121010020a62900000c403880c0084804400000500e203000008288080000210408008a10a40000000c4105001820310180000320400000000420a00304c92030020a031000000030441000628244060030505200
  | 6 => 0x28007100000c1430800008481440000424c8200002080110180000310410006482440000304c5200001880510180109304800008418240000320122000020a86900001080388000084a02406000000c1050020807100000c841480000a2982400002540e2000000c0710180148404800000301c400005210d2000022807100000c531080000070244060042412200000004208280000430404000002220a0042504203
  | 7 => 0x20205101800c500880c004a00c400004150120000208051018000a018800008a00c400004040620300000608818010431480c0064982406005000e20300202071018014941480000a221a40a00410c920300000608800010c320800000501c406005110d2030020a64900001454208000064192406003101220300292861018010403880c0084814406000000e10300000828800014d414800008400c40600000c8104
  | 8 => 0x82201000000000840c000a024406000000a1000021242901800004244000000202206000010d103000000508180000310400000008220600000411000000003080000c901880c000101c40000414c8200000aa091018000602880c00821824000021484200002080110000115038800006418a40000505052000020209101800c503880000a0988406004250820000188071028010931480c0062824400004250c203
  | 9 => 0x182601000010c01880c008a01c40600424c92030000084081800c112480000400144060000085100001aa011018001503880000829884000000002101001800510180055400800000018a20000000021000000001081000000284040024804400000001210000000820800000043040c000021a200000500a20300000648800010d02880c000002420600000c910300218071000000001840c008298040000000c5103
  | 10 => 0x248818010800880c0040824406001000e2000019264101800c5018800006a0044000020012203002028010180105204800008288240000320062030021803100000c14348000060024406000010410300190071018010d04880c002081c40600000c4103001aa0110000114008800008001c4060043402200000008408000000404400002a814406000004910000000640818000020440c008a982406002040a203
  | 11 => 0x1aa051018008100880c000010220000304c520300182601018008504880c0060804400005050920300208051000000041440c0064024406001500e200000820910180041038800004281440600000811010002a05101800004304000064014406001040a203002808290000104018800004a004406004000a203000004288180000434414000010820000305082030020280100000d402880c006001c400002140e203
  | 12 => 0xc010000000200800000030040c0000200200004340a20000202011018010920080c006099040600531092030018220901800c140080c0040900406002540e203001900110180041028800006a02440600000c01010018a011000010c00880000a4982400004340e2000018201101800c120480c00609004060000108101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0xd00432180b8582a1409848221007838080d0602c14090401c0c000280c0803010040200
  | 5, 1 => 0x14
  | 6, 0 => 0xb85a1b0104c262c158a85214000a04e2612890261d1188844211004c3e1e0e808381b
  | 6, 1 => 0xf4503c0082012081d87426271d0e400381109c6e081b0d46833190c44430110005e00
  | 6, 2 => 0x18808844c0e9182817259289248239188a44190c488132184c84080b84c0241200fc043e
  | 6, 3 => 0x1508826160f0040c082c88884580b95cac02198888a221a8bcaa5429948a2082813c9c4d
  | 6, 4 => 0x110a8ca4f09894c8010d98c84621a86c5a6115180be420b0a844532f174665c2d918b408
  | 6, 5 => 0x41cc103d211c8e20015174e02218800de422e1b8521b0b8c43a6d361acd4693419c9e66
  | 6, 6 => 0x179f48a42009f050083d84cf6703c0205e7a2f9e42c783b8a8687604088ea370b8045e74
  | 6, 7 => 0x10010e423c888008622908f022150c4268522a1106823782010641a0000081401fc547e
  | 6, 8 => 0x2d21c9e251399126004910854910384d201d47808447347234108c09825168a2d8111288
  | 6, 9 => 0x211440208002703a4f378b1366e4985d34970b804081b00a0cd6134ca6054974b0012a94
  | 6, 10 => 0x84ce0a613295007b22008542f5219c3a3c518bd181d5128410a00027d3c174e8080228
  | 6, 11 => 0x56aac3a9d341dd58423c158b6ab40058f6310404cf613132a82c773d948a4a9540014e45
  | 6, 12 => 0x3391566423dac9620822874ce2a1108852130e818367a200cc04095822550af57264547a
  | 6, 13 => 0x2101004671880800344997454ac5b99540335b1f86642038756a722105cc80104ad0bcb1
  | 6, 14 => 0x5e0097c13010dd7abc1aaed2e1d17920beba140bc783218a4000025c88800695c1800442
  | 6, 15 => 0x46800ac0200a94463134a0854c509a5c88c43915500c32807184c1212e1809a5f8205e1f
  | 6, 16 => 0x19b245417002a8b0c85984c36c72d96d28b000304c8085086ca8b21c0a0265d213184e00
  | 6, 17 => 0x31ad43ab616b359800000a03ccb0b86d2e1333a38aaae1111026310e874c4ca35a213422
  | 6, 18 => 0x130a8661619a5c04d1653416257321112eb40f06c72cf45915400104074362f2f3383c02
  | 6, 19 => 0x1110926756b3558cd42d9d43ebc699a8589e048008ad20130c2c133d230842200074be97
  | 6, 20 => 0x6d32cce576cb6120430035c2667002ad648c321145a75511886622000bc002f211dd4a2a
  | 6, 21 => 0xeb7054673d0a19434550087ea564b6d4a8c1126862532304c54000981956420eab91a42
  | 6, 22 => 0x309c28b7031962826f0a454026f8bcceab11324eade6e820549a0d85c547d009080080
  | 6, 23 => 0x4a0c5c06e0104dc80120a38543304270bc31099a8ce5b15875c6006a308c88911109c499
  | 6, 24 => 0x2da8132b10084d2ad704ad5ce8058874ee435605c78e60e84c78c6041a83ae55f0203c94
  | 6, 25 => 0x750215c1f098a9cc3f04305d242041d5d01b1988974132125cee33210a84c1d17b24fe97
  | 6, 26 => 0x3e87586f17810810847799026974e811dc005f0bc443409954d2ed1ebb0862f463ac262a
  | 6, 27 => 0x17a5d560104020f46672109280121004542a150bda0b51508802133394c002a18914ce77
  | 6, 28 => 0x7990960d5003d800c552b99be0017a2470170104dea04098a804007a208dc13133cc84f2
  | 6, 29 => 0x170085455340bc0013528c5d0b14d07426446825c54f7118885eb00dac51a1d3d8016242
  | 6, 30 => 0x3b80026a7189e83a333db29f408578a8661b1514c267b7c9f46ab259295f0004f880cea0
  | 6, 31 => 0x6b889923300331ce2a2497526000404d3208042c984007601084fb62918f48e153187e97
  | 6, 32 => 0x21114102a22020fa06040c410016bbed4a017f0cc001b131dd4a777e86c8c4509bf16a4f
  | 6, 33 => 0xd9c4262c3b19d3495199ec047d0016d341d19b092e33322c8001d003684ca50e95c9400
  | 6, 34 => 0x19bfc00a719ac904a78082002a20b2c036000e8896a43802acf4893885c66ff099640260
  | 6, 35 => 0x2c04d64080e888c22a040992a9774155928b15948022f529241045360a800a217a94ef02
  | 6, 36 => 0x8280026a63004c667f009cc621c61411c00001380ee3319ba1400117c0c842a4c90c3a13
  | 6, 37 => 0x528201046000d4029d19a5c5e391987402c1582c854870d8188442528bcce333d8bcaa54
  | 6, 38 => 0x483b00308459dd002f458cc6a660002204000981a0e22151de0c56610000000528755601
  | 6, 39 => 0x4ee332d88800330420866130b8c4009d1782160080004da0773a80044b50304d466b
  | 6, 40 => 0x17b30003304001402a4f022140000001605f58000881b4a9d4eed06306c10e6498214b09
  | 6, 41 => 0x3b820b6aa35a68100800295126b8586c0c1b00255661b0000410a53e804ce082d86d2013
  | 6, 42 => 0x69165d614198ce1ced868201022000000002862c94a33000203aa5000d4662f04004a6c6
  | 6, 43 => 0x4d80037102a86db41b04005f6a50400410012143ceeac59000021b0400466b50002156b5
  | 6, 44 => 0x1b3bc48001b558cd64003b8006a2f582ad4a070d9de222f00820ee8c009dcee29
  | 7, 0 => 0x8d21e2e228c91e3111528022f162cc5426588a002262a2391d584750004846e11020fc08
  | 7, 1 => 0xa84488000a9100000165611d593dc851851470010a143bc840121020522a1644c451b
  | 7, 2 => 0x90802411f348003a131a00084018f479c81300009c609719ecfa6400a2a2e42112000517
  | 7, 3 => 0x5300410ac212c8451a928008e169205e46770d91c8ec221000e6080411c2c699100036d0
  | 7, 4 => 0x86d1401198041002008045413000a86328448745516779124e08930bc0124009dc128a
  | 7, 5 => 0x594b4012c95aacee428d0a0005149908104889b0c3b2a4704c02000085c45132404e522b
  | 7, 6 => 0x71c1804e300889c6259102467290e805ef2597804000194cb9c6023d44d4a0004020052b
  | 7, 7 => 0x5a90827339500137321538c8a4515495c7311539044420e80002452139055305abddee80
  | 7, 8 => 0x2922a60f77b954842f00480aa01214a4e4227780000e39a86e49343b80436e40b45e649b
  | 7, 9 => 0x2c0001600159181d0411e2ec20400a313745cb26c004510a4a2a52a2c00b27e0d18d2b
  | 7, 10 => 0x27b24002f1138e613101088022a0f4bd32000004c00018ba655a1d0e87445131e2c4847b
  | 7, 11 => 0x22cc2272a9d488002a18c4c3a6b924785e01214e56402004e222427244c0001328a9df14
  | 7, 12 => 0x3719c02ef8a22858080f4f4453c96109c53b34b2c0457214b0000015088f62a111604442
  | 7, 13 => 0x2e8a9ee338d3ac03409800002010d800011c09b154a019faadc62a58005de00210b27ce3
  | 7, 14 => 0x1138e602252ca9c67519c94d2007bc787eef30088542a530a96400098a94c35044e28222
  | 7, 15 => 0x212c0454330811de2a1351238004c990051c8f3905e01a1c703aa501508371709c5c2613
  | 7, 16 => 0x21084a001100000228e0042ee38bbb4034877c9404420049462220451dc94698aee8b43
  | 7, 17 => 0x4d28527a0e8a836cf11005de420e8a8f400001dc551a22888902e00bdcfc2233922931e
  | 7, 18 => 0x3dd0a2e8d013ddc92a00024464800804014e1538dbc0815001174d3bc4e98c223a94374b
  | 7, 19 => 0x4d00400b05280227132388900001519004a1003bc00080080234ef3dd0c1033152d48931
  | 7, 20 => 0x1987444000ecc4628c15002a0425abbc671e7b84c271c010061c5752a88271f150769e42
  | 7, 21 => 0x27a08260846801f242928a82e2a9d8008a757bd452026043bd20008980144427ba28102a
  | 7, 22 => 0x1544ea6b2008205e088f11c104214074026b01494087217a94a4e3451962e8932d48008a
  | 7, 23 => 0x9d8891556558a8000841075ee080085e760819cca5955aa2ad64000f02002e4210aa4b13
  | 7, 24 => 0xe82002220baae58a5ac876b0b0590bc02e30985801571538caa2f94804106b8c1095682
  | 7, 25 => 0x4cc46b61d00804000800bdeb40000088e4472d8001033210b4c22f2dcb1ee2a210ce2c47
  | 7, 26 => 0xea543b5e71d740201010beb8f75945e8722799f628e37b9083b31981ca2c137b91dc917
  | 7, 27 => 0x6271600580262200074024892c586661afbbc005700c951800582c1da7b0ea543a2a
  | 7, 28 => 0x5aa80000100c703f4c9802000018e22454020006dc73f558041008000c4032537495ee13
  | 7, 29 => 0x88845188e2d6329517b08100000a3e4e42199f444f89100184e3b088802003f00000a6
  | 7, 30 => 0xd8d742f00cc0e64704075c82a443ddde7298006c40100bea4b2c11088000087229c816
  | 7, 31 => 0x1559cee47725988f27110003a01110aa592c18d941164718040208004ed4a00228080000
  | 7, 32 => 0x80026168b82010fa2380402ef04464024296088021d154786e3309800001d52800c130
  | 7, 33 => 0x1a86cae08960a83ab0b50d454a7042c8102ab4c69148a00005c808b44c0441d141eaaf25
  | 7, 34 => 0x560c42717013bc031323800000021471381d18820456cb5ac8104289820029a7b8003a00
  | 7, 35 => 0x295b4008b09d0d61460000400a50444426000f3bc001b008000201960080119198040033
  | 7, 36 => 0x210748e2a199088eef150aa4a8200b90f6e37795a0200480108d5f040004408154707f27
  | 7, 37 => 0x2111ddf6e0e91c4c1d8b164011c361596059929602c088f0003a8900801ee2a0438c0077
  | 7, 38 => 0x8c001560000088007200cb114007180626b2228098cf7b78cddf2c0116c0315000a9de8a
  | 7, 39 => 0x4001932b9111c44955aa5e24147bc7c02420039c0022718742c017bc4c0277001dcea2a
  | 7, 40 => 0xdc420022a482a9d8aa2660010006600389142c001288a60610080a2ef700098bae3
  | 7, 41 => 0x45e0077802861b470040357964714022150062613150b914ab3f38ee01d000011801
  | 7, 42 => 0x510a854171138c5422718043ae35280002e31107638f70150d587a0488885427fc5c8467
  | 7, 43 => 0x102002000b80454002b800549b00800108a4dbe83aa6b70048408b880634010dd0ca601
  | 7, 44 => 0x15390026469a30542a00a30021e5e1cc84a6888be8c0177a34008a6588a602693800002f
  | 7, 45 => 0xddce231722ac2582a71806e5138b88854b000a8c441d04000eecd1fc7120013bc9c10f7
  | 7, 46 => 0xcdc8e4040068e0009c5156470047ae8470e8a963134d8028c3895002220172004ee1d
  | 7, 47 => 0x45946b4358008108a98229c800040048f13899853713150bc02ab1add4d61d040224a00
  | 7, 48 => 0x100084130000640f221075ca1d00802453018876ef760f0222657004d00013778006a42
  | 7, 49 => 0x1109628082c89664005a8780047152283a2a661dc362a043bc002217909c7579628a2ee3
  | 7, 50 => 0x78114bbca26576e040740200510a88413004fc0255115e1ee00000be3c00720208ef7
  | 7, 51 => 0x8e0003ae38380a4a2f9584dde220447d3313960c585170431a5475012ac442a8b021ee8a
  | 7, 52 => 0x9f8ceb601199098c0100a388e1b00de8112011296ce094525c3a0115325df22988040202
  | 7, 53 => 0xebe9c89b7688af6ef77c80cee443804551c00b8ec6e40407445308e0740001113f85576
  | 7, 54 => 0x55808688c1300544450084cca0100888eec201288008a041085490928040008001081022
  | 7, 55 => 0x888042e0096002772c09b8c67160046660165587402e3004945a61041dc3a2d0018426e3
  | 7, 56 => 0xbec54443f9887596ba4502002ef042aefb2c00874f601be002a10e008c6602a238200022
  | 7, 57 => 0xe9de276e040a866ab008040000590205e7ebf0046b7b1151964003b9083a08238002717
  | 7, 58 => 0x3b91c8e4f440a854ef00b90c0080e8014c34bfc823c005a8043601528008f1e8f0022600
  | 7, 59 => 0x89d2cf7320004c2734bb60402003b822caed09a08032ca30964a2a7bc703a2ac0022394c
  | 7, 60 => 0x558880325002c1648a0d80119674400410450047000082dd6e60082adb800a023876dc1b
  | 7, 61 => 0x91402537b986ecf75861306f74a820002a0080403344c82008229d800002872609de1d
  | 7, 62 => 0x14ac7e003b820542a62cfe580800a94a40100229400000000021bc284d84ab778011d17
  | 7, 63 => 0xa800083bb90cec90dc5c101b778203c7700000acb204005de22040766042c32280201
  | 7, 64 => 0x9dc945477c40b800028be1e2c4571c9c100004000102d309085401173bc1270008206b25
  | 7, 65 => 0x96004c07b229d4117d5900001250e915605d0dcd14a22722c00200b287410080d9080001
  | 7, 66 => 0x3b8048b1a89ca964013f000ee359006c02013a80000ef9784c26de0086c62b1000cdc934
  | 7, 67 => 0x245196129002c810b2000041087443603a43046294a01046264e010007400330091c0000
  | 7, 68 => 0x4000000023965048a198a8c9441106c3a1d2288a9833042ac02f777ac03a00008018c8d
  | 7, 69 => 0x3b80454010e85c031f2122a4a000086c0017000a1c6ab042c99600178a99201044685e1b
  | 7, 70 => 0xd80100010018402080000598a700806611c4a9ec26003b804004552c4d4a2f00c4c0447
  | 7, 71 => 0x488269b11089858c00875c601152ac26a01346044770062c101b238cc3a6b110045e55
  | 7, 72 => 0xbbc66b2004888b13000000000010016401c71cc132c22c900013040bc1001008ab1a13
  | 7, 73 => 0x982caec0100ad5ee1d6164b228a048200034960040200888032117001dc5ee3b328b1e00
  | 7, 74 => 0xa1c10ab0ecc884331988afa7700805643500ac0119300804016717800000889a296a00
  | 7, 75 => 0xe801de1b5a802965900000021d89a66311c1280410b00000564085282000002a8d03aca
  | 7, 76 => 0xa8438660104000024200200ee009800638e4005ba3f1c9f91c5e0055804025c04118ef27
  | 7, 77 => 0xca26d60a5000bd560115001c6005588960015902000a58d2ae4b13591c084080b021c601
  | 7, 78 => 0x8d06c00a50082010010002260008b23008ef590200008558205a6100ac80001a10bc668a
  | 7, 79 => 0x88800c9000cc111ca60000200043bd26e400c4412b2000bd56086600410a63b8740200
  | 7, 80 => 0x40203600480041013000a800080000400010054068821a8000233990040008559dd6001
  | 7, 81 => 0xf000542a00804440800d2c0200008bc5e08001dd4a25008fc10010019626b22d9c18433
  | 7, 82 => 0x10001033582c0100017cb2ce008e38c031e52800020017ac22f27962c0441b008001002
  | 7, 83 => 0x5582000a200000ee00008203a000080466082a8b40201308043a010d800ee015a9d4ee00
  | 7, 84 => 0x800ac066b200001c600
  | 8, 0 => 0xcb44e357600908022a9210a89250e91c540100006862a11088451800c54459500088002a
  | 8, 1 => 0xc8a440194802cf30b70003a221508a8d46451088e001510a38e4720a884e30e8080001
  | 8, 2 => 0x8a854081500455308c088540100002611815006273b00c4e2a2200cc43b7dcbdf4541d
  | 8, 3 => 0x9909deefcb8743a2a0090a582a9665b2c2221004011609c52272471bbe4931150062f98
  | 8, 4 => 0x93c7a54221545c4422110a9c9464510854008a8022725008072a08ca9082622960880008
  | 8, 5 => 0x938888f2c008005514153dc84e3008004400150a8002a150a80330210aa272b928044401
  | 8, 6 => 0x150000022110032a009d888001d960a80144150000222000051517778a80022008a80167
  | 8, 7 => 0x883b982107688ef00088022200002616e150026201008044447cc0025202154945422
  | 8, 8 => 0x88a4513040a844080010a3c01110a8853b778a8020000801c72071d9c0201110a8012b
  | 8, 9 => 0x90a616eb70032f2bcb91e8c0111000002a8b45a28008a0043a2a008aa2a08150043a01
  | 8, 10 => 0x806592c778000201150a8448a00889de42155da3d2a71889c7300ec4c02012384dc800
  | 8, 11 => 0x806262221004551a95e5e8c1d23c5a291a0ec805422cac780222003dc100100bbc8527
  | 8, 12 => 0x11004540000801de02cc4b00000904a43b310e8883a00110045442948005400150066000
  | 8, 13 => 0x11020117600802322a00b8dde2211004011304000002223cc2dc01150748e00ca8000376
  | 8, 14 => 0x23bbe582a71804012504488001d9844f2e000000003168a518020011005c62a150040200
  | 8, 15 => 0x8000001004700208110032e2a008003a1d0045a2801008000000110232a00008a80001
  | 8, 16 => 0x8000201
  | 9, 0 => 0x542a150a85422
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 8 s ws hint
  | 4 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 6 => checkCutEntry dom_51 roots_51 5 s ws hint
  | 7 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 8 => checkCutEntry dom_59 roots_59 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 48 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_48 : ∀ i, 48 ≤ i → i < 59 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 59 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_2000 : ∀ i, 2000 ≤ i → i < 2009 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 2000 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 2009 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split (range_split z6_112 z6_128) (range_split z6_144 z6_160)) (range_split (range_split z6_176 z6_192) (range_split z6_208 z6_224)))) (range_split (range_split (range_split (range_split z6_240 z6_256) (range_split z6_272 z6_288)) (range_split (range_split z6_304 z6_320) (range_split z6_336 z6_352))) (range_split (range_split (range_split z6_368 z6_384) (range_split z6_400 z6_416)) (range_split (range_split z6_432 z6_448) (range_split z6_464 z6_480))))) (range_split (range_split (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 z6_544)) (range_split (range_split z6_560 z6_576) (range_split z6_592 z6_608))) (range_split (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)) (range_split (range_split z6_688 z6_704) (range_split z6_720 z6_736)))) (range_split (range_split (range_split (range_split z6_752 z6_768) (range_split z6_784 z6_800)) (range_split (range_split z6_816 z6_832) (range_split z6_848 z6_864))) (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 z6_992)))))) (range_split (range_split (range_split (range_split (range_split z6_1008 (range_split z6_1024 z6_1040)) (range_split (range_split z6_1056 z6_1072) (range_split z6_1088 z6_1104))) (range_split (range_split (range_split z6_1120 z6_1136) (range_split z6_1152 z6_1168)) (range_split (range_split z6_1184 z6_1200) (range_split z6_1216 z6_1232)))) (range_split (range_split (range_split (range_split z6_1248 z6_1264) (range_split z6_1280 z6_1296)) (range_split (range_split z6_1312 z6_1328) (range_split z6_1344 z6_1360))) (range_split (range_split (range_split z6_1376 z6_1392) (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488))))) (range_split (range_split (range_split (range_split (range_split z6_1504 z6_1520) (range_split z6_1536 z6_1552)) (range_split (range_split z6_1568 z6_1584) (range_split z6_1600 z6_1616))) (range_split (range_split (range_split z6_1632 z6_1648) (range_split z6_1664 z6_1680)) (range_split (range_split z6_1696 z6_1712) (range_split z6_1728 z6_1744)))) (range_split (range_split (range_split (range_split z6_1760 z6_1776) (range_split z6_1792 z6_1808)) (range_split (range_split z6_1824 z6_1840) (range_split z6_1856 z6_1872))) (range_split (range_split (range_split z6_1888 z6_1904) (range_split z6_1920 z6_1936)) (range_split (range_split z6_1952 z6_1968) (range_split z6_1984 z6_2000)))))))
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
private theorem z7_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1840 : ∀ i, 1840 ≤ i → i < 1856 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1840 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1856 : ∀ i, 1856 ≤ i → i < 1872 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1856 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1872 : ∀ i, 1872 ≤ i → i < 1888 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1872 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1888 : ∀ i, 1888 ≤ i → i < 1904 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1888 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1904 : ∀ i, 1904 ≤ i → i < 1920 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1904 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1920 : ∀ i, 1920 ≤ i → i < 1936 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1920 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1936 : ∀ i, 1936 ≤ i → i < 1952 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1936 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1952 : ∀ i, 1952 ≤ i → i < 1968 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1952 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1968 : ∀ i, 1968 ≤ i → i < 1984 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1968 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_1984 : ∀ i, 1984 ≤ i → i < 2000 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 1984 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2000 : ∀ i, 2000 ≤ i → i < 2016 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2000 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2016 : ∀ i, 2016 ≤ i → i < 2032 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2016 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2048 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2032 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2048 : ∀ i, 2048 ≤ i → i < 2064 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2048 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2064 : ∀ i, 2064 ≤ i → i < 2080 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2064 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2080 : ∀ i, 2080 ≤ i → i < 2096 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2080 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2096 : ∀ i, 2096 ≤ i → i < 2112 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2096 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2112 : ∀ i, 2112 ≤ i → i < 2128 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2128 : ∀ i, 2128 ≤ i → i < 2144 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2144 : ∀ i, 2144 ≤ i → i < 2160 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2160 : ∀ i, 2160 ≤ i → i < 2176 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2176 : ∀ i, 2176 ≤ i → i < 2192 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2192 : ∀ i, 2192 ≤ i → i < 2208 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2208 : ∀ i, 2208 ≤ i → i < 2224 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2224 : ∀ i, 2224 ≤ i → i < 2240 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2240 : ∀ i, 2240 ≤ i → i < 2256 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2256 : ∀ i, 2256 ≤ i → i < 2272 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2272 : ∀ i, 2272 ≤ i → i < 2288 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2272 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2288 : ∀ i, 2288 ≤ i → i < 2304 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2288 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2304 : ∀ i, 2304 ≤ i → i < 2320 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2304 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2320 : ∀ i, 2320 ≤ i → i < 2336 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2336 : ∀ i, 2336 ≤ i → i < 2352 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2336 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2352 : ∀ i, 2352 ≤ i → i < 2368 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2352 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2368 : ∀ i, 2368 ≤ i → i < 2384 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2368 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2384 : ∀ i, 2384 ≤ i → i < 2400 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2400 : ∀ i, 2400 ≤ i → i < 2416 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2400 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2416 : ∀ i, 2416 ≤ i → i < 2432 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2416 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2432 : ∀ i, 2432 ≤ i → i < 2448 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2432 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2448 : ∀ i, 2448 ≤ i → i < 2464 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2469 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 2464 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2469 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592)))))) (range_split (range_split (range_split (range_split (range_split z7_608 z7_624) (range_split z7_640 z7_656)) (range_split (range_split z7_672 z7_688) (range_split z7_704 (range_split z7_720 z7_736)))) (range_split (range_split (range_split z7_752 z7_768) (range_split z7_784 (range_split z7_800 z7_816))) (range_split (range_split z7_832 z7_848) (range_split z7_864 (range_split z7_880 z7_896))))) (range_split (range_split (range_split (range_split z7_912 z7_928) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 z7_1008) (range_split z7_1024 (range_split z7_1040 z7_1056)))) (range_split (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136))) (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 (range_split z7_1200 z7_1216))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1232 z7_1248) (range_split z7_1264 z7_1280)) (range_split (range_split z7_1296 z7_1312) (range_split z7_1328 (range_split z7_1344 z7_1360)))) (range_split (range_split (range_split z7_1376 z7_1392) (range_split z7_1408 (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 (range_split z7_1584 z7_1600))) (range_split (range_split z7_1616 z7_1632) (range_split z7_1648 (range_split z7_1664 z7_1680)))) (range_split (range_split (range_split z7_1696 z7_1712) (range_split z7_1728 (range_split z7_1744 z7_1760))) (range_split (range_split z7_1776 z7_1792) (range_split z7_1808 (range_split z7_1824 z7_1840)))))) (range_split (range_split (range_split (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904)) (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 (range_split z7_1968 z7_1984)))) (range_split (range_split (range_split z7_2000 z7_2016) (range_split z7_2032 (range_split z7_2048 z7_2064))) (range_split (range_split z7_2080 z7_2096) (range_split z7_2112 (range_split z7_2128 z7_2144))))) (range_split (range_split (range_split (range_split z7_2160 z7_2176) (range_split z7_2192 (range_split z7_2208 z7_2224))) (range_split (range_split z7_2240 z7_2256) (range_split z7_2272 (range_split z7_2288 z7_2304)))) (range_split (range_split (range_split z7_2320 z7_2336) (range_split z7_2352 (range_split z7_2368 z7_2384))) (range_split (range_split z7_2400 z7_2416) (range_split z7_2432 (range_split z7_2448 z7_2464))))))))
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
private theorem z8_512 : ∀ i, 512 ≤ i → i < 513 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 1 512 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 513 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 29 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 29 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (14542871186082314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [3, 1]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [10, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130123__k11_aux

theorem PEqualNP.Outside.V_meta_130123__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14542871186082314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14542871186082314 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130123__k11_aux.upper, PEqualNP.Outside.V_meta_130123__k11_aux.lower⟩
