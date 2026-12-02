import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129143__k11_aux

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
def goal_7 : Nat := 0x4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e4e
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0x4e004e004e004e004e004e004e004e004e004e004e004e004e004e004e004e
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x44ee00ee44ee00ee44ee00ee44ee00ee44ee00ee44ee00ee44ee00ee44ee00ee
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0x500a000a500a000a500a000a500a000a500a000a500a000a500a000a500a000a
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_30 : Nat := 0x55555555
def goal_30 : Nat := 0xfccc00ccfccc00ccfccc00ccfccc00ccfccc00ccfccc00ccfccc00ccfccc00cc
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xa0a0a0a4e4e4e4e0a0a0a0a4e4e4e4e0a0a0a0a4e4e4e4e0a0a0a0a4e4e4e4e
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xaa00aa00ee00ee00aa00aa00ee00ee00aa00aa00ee00ee00aa00aa00ee00ee
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a5a5a0a0a0a0a0a0a
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfcfc0000ccccccccfcfc0000ccccccccfcfc0000ccccccccfcfc0000cccccccc
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x544e004e544e004e544e004e544e004e544e004e544e004e544e004e544e004e
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xa000a004e004e000a000a004e004e000a000a004e004e000a000a004e004e
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x5e5e0a0a4e4e4e4e5e5e0a0a4e4e4e4e5e5e0a0a4e4e4e4e5e5e0a0a4e4e4e4e
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x44ee00aa44ee00ee44ee00aa44ee00ee44ee00aa44ee00ee44ee00aa44ee00ee
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x505a000a500a000a505a000a500a000a505a000a500a000a505a000a500a000a
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xfcfc0000fccc00ccfcfc0000fccc00ccfcfc0000fccc00ccfcfc0000fccc00cc
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x545e000a544e004e545e000a544e004e545e000a544e004e545e000a544e004e
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (5, 1), (7, 3), (4, 6), (7, 6)]
def r1sG : List Nat := [0, 0, 5, 7, 4, 7]
def r2sG : List Nat := [1, 2, 1, 3, 6, 6]
def mpG : Nat := 0x3f
def pool6G : List Nat := [7726763671809]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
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

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_7

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (9, 1), (10, 2), (11, 3), (10, 26), (16, 17), (16, 18), (25, 17), (27, 19), (24, 26), (27, 26)]
def r1sG : List Nat := [0, 0, 9, 10, 11, 10, 16, 16, 25, 27, 24, 27]
def r2sG : List Nat := [1, 2, 1, 2, 3, 26, 17, 18, 17, 19, 26, 26]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 4 => 9
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfe59022bb685cbe29d277db16a5fbd6e3aa712f839a0613537e5d8f92668f2b22543baa6
  | 5, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0fc0c0000e0e0e0ea0a0a0af0f0000f000f00c0c0c0c5050505
  | 0, 1 => 0x3030303f00000000f000ff0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x324b42a14432144314948214421474216443254432104
  | 5, 0, 0 => 0x32144
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3fa00b3cb14fc0f3ca384eb
  | 0, 1 => 0x5c7f000c3fd4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fea0fff355fe0c20ebacaa
  | 0, 1 => 0x145c203dfff5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 9 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 0 = true)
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

namespace S_29
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (9, 1), (12, 28), (16, 17), (21, 17), (25, 17), (20, 28), (24, 28), (29, 28)]
def r1sG : List Nat := [0, 5, 9, 12, 16, 21, 25, 20, 24, 29]
def r2sG : List Nat := [1, 1, 1, 28, 17, 17, 17, 28, 28, 28]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [32010877862145]
def xsM : List Nat := roots_29.map (· &&& dom_29)
def goalM : Nat := goal_29 &&& dom_29
def NN : Nat → Nat
  | 3 => 12
  | 4 => 40
  | 5 => 17
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x95a55b7190bec1788a16ac4164ff857f5d3d0cb44271e2ba391861ec3551b1872fecbc7c2f13174a2d0592320194c0af
  | 4, 0 => 0xec73bb34e8a74740e46efbb6e1838997de9ba60ed7564fbbd311265ac2f84294bb09ecb0b47ed7fda89ed4e6a4e6fa879b89ef888793e3e88658056682d36d7a71f9f83f719e7b0b7184a9af62cb867d57a08a915457fcd251f455c34ea4f45b4658d5063a46e734391861ec3695999331fac7df2e44354e2d9855e72689c0c61fed7986159ce3aa0e0c818a0d9aee750a3445e404c52175019a55a400f60b6e
  | 5, 0 => 0xdf04d5e2d7564fbb9d29867a95e373678c6034cc865805667f3a6b5974bc402671f9f83f68219fae64e0fdab57a08a914ea4f45b43d60cad369599932e4aa4b60a23838c
  | 6, 0 => 0x86580566
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000000330033000c0c4c4f3002200c0c080833000000c8c0c8c22222222
  | 0, 1 => 0x444444462223322c80088030303030c0c000c003300330c0c0c0f3303330
  | 0, 2 => 0xc0c00003333202000cccccc0003300444400033222222880088033000300
  | 0, 3 => 0xcc88cc8b3330033cc80cc8333300000000cccf3332222888800020202020
  | 0, 4 => 0xccccc0c300030008888cccf3300000000044470203020cccc0c0f3220000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x48c44d030031833cc630e334c00cb00a318300c4009320700c6005310300c20403
  | 4, 0, 0 => 0x7060c0468600940060c0318c5c046860c04486300470c3ca4182009418025b4686319419701842065c04586300418c015418c014418c0134
  | 4, 0, 1 => 0x706880408c00a418c3db470024a4846009418c5cf470630048063004686300418c0c0471f3114786300418c01b471d300418c3d347060094
  | 4, 0, 2 => 0x9c65c04708980418c1c0418c9404906300470630f418c023468630f4
  | 5, 0, 0 => 0x1c18c3d1c18c980570818c015c18c00f501c18c011a70630059dc18c01406863004706300295c18c01b50063006d007060094706317014018c5c04706300455c7c63005
  | 5, 0, 1 => 0x1c18c0195
  | 6, 0, 0 => 0x7063004
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 30 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8034c57744a8b40bba66
  | 0, 1 => 0x6666e912aaa88b3557ee
  | 0, 2 => 0xa83f22fc0c6436691344
  | 0, 3 => 0xdbbf3dbbf003ff698222
  | 0, 4 => 0xfea089bfe00262afd760
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe23881df88e2388e2077
  | 0, 1 => 0xe2077e2388e20771df88
  | 0, 2 => 0xe23f81dc00e23ff00388
  | 0, 3 => 0xfffffe23f801fff1c000
  | 0, 4 => 0xfe3881df8800388ffff8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 40 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 40 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 40 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 40 then wireAt i else 0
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 12 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 12 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
  scr dom_29 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_29 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_29 roots_29 goal_29 7 := by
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

theorem low_29 : Lower dom_29 roots_29 goal_29 7 := S_29.noCircuit

namespace S_30
def pairsG : List (Nat × Nat) := [(0, 2), (10, 2), (4, 6), (14, 6), (10, 26), (12, 28), (14, 30), (16, 18), (20, 22), (20, 28), (24, 26), (24, 28)]
def r1sG : List Nat := [0, 10, 4, 14, 10, 12, 14, 16, 20, 20, 24, 24]
def r2sG : List Nat := [2, 2, 6, 6, 26, 28, 30, 18, 22, 28, 26, 28]
def mpG : Nat := 0xfff
def pool6G : List Nat := [15453527343618]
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
  | 0, 0 => 0xf80c7a36c05a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0e70b6c5df
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (5, 1), (34, 2), (7, 3), (4, 6), (7, 6), (38, 6), (32, 33), (37, 33), (34, 35), (39, 35)]
def r1sG : List Nat := [0, 0, 5, 34, 7, 4, 7, 38, 32, 37, 34, 39]
def r2sG : List Nat := [1, 2, 1, 2, 3, 6, 6, 6, 33, 33, 35, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111585025]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 3 => 1
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcc198b4
  | 4, 0 => 0xc694e452b6f5a4a5a71197399b5b93197cf1c2203ebe612c
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055ff00000000ee000000eeff000000aacc000000ccff00000033f0000000f0aa000000aa
  | 0, 1 => 0xa0000000a00f0000000f3300000033
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2103
  | 4, 0, 0 => 0x630a46309461084613746150441304
  | 5, 0, 0 => 0x61304
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5abf88edcfdccd8fafaf4a54
  | 0, 1 => 0xa5450b327
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xeaf00ffff15cfaf050e0f15
  | 0, 1 => 0xf1f305
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 11 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 11 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 11 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 11 then wireAt i else 0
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
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe67e103476e5fe7b4bb5933c3e9727f5
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 6 := by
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

theorem low_39 : Lower dom_39 roots_39 goal_39 6 := S_39.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (9, 1), (10, 2), (34, 2), (11, 3), (32, 33), (41, 33), (34, 35), (43, 35)]
def r1sG : List Nat := [0, 0, 9, 10, 34, 11, 32, 41, 34, 43]
def r2sG : List Nat := [1, 2, 1, 2, 2, 3, 33, 33, 35, 35]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [47464405074177]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000000f0000000f00c0c00000c0ca0a00000a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 44 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf42acce2a4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0000cebe5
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 4) : ∀ i < NN s, Z s i = true := by
  interval_cases s
  · exact fun i hi => z0 i (Nat.zero_le i) hi
  · exact fun i hi => z1 i (Nat.zero_le i) hi
  · exact fun i hi => z2 i (Nat.zero_le i) hi
  · exact fun i hi => z3 i (Nat.zero_le i) hi
  · exact fun i hi => z4 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_43 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_43 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_43 roots_43 goal_43 5 := by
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

theorem low_43 : Lower dom_43 roots_43 goal_43 5 := S_43.noCircuit

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 1), (5, 1), (16, 17), (21, 17), (20, 52), (32, 33), (37, 33), (36, 52), (48, 49), (48, 52), (53, 49), (53, 52)]
def r1sG : List Nat := [0, 5, 16, 21, 20, 32, 37, 36, 48, 48, 53, 53]
def r2sG : List Nat := [1, 1, 17, 17, 52, 33, 33, 52, 49, 52, 49, 52]
def mpG : Nat := 0xfff
def pool6G : List Nat := [58502638797057]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 2 => 1
  | 3 => 8
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x2bf4f98d
  | 3, 0 => 0xd212a53f96e77d005eff11d12fe18dd12e6025081b2b47c613196f7a0ad7990d
  | 4, 0 => 0xdd81e049d6ebbf24c05d790b9f0353f55a3351de531db19e4b506e3313196f7a
  | 5, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc00000000000033003300000000c0008000c000833000000000000cc0000008800030003000300030c00080008000822002200220022
  | 0, 1 => 0xc000c0000000033003300220022cc000000cc000000000003300330000cc00cc00cc3000300030003440044004400473002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x20b340a3429382032703650342033203
  | 4, 0, 0 => 0xd42046d0a4d2f046d294ed2046d204d20c404203
  | 5, 0, 0 => 0x6d204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc00fe0c5af00f08cdac4ac4a
  | 0, 1 => 0xcc0feaf1c01f0ff3253b5f4a
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa90ff0a90f90f9ca90a9056f
  | 0, 1 => 0xa90ffff9c00f06f56fa90fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_53 == dom_53) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 6 := S_53.noCircuit

def isoMv_54 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30

namespace S_31
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (5, 1), (9, 1), (10, 2), (7, 3), (11, 3), (4, 6), (7, 6), (14, 6), (10, 26), (12, 28), (14, 30), (16, 17), (16, 18), (21, 17), (25, 17), (23, 19), (27, 19), (20, 22), (20, 28), (23, 22), (24, 26), (24, 28), (27, 26), (29, 28), (31, 30)]
def r1sG : List Nat := [0, 0, 5, 9, 10, 7, 11, 4, 7, 14, 10, 12, 14, 16, 16, 21, 25, 23, 27, 20, 20, 23, 24, 24, 27, 29, 31]
def r2sG : List Nat := [1, 2, 1, 1, 2, 3, 3, 6, 6, 6, 26, 28, 30, 17, 18, 17, 17, 19, 19, 22, 28, 22, 26, 28, 26, 28, 30]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 7
  | 5 => 130
  | 6 => 125
  | 7 => 19
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdd393940c9fe2586c2b00334a44d642a95781b6b3cb25df2080a0a08
  | 5, 0 => 0x675465726606478c631bf06f5ce657f35b85d0415a1182eb58bc5fbc5877a65c5812a5f6574d5b3e5732a80451a34f7251010d9f4eb590ae4e42edba4c4410c54890964346d2ce274534f8df442acb48412de3db405aaa333b0438f638682fb7385c361733a8a4da32d8ed6830da10732eb8aae62d36d6a52cfc09c52be3c9942ae9b5832ae8e13927da0fa926b5479226afbc26241187eb23f19c4123831eed21bab6961e6186281e5ef0821c14325c1ae126f519e0f134183ca8231444e9a2137692ce11df79ba10b2e77d0fa4c12d0df89c030a14fa6608d8769f08beeedb08420ec506a8323604a5c4a903ee75ea03d62bfc022a06d20195b02c015da947
  | 5, 1 => 0xfb115ba8f8fd340df7fbc75af44b018ff41034aff03b6dd7ef42c677ee25eacbeac4a729ea9749d7ea43f869e87c6c5ee8419f7ee6ae638ee46cd8a6e1f551dfe07247aedff9ac67dec8b4a6dadfce5ddace32bbd85d5ec4d7d8b559d7c71267d541b7a3d3229a7cd222281bcfeca189cf90fb78cd7a279bcd0157a6cbf87d36c4f174fec41e0c58bf5c2537ba1b872db3522835b08e7ce4ab810390aaae09fca2d3bdfaa2b3879ba164670aa106df13a0403a889efbf07598c20b4492fd58019208d9f390fe7b0c8e7d26af8d1fcca98a98f85b874163cc863a44c285e5703e812fb2177d16a05e7b7e343b7890e8f375611ce672fa31aa727b20216c9479f0
  | 5, 2 => 0xfc737994fb63005a
  | 6, 0 => 0x99c05aac989ce8d7966897d693efc792932c0ffa906efd64863508a88508766b82dce6947f95d5887a66340b7a04c1c179238a6e770f4e3f75d434127308fdf9712ca5fc6f367d3465ba88e36490fcc5648bc13a61b03f6d618213e05b35c64158c267945877a65c577eeb975678c9675553a5b24f6731104e94281c4c6898454538f19844686d624290eeb94188c1e53c94afaa38748005341b8bbf320ec84b2dcf3e2028963eca26b8440225bdec562515df972200a8ef1e50a10f1cc7a999197bee9417d26977167b5bfa11c8e5eb10f398e2105d54730f7afd400e0ae49e0c4d1c820b7c984c0aa74b430974d4bb0752e6ef06a83236042f0bce007e8751
  | 6, 1 => 0xffae031bfed8b612fe96cb13f7af5776f72b4324f57fc3a3f4aa769af414322bf2efeed5f2b12500f2765820f1e8a254f0f111e0efcc13b4efbcd746eea19148ec4ef7f4ec2a0a81e8fd6d48e5514195e51486ffe3d93edde18e80b7e05b7550dd7da8b0d8f0e129d7717f5dd759c815d62d35d8d55cb1a2d4876499d088ffa5ce52c4facba2ea2cca5afc2cc6bcc35fc4ba6a74c174aab4c13b0927bf491addbd699cf7bb285d15baa62ab4ba8c2afcb74dab72b5b5bc32b58372c9af753242af59c7e4ac656c7fa9e72701a928e4a3a643329aa5ec9609a1a684daa096d74e9ee863539e13164a9d7cd1db9d5a4f729abc05fe
  | 7, 0 => 0xea902df2d5d7a2ceceef2316b98e8086b762f0afb41bdfa3aacb8ff0a78f08148fd54a8762f72036599be9b234b0cb8f2c35619126fc623b20b0149c14e17f6b0ab33ff309e2bbbd090d6eb4
  | 8, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555005500ff00ffeeeeffeeaaaaffaaff00ff00f0f0f0f0ccccccccaaaa5555
  | 0, 1 => 0xcceecceeff000000f0f0a0a0aaaaaaaa0f0f0f0fffff0000aa55aa55eeeeeeee
  | 0, 2 => 0xaa00aa0000550055ffaaaaaafff0aaa011111111ffff00fff0a0f0a055555555
  | 0, 3 => 0xffffaa00ffff000f11331133aaaa000055550000ffffaaaaff00ee00ffffff00
  | 0, 4 => 0x550000000000ffaaffeeffeeee00ee0000ffffff00005555aaaaffffffff00aa
  | 0, 5 => 0xffaaffaa0000ff00ffffffaa0f0f0a0a0000fff0f0a0a0a0ff00aa00ffaa0000
  | 0, 6 => 0xf0f0f5f5ffffeeeeeeee0000fff00000fe00fe00f0e0f0e00000fffffefe0000
  | 0, 7 => 0xeecceeccf0f0e0e0fef0fef0fffaaaaa0f0a0f0af0f5f0f5050f050fffff0055
  | 0, 8 => 0xfafafafafff0fff011113333ffee0000cccceeeef0f0f0a0eeeecccc00555555
  | 0, 9 => 0xfaf0faf0fefefefe5500550000000f0ffffafffafffff0f0fffffff00000aaaa
  | 0, 10 => 0xf000f05050505fafaf0f0fffffafafff0f0f000aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x60420b4060808741408089406084044040438640608284406080804
  | 5, 0, 0 => 0x340c09c16a0c090362d4d01182c329204206065140c88818a28c8210314c0e02305a8a0404b9652a0c10818a5418202314a030404628a0430986524080900ca28191024145021e3032831c3408c5
  | 5, 0, 1 => 0x60808c4ca292824831418202411a830404e225142060b0ca68182184d410118191283028460b5400808c0ca0c70210414f8302305a830230d8b5140480b0ca78182023145030430ea831c4408c5
  | 5, 0, 2 => 0x240460b0ca68188182d418202106292060840c52a0c08c16a0c702184d4d0302405a9506a808c5240c10120a0c108188d418d02311283523408c506080a144aa0181182d4701182c328304048275
  | 5, 0, 3 => 0x60840c5ca2818118b1418e10305aaf520808c506080905ca0c1081889418e540462830404622506a410818a0c701202d56a90404629a060462c5140c41016a0c10118ad41820241128352080905
  | 5, 0, 4 => 0x680c10818a0d481182d418d02318ab8060808c5340db8118ad81826a315a030404828a5e440975042060662a48181182d45330420628a06c840c5040480662a2818c262d41b00420628302305a35
  | 5, 0, 5 => 0x143408c0ca6070202415e0304046281182c3315340c68138a686811819418210418a8a060463b5040481b0ca001820211019102318a8a06e808c5060460b5ca281b7023145030231ca8302305a25
  | 5, 0, 6 => 0x140e08c16aa0191023141820284829a06340905060808c80a0db81188945110230329a04206065140df8c16a297812e2d4a82023032981c0840c5140df0818a0c10c26c545037a20629a04048065
  | 5, 0, 7 => 0x140c68818b1018210314d03220462a8060840c51c0840c0ca0c40c16c545031a048283050c6315340e10118a0c10842314702109062a8060809051c080900ca6818d10314181202d8a8a04208065
  | 5, 0, 8 => 0xa830404828a06086455
  | 6, 0, 0 => 0x15181c702318d038e0808c60028182104157831c0808c68c0c702023185031c0460b61519782023180120404606500681821031452f060840c615181821031850302305866140c10118898015060808c55a281820231801a06080905
  | 6, 0, 1 => 0x68181182d452f060460b600481820231454b060808c6940c10118c5800a06086135063a3820231800304046235140e382103180031c0840c5140c108184da48a060808c6002808c161945038e080906060808c632180031c080905
  | 6, 0, 2 => 0x140e702103185030230b8b6000c10118b9450304206316140c10121358503040464c6000c701182d400a062060b5140c10120c5800304046225149418210318003520808c56c281821031800a060480b5340c10118c5818202308316
  | 6, 0, 3 => 0x15441820231800a5e080975306818202318d0a063408c6946818202318034060808c5140c101206d8d0a04046066140808c20198002023033158cd0182023185030404616600281cf0231450202303506140e7820231a50a04046066
  | 6, 0, 4 => 0xc10818c54515060808c6940c70202318d0a060809063028182103180030404831594281821031a91a060808c60028182823168831c0808c6302818202419783040463168c0c10118c5850302305b1694281820241800a0609f8c5
  | 6, 0, 5 => 0x14bc1011819854604046066140c108181980181c0808c5140c702024185030230e0b6140c1084831850304048066340c702023181c704046316063810118418a831c0808c634281821031a90a060808c6340c10118198503a60808c6
  | 6, 0, 6 => 0x5a68182023185030421a8c6000c08c16c5450304046546002810818194003040508c53028181182d801a063408c5007c18202314003040461b50028101201957a8060808c60068182027145031c0840c6000c101206d401a04046065
  | 6, 0, 7 => 0x52f0608090615181820241850304046556151c1011819852f064408c634bc18202318d46060808c63428181182d8d030404622600a01820231400e04046065140c08c202d8d03520808c6
  | 7, 0, 0 => 0x34281820231850304046106000c10118c54c0a060808c6942818202318503040461c6140c10118c5800a060460b5140c101185d85038e0808c6000c7020231400a060840c500281820241401a060808c514bc18202318546060808c6
  | 7, 0, 1 => 0xa04046065140c7020231850304046066
  | 8, 0, 0 => 0xa060808c5
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x1b0c1060eb869f93cfbe7279f7cf8a3cb18ea6e92930bb87279e93
  | 0, 1 => 0xa4d2ee9f1400031d4092727816c38ac8b7fff80038eb065f27977c
  | 0, 2 => 0xe0a0090061820ff3c0b67ff816c1b0d107fff869f114d920d87e93
  | 0, 3 => 0xfffc091fff800c6c7443f2780001b0c001fff85b3e28b2c7fffe58
  | 0, 4 => 0x18000000007df3f3cfbe7051658075fffe0007a4f93cffffffe124
  | 0, 5 => 0xfcf3ef80007963ffffbe1c560480003ff988a0493e280247e78000
  | 0, 6 => 0xc753f6ffffddf393c0007ff8000e0a3cb188a6c90000ffff3f8000
  | 0, 7 => 0xe4e2ef18ea4c939fcffe7ff816c38a08b18ebee9c603209fffe083
  | 0, 8 => 0xe7f37d9ffe7ff06c3447fe78000a4c2ef98ea6c9393cbb80187e93
  | 0, 9 => 0xe7f37d9cfe7ff0600f08000045bfff3ff9fffee93fffffe000016c
  | 0, 10 => 0x30018c06413e7f3749fffefb3ffcdd20228124
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff0bf240bf8ffeb7fbff807a06dfa03801ae06e02b72bf9007a392
  | 0, 1 => 0xadfeffff4070035c0c00007a06d28fc8ffffff0001421c956ff7ff
  | 0, 2 => 0xa10e4bebde36ff81c005201001fffffff480c007f85f92
  | 0, 3 => 0xffff801ffff1fd48d406807a000ff0b801ffff1b7e80e007fffc00
  | 0, 4 => 0xfa0380000001b7ffffffd40140005fc7fe0000e4803d1ffffffc6d
  | 0, 5 => 0xfaf78da0000003fffe36947e46d0000701a406003e80e007d7bc00
  | 0, 6 => 0xd703725ffffffeb7fa007f81c00fa03801ae06e000001ffffffc00
  | 0, 7 => 0xadcafe5ae06e03fc0fc07ffbc6d28f48dbae16e48a3f23ffffff92
  | 0, 8 => 0xd7f77dbfe07e01480406ffffc00adcafffae06002b7fbf90284392
  | 0, 9 => 0xd703701fffffffe80e00000007ffff7fdbffffe03ffffc0000006d
  | 0, 10 => 0x3f03f9404412d7f7701fffffb7fc0fc0007a06d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 86 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 86 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 86 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 86 then wireAt i else 0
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
  | 4 => 3
  | 5 => 184
  | 6 => 252
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xa2b3879b6e2d7d80165167d9
  | 5, 0 => 0x5be8f3495b0f668c599be9b25985e75358b2673d57771f1b5678c967554f6acd552c60f5550d7fce53f9558e53ad895050d6358e4faf070a4f512eb14c8ec1674b212b554af7a85349cb161649ac97fc48fdad43476b04834546adbe44d8e5ff449d8053432f64904290eeb9420b317641f0a5384182401c3af23d9f3618823633752c4333080c6931487fb431347ec82fc1ad942e3fc7632da2906d29d9932329ceb8ff26fc623b262397ac249b183d2467f93221f2bf4c20b0149c1f16380d1d85073f1d19b30a1b37285f14f3645614e17f6b1442b6c812e4fa6811f700f710c0a3a30e2932040e0ae49e0c3ac9150ab33ff309e34d2d040cdda2021863e0
  | 5, 1 => 0xad08769caa3feb4faa228331a7a7eaf9a7137c31a5aca889a591ef98a53a69cfa46ad70ea2a2302ca0831305a02aa9429fac220a9d620fde9bb7dd679a36c56698b3bfd5983319049785e30f977b9ad591899def912f4d3690874d5c906efd64906589d78f7fb5ba8dcd842f8c4efcb68c256eca8b5f62378acfdfff86590de48439f0bd81f0b62881a8c4dc8109b49c7f9118fa7c7bae787b32788d7abd66fd7a46127479c154747977217379238a6e741c678f7378b7ed71668bee6eeed1cc6ea210096c37d5ca676a4d9d664f053e6635fbe36614385e65ba88e364c09254623f7186611dfffe5fc73f255e54c31a5e5041645d5fefa75c9b4d865c3d6f00
  | 5, 2 => 0xff279f43fdcf2c26fd88be30f6f65b19f489cb05f333b5c6f2b12500f2aa3b38f0d134fcee389abdecc16aacea902df2e8fd6d48e6a564bbe62c312de5731b6ce3d93edde3285d46e1b5747de18e80b7e0f4447dde2e992adc70ac19db99864cda8abdb8d9a4863bd98557ecd9652b0ad9586921d8f3a4a4d759c815d51ff41ed4e5d36cd3150e8dd0dce8c6cc15869acaf4af09ca16a9a5c831c481c80e0e6cc305114ec1e1dc01c0efc6a9be2b1ae5bba87392b9b290a2b8d6d1d6b62ecef7b5213178b477632db41bdfa3b1873cb2b0b0bd70af5334c2ae865694add2c037
  | 6, 0 => 0x41e99b3c3fd137863f56d1093f4a3df73f1826db3e49a4933c96f5bd3b1e5a1b364aa81e362339013414ebf132d3405c3216e1eb30b117c62fe39c9c2e71161b2e0794482d72723c2d2c60c42cde55712c4f21532b00d0ed2a7c12ed29bbdef9298e8c392815e98427b9bfe12610100d24daf21d23423e9a2216817521c6893b205f4d0c204dd3751f16380d1e69702e1e2ba0b81e2551cb1c27b8bd1b578f6c1b2ce8521773a96916aba883162a946a15fb06b415402638151f25271495c9761463a74f13f52d3d13195c25129dfe4511294ff40d4569f10c5ebf740bccc73c09c6edc5090f6918055409fa03732ac503254368019d2ee6002ac174001d64ce
  | 6, 1 => 0x7cab4ef27b72526d79db395978a547bc778f0ba9776eabe0764585d575ff193a75294717736c0bfb712a8d656f92c96d6ec079dc6e312aad6d5a53076be43cfb6b17bd386afb079f6add4a646ad94e7569478eab68100b1866bb1336656abff263f4caac62f7203662c36fa262446dd56029e0ea6011f9b35f84236f5e82b5be5e32bd845e2e0e305c34cd135b4f406c5ab570fb58e6f25c58af9784586544815836681f57f58c9057e66fe557647bd9564c935655e50f0853b9c923522a38b6519fbd2550ce08e54c67d2ee4c17dab44bb75dea4ad7f59e49a52f424975830c47dfadaf476b048346fe510944b7c79043e3189343932059428d035442399376
  | 6, 2 => 0xb9ac9224b8fccd3eb762f0afb6ae09a1b53566ecb331484eb32f8d75b2b1ba1eb066581eb0569980af7e52acaf19960bade2fa2fab95585aa99b710ca8c42078a84eabcda784e577a5b3c2f4a2fff895a25fa3a0a18c6593a15198b3a1454acb9fd341cf9f9ebb499f5f58909f2fa3eb9eb86ca49d4bf3ff9a9a4279992ad46197d8addb97bb74b59398e02492b47f7092967d77916f27169069c14a8f9570a78f5b40ab8ebe1df08d14c11b8c461a4b8bf7695e896aa0ac894af979887f5fa987cc21bc8765ed6c874429e786b042d186981ddb85a091e5849006c0839f2b3c82e681a380abcf998033d1dc7f162ddf7e5120317d809bfb7d2e058d7cfbddfb
  | 6, 3 => 0xffbd0d8efaa9cdc7fa9d9133f9818a2df9777f19f973d25ff93d6d4cf8f703f0f85151b8f62828bdf51082ecf2c3a399f269d9c2f16c2f4cf1063df3ee9983a6ee3af611ed2257f0ecfb3426eba9b53beba23326eb85ca54eb523aecea5995a1ea4f2e78e9ec75c7e9a3dbc4e8d0330ce6a1530fe63a9919e5c07ab4e4063d6fe402e0d9e214b9b9e1c530a3e0ea08dede666465de17f42adc6c9a6dd96ae784d8d3f1efd8534a6bd8344ba8d8205cf3d6d54d44d6950074d36f260fcfaf914dcf3ca80cceef2316ce060c30cd39c9f0cbc774f4c9b67325c459b9f3bf55ea1abce62531bc0693beba91efa4b9e3b15e
  | 7, 0 => 0xe39fa026e269044ac3e14ac69dcd98c6974979bd92b4184b7f5dffb9569c8b90564c9356258c480e21a8620b202fbf561f16380d1e29e5df0d59fc0a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1a2051000101320800000190206034081200000020881801103880000301c400034480200000005081800000840c0640044000304c020001820510000c9320800060804400000002100019005100010430480000001c206000000004000000000000030440c00101c40000080a200000000001808120080000918240003400220001a042900000000000800000000352400e300
  | 1 => 0x8010000004288000001044000001022000000c910000000308000003144000001902000000c1100000060080000002840000001c20001448020001200710000c80188000841824000304062000014071000012320800003014400000806200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 37 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1040
  | 5, 0 => 0x9104105004104f38d3012cb2482812422070410461440c2
  | 5, 1 => 0x576553980561172021d65542844c209004204c04b48c30c
  | 5, 2 => 0xa07c108728278134244104204175c04f04265b081042682
  | 5, 3 => 0x5b0477e240c04104204b08284109d09b09d5412c18015c2
  | 5, 4 => 0x8230c9c212630774576508781d6c130191f5818dd30108c
  | 5, 5 => 0x1c1041363302941a2330928208230430225f
  | 6, 0 => 0x1c22f032f2d0b9609642d041a502cbb0a1ecb0706b42a069
  | 6, 1 => 0x281b0cb4b0420aa4291f01c11edb0ca500af76da6d31b5d7
  | 6, 2 => 0x76a1c1be9bc16cb6cbbf1b012c15962ea32dbd0b5b1c7a8a
  | 6, 3 => 0xcc20a908d04240dcf2047087a6c301a8c1c2069a870af1dd
  | 6, 4 => 0x30c401ac2307a824071ec090334b41042cccb07082b31301
  | 6, 5 => 0x40240da4ca41b82b2a5c204cd2db42a4c04bc8b06d1c7b47
  | 6, 6 => 0x42c0826c728c1ea410aaf581069047b2a2afb412c7047a6f
  | 6, 7 => 0x1dd2d71c2bec0872c7041a8c097a6a36d342750a8c
  | 7, 0 => 0xb1cb2cb2cb1c72c72cb2cb
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 2 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 3 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 4 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z5_112 : ∀ i, 112 ≤ i → i < 128 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_128 : ∀ i, 128 ≤ i → i < 130 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 130 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 125 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 125 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 19 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 19 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff00, 1, 9)] (by decide +kernel) (by decide +kernel) low_39

namespace S_55
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (5, 1), (34, 2), (7, 3), (4, 6), (7, 6), (38, 6), (16, 17), (16, 18), (21, 17), (23, 19), (20, 22), (20, 52), (23, 22), (32, 33), (37, 33), (34, 35), (34, 50), (39, 35), (36, 52), (38, 54), (48, 49), (48, 50), (48, 52), (53, 49), (55, 51), (53, 52), (55, 54)]
def r1sG : List Nat := [0, 0, 5, 34, 7, 4, 7, 38, 16, 16, 21, 23, 20, 20, 23, 32, 37, 34, 34, 39, 36, 38, 48, 48, 48, 53, 55, 53, 55]
def r2sG : List Nat := [1, 2, 1, 2, 3, 6, 6, 6, 17, 18, 17, 19, 22, 52, 22, 33, 33, 35, 50, 35, 52, 54, 49, 50, 52, 49, 51, 52, 54]
def mpG : Nat := 0x1fffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 4 => 9
  | 5 => 322
  | 6 => 253
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfd2219d4ded02836cfbbcf909f2af8dd92c7526c6f9e9b023549b7232cbab24624538e5a
  | 5, 0 => 0x3d1266323ba198833a9efbed3a5fd7c93998237f38ddecbb367ae5d0345eddf333fa7a04338f78ed33817bbe30e572912f36a54b2f2488cc2eeabf942e6991892e07d9a92d52ab6a2d3877c52caf37842c8252af2ac23c17294c4063294c3ae028e6631f2635ea83260f95b2256e0841250c82db24c591ba24b4692323faf93d23ac06d5236d2b7b22c4697722b25769228afe40219d163e2149f224211e20f11f9e5d151ed65d5f1ebc29ba1db2c3561c5e386a1c4bc60217b9423b14ba62961358f1121222951610f1d9f410d7a64f10a4a0a40f60a4d10f436fd70e2d2d670d751e1b0cfbac450c8ccfdc09e256f4082b0085067cf714015eb3840117253d
  | 5, 1 => 0x6cf58cbc6c8523e76c31ce486bec380f6b6c3f12682b9c81675f8167659c91b364abcd31649d776a614997a161039b1160f6223a6060f6be6046c3195d10b3f05c7df7505b4a7fe65a571d2e59a7fbdf59763acf5878d24c58718a6457cf32695727a8cc5426b3f1522d88ec51d0c76951b693c450d504305057e52950541a0f503db184501f8bfa4fe2d2b44f6c83be4de75fe84ca06d5d4c79ad074c11bd2c4bc00de94b3602d64a0804db497fea2848a8bb04485596ea4778c68a4752c62746dd7ff14639deba45e172d84560ba9b453857c845262982452384b34307efb4430711ad42edbc0f424c02d7412317cc3ff6164f3e7d340f3e2ffabf3d780304
  | 5, 2 => 0x9cc682489bb1d3f89b3d07e69b22d44199f4ca9399a791439893590f9845a8e397e4acd597dd834c975e975596190a0395bb889d94d890de94cf060b945359b19422d1c994046d8e94002da1931a5c1492f7dcd592874b6192467a119065e1328edc93888ecf85a18eccd9e88e9437b28d80ca768d6568828bb771f78b9d3e528b816ea18af0e00a8ae0a0d88a44650f8a0907da89bb6fe989151d7c890ce62988079831875267df8724d46f84c3d6e78473ef8783b81b758362656380cff26b7e36a1b87d8508f47ce5968a7ac2fef779ebcb45798f878d793a328177f4e0507544b11a743163207400b54771657eef708aa1ea6f8211a26eafe3d76d6cc145
  | 5, 3 => 0xd2cda099d14c2529d0feebd9cfa1ef83ceba5225cd50e3eecb53f437cacb525acac9ce1ecaa49204ca9694d5ca4de948c857bd95c70430d7c6a06726c44d90dcc0912a16bf5ae8c7bd24aec9bc1b317dbb101254bad3905db9895e79b942cc12b8c9e0eab8bbe3bbb7a37c07b67d0c7bb56a2eecb56493f0b4aaf4d2b4710d48b43c02efb411b779b28d1367b273f53db272dfc2b23fda17b193a1edb1407dd3b0fbde44b0e96bdcb0956fc7ae613480abcf7badab77eca7ab49fdafaa6e0a29a9fff9b7a9e08f78a9bbec86a9b2c067a935613aa8b28696a8a717d9a542467ea398ed3ea38af00fa091896aa06528fd9f87de599f40199c9d5c1fbb9d41ec16
  | 5, 4 => 0xfea66f86fda81427fbc0e648fba6b2a3fa7f1917fa74912cfa127c2bf99ad130f986a984f93b1d44f8ede3f4f821eef0f75bdc30f4e43a9bf4bc799ff46f404ff33a99f2f2919892f25f98fdf1de6283f17917cbf0d4265deec746bdee8ecaeaee3ba6d0ed402eefec894feaec6f1c45ebcd630deb4da694ead1f97bea7c8327ea623ca5e9e6352ee998fbdee7ecbdd7e771acb6e702d021e6e89c7ce60288d8e59b5ebbe58f5a5ce5812b16e572aa0ae54e256be40a2998e35890d4e30ca29ee17ca09de095033fe084e7e3df9a2d33df8b85f3df630f6dde43e4d3dc75d3b2d96eeafad9246e5ed8a1bf30d7e66fc1d51cb531d4a533ced3737451d31be9ba
  | 5, 5 => 0xff541501fec9ef8a
  | 6, 0 => 0x3d2f91173d22f5d73c7becc63c30fd6d39f23b4436e6c8b836a95e29355327d83502ced734b595872f7892332e45371d2d0dfcc72afc17e62afb0b6d2aa13bac2a54025c28770473284bd6bb27b801ee26930a9225cd91e925247b922441c51523ac6499236d2b7b21ce839f21b5d50c2182bb76216887d12008f5051fd1db2b1e286fb21db2c3561cab59be1bc85351183709d6180b7bd41617511115704800156d984514a6b23413d1ffbe13c0a56113a671bc133ae37c1171435f114541111085cab80f5ad10c0e2d2d670a5e13fe09e256f409c8234f0843af18066ea6de0322b61c024a52df0211824901e5f44701c448f90198baf700d1709f00804d26
  | 6, 1 => 0x7cab8c4a7c89c1b179ebcb4579d197a0792c266a783eeb3e7824b79974e14ff774d5546d74c71c526fbbb0286ed249926e8510426cf22bba6ce40a3a6beba3996be2a74c6b70d9b56b56a6106a62794769788b91687e55e768111a2b67c3e0db6793abb466643a24659c91b364299e2063f25c0d630abeaf63069edd62b9658d60769a71602887c15eeb8f225acf0d6c59a155e65996289b57adc6a05718155056baafed568436f9566a035453a251f44f577b814f3d47dc4e45fa3b4dd5ab314d1a4d744d0c50454acd790549a9e39048c179d2479e5ac5477f15a446dd7ff146c34c4c453ed815445c4c8f441b9413416dcc4a40c6c3393e5066413d85cdc4
  | 6, 2 => 0xbe4f6e8cbc7cb5cbbc67f6b4bc5f6c20bbb63d2abb8aaf28b9d24349b9c2216cb9a6b547b842626ab710b62fb4d44326b437223bb1ac60bbb1452999aff00714afc866daac3a71beaa84bb06a6dc21d3a60ddcc0a5797ee4a566d3afa542467ea52812d9a393dc61a2103d09a14c18cfa0dd3c669e389512990c61559661eed3965e720c963660d196304c259519b07393679564931a5c14910e8eb58f1cbef18f028b4c8ecf85a18d8b89ce8c5812648b4123388ad5df288a2394ca890ce62987e8588e87ac8133856379f18544b8f784f7d11f8398dc3782112b268202ddc9811e803b8118f01380acfaac8092c7077e36a1b87dc654b37cf4d4877cd71a4c
  | 6, 3 => 0xff936efeff3c613efe4e40c0fe3581f2fc6a46dffc6186b5fc01a981fbafedf1fa7716b0fa5cabccf8ede3f4f8c743faf7ba6c8af7570b67f7218548f53d8b67f0447a19eea789b8edb8bde4ed6b8494ed43ddedece08e9decb5009beaa6bd03e997e195e7eb93b5e7e4b306e6b13b9ce5b18cb7e55b1352e30905bde2d6b22ee261fcacdfe6ef12df866f60ddcc36e0d891550bd887ca38d69c6f61d44682d9d3806238d3461684d33328e8d2cda099cf4fe8d5cf2e7da5ceef6877ce35c959cb8ae1e7cacb525aca141635c9533b61c94cc53dc768cb5cc57dab24c5095a34c1bbf05bc16b656ac11e2c1abf6f1de2be98f3a0
  | 7, 0 => 0xfc6186b5fab4a6aef7570b67ede69525d8f9f269d1cd36f1cb373542c9533b61bf98b147bef1a836a5e2e6eba3f876e69661eed3963660d18c58126482092a6e67d0cec255bbd1f43ed5279027b801ee236d2b7b2352f7d611927a61114541110322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00000000ff000000cc00ccf000f000f000f0aa00aa00aa00aaff00ff00000000fe00aa00fe00aacc00cc00cc00cca000a000a000a0
  | 0, 1 => 0xff000000aaff000000ff00ffaa00aa00550055ff000000ff0055a500a500a500a5ff000000ff0000f000f0000f000ff000f000a000a0
  | 0, 2 => 0xff000000000000ee00ee00ee00ee55005500550055ff00ff00aa00aa0000ff000000ffff000000ff000fff00ff00ff00aaff00aa00000000
  | 0, 3 => 0xff000000f0000011001100330033ff00aa00ff00aaf000a000f000a000000000ff00ff55005500000000330033003300330f000f000f000f
  | 0, 4 => 0xff000000cc000000005500000055f000f500f000f511001100110011f000e000f000e0af00af00af00af0a000a000a000aaa00aa00ff00ff
  | 0, 5 => 0xff00ee00aa00aaff00ff00f000f0f000f000000000ff00cc00000000ff00aa00aa00aaaa00aa00000000ff000000aa000000000000ff00cc
  | 0, 6 => 0xf000f0fc00fc00ec00ec0f005f000f005fff00ff00fa00fa0000000055005513001300130013fc00fc00a800a8f000f000f000a0
  | 0, 7 => 0x5f005ffc000000fc0000fc00fc00cc00ccf000f000f500f5fc00fc00000000ff00ee00000000ff00cc00aa0088fa00fa00aa00aa
  | 0, 8 => 0xf000f000e000e0fe000000fe000000005f0000005fff00ff00030003000055005500554400440044004455000000550000ff00ff00a000a0
  | 0, 9 => 0xff000000ee0000ff00ff00cc00cc0f000a000f000afe00fe00fe00fee000e000e000e0ff000000a00000ff00aa00ff0000ff000000fa0000
  | 0, 10 => 0xff000300ff0003ff000000ff00f0ff000000ff0033ff00a000ff00a0ff000a00ff000aff00aa00f000a0ff00ff000f000f0f000f00000000
  | 0, 11 => 0xff00ff000a000aee00ee00000000ff0000000f0000fe00fe00ee00ee0f000f000a000aaa00ff00aa00aa0300030033003300000000fc00fc
  | 0, 12 => 0xfe00fe00000000ff00ff00000033fc00a800fc00a8fc00fc00fc00fcf000f000c000c0ff00a000a000a0fa00fa00fa00faec00ec00ec00ec
  | 0, 13 => 0xff00aa00cc0088cc00cc00ee00eef000a000a000a055000000000000000000000f000fff00f000ff00f00000ff000000f00f000f005f005f
  | 0, 14 => 0x5000500050005fe00fe00aa00aaff00fa00ff00faee00ee00cc00ccff00ff00ee00ee0000ff000000ccff000000ff00aace00ce00ce00ce
  | 0, 15 => 0xff000f00ff000fff00cc00ff00ccff00ff00ff00ccff00ee00ff00eeff00ff00fc00fc500050005000500000fc000000fcff00ff00ff0000
  | 1, 0 => 0xff00ff00ff00f000000000aa00aaf000c000f000c0000033000000330000000033003303000300030003ff00fc00ff00fccf00cf00cf00cf
  | 1, 1 => 0xfa00fa00f000f000000f0000000f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x801040f40e08010440a05010d40c0801044030a010b40a0901044080104074060501044030201004
  | 5, 0, 0 => 0x31f0516045030a05041e50a0419181b5050419131b51d0104181b50a1c01041b5030504190750a0516041b5030c05010450a05151a19503041918135030a160418503170516155140801041350312050104511100501045
  | 5, 0, 1 => 0x140a08012a5030a010418514290801045010418131b50a050104285032705011550305011526503010418075031d25010450a01151a1850501151a135030a0504245141d1c01045031d2301045030a01222150a051620045
  | 5, 0, 2 => 0xe050104375140a160418514051604135030a3608045030a0104355340a08010450a050115335030a05043250a310501045031d3001045032905160450e0501151b52f0a05010452e0a2d160452c0a0501155032b0516045
  | 5, 0, 3 => 0xa0501043f5143e05010450e0504191b50c0501043352c1d0501045140a3d0504503050419265030a3c010450a3b0104005030e0516045170516041b5140c0501045031716041853a0a0516045390a0501045030a3801005
  | 5, 0, 4 => 0x140a010418503460516045030501044550a3b0516045440a05010451417050115503050104435030a1542185031705042450305154213503051541195140a0504245400a05041950a0504193351d050104335400a2d01045
  | 5, 0, 5 => 0x5010413335140a3608045030a4c4b045031d1c01155404a0501045050104261b50e0104181b5030a08160452c0a01041850349050419514480501045142905160450327010418503010418265030a47160450a0515421b5
  | 5, 0, 6 => 0x3101c0104503100516045141705041950353010418503520501045510a0104505050115411b5140a3c01045034f0516045030115411854e0e0501045400a010418540050104135031d01044d50a010418335141f0501045
  | 5, 0, 7 => 0x30a36050452905010433514170104185030a3d05155030501040f50355050104503540504195030a08010450a0516151b5031d1c041950a3c0104335030a4701045142b0501045030a16151850305161513503490104185
  | 5, 0, 8 => 0xa0501151b5540501041b50a0501045851d1c01041b5030a01151851d0516041b50354010418503570501045031d1604185030a0515245030a1c1604503560501045140e0501045140a0816045033e05011550a05012a335
  | 5, 0, 9 => 0x140a0515195031708010450a050120335035d010418503051604075030a5c05045031d0504245140a0801045030a01045b5031604181350305015a0450a050120155140a4701045030a0504595031f0501155031d3d05045
  | 5, 0, 10 => 0x144f0501045032b0501155400a08010451d0501041b5030a3d041850a08010433503176101005140a3605045140501040f5031d0104185031705600455f0a01041851705165e045031705151950a1604181b5051604131b5
  | 5, 0, 11 => 0x3650501045030a6463045030a0424185030504241350a0520041951d050120045031f050419514100501045031d010435503620501045030a231604503290501155033e01041852e0a08010452e0a2d0115503170504425
  | 5, 0, 12 => 0x2e0a2d04195030a01046850a6705160452e1d2d01045032b0504195660a05010454e0501040750a0104181b5030e0501155170501151b5030a644b045141d05041950a0504241b503170115185140a011518514050115135
  | 5, 0, 13 => 0x30a25010453a1d0501045140a0419185031c010426514050419135141d01041850327051604503051604265140a1c01045030a230104503050104695141708010450a012004185140a01045b503290504195031f0104185
  | 5, 0, 14 => 0xa2d01046b52b0501041b503290104185030a0801155032b0104185030a3001045142905011550a051604335030e0504195170504191b5036a1c010450a05041a1950a3b05011550e0516041b52c0a051604503170419185
  | 5, 0, 15 => 0xa050104335030a0804195031d0801045140a052a19514290504195140a010468503100501155030501042650501151a6c5030e0104185170104181b51d3b05010450a01041a18514050104075170501151a514010418135
  | 5, 1, 0 => 0x140a012a1851429010418503100504195710501041b5140a0801155031d1c16045140a30010450a3b0104185030a700418503250104265030a6100195036f0501045141705160450a056e041b5031d0515195032b6d01045
  | 5, 1, 1 => 0x36101001350a0515191b51d0501151b5030a74041850a0801041b5030a600418503056004135730a055e045030a15191850305010472503051519135030a01044d5031d0115185030a1c0115503541c0104503080104135
  | 5, 1, 2 => 0x560501041b50a76050104503100104185110a080104503751c010450a0504421b50a6101001b51427050104514050104265033e0104005030a044218503050442135030504411950a0560041b503170515425030a3d04005
  | 5, 1, 3 => 0x33e0516045030104411850a0115181b5050115131b5031d0419185030501047950305011507540170501045780a0801045030a1c04195031d1c010451705010433503011518135030a0100775140a0804195141d0801045
  | 5, 1, 4 => 0x32908010451d0504191b5
  | 6, 0, 0 => 0x7b030a0501046031d051601046000a0516041b5030a05012204600030a1604185000305160413573030a0516046030a0501157a62e030a050104640030a0501046030a050419186030a610504196031d050104186031d610501046030a050104336030a051c01046
  | 6, 0, 1 => 0x30a05010477600030a05042451403170501046030a0516042460a050104181b60a610501041b6037e0a0501156036a0a050115600030a3d050457d030a05010460305010418136030a61010418603610501041360317050104006037c0a051604600031d0501045
  | 6, 0, 2 => 0x36a1d05010462e03170501046030a640501156000a0501041b52e140a05010460a051601041b6031d050104266140a050104336141d0a050104600030a010418573030a05010460003170501155030a1601041860305160104136031705010415600140a0501155
  | 6, 0, 3 => 0x31d640501046037e0a0104186036a0a0104186030a0516041b651030a010418600031705041950a0501041b376030a05010424600140a050419500141d05010454e030a0501156000a050120045030a3d0501046037c0a0501046037e1d0501046036a0a0504196
  | 6, 0, 4 => 0x30e050104500170501041b5000a0501041a503810a05010460003170104185030a800104186037f0a050104600140a0104185001405010413573140a05010464e031d050104603643e05010467e0a0501041b66a0a0501041b6002e0a2d0104500032b0501045
  | 6, 0, 5 => 0x30a01041850611030a0501046000a3b05010454e0a0501041b62e030a0501156030a050400196030a380501046030a2d0104006031d0a05011564e030a01041864e030501041360a640501041b6030a640104186036405010413678030a051604614030a0501156
  | 6, 0, 6 => 0x31d051c01046030a010400186030501040013600030a057404500030a0560045030a052d1604600030a051519500031d0501155030a4c0516046030a05041519600030a080104503751d050104600140a05012a5001429050104514030a050419614031d0501046
  | 6, 0, 7 => 0x30a6105160460a050104151b600030a01151850003050115135140a0501041b6030a010415186030501041513614030a0104186000310050104514030501041360a050104001b62e030a05041962e031d050104600030a6101005784e0a0501046031d0a0504196
  | 6, 0, 8 => 0x30a012204186030a050104836030a0501046b6030a0501048262e0a0501041b611140a05010461d0a0501041b6030a057401046030a4c0501046030a0560010462e030a01041862e03050104136000a0501151b5031d0a010418600031d0504195030a051604186
  | 6, 0, 9 => 0x37c1d0501046030a610501046030a05165e046030a050104846000a0504191b5001d0501041b5140329050104600030a0419185000305041913500031d010418500030a1c0104500030a051604578140a05010460a643b05010462e031f050104600140a0801045
  | 6, 0, 10 => 0x140a0516045030a0501151b6030a05042a196030a640104006037e0a0516046140a052d01046036a0a0516046000a0104181b500050104131b50003050104075030a010418216000a0501151a50003010418135030a05850104634030a0501046030a050104186
  | 6, 0, 11 => 0x78030a050115634140a050104651030a0501046030a01042a18603170501041860317610501046140a050104186030a050104266140a610501046030a64051604614030a0801046030a0501043760a0501041b86600031705160452e0a052d01046030a0501047a6
  | 6, 0, 12 => 0x31d100501046000e0501041b5002c0a050104511031d05010460003050104265030a05800104600140a05010450317051601046140a05160104600030a0515425037f0a0104186030a050104886030a0504191b6031d0501041b64e030a051604687030a0501046
  | 6, 0, 13 => 0x78030a0104186147e0a050104600030a0516155146a0a0501046030a610501006000349050104514030a0516046030a050801046030a052d01156000305011541500400a050104578030a0504196030a0104181b678031d0501046000a050104335030a0501151a6
  | 6, 0, 14 => 0x14030a05010460317640501046140a640501046030a8905010460014170501045030a052d04196031d052d010464e030a6405046030a050115186030a61050115603540a05010462e030a05160467e2c0a0501046031d0a1c01046031d0a0516046030a05164b046
  | 6, 0, 15 => 0x30a2d0104186030a054b010464e031705010464e032705010464e140a050104600030a0501155140a0508010460003540501045030a051601156030a05630104600031d1c0104503750a050104600031d0516045
  | 7, 0, 0 => 0x30a0501045030a051601046030a050104186030a61050104600030a0516045030a052d0104678030a0501046030a0501041b6030a0501042a6000a0501041b500030a0104185000305010413500030a050419500031d05010452e030a0501046031d0a0501046
  | 7, 0, 1 => 0x30a0501155030a05010415614030a0501046030a0501040064e030a0501046030a640501046000317050104500140a0501045037e0a0501046036a0a0501046
  | 8, 0, 0 => 0x30a0501045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc0447f012143c72f9e9e094c54fffc0447825f15285c91b1e094c54
  | 0, 1 => 0x1fc06e7f01fddfc126647fc07f23fe7e7afff01fc03c720707e394cd4
  | 0, 2 => 0xfe0000078bd33703ed6757fffccdc01fc07fff01fc0ffffffb9fc90000
  | 0, 3 => 0xfe03e000742dc9ff92fea9e097c540003fbb87da02217a36e4e1c6830b
  | 0, 4 => 0xfe0240000da02afc7ff9fe1d0b323f14be6a7f3f3d7c0000001e097f77
  | 0, 5 => 0xff7a66e7ffff3f3c720101fee0088fe4a62a78240003f8098000007f50
  | 0, 6 => 0x3e3a78fd33703ed0757ffffcfc00019918742cc8fc7e99b9e397cd4
  | 0, 7 => 0x1991f801f003c7e91b1e397ff7f1f80447fbc0223fdc99b1e394cd4
  | 0, 8 => 0xf1ca66a7801f00006d0157fff838b01b59d5809802203806601fffccdc
  | 0, 9 => 0xfe026007fff23603800601e3f7cfcf14a66a7f013003f92fe01fc07c00
  | 0, 10 => 0xfe07f81ff01fdd3f80fe4ffc97f54fe03f807f25f153fff07161c68008
  | 0, 11 => 0xfffc04478bc0223f800601e3f4cdc0e3400478ff33703816e4e0007c74
  | 0, 12 => 0xf1f80447ffe02bfc12f8a9e3f7cfcf1ca4687f253153c72f9e9e2f4cdc
  | 0, 13 => 0xfe4a42850b93373c1298a81c000000000181ffe5ffd007f01f81c6b32b
  | 0, 14 => 0xe34185f8fd3373ff2ffe9e2f48d8fffe66e00fe0363f80fea942e48d8
  | 0, 15 => 0xfe37f85ffb9ff63fffffb1fef7fdcffffe7e00c0c28007e01f9fffff88
  | 1, 0 => 0xffffffe00013153c50f9a001180270001b9387020c0fffefff95eecbdb
  | 1, 1 => 0x3c72f9e8006800b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5c0007fd1ebeb260e1c064b8d15fffd0007ffffc5695cb5f40000000
  | 0, 1 => 0x5c00affd1fffcc97a5d5ff47fea04201057fd1fc032605e3f9302000
  | 0, 2 => 0xffa10005bbf7fff368e5d5fffad15005c07fffd1fc7fffffe2bfffa000
  | 0, 3 => 0xffa380024409417ffffe2b93070000002fffe6d080016a34a0a6cf8f1f
  | 0, 4 => 0xffa3d00000003ab260e1d49102000c9838701b3e3c7cc971a2a64bdfff
  | 0, 5 => 0xfffd68affffc3832604001ffe2000fffd68a992e0003fe85a000005ffa
  | 0, 6 => 0x287076f9ebe8d9f1fffffffdf500029752d469417b7c50219307000
  | 0, 7 => 0x2ffff6d1e803b7cf5f593072eaedf10007ffe8003ffc5a21f7bad15
  | 0, 8 => 0xc9838707fd1fc0001701fffffa505000297542914bab368e401fffa000
  | 0, 9 => 0xffa3f807fffebe8d9f1e2bfffffff81028707fd08003ffffe01ff47d00
  | 0, 10 => 0xffaff82ffd1ff83fe8fe0bff47f00fffff8affffc003fff5e3e6cf8000
  | 0, 11 => 0xfffd68adbbe0003fe85e01fffffff367c68a992e34544830a0a0005afa
  | 0, 12 => 0xfffd0007ffe8017b7cf421dbe7afac9838707fd08003ef7fbeb4ae5afa
  | 0, 13 => 0xffffd0852b97fff26040019b42000000078fffd1ff8001701c06cfdfff
  | 0, 14 => 0x4201057ffeb457fffffeb6efdafafffffff802e03ebfe8fe2b6efdfff
  | 0, 15 => 0xfffff8ffff9ffebffffff5fffffffffffd7d64c1c38001401f5fffff00
  | 1, 0 => 0xffffff000003457260e1c00018005000028289061417ffcfff56efdfff
  | 1, 1 => 0x3ef7e1c000b801f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 29 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 29 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 138 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 138 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 138 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 138 then wireAt i else 0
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
  | 4 => 2
  | 5 => 306
  | 6 => 262
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe41d3fe5c794fdfd
  | 5, 0 => 0x39fd607639e55ccf39207ca537e3a5eb36050f2a356a32e53502ced734b5958733a7eb0933619ad733115d7a3142a47e30e0054a30d2d2b93087d0602fc3c6682e45371d2dfe65a12dc0d5a32d5af78b2ce3c5992cc1ee642b66a2db2ac522a32aac888a2871ee6927df606c27b801ee2697b06525df3c042568f76423c6cd722394621d2352f7d622b2b23f222639ac21b5d50c2112c2531fd1db2b1f83c3fa1f2042671e2da31e1cdd36261c09ac3c1b2ac1001635af2f156d984514c68b6f11927a61114541110f39930d0cba207f0cae72f50c8e1e120afb9ab90a098d9609c8234f08bf6c3e064706a404bed66e033abe2902f6c3d601f2ea9a01956e55
  | 5, 1 => 0x6eff0b5a6ec17b5c6df9bfd06d9dff646cf22bba6a683d3e6a6279476a3f098c69c9c4ab69788b9168111a2b67e3cb7067c3e0db655260e763f25c0d63a4b498638cc47f630abeaf62594d15615b8a6360f2cdc65fc4b3415f088e455eeb8f225ee665c65aedabc0577906125727b52f570ef66153998574536757335352b3f852e9da2652971733522e8dbb51b64fde516eba174e390c544e092d784d1a4d744cf391774ba5da444acd79054a67878649be570549841e5748c179d248af5d53479467c047406f374704b69346c34c4c4596788c451f143f418c2a68416afacb3fa8dcff3f9a6a393e5066413d85cdc43c3431da3ac8b2e93ac1e69c3a5add39
  | 5, 2 => 0xa11ea6ada0dd3c66a06356789fb893d09f5476129dee7d889d95e4829d35c0fe9d2df7a29b55c7a89a065f109960bfc7995b6fcf9742b3489685af1d9367956492dda930922fadfd90bb2b74906280308fb6c79e8f43f5938f1cbef18dd2cdbd8d8b89ce8ce8e0078c5812648b343551899939578946aa64885206a287c14448864426f985e77136847d056b843fdd798226d54f81f9508681663ba080b7ab8b801dcf977f9a6b5c7eeeacd87ec444677cf4d4877c2e8c387b97dc4c7b87017b7b26855a7b0cbde97aa7f80e7a62361e7a1301e779ed0b5279d197a079b3e26b7825724278134b1174d5546d7486f4ff744b2e5470b27d537021c75c6fd27295
  | 5, 3 => 0xd3b39ee0d384820ad2764d4dd139ec44cf609c3acf54b633ceef6877ce76407ccbdc3b09cb373542cad0e089ca9b2298c9533b61c83d89f0c5fb9ad9c5bf4cbdc57dab24c55144efc3a558fdc346c10dc2bf32c0c281578ac1df1102c1a5e81bc16f853cc0e11911bff72b5bbf2a503dbf1b8695bd119adabc713771bbc0772cbabbae52b93b52c3b62fd32bb59fecddb2dfd825b2a93deeb1ac60bbb0261a32afd380a4afc866daaf5dab68af4377c3aeb8e09cadffa6b5addb179babb54808ab88aa31ab6e768caa8483f1aa0d13c0a9b7d1e3a957b016a7ea258fa70b9efda62c3adea5e2e6eba5697d20a52812d9a393dc61a35a09aea35687c6a14c18cf
  | 5, 4 => 0xfdb93c9ffda9df5bfd5fb43cfd3eead8fc6186b5fbafedf1fb3cc0f1fa0cc3d7f96e662cf7ba6c8af6aa6f70f38a17b0f3261c64efa466ebeea789b8ed0351abec37944aec24a4cdeb6c2432eb1f57caea0248ffe91e897be8edff9ae7d28a32e79e3ee7e793b512e6cba475e54f2d5ee32763dbe2d6b22ee225196ae1626cf8e085f5a2df866f60df5a4053dcab91a3dc5ba00ddc23d8d6dbdd0898d9f00b22d85485e0d824ee70d818a8f8d69c6f61d6166aa4d5c4d36dd57c9da6d4dae5b7d44682d9d3cdd285
  | 6, 0 => 0x3d7cca673d08c2323c61b9213c111c863c031f573bb10e333aa3c6ac37b848e435ba1b5e32abd2bd3262073832453be531d366d82e91394b2dfe65a12ce3c5992c0434fa2b4844bd2b02e9f02ad5bb5b2932dee326f831bc2659db2825dd97ca25905e7a254a53092485f8792394621d2352f7d61e24fb241c4a31131c0f70781bda94ab1b3fc8261831440d1760dd5a15f3423f153da8bc14c0c9a412c3ee3b12bc9db91249c6e811927a611156e99b10aca41e10710c500ffabc5e0fe011240fa80a5c0f2d56380ed4e76f0e50dca60ccf06a10cc71c2a0b0410e40893e0840728131f04e9a550046f0bf603f2196303de45710354b9ec02faf5b5003c1023
  | 6, 1 => 0x78d1490b7878b0057669934975a9ceb2744373fa73f63aaa73a32292737c8a957325903172c2b7ec6f149ea96eff0b5a6edab9be6ebff4bb6e2182756e01e2966de3f2776ddf7d246d263ee76c5436476b454bb36adaf0ae69b4de3968c866b267d0e45867d0cec2663d2296661700d465538739642975e763cc237f62457c065fd736de5f214d135f12804e5cb2cf545c4907235a3bd4ed5948ef4b57227ddb568a494f56438df555bbd1f4551d18f754cfd6d55496adee53083dc55246f92352018dc151d0eb2d4e872d3a4e181c254ca333594bae297f49ca2f9e4973cb5a47cf14f844a985df446534ef44608fe243b39c2b3f9a6a393f1df3553ed52790
  | 6, 2 => 0xba2e0454ba154586b17c39cbb14e5d99afc2ea08afbb20acaf339d49aeadde77ab525bfcab07f9e6aa3781b6a96ded2ca912d827a82ef62ba75d78c5a6bd2373a6a2efcea5e2e6eba3f876e6a3e41fb8a3c9ec13a13b8999a0a32fcd9f9f38c89adf2fac997e9dea996aad23970843d39553c75a94953909941ee1eb9375d0cc91f62c1391bc354e9191d6eb91225c2090aa02728ffb421a8fd40b788dfb50e08d251d198cef5f288c5f2bff8bf2a1508a68fb878a3b6098869f6fdc863cd907861e251484d010b88289d7c082092a6e802b286e801dcf977fb17ead7df95a5e7dac210e7cd87af27cb261947c76cc327be4219c7b10204b7a847ae57a374195
  | 6, 3 => 0xfab4a6aef8bef261f54a12e8f365db08f283035ff19f332df193dbc8f150752ef0ed9ce9eff69d78ef090bfdede69525ec090fb3ebabc705eb919360e9a5e9c5e5da9ff9e540dfade4ecff9ee445f68de2ec55e1e25e28a0e129d227e114841ce0ba0062e07f2fdedf4f67d6de1e2226dda2cb66dd9e58cadd1e0fa6dbfaeb30d983dc9bd8f9f269d7c5a0a7d70844bdd4ef8f5ad45bc09ed32be2dfd1cd36f1d071de20ce7d3e72cc832c9dcc341275cb373542cb1e7674ca21c25cc8be71d0c7af0354c635aae5c5933e73c53e9485c4a0223fc3d0cb1dc1ead472c1d0a0cdc1975700c0aa4293bfb70f65bf98b147bef1a836bed2ec41bde63789bc45387b
  | 6, 4 => 0xff793b59ff1c5b1cfea998f5fcf3387dfc39995ffb295814
  | 7, 0 => 0xf150752eba2e04546e21827544608fe22932dee32659db281249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd020480d9003101c04c820360990406c800880d900710180080101821024060001840c0062081800c41010001c2060002840400608808000a103821824060021040c0003080800c11030001c2020032040c0001081800021018418240600000004000000180008101000822020020440c000000100000000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x3190a414260a4c00a007298c6094831802200401
  | 5, 1 => 0x7290d0a18102c4108420014a0329a15058b32001
  | 5, 2 => 0x8020605600502194e4000e311c1610980603c01
  | 5, 3 => 0x2940508420005250a82024460018d50262a5002a
  | 5, 4 => 0x9d5200581531ae010141b15804050c0840001802
  | 5, 5 => 0x94b618802200402280b306b21036c1c04a130121
  | 5, 6 => 0xf42820c61986d007000b40d6300c01956b34521
  | 5, 7 => 0x818a030400899b508020480000c8220042148400
  | 5, 8 => 0xc32f20812d0fa210826164806340209a1e100436
  | 5, 9 => 0x1600942100641028318a800
  | 6, 0 => 0x34cc100586318a1414c0298c529426300a500406
  | 6, 1 => 0x298c05a8b289831298a6894a52c8ad3042630425
  | 6, 2 => 0x2990200026514050942b89946629854942509801
  | 6, 3 => 0x4c569820980c5b04a5284a0099486182140001
  | 6, 4 => 0x98659a5630245584a5900202992d32406301a6
  | 6, 5 => 0x31825100662cc262cc16814b681461498a60896a
  | 6, 6 => 0x114a10840530186318262cd01486d0280c531800
  | 6, 7 => 0x8c65a880504c6135a00098c604026098a0c4525
  | 6, 8 => 0x608005
  | 7, 0 => 0x5314a5298c6
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 3 => checkCutEntry dom_53 roots_53 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 322 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 322 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_240 : ∀ i, 240 ≤ i → i < 253 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 13 240 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 253 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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

namespace S_59
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (9, 1), (10, 2), (34, 2), (11, 3), (10, 26), (16, 17), (16, 18), (25, 17), (27, 19), (24, 26), (27, 26), (32, 33), (41, 33), (34, 35), (34, 50), (43, 35), (42, 58), (48, 49), (48, 50), (57, 49), (59, 51), (56, 58), (59, 58)]
def r1sG : List Nat := [0, 0, 9, 10, 34, 11, 10, 16, 16, 25, 27, 24, 27, 32, 41, 34, 34, 43, 42, 48, 48, 57, 59, 56, 59]
def r2sG : List Nat := [1, 2, 1, 2, 2, 3, 26, 17, 18, 17, 19, 26, 26, 33, 33, 35, 50, 35, 58, 49, 50, 49, 51, 58, 58]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [65125579030785]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 74
  | 6 => 22
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x392702c3
  | 4, 0 => 0x8d4a0feb6c3b42714d26cd52
  | 5, 0 => 0xd8cd81a8d88f1b14d4c054a7d0fd7416cfdefb5dcf7a8456c9e93b37c5d5c317c465150fbeb0c851baebfd49ae96ff96add9cbf9aca5508aaae9aaffa576a76f9f931f3a9655f3dc91fffc538e23c4498d9da83e880f471d85db9c4f8587c492810f99d27d3bef657c8380467a2f5a5a6d98eeb66a367190670c46a464d0fa6d6371342b60f1bb255db4a34c55a05f765505d36753476869518fca97503c5d744458468f43491dd842a5390741b591713e191f7b3de31ac039760cc4327ba01b31a80ded310a56092fd272bc270b996a2061a4831c2b91e0192361bb1715e6001390a3970f6316090d4100500bb75ff108b4e6c404debd0d04ce12e101c0a8d1
  | 5, 1 => 0xf9565e14f6e1d746f508459fefef908cec490353ec442cc4ea3cd0b4ddc13115dd599b34daa0882d
  | 6, 0 => 0xff8168a2ff13f26ae4fac21bcf7e460ec093b47ebc640ccdbc5f363ebc079af2b5f0be62a967b5099113e54382cd38847d6da2187a230fa47407ca1a5bafac8c43cbfcf33d56226338da78c02bc8477014446f530d6ebd47
  | 7, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f00000f00f0f00000f0f000fc0c0c0c0c0c0c0cf0f0f0f03030303c0c00000c0c0000f000f000f000f00c0c00000c0c000ca0a0a0a0a0a0a0a
  | 0, 1 => 0x303030303030303f0f0a0a0f0f0a0a00f000f000f000ff0f00000f0f0000000000005050505f0f0f0f00000000e0e0e0e0e0e0e0e0000f0f00000f0f
  | 0, 2 => 0xf0f0f0f0a000a00e0c0e0c0e0c0e0c0000000000f000f5050505050505055050000050500004040404040404040000c0c00000c0cf0f0f0f0a0a0a0a
  | 0, 3 => 0xc0c0c0c0c000c00f0f0f0f0f0a0f0af0f03030f0f0303c0c0c0c08080808f0f08080f0f0808f0f0f0f0f0f0a0af0f0f0f0f000f00f0f00000f000000
  | 0, 4 => 0xf0fc0c0c0c0c0c0000e0e00000e0e0000e0e0a0a0e0e0a0ac0c08080c0c0808f0f0f0f0f0f0000f0f0f0f0f0f0f00f0f0f0f0c000c00
  | 0, 5 => 0xf0a0f0a0f0a0f0aa000a000a000a00c000c000c000c00101010101010101b0b0b0b0b0b0b0be000e000e000e00000050500000505f0c0f0c0f0c0f0c
  | 0, 6 => 0xf0f0c0c0f0f0c0cf0f0f000f0f0f00f0f0a000f0f0a00f0f0f0f08080808808080808080808
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x85007418214041020c04
  | 5, 0, 0 => 0x28200f2159302240540e085015960214055cc085014a30250f528c096014c08501552821544d4a30201252820c03d4a085011540c0803d4a38500d53021402d4a0890085
  | 5, 0, 1 => 0x282905015930200f52821630162302240584c0850160302140528c154354c0857c0578c085014a38215452850c0354a74200f540c140354c085700529b085015a3821405
  | 5, 0, 2 => 0x28e089015930500d5402140214a32a1405282140a55938214052a8083016230200f52821435144302140540c085514c0850275402143014c085980528500d214a0899405
  | 5, 0, 3 => 0x40c089014a32f16e564c085514a328b40528c094494a38200f510c0803d590850c0528c080b15a302140588c140354a302ac0528c2403562382140528c26a014a0855085
  | 5, 0, 4 => 0x88c085514ac82140529d0850171302140528c089c14a3022545642140214a3003cd5282243015930502e5
  | 6, 0, 0 => 0x28c0850146010302140528ca0214062b4302140600a30500d500a382140528e302140628c085b4062b3302140600a30200f528c08502e628c08500f6022302140500a3022405019302140528c0891406
  | 6, 0, 1 => 0x28c08500d628cbc2140600a085008500a302154500a0850c0528c0850306
  | 7, 0, 0 => 0xa3021405
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f03e7e07e0e8f28f1ffeb97a00a0079979b2802801625624
  | 0, 1 => 0x5c35c3fe97e90334327f81f800004e5fff8042cfacf807e07f
  | 0, 2 => 0xfffb1a59f59f00003069da9db4c04c001601600f00f1fff634
  | 0, 3 => 0xa3ca3c7fff9f3f0ff0f479430fd0fd07fffed3fffcf9f81e00
  | 0, 4 => 0x37d1e5042c02c01625624a10a107fffe43fffff9fff478
  | 0, 5 => 0xf32f3658958928c28d0982983fd3fd3d9959b00b40b7e7de7c
  | 0, 6 => 0x1ff9ff8ff2ff67e97e93ffe861421420
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x170007f47fffaf3af5ffe285ea8ea06106103aa3af46ae6a5
  | 0, 1 => 0x143142fffff94f7cf7ffd1fc0000cad7ff8003fffffe02e03f
  | 0, 2 => 0xfff00075e75e8000f7f95195aca8ca06546568050075ffe6a5
  | 0, 3 => 0xebcc207fffb97faff8bd78420ffcff07ffff97fff081fd1840
  | 0, 4 => 0x1ff5e7503fa3f81ffffe5ebceb07ffff03ffff81fff840
  | 0, 5 => 0xf77f728000003083080000000357352e106100000035d79d7a
  | 0, 6 => 0x1ff9ffafe8fe07f47f03ffc840428420
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 53 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 53 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 53 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 53 then wireAt i else 0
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
  | 5 => 36
  | 6 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xffe94be8f6b04679f0dd32ccea6bcc84e296860dd8cbbff0cc833fdfcb6b9426bbf5107dbb78fa15a8e45ad48c7577068b9194f97c70f5d1795292f674bf188e749ec1f0730a82926d3f2b766a16636e641c84cb6216d57f5314be434d507cb84c9a5972480b13b744c40fa4400634443dafc7e22f4793972eb3dbda28402ab7205d02070f0260ba0ed2da210e2ff8a7
  | 6, 0 => 0xebb17d13df9b2bafdd329d31bb341e129d544d899374a8b28c1e741e89a9dbc078f12a1a771306256ecbae436cb2dc48638b81de4638bc03104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc110106101411010e10102101c410100001000000a101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x87512761641221361512415134213210
  | 5, 1 => 0x8001
  | 6, 0 => 0x2111222221222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 1 => checkCutEntry dom_27 roots_27 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 74 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 74 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_0 : ∀ i, 0 ≤ i → i < 16 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_16 : ∀ i, 16 ≤ i → i < 22 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 16 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 22 → Z 6 i = true := (range_split z6_0 z6_16)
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

theorem low_61 : Lower dom_61 roots_61 goal_61 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3333333300000000, 20, 52)] (by decide +kernel) (by decide +kernel) low_29

theorem low_62 : Lower dom_62 roots_62 goal_62 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5500550055005500, 2, 10)] (by decide +kernel) (by decide +kernel) low_54

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 2), (5, 1), (9, 1), (10, 2), (34, 2), (7, 3), (11, 3), (4, 6), (7, 6), (14, 6), (38, 6), (10, 26), (12, 28), (14, 30), (16, 17), (16, 18), (21, 17), (25, 17), (23, 19), (27, 19), (20, 22), (20, 28), (20, 52), (23, 22), (24, 26), (24, 28), (27, 26), (29, 28), (31, 30), (32, 33), (37, 33), (41, 33), (34, 35), (34, 50), (39, 35), (43, 35), (36, 52), (38, 54), (42, 58), (44, 60), (46, 62), (48, 49), (48, 50), (48, 52), (53, 49), (57, 49), (55, 51), (59, 51), (53, 52), (55, 54), (56, 58), (56, 60), (59, 58), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 5, 9, 10, 34, 7, 11, 4, 7, 14, 38, 10, 12, 14, 16, 16, 21, 25, 23, 27, 20, 20, 20, 23, 24, 24, 27, 29, 31, 32, 37, 41, 34, 34, 39, 43, 36, 38, 42, 44, 46, 48, 48, 48, 53, 57, 55, 59, 53, 55, 56, 56, 59, 61, 63]
def r2sG : List Nat := [1, 2, 1, 1, 2, 2, 3, 3, 6, 6, 6, 6, 26, 28, 30, 17, 18, 17, 17, 19, 19, 22, 28, 52, 22, 26, 28, 26, 28, 30, 33, 33, 33, 35, 50, 35, 35, 52, 54, 58, 60, 62, 49, 50, 52, 49, 49, 51, 51, 52, 54, 58, 60, 58, 60, 62]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 10
  | 6 => 398
  | 7 => 616
  | 8 => 167
  | 9 => 16
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdd39f734d4ab8b88b7bad9f3aebb359d922f030b60cbe1f03ec6261c16b6fe42105dadcf0f59db34
  | 6, 0 => 0x28ad6650287dd3ea284ff25e27ea06e225be2f8225864fba253723a525355902249b79c9241ffcd1239c538222e691032195415a2185979320f8e8f7208afe7620167f3e1f0b83781e174ade1d6a2abe1ce116831bd424d31b9191251b5df9921b2613101a8897791975484819738359178b6ae2172f7b8415df752215be00a71486516113e4a1d71345b92712e0cf3c115fa391113dd67910ff56e310d26b11109e6abb1098e5d60f256f9e0ebb4f0e0e818d100d0a60820cf9cfce0c4a0a5c0c378bb60bff3bca0b5f40c90ae7ef050918244f0684d91a05b3648904a48fc504502a4f03ef36bf0370d01e02e9e57102c9ca08026ae9a1023f8c5700ffce29
  | 6, 1 => 0x4d7ddd924d2a24134cc83f594c5ca3f94b3d4cc34b2681e14b0c42ab49f1bf69494f5f84481f6711480361df47b8b02e47aa693846b7520f4611a6e645eef59445187c3644ec184b441940ce43ef79514318995042c9bb7042c9204d42aee11741d36d7f41729d58412237fc3e1f1fca3d7ac91e3d6089e83ba514583b8ad5223b5af92039b11ba138a4bd1a383a77d137f6182e36bcf3ba366a30bb351c8c7934e9ae083445ac7833767f39336a308a32aeb23c3267de9932530d613190fe9831224bd430de5e0a30ad829e307f7da32fed5c022f8ef9c22f8e7add2f1e37282e7699a92c2d59f52b5925ee2b5537592a55535329c6a07a293d49e828e81bd4
  | 6, 2 => 0x76a973a0768850e3767b9d5175300ff774c6941774b7f92372475c9a723f2ed4709fca5e708b5fec705b83ea6f57915c6f2dc9df6f194c076e3484aa6c7981376b1be6d66a0153b269ee5fd469311f1d6929058e6925ecc268dcd7ba68173376680de50a66c925b066892ed86618a84d661467a164ef6c2f6452d5f8640214a562fe420a62dfa72961c3c7a1617a335e605add075fa3dfbd5f0d90dd5ce704d55c609c625c0439a35b07ffd45a6b7ab35a09eae259c5e2d259b8c20b57e6fbda57101bd955fe9ae455ded4255521b61454761e8b539aae57512a565f50fc8010508ae56450757433506210e74f72cf644e54bd934e24e1914e10df794df7eb2c
  | 6, 3 => 0x9e64135e9e2c253c9d8df6d59d70b2ea9d0de2189c1a15d69b37aa999abb8a289aa9c5149a8d18299a3babdc9a254cc99972d538990a90779845ffaa9676002a95d198e095521fb29519ca5f94ff8b2994cfaf27947f766c94468466934c3598926b5a2890977c2c8f9126868f85af878e0912878cdc78a68ca585d08b9384e28b5ca17d8ae2304b8abac17d8a7127c48a3672408a06dfda897312d2892fffd9891e1227881e7ee48782303b86f928d586dc0a0886be64f2843966ac8305193681f48368806006a28028e7c57feb3d6c7e2bc4ef7dda45bd7dc54d127d8e09817d5d30c37cd45a437caf1f007bc75a0f796617bc779af487777bf3f97721d81e
  | 6, 4 => 0xc9843d94c6960b02c65f92ecc5f9dab6c5639d57c4352392c3ae17b5c3412ffdc33637b6c27e1644c18d6115c15f8bb2c15d8513beb73b7dbe5dd877bdb368e2bce75020bbf7cea5bba6b7e6bb41cdfbbb1fac09b9a2143bb919349fb914d3edb8f61074b8586234b6025ef2b5f9120bb5d89775b5cb4dddb5af7852b53f94bab4b16360b47048c6b25b95e7b242d147b21a5a96b1e7e448b157c34cb13d8b2eafed5dd7aed6390fae146348ad73f346ad226554acb1290eac3d8233a96ee157a95ee315a8f3bc56a8cca4e4a8c957a0a89b8151a705aa9da467409aa450fcbda43c2b85a3c955bda2ab43eca27b67eaa27b47f7a12a1841a081a8579e7eac04
  | 6, 5 => 0xfa0d880df9cea60df8e1ac43f8dc514af7a9f0ecf73b76fcf6e568f1f6d1ce50f5dedc51f22c196af0534097f019aeedea0a5b69e98336bbe90b3c2be8fa658ee868b379e7c65394e6801e89e64a994be55a9548e4ee0285e4ae5858e47b79e7e37d8f58e36b4ef4e2666d61e125d527e0c0eb3ce07de548e0620ad5de5d6633dda84d68dd86e255dd4aacc7dcdc3a88dbd77df8db7ec715da01c932d99085a0d8b0e631d860b5e2d84cbec6d8327f90d802a38ed7ef799cd77804a3d4d0a61dd3938089d230464fd1e48fdad12fc961d0ded2a9d0968296d009bd4bcff6e7cecf2476aece05edd2cd9e00bccbfd266ecb4742dcc9d019fec9c0c485c9b77f35
  | 6, 6 => 0xffbaf608ff7b3ceffe96ee08fe6d47fdfdfef95afded5b0efd6e96ddfd52bc6afc80ee86fc43f5e7fbeffdfefb2920d5fb16a15afa7b2db3
  | 7, 0 => 0x1d1e19bc1cd5a4881c34d9931bf318101af5031e1ab65c491a76b50e1a6dd1431a69fe841a4881dc1929eff6185ae1601840553e172af90d16bb6f0016ae4cb716a0d74d154105961515e261149a4ea1141c073513c0ad1d131b153c12d4145e1282c5d21229efcd1227f09d120d46c71204e72a11befc9d11319c9310e31f4f102dc9f80eeac9300ebbdfe60dce9db80d1a20270d16ec7b0bff3bca0b1cb3f40a668a080a3a77c009a59ca2099bb6c1092ebe40082470f70822c4d2074a9e190709560f0681f30b062c153d05e1281605a82a2b056c7bd7055c8b6404cd92c7042b32e203a7a7ad0370d01e0241f42c020d503800d1a74d009978f50022e4f5
  | 7, 1 => 0x3d3c97f43cfa499c3cf888fe3cbb9fe43a42a8d23a0ecb5139a5a9a639a4c2673904deb138f9f1d038b3f81738a1d70b38010c163722863a36bb1df7367fe06b36727dff36263f93359ae37e342d343833f8b6f933945ad232e0ac81319b7248314ce6a1311656bb30d126632fe2e0532f0fe7212d3658d52cb0bae12ca409f32bed68c52b27e2c52af61e482aafe6892a55535329d53e9629c7eff6296be617293e10b428641b1828226dd128198a06272d467d26c045b626b0113626817b752679978f24deb01a24d6b1d0244c901023efb98523c4c63822f2275b22e9b86822db430d22460764221a04bf2197efbb20d517322037f8751eb906901d7f29a8
  | 7, 2 => 0x542a9fec53fa4c3e53e68058534c3a7b52b710ef52446afd514d96cf51451f355102dbdc50fc8010507d8f7150757433503e3f22502f03ca5011dd494ef588884e6efcc94e6a9c174e54bd934e24e1914e1c7b884dada4154d0203e74cd391e84cc3be474c42aaa44bf1bf454b9e16244ae58e0c4a2b4c9d49d03e87496ed6c648de1a5a489f703e4798997146a5aa934695e5d2462496f0461cc42045b5059c4586d26a454cfb22451733524512459e4504bd6644b1d3e7432ead3942cfc30942c9bb7042b870d0426dcc12423d3c4e4206f1384128248d408655d9403aa2ec3fd81e2b3f96f1e83f22f2653eebff8f3e6d3b833e1f1fca3dbf727f3d9cb169
  | 7, 3 => 0x6e899a276e2912af6ded31a56da19bfd6d8847ba6d4541c66cc879026ca5bfe46c24c7d46bc4a6676b9ca6a46b43aaa66ac5e76669b46fdc689eda7668761636680afefb67860e7966c925b0664bccff64f9521064a6aa8e63b72ebb63b09b5e63965c28638697676376351f63668026633e4e9d62387e7860c0314560a3fb55605add07600403e25f7332555f4dc8b15ef7a2cd5e790f115da62f275d97f1e35d915def5bebd32c5bdaa6275bb55b165b791fcb5b3d47a55acd4a505aca5d735a5f46385a0c64f759feb08459d2e09258fabdf657d3de6e5783f434571a8f8956e3293f56ca5f765697767c561119865604e29b55eaa36554e35c90548cc5b5
  | 7, 4 => 0x8bbc70aa8b34a47b8a35f35b8a25c7cf893a73898820d24187e29fff87b79bb98781e1948758335f86ed1c24867b9833862e5fd985a908c1856cdd14855258d8852dea2884bf9b8583eaedc783b377ea838c6a06833c7e9483254c6882e54302828b485b82585248824ee7ca81d6cb138167be34811a9ba17f8b9f887f0e00867ed8fee57e78efae7e5eb0787e2ed4767c9f7e7c7ba061757b8ebac67a0be2f679c469a479485f67783fe09f77b2125f771ec3d2767b9d5176554d02764a9339754e913975300ff7748db012742b12507348088d7242db887217b12271c6dce271c5b78b712d46227098f8c170499e6970430df46fdf567f6f57915c6f2dc9df
  | 7, 5 => 0xa89b8151a884b31fa8812645a84a90f6a8255610a81c90b2a7ed6f8ea6ae2eeea5f20077a5669223a4b7b929a462bf88a3f6d802a3e70f89a383d1a0a26028aca24f97f8a21e9bbda1939d90a12cc6a2a11a44a0a01086a99ff3d51f9f7bf9f09f487e6f9e44abd49d3f16bb9bea9eb89bd7494f9bc9b07a9b8e2a269b2dce579a56ee5699a5f27998c6984898bce30c984429e7982a7c9097b2375996dc14bf96305e1095965e40952cb06293810ddf9354c184934c359892e07c9f92c45f0792a884949199be119098f311904504a79037a29e8f9126868f2f8aec8eb931e08e7fa0178e39c6d18e3270a98e1df7b78dfb48c08dfa8a278be51f988bc200e8
  | 7, 6 => 0xbf1c6dbfbeeea0dbbec1af2dbe931212be0af635bda5ba88bd63b217bd318850bc45abcfbbc07883bb793359ba6ddb7aba1aaad3b9d77fb9b90d0024b8a39b79b88ec8b7b801bb90b791368db780781fb6eb0984b6b913f1b5af7852b57154edb5453068b4fa81aeb4b16360b4ae3bd5b35f22cfb345a3a5b31bd1c5b31142b1b2f591f6b2e9c169b26f73fdb236deadb2069b61b1fcb580b1b80fbab100ccf0b0e7594fb0b3c1bcb07bdb3ab03a9b5baf8ad50eaf757693af6a54ceaf470c66af293e55aee9412baee7910eadcd7a96ad61bd40ac2bc6f6ac203c81abf7c5d0ab00b1adaaf7e2b6aa816580aa01b232a9a87301a90d5b2ea8e6f272a8b16bd0
  | 7, 7 => 0xd66ede3dd5fe0fffd5be448dd5b41e40d57f7a4cd5340983d4e9720fd4e6c38fd43e7fbdd3eac63ed3cbe778d388e184d38539cdd34c97d7d2f50777d2b65212d20b4ee2d1d941e4d1cce4d6d1816841d0e09d4ccf118c2ccee27a34ce6b0b63cde9947acdc9ae37cdc18071cd18a10acce0ba88ccbf29a0cbbff8e5cb3c41cccabe2c2bc9afe55ec93615f1c928a34fc8cc4763c87d6749c8047a66c69961e1c66f5291c5d82793c5c3c263c53b428bc505a12dc4e44307c42d8921c3845038c2cf312ec264e8a7c1d21335c16eae9ec11eff5bc110ea0ec0d4aecec0bcfb74c09fd083c06ea933c061f6c4c03ddbb7c01b2cc0c00ee3cbbfc580dcbf52f044
  | 7, 8 => 0xf047ce9cefc142ddefa703a7ef8454b0ef5ebb5deeb53332ee60f2f9ee2e8df6ee28865dee07bedced929b2bed2ee0bfeccbb1a3ec3a96cbebeca87fea777e3ee9d791d3e97deab7e940a7a9e928e2c0e8e13f4fe87d8fa3e6b6f618e6801e89e626c786e61c5f1fe54f234de53126b1e51c9ea3e4ae5858e49b8b00e3d77857e3aa85bde35fd703e2d3a5bce2d121b1e2cbffe1e2a3a791e0b4305ee0620ad5dfbfe2c3df81a140defd49e9de8ede08de0de5f8dc8e32f7dc13a579dc0d1a39db94eee6db73afb5db6fd9b3dad14fd0da5b5082d8b99ce2d869e4eed825c4b2d809fe43d804a941d7f9dca0d785b8a2d77bd2c1d770e5e0d75e8d0fd6780026
  | 7, 9 => 0xffe99237ffae985cff60075cff4427feff0a3806fdf3875ffd88ea39fd6cfba0fd52bc6afd22e068fc1eeddafbd43f20f9f0e2f7f9cdc7b6f9bd187cf9b38880f9986142f98fd556f983ac7ef983276ef907fec5f8ffd0fff8ec2452f8d63a48f8b945e1f85eeccef8356f53f74c0217f6cffb88f6b5bc52f635a2a4f5d4c644f5a26864f4f9a7e7f4619775f37209e4f2dcdf74f1ce1097f1167821f0f73096
  | 8, 0 => 0x64432f3f6438425e633f5ca46013f4555f938c875ed2ab605a910ab55593a3e153d943355360be5f4f85907a4d8457f24cd640494a258bc547732a214307780a42de0743417604ab3fd89f2f3f643da43efe3b2b3d7b1e3a3d4337b83ce83b323c79d3023a2919be3a1aa6c2377463e735a8333934e3ed3034d1c21a33611560311f78a42ee5f83b2d8044ba2a82788c28910cf827819342268e2ccc24f1d90e2373bfe121f40ce01f8bbb851d0c61251ae554351ac2a53e1a1563af189246be1723715416ed244d14f312d4147ef8371439cce4141f8fdd13b478a211f546a610dfc44d0e9e27910de1f81f0ba05b6306d33f740342f9cf02c4093000f26ece
  | 8, 1 => 0xb3c7f7b0b22b6cb2b18aa1bdad70b361aa6baa8ba99d0106a9167547a906a98fa8fc3611a77db8c7a61c3eeda558841ea3bd12ad9e86591b9bce994c98fd6fd798c6984897e4107297631862958aec4594ea215093494f8992a884948f0950aa8ed4acb68ca1ca418c0b847c89b75f9f87abe572859d96c684fccbd184135e95822179cd8128f3f3810644fc80b185227f2d59fd7d82bb8b7b7c8fb07ac3e1087ac297f579930e217596bf2d7515aaed74e1c74f73a4843a71e3fb217162e77e700149d46dbfad186d7b8cdc6cb455396c66751b6bc4a6676ad542766a20792e699447e768db01f767360e8c6722ad006580f96064ede01564d6e24c644d1520
  | 8, 2 => 0xff0a3806fdf4a2a0fc1eeddaf98cef47f8ec2452f8dc5f91f8350b36f44d6af7eecba126eb406b8fea36d74ae8a202a5e5f93c5de44b50b2e3e1ec07e3aa85bde2295a12e042b81dde33e284dd44ebefdcf66048d80e38fad7a6873cd6363344d4034cd6d3c303adcff609b7cf64937bcf352890cdef810bca86cefdc982fc62c66c1ee5c6579413c5164b1ebec1ae41bbd7439fb9a45e1db978175f
  | 9, 0 => 0xf92dd199dcc8f24bd43a869fc43bc065c02871debde6d522ba47a138b749d50ab03b1c5f8f8b65ae3ef2c9303e51fe3b242a74e0196926bf167ebc1d0ee8d64b
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaaf0f0a0a0f0f0a0a0ccccccccccccccccffffffff00000000ff00ff00ff00ff00f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeaaaa5555aaaa5555
  | 0, 1 => 0xf0f0f0f0f0f0f0f3333333333333333eeee1111eeee1111ffffffffaaaaaaaaaaaaffffaaaafffff0f0f5f5f0f0f5f5ffff0000aaaa5555eeee3333eeee3333
  | 0, 2 => 0x4444444444444444ffffffff030303030000555500005555ffffaaaaffffaaaaffff0000ffff00000f0f0e0e0f0f0e0effffeeeeffffeeeeeeeeaaaaeeeeaaaa
  | 0, 3 => 0xdddd0000dddd00001111111111111111fefeaaaafefeaaaabbbb1111bbbb11110000fcfc0000fcfcffffffffaaaa000055555555555555555555000055550000
  | 0, 4 => 0xaaaa0000aaaa0000fcfc0000fcfc00000000000055555555ffff0101ffff0101ffffffff0000aaaa0000ffff0000ffffaaaa8888aaaa88885454000054540000
  | 0, 5 => 0x1111131311111313a8a8a8a8a8a8a8a8ffffffffffffaaaaffff0000aaaa00000f0f0a0a0f0f0a0af0f0f0f0f0f0a0a0bbbbaaaabbbbaaaa0000545400005454
  | 0, 6 => 0xffffffff000033330101555501015555ffffffffeeee00003333111133331111f0f0f1f1f0f0f1f1ffffffffaaaabbbbeeeecccceeeeccccffff0303ffff0303
  | 0, 7 => 0x575700005757ff01ff01ff01ff01000000005555fffffcfca8a8fcfca8a8fefe0000fefe0000ffffffff00001111f0f0e0e0f0f0e0e0f0f0f0f0f0f0f5f5
  | 0, 8 => 0xaaaaa0a0aaaaa0a0000000001111ffffeeee0000eeee0000ffffffff01010101ffffffff00000303ffffffffeeeeaaaacccc4444cccc4444cccceeeecccceeee
  | 0, 9 => 0xaaaafefeaaaafefeffffccccffffccccffffffffaaaa88880000000055554444ff00ff11ff00ff11ffffababffffababaaaabbbbaaaabbbbf5f5f5f5f5f5f5f5
  | 0, 10 => 0xffff0000fefe0000fcfcfcfca8a8a8a82222ffff2222ffff55554444555544440000fefe0000fefefafafafafafafafaaaaaaaaaffffaaaa5454545454545454
  | 0, 11 => 0xffffffff0f0f0a0affffffffeeeeeeeeffffffffaaaaa0a00000dddd0000dddd0303ffff0303ffff0101ffff0101ffffffff0000eeee00001111333311113333
  | 0, 12 => 0xffff55550000000000005555ffffccccaaaa8888f5f50000f5f5000031313131313131310303575703035757ffff5555ffff55550a0affff0a0affff
  | 0, 13 => 0xf5f50000f5f5c4c4c4c4c4c4c4c40000111100001111ccccffffcccceeeeffff1111ffff1111111100001111000000000000545454540000333300003333
  | 0, 14 => 0xf1f1f1f1f1f1f1f10101010101010101fefefefefefefefeffffffffabababab0f0f0f0f0f0f0a0aababababababababffffffffa8a8a8a8a8a8fcfca8a8fcfc
  | 0, 15 => 0xfffffffffffffafa00000f0f00000f0f0000fafa0000fafa0303030303030303ddddccccddddccccfffff0f0fffff0f0fafa0000fafa0000fcfcfcfcfcfcfcfc
  | 1, 0 => 0xaaaa0000aaaa0000000055550000fffffafafffffafaffff0000fafa0000fffffcfcfffffcfcddddddddddddddddffffa8a8ffffa8a8eeeee0e0eeeee0e0
  | 1, 1 => 0x5555505055555050f0f0fafaf0f0fafaeeeeececeeeeecec0000050500000505ffff0505ffff0505fafaf0f0fafaf0f0fefefcfcfefefcfcfffffffffafafafa
  | 1, 2 => 0xffffffffffffeeee0505050505050505fffffffffefefefe0000eeee0000eeeefffffefefffffefe0000ffff0000aaaaffffffffeeeeccccf5f5f0f0f5f5f0f0
  | 1, 3 => 0xf0f0f3f3f0f0f3f3cdcdcdcdcdcdcdcd0000000005050505fffff0f0fafaf0f0fffffffffafaf0f0ffffcccceeeeccccccccddddccccddddfafaf8f8fafaf8f8
  | 1, 4 => 0xfafac8c8fafac8c8fefef0f0fefef0f000000303000003030000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0xc030205005040305000f5040302000e50403020d0750c030a050b504030a0500509030205075040302080750403060500504030201005
  | 6, 0, 0 => 0x403021f071e60c030205071560403020b0e15604031d0205196041303021c0760c030205071b60413030a010761a130302190e604030119180f60403020b07176040305070f15616130302010760c030a05071560414030a070e604130301071260411030210076
  | 6, 0, 1 => 0x4130301072b604030605191560403010b070f604030201191561a03020507156041403070e2b613032a050725604130302291e60403020507286041303060717604030a052715603260205072560424030201076230305070f22604130301210f60403020519206
  | 6, 0, 2 => 0x35140302010760403020734226041403330507632130302050760c130319170f60c0302010b076040307170f2260c140305270f60c130331070f6043003020107604130302072f60c13032a05196040302191e2260c0326020519604032602012e62d2c0302070e6
  | 6, 0, 3 => 0xc033b02050760c130306010760403050b0f1560c14030a050760403020b190e63a1403020507604140302191e60c140306070e604140302050060c03020717226041303020129604130339011961a130305190f60c1303380507637130302010760403020507366
  | 6, 0, 4 => 0x4030241192260c0302050b1560403024019226041403020b0e62d2c032a0507604033b020119604030107180f604030205073f604133e020107604030205211560403060519226040302071e1560403020119226130302070e3d604140307170f60c033c0205076
  | 6, 0, 5 => 0x4130339071e6041403061917604030201071b6431303020507604140306310760c140305072b635130301070f60413030a0519604030a01071560414030a052760c0301070f22642140302010762d2c0305070f604130306190e6161303020519604140306270e6
  | 6, 0, 6 => 0x40302050700604030241071560c130302191e604130305192b604140305272b6040302071e2260302050b072560403050b190f6040339014507644130302010760c140301070f604030201071560302070e222560403190e0f226130302071e256041303191e0f6
  | 6, 0, 7 => 0x4140301270f6041403020549604140302180e604032648051960c0302050b196140302070e256041403190e0f6043003020519604032602011960c130307170f604033b02071e6230302010722604140302470e6130305070f3d613030201074660c0302190e226
  | 6, 0, 8 => 0xc140306052760c140302050b613030205074c604130341190f604134b02050760c140302190e60403070e0f1560403020b070e6044a03020507604140302071e63713030205196130306050725604130301190f6041303390107623030240072260411033945076
  | 6, 0, 9 => 0x40302010b1560c0305190f22604032602071e61303070e0f2560413030a0507604031918170f6040302054f07604130305071260403024107226044e03024519604033c02010760305070f222560414030a010764d030205072260c0302070e1560c13030605196
  | 6, 0, 10 => 0x40352021817600040302050050c1303190e0f616300302050760424030205076041303480550604140301072b6140305070f25604030205191b6041303071e0f613030205512560413030201506040302270e156041403060717604030a0519156040306050b156
  | 6, 0, 11 => 0xc0305070f1563a130302010760c0302050b076043003020507604030205195561a130302071e60c14030205186041403020554604030201075360c140305190f60c140339050760c130302071e604130305072b6041303330107604030219171560403023107156
  | 6, 0, 12 => 0xc1103024507604130341070f62d5903020507604130340070f604140302075860c570302050764d130305070f60413033905196040302010b1960c1403060107604130331190f604030a051922604110345070f6040326480507603560205072262303020519226
  | 6, 0, 13 => 0xc032a050722604030718170f604030205195c604033c020519604033b020519604130306011960414030a05196041403060127604133e020507604140302010b60c030205075b604030201075a604030219181e604140306190e61a140302070e6040305270f156
  | 6, 0, 14 => 0x403020b071e604610302180e60302010722256040301190f226040339010722604130307580f6040302051960604030205071b60c13032a070e65f130305072b604030a050715604130302211e65e0c032602076040306070e1565d130302070e60c03020527156
  | 6, 0, 15 => 0x40305072b15604130302014960c03020119226041303022e1e60c130302075864413030205076040306011007604036402190e604030605191861a1303070e0f60c1303020551604130302196360403020717156040302050762604140305192b60356260205076
  | 6, 1, 0 => 0xc031d0205076040306014507604144b0205076040301070f156040302010b07604030a05072260414030201186040306070e2261603020507226140306050725604140301190f6041403390107604130306071e61a140305070f635130302011966503020507226
  | 6, 1, 1 => 0x414030a0507604030a050b1560c0306050715604610305180f604030207181e616140302050760c03020107156041403050712603020507226762c030205076660413030a070e60403071e0f2260413030219346040319180e0f60c1403060519623130302070e6
  | 6, 1, 2 => 0x41303070e2b604140305210f604030b070e0f6040302190e156041403071e0f604030201075b6130301070f25604031f05190f635130302071e613030205076960c0302071e22604030205075c6040305072b226040302450768604033c02050760c030219180e6
  | 6, 1, 3 => 0xc03026c07226040340070f22623130305070f604036402070e604130302076360c03020b070e60c140302071e60413030201546160326020507665130305070f60c130301190f60c035202050b60c130339010760403060527156046b0302076a60403020127156
  | 6, 1, 4 => 0xc13030a050760c030519180f604140339051963a130302050760c130306070e6040302050770604140302271e637140302050760c030240072260c033b020107604030205196f60403026e1922604030205075360c03060507226041303330507604030245076d6
  | 6, 1, 5 => 0xc03520205186710302050722604030a070e1561a140306050760c03070e0f22604031d02010760c1303071e0f60414030a050b60403020b1917604130302073460302050715256040305190f1560403390507156040307180e0f604031d02052e60403020547156
  | 6, 1, 6 => 0xc300302050760c03260201076040302070e15637130305070f604130306191765f140305072b604130306051960403060107156041103024519604130302017260c130305072b60c03050b070f60c030205191560c030207180e604140302190e60414030601196
  | 6, 1, 7 => 0x4030a050b07604134b02010760c0302191722604030205076f604140306052160403026e07226040302012e22604140306071e6041403270e0f61a130301070f6040319170f226230302070e2260c13032a010760c1403070e0f604030205195b60403020121226
  | 6, 1, 8 => 0x414030218176040302050015604130302195860c140302270e604140319170f674130302050760c030507180f604140305190f6710326020507604140331070f6040306010722635130302051960c130305077360c4e030245076
  | 7, 0, 0 => 0x413037902010770c4e1403020507704033b020105077000c140302051960411130339050770403020107192270403753b02010770430037802050770403782602010770413030527190f700040305070f1560c13030201051970c14130305070f7041303770201077041303020507767040375020107227
  | 7, 0, 1 => 0x414030201072270413030205197e70004110302450760414037502010770403020507227d7041103020507227000c030205071560c13030205077c7041303027b051970413032602051970413035202011970004140306010762d5e130302050771a13035202050770c7a13030205197040302400507227
  | 7, 0, 2 => 0x483030205072270004130302400760413038205070f704037802051922704140306050719700130305070f256004d130302050760413030201076870481037802050770413030201076a704130305071e0f70413030201800770004130302311960c13037802010770414030605072277f0c13030205077
  | 7, 0, 3 => 0x403020719180e70c4e130305070f7000c130305190f60413033c0205077041413030a050770c13030205071e70403020519221575e0c030205072271303020507258670403520205191870413030205720770004030205271560414130306070e70413030207172270485140302010770c1384030205077
  | 7, 0, 4 => 0x7113037802050772d0c0302050722704141303020717704831403020507704035202070e2270413038902310770413035202052170403780205071b7880c130302010770414037802051970413035202071e70413030201191e70403020107228770004030207181760403020507212270414030a0205077
  | 7, 0, 5 => 0x2d0c130302070e7041303020107187044e030201072270413038a02070e70004030201192260004130302075860414130305072b70413030107190f704035202050b0770403780205071570414030205191575e0c140302050770403024007228770413030201076d7044e1403020521704130301070f227
  | 7, 0, 6 => 0x413037902051970004031d02050760483032602050770414130301070f7048b130302050770403782602051971a13030201050770414035202070e70414038a02050770411130305070f7001303560205076001a130302070e60c13030201072274e65130302050770c130375020107704030205072e227
  | 7, 0, 7 => 0x413030201077c70413030282071e70414030231050770c1413030201077047a130302011970403050719180f7044e140306050770c111303020507700041403060519604130302190e227130378020507257044e140302010770004140302011960414030205078c70c1303024505077001a14030205076
  | 7, 0, 8 => 0x40302071e2260413030507210f7000c032602050760413030205196870004030219180e60c13037802051970411130302011970403020507221b70413037802012e7041403020519227000403060507156005d130302050765e0c130305070f70004030201071560c1413030605077041303020145197
  | 7, 0, 9 => 0x2d0c130305070f70403020507191570004610302051860414130302190e70c132c0302070e70485140302051972d0c13032a050770403020507221570403520205071870403783c02050770413038e020507704033b780205077040302010519187000c13032a050760c831303020507700041303028d076
  | 7, 0, 10 => 0x1303020107256000403021f051960004130301190f60004130339010760c1303020507867040390020519187000403640205196001a130305070f604130302070e1570485030205071570413030205198f70403260205072e7047a030205191870414030a05071578813030205072570c0352020507227
  | 7, 0, 11 => 0x4931303020507704030201050b0770c03020507229270413033105070f7047a130302071e7880c13030205197000414030205216911a13030205077374e13030205077000403020b070e60c13035202070e70004140302071e60403020519228770c13038a0205077041303890205077044e130301070f7
  | 7, 0, 12 => 0x44e03020519227950c130302050770411140339050770411130302052170411130302071e70065130302050760c4e130302010770c1403520205077000c130302011960413030207271e70004030605072260413030245071e713030205072225704130305190f227041303020107947047a0302070e227
  | 7, 0, 13 => 0x413030a050760403753b0205077041103020145077046b130302071e70004030519180f60c13030205192270004130306070e60403020507962270016130302050760004030240072260c13030231050770023130302050760413037702050770413030219181770004033b0201076040375020507227
  | 7, 0, 14 => 0x44e14030205197000c0302051918600041303071e0f60414030207270e704130352021917704130302070e9670485030205072271413030205072570414130305190f70c132c0305070f7041403520205277041413033905077041303520231077047a140302070e7040302071917227041303060105077
  | 7, 0, 15 => 0x970c13030205077044e03020507157000403050b070f62303020507228770004030205191560004030207180e60411130306050770413030205197c70c141303020519704111303020107704030105070f2270414030205079670485130302070e704130305070f157000403070e0f226041403750205077
  | 7, 1, 0 => 0x483130302010770004300302050760004032602010760c03020105072270413037802011970c1303020507157046b130302010771a1303780205077041303980205077000c0302070e2260413030205195070414033c0205077040302010507187041413030601077000c130302071e60004130305072b6
  | 7, 1, 1 => 0xc140302070e64e1303020507257044e130305190f7044e1303390507704130307270e0f70037130302050760403520201072270c7a030205072270403752602050770414030105070f704140302050b157044e13030201217351303020105077000c0302050b07604130378480519700041403070e0f6
  | 7, 1, 2 => 0xc13030207270e70413030719170f70403780205191870413030299050772d0c130302010770414030507270f7000c1303060507600048103020507604130302070e8770c13035202052770413038a02010770c14030201050770413030205076d70c7a130302070e7371303020507687040326020507197
  | 7, 1, 3 => 0x413037802071e70004140302270e60004030507180f60c130302050796704140352020107704610302051922704130302070e7e70c7a14030205077001a130302010760c13037502050770c4e130302051970413030207181770c9a130302050770004030219172260411140305070f700041303026e196
  | 7, 1, 4 => 0x4140302051960004140302310760413030201192270c85130302050770413035202071770004030a05071560461130302190e79b1a130302050770414030205077e7041303750201197041403020105277000c0305070f2260c11140302050770413030201310771613030205077c704038e020507227
  | 7, 1, 5 => 0x41114030205277000403020119186000403020507156040302050b071570413030245051970c13030105070f7041303900205197007113030205076040348020519227047a13030219177000c1303070e0f604030201071e2270004140302191760004030205071b604037802050b077000c03020507186
  | 7, 1, 6 => 0x4130302012160c13030507270f70413037848050770414030201071e704140302070e1575e13030205072570c9c1303020507704130305070f8770414130306051970414130302011970413034802190e7046103020507157041303020507507000c140305070f6040302010722947041113030205197
  | 7, 1, 7 => 0x40302010b0765e0c130302051970493140302050770413030219180e70004140305270f60c13035202010770004130331070f60413037502071e70413030201077670413030605071570483130302051970413030201071570004032602051960403780205075b70430030205077c7002303020507226
  | 7, 1, 8 => 0x4037802050718704850379020507704140302051918704030207190e2270c13030205077e7047a030201072270461130305190f70413030207191e70411130339010770403520205192272d13030205072570c13030205079d70004130319170f604130302071e2270413030231075870c1303260205077
  | 7, 1, 9 => 0x2d0c13030205197040302990507157041103020107227000c130302191760413035202190e70004140306070e60413038a02051970c1359030205077000403020717226000c14030205276000c130302310760004130302012e60413030205079470414030201100770413037902070e7041303029e05077
  | 7, 1, 10 => 0x4140302070e2275e0c1303780207704141303020521704130301071e0f7001a130302051960414130302071e70004033c02050760413037502052e7000413030601076041403060105077000414030a05076041303021f05197046103020507227041303640205197040302050b071970c0378020507227
  | 7, 1, 11 => 0x485140302070e704140306050727704035202050715700041403020717604140305070f15700040302050b1560413030231051970414030201450770413030201079670c03020507222570414030207190e70461130302070e7041103024505077047a14030201077044e13030201197041403520205197
  | 7, 1, 12 => 0xc130302070e2570485130302010770414030205076870403480205072270411140306050770413033b0201077047a130302071770c14037802050770413030240050771303785602050770403027b051918700040301070f2260411140302010770c13030201071e7041303060507197041303480507967
  | 7, 1, 13 => 0x4030507190f227044e03020519187040302070e228770413030a0205077000c030201072260413034802070e7002d2c0302050760c14030205071570413030205077d704030282051922704031d7802050770413030519180f70c1303020507667000403020107186880c030205072270004140305072b6
  | 7, 1, 14 => 0xc0378260205077880c1403020507704130307190e0f7044e130302071e70004130302191e6130352020507257041303070e0f2270413030207470e70004140301070f60c1303020519187041303020519547041403780205277041303780231077046b13030205077003513030201076880c130302070e7
  | 7, 1, 15 => 0x411130301070f70413039f02050770414030205076d704030201051922704140305070f2270413030205075870c13037902050770004130307170f60413030107270f70413030205490770413030205191570413030207180e70413030145070f70c030205071922704140302052715700040302190e226
  | 7, 2, 0 => 0x47a0302051922704301303020507704033b5202050770413032602010770c13030207190e70c7a130302010770414030507190f704130305070f68704140302990507700040302050b196044e030201450770c1303520205197000c140306050760c130302070e2270461130305070f7000c14030201076
  | 7, 2, 1 => 0x4130302011960414030201051970004140302012760c1303020507a070413030205078c7047a130302190e70c13030205076870004140302190e60c130305070f2570413030201077e70c111303020107704030205077c2270c140302050722704141303070e0f70c13030201450770013030205073d6
  | 7, 2, 2 => 0x413038205190f7040302010507157047a140302051970481130302050770413037502051974d4e130302050770413030227190e700040302070e156040305070f22877041303020507a17044e130306050770403780201072270c14130302070e70004130306051960c8514030205077000414030605276
  | 7, 2, 3 => 0x44e0305070f22700030205072225600040305190f226041114030205197047a030205071570c0302050722877041303a30205077041303028d0507704030205071e2270413037702071e7041303a20201077161303780205077000c130301070f60414030205077c7041303021917227000413030241196
  | 7, 2, 4 => 0x4140302010715704030a020507157000c030205192260c13030507190f700130302070e25600041303190e0f60403020507229470413030a05071570411030205071570004030219181760c130305070f227040302050727157041403780201077048513030205197040302820507227048514030205277
  | 7, 2, 5 => 0x4140305190f60004140339050760004130302071e60414030205071e70004140302054761303020105072570414030605071570413030105190f70414130302191770413030205071b70413033901050770493130302010770c13030205071870413030205075470414130302051970c4e03020507227
  | 7, 2, 6 => 0x413030201191877a130302050725704130302071e6a7000c130302190e6041303020507157044e140305070f70403260205077c7001403020507256
  | 8, 0, 0 => 0x4111303020105078000413030205079670413030201050727800047a14030205077041303020145050780004130375020507700044e13030205197000413030207270e7047a13030201050780004140302010507700047a130302070e7000004140302070e600047a030205072270000040302050b076000c130352020507700040302010507227
  | 8, 0, 1 => 0xc14030205076000413030507270f7000c130302010507700000c130302070e6000004140305070f6041303780205077c804837a13030205078000413030105070f700000c030205072260000041303070e0f600000403020507186000485130302050770000040305070f226000411140302050770004130302071917700041403020507277
  | 8, 0, 2 => 0x44e13030205076880004611303020519700040378020507227041303520205071980000041303021917600000414030205276000004130302310760413035202050796804130352020507228000413030205077e704130375520205078000c1303020507277041303020507191880004130352020107700041303020507877000c7a13030205077
  | 8, 0, 3 => 0x4140306050760004130302070e22700000414030201076000403020507192270483130378020507800040378260205077000413030205191870000040302010722604130378020507278000414030205071570004130348020519700041403780205077000413030201071e70414130352020507800000c130305070f604851303520205078
  | 8, 0, 4 => 0x47a1303020507198000414030205071970004130302050768700046113030205077000c1303780205077000411130302010770004140302050722704130302010507198000413030201072770004130302014507704130302010507228000413030207190e700047a13030201077044e13035202050780413037502010507800041303520205197
  | 8, 0, 5 => 0xc130302010760004130305070f22704111413030205078000413030205074770004130302820519700880c130302050770004030205072287700041303480205077047a1413030205078000004130301070f6041303780205072e8000c13030205072570414130302010507804857a13030205078000414130302070e700048514030205077
  | 8, 0, 6 => 0x403020507156000413030205077c7000c1413030205077047a4e1303020507800047a1303020519700044e140302050770000041403020519600041303020105197000414130305070f7000c1303020507197000004130302190e6000c13030205072270413035279020507800044e0302050722700000403020519226000413030507190f7
  | 8, 0, 7 => 0x4141303780205078000c4e1303020507700000c13030205196044e13030205072180004130302820507700044e130305070f70000130302050725604130378020507198000004130305190f6000413030205071e70413037802050722804834e13030205078041303757802050780004130378020107704114e1303020507800041303020527197
  | 8, 0, 8 => 0x4035202050722704141303020507198005e0c1303020507700048313030205077000403020507191870000040326020507600041303780205197000414130306050770004141303020107700041113030205077041303020507192280413037826020507800041303020107197000413030201072270414130302050715800041303750201077
  | 8, 0, 9 => 0x403020519186044e1303020507198000413030205192270413035202050727800041303023105077000413030205072e700044e13030201077000414035202050770000041303020119600001a1303020507604130352020105078002d0c13030205077000413035202070e7000413038a02050770004130302050721704851413030205078
  | 8, 0, 10 => 0x413030205071570000040302070e226000004130302071e6044e141303020507800041413030205197000c132c030205077041303020105071e8
  | 9, 0, 0 => 0x41303780205077000c130302050760004130305070f6041303020507277047a130302050770004140302050760413030201050770004130302070e6000403020507226041303520205077044e13030205077000413030205196041413030205077041303020507197041303020507227000413030201076
  | 10, 0, 0 => 0x413030205076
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
  | 0, 0 => 0xe7e019b91e02ccc6a008b1ea0244a582de29185ef0ffffffc0000820f943913e147498c6a368b1ea6f44e7e2dfb91e5efce7e3e6791e7d33
  | 0, 1 => 0x395c974e1590bb5a7d21d6e7a10fe7e120791e2103fffffff91e0aece7e3fff91e7fffc6a3eef1ea7f77fffc00391e7513e7e121f91e210f
  | 0, 2 => 0x2c600005c30ffffffc605882b0003e640007d33fffc19bfff82ccfffc003fff8000395c970e1590b8fffedfbfffdefce7e019b91e02cc
  | 0, 3 => 0xbd9c002ff98000181d2046e1a103e7e019b9fe02ccfffd207fffa1030003fe80007ff4fffffff91e0820181fe646e1fd33181c0006e18000
  | 0, 4 => 0xe7e000391e0000e7a00039fa000000000006e1f513fffc007fff8003ffffffc0000aec0003ffc0007fffe7e018391e02c000000000e00000
  | 0, 5 => 0x181d2146e1a10be7a018b91a02c4ffffffffff8aecfffc00391e0000395c110e158088c6a368b1ea0a44fffc19bfff82cc0003e600007d30
  | 0, 6 => 0xffffffc000292f181fe64601fd33fffffff91e08205a7d2056e7a103c6a368f1ea6f47fffffff91e2befe7e2de391e5ef0fffc017fff800b
  | 0, 7 => 0x3e740007d3bf95f917e15f49b00000006e1f7dfe7a018b9fa02c4e7e00039fe0000ffffffc0002923c6a248b1ea4e44c6a368b1ea7f57
  | 0, 8 => 0xe7e008b91e024400000006e1f7dfe7e000391e0000ffffffc6018823ffffffc000082bfffffff91e0aeca582c629185c30a582dfa9185efc
  | 0, 9 => 0xe7e3ffb91e7ffcfffede3fffdef0fffffff91e0ae000000006e1d410f943b17e14759bfffc19ffff82cfe7e139f91e23cfdebfeef7ebff77
  | 0, 10 => 0xfffc0039fe0000e7a3feb91a0ae44263ffd0067fff181ec606e1dc300003ff80007ffce7e379b9fe6fcce7e019bfff82cc0003e600e07d30
  | 0, 11 => 0xffffffce1588a8fffffff91e5efcfffffff91e0a640003fe40007ff3185fffc605ffff181fffc601fffffffc00391e0000181d21c6e1a10f
  | 0, 12 => 0x3ffff51300000000007513fffede391e0ae0debc0037eb80005a3d20d6e3a107185fe74605fd3bffffe67ffffd332143ffc8147fff
  | 0, 13 => 0x3eec0007f778482ce21085e7000012040002103a583ffe9185efcfffd207fffa103181c0006e1800000000000e07510000121c000210f
  | 0, 14 => 0xdebf68f7ebef47181c0046018003e7e3ffb9fe7ffcffffffff1f8aef395c974e1580a8fffc19ff1f82cffffffff91a0ae4e7a3feb91a7ff4
  | 0, 15 => 0xffffffffffefec000097400010bb00037980006fcc185c014605800bbd9ede2ff9def0ffff68bfffef44e7e00039fe0000e7a3feb9fa7ff4
  | 1, 0 => 0x19800002cc00000006e18000ffff79bfffefccfffc0039fe0000fffffebffffff4bd9ffe6ff9fff3fffc18bfff82c4e7e248b91e4e44
  | 1, 1 => 0x181f6006e1ed00c6a379b1ea6fcce7e2deb91e5ef400008640001033fffc867fff9033e7e368b9fe6f44e7e3feb9fe7ff4fffffff9fe6fec
  | 1, 2 => 0xffffffffffdefc181c8646019033fffffff9fe7ffc0002df80005efcffffffbffffffc0003ffc0000aecfffffff91e5ef0debf68b7ebef44
  | 1, 3 => 0xc6a369f1ea6f4fbd9ede6f19def300000006019013ffff68b9fe6f44fffffff9fe6f64fffede391e5ef0a583fe69187ff3e7e378b9fe6fc4
  | 1, 4 => 0xe7e25839fe4ec0e7e368b9fe6f440000014000000b00000006e1a103
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1e41bc01e80cdd6136035e06000ad8ade2b395ff2ffffffc0800000f803803e407000d6136035e06f00adeedfeb3fdfff01e400001e8f32
  | 0, 1 => 0x29ec9fca1f90ff527521d4c6a00dadeec42b3fd000ffffffc09e80cd01e41bc01e8fffd6136035e06f32ffffe4009e8f32adeec5eb3fd00d
  | 0, 2 => 0xac0ac42b215f32ffffffc086800d00000000000f32fffffffffff0cdffffe43ffff00029ec9fca1f90ffffffffffffffffadeedfeb3fd0cd
  | 0, 3 => 0xff9be43ff9700052112014c02000fffffffffff0cd53f52014dea00000001a00000ff2ffffffc09e8000fe1be43fe17f32fe1be43fe17000
  | 0, 4 => 0x1e400001e8000ff9be43ff970000000003f617f32ffffe43ffff000ffffffc08000cd00001bc0000fff01e41a001e80c0fe1be43fe17000
  | 0, 5 => 0x521121d4c0200d01801a001800c0fffffffffff0cdffffe4009e800029ec9fca1f90cdd6136035e0600053f53bd4dea0cd00000000000f32
  | 0, 6 => 0xffffffc080000d00000000000f32ffffffebbfd00052752014c6a000d6136035e06f00ffffffc09e80cdadeede2b3fdff2ffffe5fffff00d
  | 0, 7 => 0x1c0000f3ff803803e4070000000003f617fffff9bfe3ff970c0ffffe43ffff000ffffffc0800000d6136035e06f00d6136035e06f32
  | 0, 8 => 0x1e400001e800000000014402fffadeec42b3fd000ffffffc0800000ffffffc080000dffffffebbfd0cdad8ac42b395f32ad8adfeb395fff
  | 0, 9 => 0x1e41bc01e8ffffffffe3ffffff2ffffffc09e80c00000003f617f32f803803e407000fffffffffff0cd01e41bc01e80cdfe1be43fe17f32
  | 0, 10 => 0xffffe43ffff000ff9bfe009800c000641bc0068ffffe1be43fe17f3200001bc0000fffd7f77bf5feefcd01e41bff7ff0cdfe1be43fe17f32
  | 0, 11 => 0xffffffca9f90cdffffffebbfdfffffffffc09e800000001a00000ff200641bc0068fff00001bc0000fffffffe42bbfd000521121d4c0200d
  | 0, 12 => 0x3f7fff3200000000000f32fffffe009e80c0fe1be43fe1700052112014c02000006401c0068f3fffffe43fffff3201e41bc01e8fff
  | 0, 13 => 0xf32ac0ac42b215f3200000000000000ad8adfeb395fffffffe43ffff00052112014c020000000003f617f32000001c000000d
  | 0, 14 => 0xd6136035e06f0000000000000000ffffffffffffffffffffc09e80cd29ec9fca1f90cd01e41bc01e80cdffffffc09800c001801a00180ff2
  | 0, 15 => 0xffffffffffffcd00001bc00000ff00001bc0000fcd006401c006800dff9bfe3ff97ff2ffffe43fffff00d7f76035fee000ff9bfe3ff97ff2
  | 1, 0 => 0x1bc00000cd0000003f617000ffffffffffffcdffffe435fee000fffffe3ffffff2ff9bfe3ff97ff2fffffe3ffff0c0adeec42b3fdf00
  | 1, 1 => 0xfe1be43fe17f00d6137bf5e06fcdadeede2b3fdff200000000000032ffffe43ffff032d7f76035feef00fffffe3ffffff2fffffff5feefcd
  | 1, 2 => 0xffffffffffffff2808840a011032ffffffffffffff00001bc0000fffffffffffffffff00001bc00000cdffffffebbfdff2fe1be43fe17f00
  | 1, 3 => 0xd61361f5e06f0dad8ade2b395ff20000000a011032ffffe435feef00fffffff5feef00fffffe2bbfdff2ad8ade2b395ff2d7f77a35feefc0
  | 1, 4 => 0xd7f77a35feefc0ffffe43fffff00000001c000000d00000014402000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 164 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 164 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 164 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 164 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 4
  | 6 => 1260
  | 7 => 2705
  | 8 => 676
  | 9 => 31
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfa210620f6874ecaee83ca365bb1bbb3
  | 6, 0 => 0xda5623f0d23ce0a0cde95fb0c847a220c7fca1a0c4514960beb66110ba42bb80ba05b630b6c7c7d0b5ef9fd0b418fdd0b3d10e40ae59b7d0ab1918c0a2b7f450a0b496109d4cf5c099bb6c1097f97b60978a57f09415dae08dbdcc608cf3fc5085af38508530f8808265c8d0767b98606f16d9706c6ec510696a994068d6506068c91e30592d5d5050faa2104d2619304b97367049121b4047b02f80446cc9d03cdafc403c34b9f03b54f2b039b34d40368fe930342f9cf0301986902e3a85002d08e51027da306026bb60d02565f560209e32f01b60b0f01864c95011907a30113ab2a01100943010de29800f8abef00d601af00c78cfd006c47e7003b06c1
  | 6, 1 => 0x19fb6c8319b9c86819505c541939c8aa18e318c1188d8bba185d4a4f185ae1601832f290182c64f5182830dd180ebea8180932a317d7380817ceac1c17ba9f931791727b1734d488172afb1817245e4216d6d09316bbee7316ab8c8d161c3495160be53615b5cecc15883b7a15425a9615410596150e3df314498cb91442625714384aa614139d0a1411e2671407dcac13adaf0113ab8ec912ea4a00126ac67b122f03d91204e72a11e8607611e48b0611d853f01133ded810fb6b4710241e6c0fffe8bb0ffc5e130feca8e60fec37ea0fb71aff0fb606520fab47800f6b3e1a0ee8d64b0ebbdfe60eb869df0ea10fd80e9fc0db0e64ef480e2fb1420df3ceb3
  | 6, 2 => 0x28794e86284fab9228411237283dca84283ca41327d6a79426e5816d26d20e7c26c5b1ae2687833a264b52d52639447d262bed9125b4eb66254c936025007fbe24923cf9248289562445ca242417a42e2396599c2374b2842373bfe123733edd2369b8e623620fd72330ac3b22ee135922e4ba4022b7e7cf22af663421f40ce021f27c2321b2ab7a20be6159208059762059b0282037f8751fdabc9c1fd230b01f9c44651f8bbb851f4a5a1f1f2e7fac1ef5156c1ed6945c1e2868fd1e1fb9291dc6b3441d490ecc1d42d9121ca64adb1c87a0f11c6528f71c5113411c17219e1c05bb541c04fd911b85a6971ae554351ae4d3311ad06f051aa3f2cf1a565e5a
  | 6, 3 => 0x35bc489a3569cfd335217c69351c9aed34bd11df34b3e96a34ab512834802b0a347a237134736aa63456a4b434333bfd33d88edc33d3917533b75939331a67cf31e6caf631cbb59431cae27131c88ed731206b47311f78a430d35a6630d1266330bbb4ab307cd31a30770a883063a0923030aecd302ef56e301153092fcf87cb2f3679eb2ee623c42ed593102e9f17e82e2ae9852de2986f2d780fbf2d36b2622d31d5492d1df7d52ca7cc942c958de02c735c522c6fe6122c5758312c48aa712be7292b2b86667e2b4fd7bb2ab546b22aaf908a2aa63b592a8bfc232a82788c2a10e1ba29b1741729419d1f292c7399290134ce28f48d1728ae58f328910cf8
  | 6, 4 => 0x41375e784126cadd406493374034b735401b0418400525943fd549923f769b343f74479a3f22f2653efe3b2b3ebcd9c53eb26be83e82b0983e275b2a3e0300bf3ddc67903dc5a8a23d91f7fc3d7b1e3a3d6d54673d4337b83d39bcd43d3932ea3d01d6523ce510603cc096733c8cf5fa3c4ad0ab3c394efb3c349c413bc6b4983bc2a2153b4dc5943b0d53a83aaaf6cd3a31eed63a29e17439fb5db839c7a6ec39bb22af39b7f51e394901723933d9e43904deb138f9abda381ce68938173dc337d1bf1f37c2cab037885aea378797eb376c92f1373f67783702354636d9576736928698367f2c043666b09d362e6e1936263f9336067b6b35e85cd635d0dcc4
  | 6, 5 => 0x4e52ddbe4e1d92c44e08c2864dfab27e4df656554dae40d74d9c3b2d4d9924194d702f384d30ccb14d0203e74cc3d6cf4cab99e64c7db2514be40e6e4bda5e6b4b8b535e4b6882954b1dbcbf4b190d2a4adc66a94ada94f34ad34a044a86ed7a4a2bb5a04a0026a44966b98b496494734847de7d4844d6614806c6bc47f95c2347d9102947ce33d947732a214736b044468d863245f1e66344ea515244c0523b4498efce4497088f448eace2447819384459c9ea443e3f5b442eb0b343cbdc484371049c4364a67f4315889642fdfed042cfc30942ad9c6542ace811426ebeb5425fa22d4235736a4228310c4225dc344206f13841d0308241cb2b804144f940
  | 6, 6 => 0x5c9afd395c871fc55c7083a05c4391065c0bd26f5bebd32c5bb55b165b6cb1055b6bfd315b2cedd45b1d34c35acd4a505ab12b455aa257295a91f0d85a6f8f925a4f42775a134b9759693a13593588a758b353aa58afb4c058798db15845f3fd57d3de6e57a6f27457a5cc035738c89657064e8356e41be256abfe7056546230564852af560c493e55ca4cb15593a3e1558e4334556313d05552427b54b5972c548a757e543f855c5426324d5361b5b05317ee905315592652f160c7526c0afe520d543b520b4508520a23d9520582ad516a3e1f514d96cf50e4481950a80ace50595528500a4b504ff4849e4f85d0be4f5697284f16d9074ef0b2034e6a9c17
  | 6, 7 => 0x686f9e9f6859eedb68324b69682cfc41681a84ae67fafb3a67cb468867860e7967734ea967719b9567561c4066e077f866ad06a566a5e81e66a01da0665b6d83664e734e664711fb66427f57663e1813663b115f65f535ca65cfd88d65683202655184c66544638064ea0db864e48159649b1acd648aa45964715d3564432f3f64421dd964201dfd6401cdd963b920246371b14a633f5ca46307a40662fdfb3e62c5e87962aae37f625092cd616cbea7613f574160de31e060d49b7d60068f305f9d99a65f7a7af95f6aa0325f66f0715f3c4d2a5f38afbb5f11e2035ef7a2cd5ef5cfdc5ef5a9c75ed6be5b5e58b85d5e5664c35e177c725d6698645cb15bad
  | 6, 8 => 0x754e121e7495ab0374297a2b7424660473f2cabe73f0148273ebc74a73c99be67397d8a3739614257379cfbf730619a172b0ab2172adad64729e9895723bba7c7134537071326105713036f170e79fd670ae213070a7999a70800c2c7072a749705d736f703080d57008c6fb6ffc4b906fb5b6716f59a0d46f5883ff6f3b72516f04f4606ef9f4c26ee241d66ded31a56d91c27e6d8847ba6d7879646d5d01e86d4541c66d2986796d0d18026ce805ed6ce676406b9dc4316b96581c6b95692a6b6f987a6b19de816b02950d6ab6a0986a84b17b6a83250e6a626b8f6a3c8bb969b8f0ee69978bef69904ec96964fcee694290416930cedc6893155168778378
  | 6, 9 => 0x82e39b8d828059f0822179cd81d532ee81a556ec817fa2ff8165a1bb8141cce881418e878132cf6e80d6d68b80a1645e805c63e47f39b5777e8aaca47e8461a97e73597b7e59d9f37e4b4f4e7e38a52e7e083e277dab375e7d0144b87cea2b947ce50c7c7cc95e367cb729807ca423e57c6c6cd87c473df57c2cfebf7be65b5c7bd83eff7b3832d67b12e2e37aa4ccd07a4411a97a41d41d79bbfe8079a8eca579930e2179867874797c1e6b7951acbb786e2a8778405475783f184177ea519077bcd9db77a63a7b779308be778878dd776a37f9775970c2773b45a677225efc7702c0d976fd795676f97aa5769fd834768dade9765c0d4d763e88fb75dd3109
  | 6, 10 => 0x8cf6915b8cf26bea8c0b847c8bca23168bb5c81d8b749ed08b6dc9d08b565a7a8b37f3058a82c8e58a7700498a467c3b8a35f35b8a34206a8a072a0589f2f6b889d8b78289cfb50b89c13b1a89a8db80897a909f896542378927abbd8922517f88fcfe5588a4e8f2888a67d0888918058879a91888587884881f883d881dc30087f346a287efca6c87de2ae087a1782b8765c28986d57b2c86aa4dbf8676de0f85a908c18596cd25858199b0853d8aac8527acbc8505298584fccbd184fc9d9984d2bfe184bb6a6b8477eda78466aaab8464003e8458ec9583ee054e83dfc5d483cab828838237c88355f6a0834a2612833bb76a8337c390832c42d682e54302
  | 6, 11 => 0x9cc629d89c7ae5fd9c751a479c2422589b7b5e399b58db029b41dafe9af832859a4be95299d5be1199c37c1a99a5f279999dd78f993e1dda99085a4098c6984898c5cc1e988536e297fbfa9397957e65978f875b9726496296d3b9b896875dae9626b6db9621b1d995d8226095ab193295a74003959b12629562efe794ad8b7094a123eb944b700293fffff993874b00937e5f7e93709bf79361a3569354c184934285e8933e566a92ca9add92c45f0792a88494929f79019267232e91b8991591aab752919a5ef99199be1191856289917d9f06917c6ef8910e291b90f3eca990e37c5390adf3e9902752538ff6cb368fafadc38ede68b98e54373c8e1e2d45
  | 6, 12 => 0xaa20d30aaa0ec716a9a87301a99f53eca9963765a9167547a8fc3611a8bad4aba87f6246a7ed6f8ea76b0c5ca75fe053a755060ca7489129a71bff35a6f59869a661cb61a620147fa61257f1a5c1ad00a599b3bfa595a713a58d64afa5838734a5729a33a56b1335a50385f3a4edb26fa4e0dc78a4ba6ef9a4a314f2a4048890a3dc5717a3ad1d81a37d68cfa3593c72a30783d6a2e8117fa2c58322a297c150a2825c71a26028aca253152ea24f97f8a24cdcaea1eb035ca1c700aea11b8197a0d07769a072eafaa04d3d14a046a8359fa110549f985d649f496a799f3e810d9f311b4c9f1dfb699f071d109e8ae2429e6efa3d9e6e1c509ddce9239cdd57e4
  | 6, 13 => 0xb7974674b78a6146b73d1288b6db4e6bb694ab08b6608407b65b39aeb65385efb63ea31cb608668bb5d36433b584ccc9b574c2ceb534b839b529115db51fb305b516c51fb461afb7b419db83b4052a77b36d65c3b2af3eb6b24db15bb241586ab236deadb21f17f2b1fcb580b1ee43b8b18b9460b18aa1bdb107e206b0e7594fb0cec9abb090a966b07bdb3ab0512c3ab0437a13b00be16fb003ef78af562289af38e4b8aef3b09caed7c9d7aec08856ae8eb4faae76141eae57b51aae5749d4add684e4ad79fadfad1803e8ad145f4eacf671ccaced7638acbdf38daca6a552ac74eb82ac2a64c7ac221560ab5de6dfab58e6d2ab4ae430ab39af98aadea1c5
  | 6, 14 => 0xc4e44307c4c823fcc4bbb931c4acc54ec4a96874c487072ec4863a51c482f24fc466ba13c40c3ccac3e05078c3d1aa84c3acc831c3a568e9c3845038c305db83c2e99638c2cdd7e9c2ac3aabc2a1964ec2a0e184c291054dc24b2f0bc231b1bac12ef9d7c05fca4bc021bcacc0162285bff96a1ebfe1c44dbfdf70b3bf99fc7bbf53aa4fbf124feabf0ae44cbf075870be947c9cbe931212bde6d522bde6133cbda5ba88bd875535bd6f3cb2bd57217bbd2d403ebd2a85c4bcb5f9c4bc83829abc68db6bbc21cce1bbe11f1abb646cb8bae67defbad13cf3baa8b617baa22a8fb99d485ab8c66859b8a08e2bb8739cbeb847e4bbb8350a60b7c75064b7ac3bbd
  | 6, 15 => 0xd243ce11d22eab12d21272d6d1e2be24d1847a6bd137ceffd0e09d4cd0deee00d09ec943d05dbf06cfe16580cf5bdb1ccf55be21cf4fb688cf4c93bdcf352890cf32a8bbcf2569d9cf14f124cef3c72acec7ee0ccea4ac0dce978d00ce8cec50ce2caf2ace06e075cdcd756fcd12cd33cc959e9acc1b0ff5cc0061bfcba8ed7dcba3d9dacb930280cb91cbffcb91aafacb71faa7cb6a769ccb47fb69cad9424ecaa51ae2ca829265c9b51142c98f8f94c9702bb0c959e7b6c902f033c8e131c7c8e0c8c2c8cd3a06c8b02858c8469adbc83b95c5c80053e6c752398dc74c31f4c6f66b29c6a43d0fc6972b90c68967bcc629356bc5e815a2c58ad9c9c5778226
  | 6, 16 => 0xdee43e10dec68952de8aa6c3ddd391e7dd866151dd827b28dd752f3bdd2a46a1dd14befadcfb6f4bdcc8f24bdcb9649cdc8299b0dc760e96dc27e63fdbd867eddbcd1d99db93fc04db19ed00daf4f7e1daf0972fdadab8abdaaadca9da5fee47d9ee7c3ed9b594cad987feffd9598d00d884fb11d87251c8d85f7672d830868ad82bc6c6d804a941d7f56e8fd797aa59d790a2d2d77bd2c1d76065eed678f2c9d65ec059d65be11bd629ade5d5ebfa01d5d00d53d597b121d592d408d587e058d57ef694d55aedbed55324bed502dbafd4f7eab7d4e6c38fd4840dbdd41e9489d3f8e248d3903bd0d3305737d2ed129bd2d73417d2a75815d28efb14d24f82ec
  | 6, 17 => 0xeb4b9c34eb329b18eb2014dbeaee4e27eaeb06ffea2c2a3fea1c8760ea176e26ea175907ea02b508e9a5f7ffe9988565e978d65ce92463cae8fdfbbce8b5f3f5e8825c8fe871ce44e8662453e83b562ee7dcc4aee7db8883e7d04339e7772d12e7534568e6f28cebe6aa0fe8e5f2f6bbe5d2f551e59250e9e580f6c7e5047a42e4dd538be4959b00e48e49c3e459d986e453247be4448711e3aa85bde37a1951e3692457e31d7194e2d3a5bce2c5f762e2295a12e228a5abe1fb5c00e1e57d7ce1aa805ae1576ba8e105bbd9e0d54f1ee0c61494e092c3d0e06e49b0e01117b0dffec056dfdcb5a4dfda47cddf8e795edf4fc0d4df3a5626df37e7e8df13aa31
  | 6, 18 => 0xf751b0c2f73fff65f735ea63f726a8d0f713a7f8f6eaac63f6a61e51f61de684f61792dcf5df2317f568061cf524d58ef521381ff4f9a7e7f4de5840f4998b8ef44d6af7f40c0991f3db3bfcf3be1974f3b04063f381d4aaf34f20c8f32caf8af2e673fff28862b6f2764c7cf26fa829f236ffd9f234bbb7f20abe3ef1ecc207f1c7b84af1b05e43f1601fd8f1495063f12535bbf11eb76bf06f6da8effc90aeef96ea10ef7727a5ef09ed80ef03246beef44f2eeee648feeed34869eeb558c4ee983d24edcf55dbedac6687ed8f7ad8ed4536bced2150faecfc0107ecf120f3ecee1467ece0d81fecaf9298ec8ff6d3ec0dca4fec093d9deba14af8eb7d9de5
  | 6, 19 => 0xffe6c70fff8a4c31ff0eb918fef5d706fef2b251fe3df30ffdf66d6efdf4a2a0fdcdd67ffdc1ddedfdb3413afdaefc54fdae2d85fd95d71afd76ecabfd2c65f0fccdb276fc9b7dabfc813e75fc516273fc1eeddafc02cecffbdd8c74fbb3c4f7fbab8c65fba13badfb9dfe45fb4c1ec2fb11f149fad85d42facd09bdfac729cafaa7b9cafa732cbdfa0e42d2f9f0e2f7f9cb3cdef9b2867bf9102696f858090ef7ff401ef7d3ef28f7afc2cbf767183a
  | 7, 0 => 0x674bcee0630021d062f60380620bd3c061909390610f64e05f4b00505f10ae605dba0bf05da15a005cff7de05b2eac505ab6a77059857940580fd36057b19b90564e0a3055a5d2905458734053be41f053880890533fba6051a7c1e0517e26105140e5e04e4e8ea04e3ea02049776c20492ebef044067d1042c70da03c1e6e303afd08103a7dab803a5aea7038c1671036514f10360aaa703456b380342f9cf03337d3b02e42d5302c4fbd30298e12a028e48480288edb00230117c02210919020eb91801dfe0b301b60d1501b19fba01ae1d8b019ba605015f401001506d010118105d00d64fc3006fe7a2004e8f9200412c3d002f67f0001528ba000e3333
  | 7, 1 => 0xcb2e1170c95bc360c9328990c7ffea00c7ed8d10c730d3f0c59628c0c4feadd0c3613590c3025590c2d1daa0c1f09b30c1a821d0be30d920bd16bcb0bcfd24f0bc5cbb00bb355150b7298ff0b274cd60b24a2690afd70d10acc9fe20a75aa570a5a70930a42aebf0a3782cf0a2d480b0a200d4a0a1cef110a13a1ea0a0eeb570a08b6a309bad19109aa058b0993718c098a34cd097f4255097a53e009691cef09646595095806c909426d5e09375b9d093090f108f222b908a39466089d8c4e0895d5190892763f086df8bb0868b13b0821c8800812e9d208028ac808026f1307c6446507a1618d0758d0260749dc20070b6e270694c2350686615c0685ff1b
  | 7, 2 => 0x1288b04612819f61127776401276394912576616122391de120cdcbb11e861ff11e6727511d4318c11c9fc5911b2f343119a205711967b201194d57e1182c6e9117e7c881157991f1153937b113c2386112e0729111b2bc011123fc210fafe6d10f31c5810bb35d6109959ad108dfb00106e2b611060218d1053c6840fdbca3f0fb19ba80f8f22d10f5d587d0f573c4f0f44efe30f1dc0ea0f0af8d30ee8d64b0edf210f0edabba70ed4fd100ebcc9260ea774e50e86711a0e8522c40e8208860e68f5ce0e5684bd0e514c900e4468b30e2d6bf20dbfd0040daeef0b0d3bb2c20d37803a0d31c24d0d20e65f0d0b4b9c0cf3a8a10ce8d0e80cd494d50cd020e5
  | 7, 3 => 0x18f7b2bb18da7e6718d9d53c18a40cb318a297e518917f94188d8bba187627b3183e413117ec8ed517d900ce17cbc60d17bf419b17a41e7e1769b970176707ad17478e2b172afb181714dcc61714a0de16fd86d616f7617a16a2410f16942b5016889798167ebc1d163d5ab7162c9eb516202697161b60761601e6a615b5cecc15a42fb5159dc5ad159b56a6159152e71585bdc91571fd2815290c8714e168cb14c596e114c1c47914b726ea1460b59214498cb91425a526141f8fdd1409e88713fda56313cc75ff13b30e1513ad7a4213a474e1138bc72e135b0b8e1357233a13450253133bd6551318349a130615ec12fcec0d12dd98a112be19e612a5b21f
  | 7, 4 => 0x1e3d7d241e12f6b01daf8ff81da44e0d1d968ddb1d7fe65b1d7550671d490ecc1d1e25bd1d134ea11d0c61251d05f3ec1ceeaed11cbc51791cb55edc1c9476741c8c110f1c6ef0421c6686f61c4743d31c023d801c0015e91bc135ad1bb8628c1ba9074c1ba5c5371b8f4bc21b8240731b67bfdb1b5aa7ce1b23c71b1b171bf21b0c122d1afbbe891adb9ef91aca7bc81ac426e21ac2a53e1ab687241a939d131a8c40601a804d981a7cb64b1a6e326f1a4174f91a415eef1a28899f1a1563af1a0397ba19f749e419f1274919ea89b319dee4d419dbde1c19d8d66d19b9c86819ac22b519872eb8196c97d4196926bf19601b2c1948027b193bf80a1927c559
  | 7, 5 => 0x24868b092485e17f246a0b8a2465f4e2245dbecd242a74e024224f3523f62b8723e95a4623e9137a23d3141423aa133923a12dde239ef080237b121b236a0aa523497e70233bab092331768c231c4f45231c25972308cf9f22ee135922afc1f5229a109322880a07226e339a226d7d3c2254b62c225227cd2242c7d022272e9b221f408b221bd38f21f97b7521e3ed0d21a95e262192d987217c89ee21701c68212e936c2112506520e3556c20dc7ec920b14afe20ababeb2096603c202d5824201c688a2016bee31fec7aff1fcf4aa11fce16b31fb34db51fa9a8051f9c44651f8bbb851f8206491f548f781f49e7111f2e7fac1ef431ca1ebc9cbe1ea9cc22
  | 7, 6 => 0x2abf74ef2ab1acaf2aa41e8f2a3a66b22a37c9d22a2b48f72a20277c2a03539a29fbfd3129f1b85829ebfa5729e09a2c29c95011297cc0d42959c76929222ae829199ff8290d7ed9290ba1ff29007e6628f2496d28d427a8289b697328997e9b2898a3ce288b90f02885da4d287ae13927ff675027c003a927bf8f0327af507d27a7a87827a744f827817c292773e4862726dd4726fa869a26f6ce6726f3c2d426c65b7f26c5b4ad269dd4ef269d04852694553126822a1b264e1b392639447d262615ab260a0ca426057a5825e2d44e25d07e9b25c7bf3b25c5d19325b2249125a675cf25836aef25613c15254c93602525ce5d2512c07024d6cd2e24d5ba03
  | 7, 7 => 0x2fd90f922fd2e75e2fd2a1332fca91772fb4080e2fa0d4092f7aeeb72f775b232f4cd03b2f3e924a2f33f4072f2b863b2f2664432ef39fb92eee210f2ee0625e2ea3657f2ea07b222e80ed852e73ac012e713ffa2e5d03c12e481a242e3f75a62e2cb24b2e217fe22e1f778a2e1d7b042de9c0a22ddbe4da2dcd64312dc73e3e2d851e242d81375d2d7eac952d6425af2d0e39ee2ceb468f2cd48a3e2cb1ad842cadaf6d2ca651be2c8e2fc02c73341a2c64bf532c2fa9972c05dd8b2c002f4b2bd981bf2b9ea3c32b93415e2b87e7692b862f342b72e4032b6ae73c2b558d382b4aa3fe2b351a482b32ee6b2b32a9b92b3208062b0c54332ae3339f2ad7bef9
  | 7, 8 => 0x35907712358231293574f6883553613b354c0f9d3528c6b935017f8434ea9d8534de448634d1c21a34c7ce2534c3851934b61f7934aeaf243497d1de3458ce583457b94234541a51340e40b13403b3df33fc13df33b9b7a933b2c29e3399441333725b2e33718a56337026a633266cac331102a832f5b1f632dfb21b32dcac8932b0148932ae9328328a68dd32681bf4324ad9dc3229f271321833be3209779031fa51c331cae27131bc8ad831af429a319d211d31890730317bab923107d3ae30fab30230f3040e30ec4ec230e763cc30dd2abe30bf4dc430b4684030b123c530aea32c308ead5a3086291c305632ef304dfaaf304264e53035b0a42ff00c9c
  | 7, 9 => 0x3cbb43653ca2e1bb3c992b2f3c8cf5fa3c5fea2a3c15c93d3bd7674a3bd513b03bd23dc43bc972183bb4ec173b879d9d3b7aa4333b6671ed3b4a54253b22fa393ada7dae3ac378663aa0418d3a94329b3a5868a13a4fc2b63a3459363a1fbb5339df606639626ac139424cbb39321f4138fe209238f9c94538db6def38c17d2738c12eb938bdfb4538ab9cc13899b8e1388eec6238879a073872f208385f36ed382a570f381516bf380acf4537f131a537ac804e377463e7376a4f69375864893722316636fc90e836f1a5a336b75ac236b1e54136936f68365b88e6365733d63647223636445c9136374b243622fc1e35e7bfcb35ac22d8359c705f3592eb57
  | 7, 10 => 0x422b9b994222419b421393b54203720541bf15a941be98b941b837f041b76904418c37e7417604ab414f9a654135f87b41230c9a4109a47a41055e2c41015db440e06b1a40be667a40bcbb6b40acf6aa40a506c440a16ab9408b7b4f4088654c40811af04059ba23404999093fbcee743f9f06203f8a32283f872d273f769b343f6b47a13f5afb5d3f3e38b83f34bff33f23db193efe3b2b3ef2c9303ee60e733ec4651c3eb38c713eb167ca3e9ebcd13e964f9a3e86a84a3e55f7593e51fe3b3e4cdb073e4848ff3e4480d63e3a661d3e109cd53dfa8de33da22b0c3d9991003d927cff3d51cce33d4337b83d35d18c3d090d813ce624ee3cd4cbae3cc98e25
  | 7, 11 => 0x48e3e494488d5190486b9cc54860daab485d3eb74852601f48185d2547ef23c547e011f947c2ddf347c0936847a969a647a3798547a0981e4786d79f477294e647440be246f3f1d646f27fda46dacf1f46da305e46da15bd46a9a52c4695e7ff466cb1ec4646e00c463352ca462698db45fe127745d2f21545cb867745bd00e6459243c74591ff1b457ce102457aef8e45112660450d57a544c9180e44b0b53e448eace2448b58424488eff6448673494420251d43f4dd9943f4158c43ec44e643e74c2043e12dec43cbdc4843c35a3743a70ae5434424c543327a6c4320af4b43174d5442a5c7fd429d36fd429bb670427373de426f3ddc4258c7cf424039f7
  | 7, 12 => 0x4eb504874eabf50f4eabb3414e8c23dd4e6a1f3d4e1a86b44e0572e64df656554deb64974de119ad4dd861214db9f3f44dae62e54d950f414d7c1ea04d65158a4d3f20ea4d39bde44d32e5ea4cd640494cd3f7294cba213e4ca53e9f4ca0b7c64c8db5434c6142ef4c43252a4c4172b64c3bb58a4c1ac3744c172de44bef9b8c4bb6a0f34bafb81c4ba712b84b9c124d4b979ccf4b9779ef4b7eba714b6d7f204b665da04b550f714b47a9594b46dc7c4b4480574b0b58154aee95694ae5e7da4ada94f34aacdde34a91ddb14a5726ec4a4e9a7e4a4d04654a3282584a1b181549dcdc0e49d75a5f49b6faac4988577f4934c0c64917457a490997204904d469
  | 7, 13 => 0x5539a68b55293f5f552679ba550f9dbf55073dee54efc4a5548e179a5485ce805478803b546f02b95462abd054357e6453ed427d53eb878953e709ff53b931c753b79f145368b9a95360be5f5337e0835333ba72530dd69552fe543752f219fd528577355271f78f5253a77f52526e2a52368d015200f47051e1ba9751cea8ce51c5f1d451c45c5651bb968e5177950b5147ebfe51001be150fc017750f4e59f50eb94b950a3900150a37433508bf3155089060c5083136150816807505919fb5047ce895031cd6a5013ea85500d7a31500480924fd002ca4fc8b2954fc4320d4fa77cfe4f85907a4f1c75a54f0945814ef8dc934ee29ddf4ebdb7684eb55d3d
  | 7, 14 => 0x5a757c235a5bec785a55be6c5a396e065a046b2659f0f96259db1ce459bd10fd599b544f599774b7599470e7596f80cb5931dfdf59196ee159166efa58fc5c9c58f0391a58ef4d3d58d3150158c2ef5958a0143c5874c9ef5870a038585896a6580aba2258039e4a57b45fc75790cf04578894d15771098b573ab3ac57316161572aac1e5718f8f75710d06857106ce8570cca1556f6b12e56f51c3656ed834756dcf45156dc16c956b59cc556b08d2c56ac94615693ddc656713ef956590b955617558856160f87560d35e85608f77a55fd7d2155f3974055e8aa5f55ca4cb1559977eb559697f95589eea55582580355784b9c557784d655733494554f3248
  | 7, 15 => 0x5fe245c45fc91f585fbad6525fa2262d5f9ed8945f8387e25f83829a5f7015195f66e6445f4c913f5f459d3c5f2bf4dd5f16df6a5efa21385ee5d3d05ed2ab605ea7ba3a5ea09e625e64bd3a5e58b85d5e3596265e33c3765e2d20ca5e1f89135e06b7485dd47c0b5d95a99a5d8de1f65d80d9fa5d750e685d6842ff5d5b806d5d51ec065d4631575d251b845d1c83465d0c7e285cdb71ab5cd1d3785c90af7e5c8704475c85aa775c7c04cf5c7bae295c57add25c46243c5c31f5785bfa05395bef74535bea8e935bdc9b3d5bc63f775bbd1be85bbb23a85b9966485b6d297d5b44afe85b3983f85b22d3925b1ef03a5aef23a75ab8a9c85a910ab55a8b69f8
  | 7, 16 => 0x65f0a6b065e369f465d49d0365ae1f78656757586564da55655c4e5a655258d66539ae4665156ff3650c780064ce772864c5cdee64bc892b64aa4cdd64943412645d37e6643bf4796438a6206438425e64334a0063cf269a63ac53e563a97e4063946322634d4b7d6324045f63233d9963134f7f62f5536462bc2e5c62adb27b6245d479622d0e096202cc7461d9161e61c7627361b0ce8d618040f46178d6cc616dfee36158bd6760e9aef260e5b79460e58f2e60c03ec660bb80ac60a24bfb60a2177a609dc393609ba710609123fa60671747605f59a6605ef7b2605c2bfe6048fec5603d7ad6603482b5602bde886013f455600cf9fc6006ceba5ff7d54a
  | 7, 17 => 0x6ba8875c6ba70ca76ba2e3c56b824ec16b58ac7e6b4376226b3c1e276aefe1a56adad7966ada9cdf6ad97ffd6ac0491a6ab9dd9c6a8d10a46a7bb2e16a3c8bb96a02b5aa69f1dcff69cae70769c1909169bc6b2669a501fe699d8126699447e76991695b69904ec96986998d697c5b60697828dc69548d246930b7a76918e240690ef285690e091668ff83c268e6746468ce8c5568cdc73668bee2ec689adc6a687c2b7f6864628b68475e0f68377a74682cfc416821e50d680b4b5c67eba76467e9fe8b67cb468867b43314675e66dd675419cb6722ad00670425a966c18c7966b8f4c16684cbfb667cc29c6678e4496673fe516658320f664ba436662082b2
  | 7, 18 => 0x7155116e71541dde712f594d70ddc1fe70d8105170d14bca70afdf3670ac39d1708d1f83707dcbb87067e71f70596b3e7055ce3d70397887703080d56ff18d3c6fef05cc6fd9346f6fc2e2136fb5b6716f93c2616f7696206f43ea976f0608ee6efa600f6ee69dbb6eaf552a6e9fdaee6e6dbd796e6bea086e2ca2d66e0c2cba6e0b00166e07e4c16dbfad186dbdca856da936f06da38e0d6d72199c6d6e41066d6092296d4f0de56d4c3c666d2cf7b16d2479296d129f076d043ea96cfba4ef6cee2f236cd1684b6cb4bf456cb455396cb058c66c7449096c6b07056c6767be6c54c6686c3e96666c322b636c24c4ee6beccc2a6be1a7606bb2700b6bad6939
  | 7, 19 => 0x7862d689785ddb127840547577ff6aae77d62f1f77c708b577c666a777af7d4477ae61357791cd227775d73b774dfec7774939e9773b45a6773ab3cf77300fd376ad33d276a6eed276a4ae2e764bac497623de9a760fa0f075c3c696759760277590c5d175715c62753c1a057527fdbd7515aaed74ff7fa474fb6bb774e4177e74cc570674c6a80d74bd1afd74a2e501749470847480d24774653a047438a398743377b57425f87574032c8373c1a1c1739f2b3973944620736f7e65735d3d7c732141b47308071d72d95bf472bc21e472ab5f4f727f377572697d097261ed23724ad6d2721fd50771fe46de71ee52ba71cbd6c0717d774a717adf5d7162e77e
  | 7, 20 => 0x7e151cff7e103b177de5e2f37dd824b97dbbec7d7db5944c7d84ed327d82bb8b7d6e9ad67d674d9d7d66c07c7d4a419d7d42df457d0442627cbd2ffa7cb1c1b17ca027e27c8e73657c863c8c7c6ce8657c3f68397c2e85b57c2395e47c1ebfe47bfcc00e7beda6217bca6adf7bb3add87bac4d1a7ba3efb57b8055d47b7c8fb07b701df87b5f89e47b5117ea7b3cbb0d7b39cafb7b2a79de7b1dd25f7b103aa87b0703237afac6a87ac3e1087a8cb28a7a5ac6337a5716df7a5120837a403fb579fd2fbd79f15f8f79a8eca5799132927976ef16795921fc791b8b2f78ebf4a378e7d6ea78cfe17b78b151a6789de8b6788c2ff578816219787d7178786dfc59
  | 7, 21 => 0x84d9170e8475d57484738b7f8466eb3a8458ec95844692f5842e74b884135e958412639f84117ec083f73f8a83ee054e83cbd3c083b31a7d839ea654838cae8a8387f40383079e2782e41c9182b2a860828ac9e38277192482641cb98261ddd882226c708206218882055ac281e87e938198ff6d81975c23814ae3fc8130b7408128f3f3810ac0a180fcd81780d3e75480d3660f80b9b8ab80b1852280a1645e808514b7806e40e8806943d180458e7c803a6ab48032d8127fd996ed7fca39d47fa9ffa17fa56e0e7f6c93bd7f5f04ea7f2d59fd7f295a5c7f29300d7f223dd27f1dbf9e7effd6a17ed12b787ec9c7b37e9e811e7e9610ab7e4c27237e1f317d
  | 7, 22 => 0x8ab8cb878aadd7d88aac4b6c8aa2abe88a8e51ef8a7a9db88a7700498a5d0d3d8a3e46248a34206a8a1656d289dd480289cf4ea789c21aea89b75f9f89a878d1899d86de89947873897535508973e6b4895436e08952d794894fa8788931b3178928487388d3fa2888a9727788a4e8f28899b4438869664f88386b4d8802cfa287f2185f87eb04ca87de2ae087c5705387ba31dd87b698fb87ac2b4a87a7c0b987867ebf877cf99387592602874f8de987465dba87428a3186c69971869a8951865fd91e86453eb9862b74678619b51c860993d585cf5b4385940efa8574e55285721f6a85625aa98551395b85437c80850b95fe85029fdb84f9b78a84f31695
  | 7, 23 => 0x908fd5549061903f905cfc86903d90e99036c11c90269b489022d1e79001ea248fd2498d8fcffd1f8fc8f4e78fc881968fb58d9a8fb464b68f8b65ae8f6f7fe28f533e868f4a04488f46728f8f45f7d98f3b88678f17c7668ee9f6128ed340a08ed225db8e9b92298e8f7bad8e1f01db8e19f9ab8e032ec18de623778da5d4788d9ceb668d9225708d7869e68d4e07318cea01ea8ce4dcad8cbe91828cbb13f68ca1ca418ca0c83b8c899ec68c85ab368c7ce43b8c7cbb378c491a168c3afb688c37c8d08c2c48f78bf4bc308beb11a48be3e6828bcaea408bc0d5c28b90331e8b76bbc28b6a2f168b55b5f88b51c3df8b3b80918b226ac38b1a23268ac1d328
  | 7, 24 => 0x971329b99709d55196fe905796fce5c696fc4e5696e4c09796919a6d9685eb17967edfc8967c8c2e9677bd2a960def5d95dd264195d6492b95cc8b0495c7433b9596bd8d956f07ff9553881e954d6df6954c91e49545ff51952591739522500394ee460f949410e39475b1e39474261b945c2a61944c59a49437159c9422b074941374cd9413414f9403b00c93db5acd938b73e293713f0593593a8c9353153f93384e8a93209e159305732e92fb6e8992ecd5f392cecdec92c1fb7a92646ea39202320891f8b16591e9035891dee97691d7069f91bebc9491a36be2918b00929180cfe5915ed340912b52079125b9c3910e291b90f7d1fb90ccfe8890b356ea
  | 7, 25 => 0x9d87c4a79d5c02279d14bd429cf414049cd5fbe69cc380299ca8e6789c926e6c9c76c2089c6d66999c670a5b9c1c128c9c1719c19c13384c9c0945a09bf8bc329bee2fc49bec71be9b94680b9b93deda9b751e6d9b6f9ad19b65def89b4d69079b4683ef9b3dde339b345e369b2422a99af8ecd19af3a5179aeb76b19abbbe959aac9e129a91b62d9a9095709a759f419a67f3379a4707359a43ff869a3db8bf9a31aaa69a3188819a2873fa99a9acc7995d02aa995097ba992e20c8990ffb6b990e95b299016ebb98a206619849c5b89839707a9836ef269826567b980f33cf980e822f97f4810397eea95497b291b3979e95799773f442974a5a3997356364
  | 7, 26 => 0xa32d150fa2fb2a69a2ad26aea29f09e9a28a69a4a2799634a26ac316a261a1cea241eaf0a22ec675a214873fa1e53f60a1de28c2a1d2a4f9a1c22db6a18ed7a9a1492d27a13bd84ba12a7d82a104f34fa0f73e1fa0e4074da0afacf0a0a97e27a0a7274ca0a58af5a098813da07a6a93a06bbb55a06a0ba9a05bb1f0a05872d4a03a73baa02d0125a01eb416a00a9e069fd4e3529fb75e669fab95ca9f8e25069f8a2bb69f75beff9f67cab99f451bc29f2debc79f1dec7a9f0ee7459ed629319ed626a69ecf60d39eadcef39eada8c49e97da339e8c1cca9e7b41be9e6f30de9e5b439f9e34e7139e0d81059e0b4d369dfb72369de1f3ca9dd2540b9daa7bcd
  | 7, 27 => 0xaa5f8a46aa4f8b80aa3e272faa3324b1aa303209aa0f7c06a9d8de5ca9b4fe63a9982a81a9925c3da9744f92a95a97cfa9536d8da91197bba8d0e661a8cc5a0fa88a95faa86f31f2a85b9c23a84315e6a831c5a1a8206948a80a659ca7f0b8ada77f0384a76b4f4da76199bca75d1072a748a056a745388ba7352dc1a7070867a7021b01a6e510fba6bbb42ea69b5ec7a697cd48a689dde2a6768364a6513371a5f8f697a5e53203a5baec92a5ba3af2a59a240ca57de989a5438ba2a51841d6a4fa4f0ea4f612fca4d35194a497b14ca43fb907a414243fa41314efa40e3209a3dc16d3a3c1d2aea3b74bbea3b4a789a3a12717a39c9fa5a3731f65a372fbfe
  | 7, 28 => 0xb0772feeb0721642b040f069b03f157db03e1077b03b1c5faff9baf9afed15c4afa9bb63afa392a4afa29f8baf85cf8daf6de679af0c320aaeba2964ae7a07f8ae49084eae45eeb5ae288fb8ae15c46cadf95653adf473f8addc392fadd68ec3adbb5be8adb656c9ada685f3ada62398ad87aba0ad7f9a2fad6cb7a6ad31ac4fad13837cad1082d8ad09eef0acf9e6a8acf3eaaeaccfe86cacc840a0acac968aac8c31a1ac7e3138ac5efcdbac1ae9a1ac11b69dac0b8d85ac08d977abe5a722abd9c73dabd61055abc121e9abb8bae8ab65e7feab287f60ab1cd5c8ab07baeaaad24ca0aaaa4cddaaa2f2ebaa9e82cdaa9d5578aa9488bdaa82d705aa6baa8b
  | 7, 29 => 0xb740e981b7401fceb72bfc32b72283dbb70873a4b6ff2650b6f675c9b6f2a7d9b6e2d1dcb6cff4a6b6b24b4fb6af85aab657f013b63e8ff7b6142983b60a28a2b60754e6b5e0ad80b5cc220bb5ca4c10b5c668b8b5be8a54b5a15830b5902909b574c2ceb554a760b5170810b4e0e684b4aea82db4ab7f69b496566bb492876eb47bed3ab4660b32b443860bb43d5ea9b4265a72b4260588b4122ae2b3d5dde5b390eac6b3842a74b3686ebfb338b889b320141eb31c7b6eb3129c5ab30c2abeb2ff93feb2e307eeb2cd5eebb28e24e8b274a0a9b26a3914b2436a0fb238fd55b1a60c98b177d426b169c4f5b0e446edb0e12fb9b0d183e5b090a966b08e6291
  | 7, 30 => 0xbcb47134bc8cd216bc5ae0bebc4e049dbc3736febbf4c111bbf2c6b6bbf1a778bbe6eea8bbe6e79bbbd7439fbbd2150cbbbb2494bba3605bbb92d206bb6bf353bb6714abbb60af6abb5c21e8bb49c479bb403ab2bb35131dbb336463bb06d224bb067030baf3de28badb5254babaebcfba844867ba584f4dba47a138ba3e134fba2fc850ba1ffb5cba063fd2b9dd9279b9cc0f4ab9b4923ab9a5abf7b98d4c4eb980c1b9b978175fb96663b4b95d5269b95bf854b954389eb911a0c1b90a9123b9008a16b8fa157bb8b4c543b8a23c8fb85605a0b82e8fc8b8293168b81c86e6b802dc33b7fafb32b7bc432ab7bb34c9b78c2781b78bd479b751f800b749d50a
  | 7, 31 => 0xc23da4f7c22b236ac21450dec1fd94bec1c5ae3cc1c43ba5c1bbb61cc1a671b8c169e848c15b6c67c157bd32c1522b48c114fb7cc11499b9c10c93d2c10adb92c10593c9c1009540c0f38e65c0e59091c0e4714cc0b7e381c0b195f3c0ad588dc0a7fd53c091d8acc08bbe84c05fdfd3c04ca09dc039ddabc02871dec015f1d7bfebdbfebfe71078bfe1c44dbfc62476bf9fe90cbf8fc338bf653cc4bf2fb475bf1361a9bf09e5eabec1ae41beab9042bea58f36be9f0fa5be8db2f3be672923be14a030be04ba19bdfcbc5bbdeace40bde7efb4bde6d522bddd1fe6bda573bcbd88ba3fbd5c6ceabd569d44bd4f4b67bd2dda18bd24638bbcf80b4bbcd8af87
  | 7, 32 => 0xc966dd57c9204458c8f98b0cc8971b8cc84d79bec84b3b12c849e1cdc81e2380c8144c74c7f3b4e4c7e69b45c7e4a5b2c7c56915c7b58e37c77fb61dc7703efcc75da8f3c75c52b8c758fffbc722c4afc7049024c6d9a3e1c6af14d6c6ac59e0c69e7be3c6996150c686c8f2c6765b60c673f56fc66c1ee5c6616f8ec5f87b2fc5f2e1ccc5ead896c53eb494c529e28dc5269e35c4f17c22c4e571b1c4a22e8cc49d09bbc46975e9c45b15b3c43bc065c40a0846c406c3f6c3fa5effc3d83025c38bd864c3827a75c380b1afc37604d3c36d5f1bc368bb42c33be1ccc317b5fbc2cdd7e9c2be33fcc2a65918c288da54c26e9b1ec25bab92c2551927c241f8b1
  | 7, 33 => 0xcf73c5f6cf64937bcf487470cf422f75cf208656cf1a6761cf196a7ecf0b150dcef74cf6cef553f0ced54856ceb14c8ccea7a6dccea6c849ce9bbdfbce87419dce846d20ce6b659dce5003a2ce32f271ce07748ecdfbffc3cdefb0f9cdee4f33cd9e0f03cd52d7cdcd3b7bfbcd083060cce6e03eccc52a17cc7a28d9cc5e9a47cc2a050dcc1fd388cbe57219cb99d273cb96c362cb957383cb843643cb7d8f0bcb7d4e04cb349801cb025607cafd06cacafc3a61caea07e8cab9c397caac0d7dcaa3c40eca996e56ca5b2325ca537f57ca011952c9f9bd60c9f8ee7ac9f3d846c9e9d813c9e8e892c9e49c43c9c932d0c9bea0fbc9ac6cdec97ce336c96c3146
  | 7, 34 => 0xd556fe66d52b6ee0d5080b7bd506c494d4f0f799d4ce7d72d466f399d43a869fd430d163d40806fed4050714d3f92539d3d3e2c2d3c303add3bd3c1ad3a8e0f7d383e056d37fe0b5d3598fafd3571d07d338bdb8d325a334d31e59f0d2d200f6d2a6e32cd28efb14d28c47b6d2838919d281ea23d24ce525d24a03a1d24558f5d2367bb5d21a4e1cd207a687d206ce76d1f61820d1e2be24d1bac628d196739fd187f6b8d16ca0bed1644545d15e650dd158b6cdd138e84dd11f33d7d0f8af51d0c997ced0ac00cad06fa9abd02c02fdd02b3136d017d114d010d06bd008a737d00843b7d001d7cad000bef7cff609b7cfb83305cfaccb24cf96ebf8cf7f9174
  | 7, 35 => 0xdb24685edaf5e009daf1b18fdae8fe94dad6de3adab2ba58daa4971fda7ea9a1da70e2dada526aa6da51a9a1da2a499cda25e19cda161a65da0a530ad9d5bdd0d9c9b650d98f9349d967f682d95c3b61d95b6233d93a6c76d92947ced8ee204cd8ed43cdd8c624d8d8c3bfbfd8b7b395d8ac13ecd8a9c1e2d8a57436d896af63d857c640d852afdcd823951fd80f767ed80e38fad7f3bdead7e334e3d7a9a45ed79f9109d7899138d77e4e07d73822c9d71bb645d719f753d71460e3d710acf1d70b94fed6e2b88bd6baf7edd6b7954cd6a543cfd6951e9fd6827ea1d61a4d78d5fbb8b3d5f89068d5e14379d5dcd35bd5ba5b61d5a576d8d5925408d55aedbe
  | 7, 36 => 0xe0f8509ae0bfa32fe0a4bd04e08ef68ee08c0277e08278e7e04d6edde04873b8e032063ee029122edff6760ddfecf8bbdfec8c63dfe6b977dfdcb5a4dfb96348dfa83d6ddfa1d0e3df85cadedf78f11cdf739b43df33af7bdf1bfad4df185981df138139df0bc77bdef80f00dee4c313dea259fcde9849e3de90e7f2de83f433de6bb4fdde49630fde486e55de3e0348de33e284de12074addf40d37ddb45ffadd752f3bdd70ab49dd6356c7dd31dd94dd1f7eb9dcf66048dcf61870dcf0d390dcf03a9cdccceb69dcc9e4eedcc8f24bdcc2d6ebdcbf3d0fdc316890dc15be7adc0d1f54dc0b8b92dbacc59cdbaaaeb5db47ae8ddb41ab40db3dab48db27b5cb
  | 7, 37 => 0xe8a202a5e82cf361e8009180e7f44a52e7f43df2e7e3af24e7c1d328e7be9b7fe75621b1e749b073e74840b9e7253829e71705cde710659ae70ff086e6e489dbe6d7cebbe6d3c175e6ce8c2de6cd35a2e6c8900fe698fc90e62b425de5fdd2f8e59d96b3e56e18dee56720aae5589c89e5465ba0e53549fbe521d0ffe4df26f8e4db98e8e4a63fcce4966ad9e4634e0fe45d47dfe414a759e3a96caee3990d74e38f2d78e3735aeee35521e4e3487461e33d926de32e2bb4e3165063e3106e12e2fab28ee2d452cfe2c5f762e29557f5e27552aee260d469e22d5330e221226ae21dfef5e2199ef9e1f74cd8e1b55813e191d67de17cf3aae1560784e102d5ca
  | 7, 38 => 0xed9369b5ed8e5ccaed8629efed7dc820ed6973f8ed65bc25ed5d787bed53f630ed34ab78ed1c0faeed127202ed09f100ecfead04ecfc3b00ecf958ccece2a26cec99ef6dec6e369fec489e51ec452fadec41d777ec1d9924ec1226f1ec0546f3ebf312b0ebaed3bfeba52384eba04752eb9e1ad9eb8af12beb7f205deb7e1f2aeb5bbcf8eb58a678eb576e8feb535dafeb406b8feb2a7523eb222eefeb2014dbeb1dc141ea9c8c53ea9a6fcaea5d0618ea51b237ea31a50cea036fe4e9e4b65be9e47330e9c1773de9a32746e985e137e9840b59e9566778e93b0ce9e939b56ee935373ae927bc4fe9060583e8e9640be8cf8ba4e8c5a5c3e8bab8e2e8a78d9d
  | 7, 39 => 0xf36d449cf318ff3cf304554cf303b9a3f2f21463f2d7cacef2a2d6cff280ddebf265fd7ff2583d4df25261f5f242239cf21bf636f206f478f2010226f1fe0360f1e60876f1de31ecf19fc01cf195bf85f1784439f136cbbdf0fc6b45f0ded38df0d31038f0c92a57f0c49457f0c1c55bf0be3d76f0baa007f0ad96f3f0799319f064dccbf0471cebf04110b8f02d76b9f0296f4df0210b71efed77cfefe7b902efdf8af1efc557bcefa50aa1efa3059befa2a6e3ef95be8def901e62ef57b8faef3e65bdef335fc1ef015542eec4f473eeb4623aeea09446ee894606ee33f0d4ee21ca9eee16be6bee091bd4edfc848aedf34286edf00c4cedcf55dbed9b84ae
  | 7, 40 => 0xf848f742f846288df832bf9df82e5cddf82530ccf81aa65df80b64f7f80abc96f7ddd509f7dd5dcff7c46fa3f7c43d1bf7bdb557f79cbb55f782419cf7717167f768559bf75b3d8ef7568747f7273050f6ebbdfff6d37512f6bcedbbf6b42a57f6a9cb55f66671a5f63f1f25f61a42fff6028940f5fb6d68f5e55e02f5e05daef5c1194ff5b4f1e4f59e44bdf587c478f58760f8f56e4c46f560fd0ff5373f08f5303f75f4f361d0f4ee35ecf4de17fcf4d0f0ecf4c241aef4a423e9f490429ef484ad5cf478ee65f4782ca3f474fd27f44d6af7f443b5bbf41bbb30f40d8c09f40827e7f4081177f3ea28a4f3e0b20ff3a8a818f3a4b43ef38691cff3733036
  | 7, 41 => 0xfe770e46fe6ec95afe69f639fe3cc758fe24198cfe1584a5fdfa76aafdf0164bfdeaed64fde8e296fdcd4ba2fdb3f8dffdaefc54fd50c364fd210eb2fd1ceacafcdf1884fcd4c42dfcd05c09fcc3aa8ffc967d23fc8bca0cfc5d8465fc5b4afdfc34fec9fc02cecffbfc5ed1fb9bbf1ffb88fb78fb564cfffb50f6a5fb402858fb26bad0fb152cbbfaeb1bb2fab6ff8cfab36ce9faa5118ffaa4bae6fa9a2baafa86c4fefa4e962dfa45a830fa3fd5e2fa0187f4f9dbef63f9da0e89f9c5922bf9c44b15f99a11fbf9611aa0f9552142f9530003f93a5051f92dd199f90e8f31f8ec7033f8ea7c35f8c0b716f8b7daf9f89e2a03f8963f60f883a775f84aa17f
  | 7, 42 => 0xffff0634fffe1ab8ffe4f2f3ffc7aef9ff945926ff926020ff86098aff4e3096ff46578cff3d1588ff32ed62ff28d2f9ff17c595ff0eb918fed3200efec230e4fea4321a
  | 8, 0 => 0x14c25be7147805fc147387c814445611140ddc3212b5374512a036a6128177ed126ac74e11c9fc59116093e11106cdc710af571910739a89106602d20feca8e60f970d4b0f52f7e70ecd7e060eccb7400eb2ba8a0e9187990db3a33c0d4c5b2b0d359d660d2e3d660d2c2e290cda57470cd4669f0c041eab0bedd9ed0b8bbf6b0b198ec00af1fed60ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a7108cb2a35085dcf47082f241e0801277907f0d024076fb91e0769545207540f0805e2e7ad05c078cc05af33680544cdf604be9b5d0499b2c10402104d03320e7802c7e1c6025a06d3020fff7e01c0cf2f01737d8800f8abef00993e4c002f4827
  | 8, 1 => 0x2c9d909e2c33b3742b5379482ad2a9b42aa950482a9cb8fe2a339e29292e66d9285b3b5827a4a97826c74c062595651925029ba324ba3ed6249d63ef249231972491509123d4986c23937e852358f6eb22f2b39021b447422140d9ce2136416c1f96edc61f505e561f28e87e1eb180c41dbf2e791da0f8bb1d42c60e1d2459041d22f2e51cc1ea541c8d2d2f1c3bd1d81c1a73291c1160c61c02e4e51b9b06e31b5f5bff1b54b30e1b36540e1ae156291ad3e37a1a52295d19edd2a919b15e68196926bf194d07b418bc18ae17c02815179ba568178028051773f915175be9b21742223f1741648716c885cc167ebc1d167506e115dadce1159b56a614ffc7cb
  | 8, 2 => 0x455fb1d04541e84844aae862440fed9243ee7c4343cfd02243a4cbbe434d744142a809fe42694ba6414c634941403734412582f040f62fdf409e34a4400015073fd242ec3f521ef63f0ac68d3eca17bc3eb72f933d9f9c853d9cd9ed3d084ce73ce7d84a3cd4cbae3cc117773c8ae61d3c5cd0913c394efb3bcc4b8e3b6b92a33aefec363a49496139c37352398f9d1e382614fb380b1a5e37a1d1e43797b31a376a4f6936aa15773578c84e3551f27834f9221f34bd92e333e1e4f433c0c90033ac49493354954533513a6032db8bcc3265f7993263f9b831c32ec331b30d7c315f0dca30a33131307f0a6530452eee3002663c2ff1212a2f21b87a2cf45da3
  | 8, 3 => 0x5e4f53365e471a635dece3b65b8a9b545b7badac5b1760205ab5abb15a9a33625a44828159bf3e13595fd07059428c4e58bcfd2358652e3d57c4634856b1349156a65876562852a055fdc57d55e7a0d655da7180555e780a5541a428552f3dc754bb11625400b90d53fc1e2653ad13b6533db7de52eda10b52d41b9452b2351452652dd5516466395111b38450c1bb7d50ba5f8b509f8ca35046c4424fed6a864fc5f4ae4f4e6d214f1c75a54ed13bb34dcff4e94dabcdca4d476b1d4d2e4be94cae6cf64c8d80f44c50a0f34bba97004b550f714a93910d4a6cd03a4a0c99e049e52408497bcdb248be36e94716cec646e757da46cd9c50463a0f1745d1eda1
  | 8, 4 => 0x742c1b037414985b740279ad73f742fa739f2b3973793d24724ff73c712a2db970821968704ba8336fef2b266f1f7e7a6ee55b736ea16f056e3ca8b56dad8e6a6d97aec66d16df326cd46e566c8deaf36c615d286bfb0bf96bf5ec266bf2d3266be357526bbf6b7e6afb3f026aeac5db6a866f276a3c8bb96a0e5a806999900369904ec96986998d694eed63690b818468f8c50e6874221a685bd80f679e3ab8679b211f67108e526601c8f4655e0be1655be55d64bb1a6863ff7f4763e020e463d8096f630363cc62a89ff761b0ce8d619f6a4561759bb26131850560f5b64260c081b760965ffb608a602b603fd0126001d5a75fecffb25f3a646d5ebd6c47
  | 8, 5 => 0x900cc7b68ffad9b98faa1b9f8e349d828dbf9f568d8425078cac4f718c5ba5cf8c27a7848b9a7c8c8b4b4a8a8b3625d88add29228ac1d32889e60ac88969c355895dd9a188f2ca4188c8f86088a3b6dc86bb27768646d6de861a5c8185cf5b4385b3ccb1857f377784d2c1758402ce3784013fe783b31a7d83490ab082fc9636824f20f6824ebd7681a2fbbd813bcdaf8124f5e78112770580d4e8878077f719804dee4d7ed5e67c7e67abc27dc3c7c37db0481d7c3a52057b9abeb87b4367897ab727867a5ac6337a51c30479fc07f67985c09778e4f5a278ba6f2e76e1ad9c76b73a4776abcfae7663a7c6764d3db5764401fc75a33707759045d87584e273
  | 8, 6 => 0xa54e664ba4c92733a3efa234a3dc3944a3bebdf8a3ac4ce7a304b735a2878a77a1eb8460a184c90da156df12a08ce91fa07a6a93a039bc45a022680c9f9b20929f36c9de9ee8568d9eadcef39e9b8e0a9deb9d439ddb52d89dc6e8679d717a869c6b500d9bed4a379bea8a5f9bca85189b87d20b9b6ed1639b4c7f429b2fddca9b237b579b0132a19a8d182a999e3acc9946354f98e1de9b9839f57d97eea95497b3be8397a2ad889790a9e0964fc4fc960bbbd995cb9afe95a70165959b5dd2956af0e49542aab194ffe11f94dbd1b49492ddb293a06ffc936b4ccf92e1305c92427637923c767591ffdd07917f8e97915ed34090dec3a290c13cd3903af60b
  | 8, 7 => 0xbcfd0d22bc41653bbb553d6fbb389c78bb06d224bab4727aba322c81ba2b822db981579cb940c30cb93140c9b8db3bf4b8285278b7f96484b7c3fbc4b7acf0edb7794bf6b750509fb6ff2650b5f481dbb5ec2866b5e0fc76b5611d4db51da5ecb3ef6d88b399a266b35ff266b1d8d9dfb19e29acb1838f47b15805aab141b29ab0bd8805b0b06ff8b040f069b0316723af973d23af359018af0a244eaedcf6e2ae6ff2a8adb8d1c0acf9e6a8abf80939aba7945fab858806ab7128a0a9536d8da92e1f67a8fdcabba8fa3d0ba8f48ae1a8dc75baa8aceb64a888922ba7de7870a7420870a708bb6da6ea9da8a6bea662a64e8b36a643b4c5a5ef21d7a57263d1
  | 8, 8 => 0xd753c3f4d749a837d71460e3d6a4388cd676da41d65b2656d5e14379d5053b33d48d31c6d428db12d3f99519d3f12e28d3ba0645d358ca24d277431ed23eabb7d1e2be24d118e234d0bc3a17cef2f817cedaf033ceb7c1d8ce904c00ce63f497ce16f6e3cdc8ba32cd52d7cdcd10f587cca5cfb7cc2257dbcbd6d1cbcb78c448cb41d630cad7f953ca1e5d15c9ad816cc92fe007c88323f1c7abb727c77d5d96c6dc9e7ac6457565c629c73fc5eaeea0c58557c3c5825014c5742e9cc52d073fc492f2f4c3827a75c3753fb4c2d474bfc1ad5ec7c11b76cfc08ae272c060a091c016ba9bbfd6d0e9bf75efa6bf51c55bbeaf8f93be769f18bd541193bd15572d
  | 8, 9 => 0xf198da04f179c596f029aa86eee28738eeca28f2eeb98278ee18b783edacebaced6973f8ed070007ed03ec8bece124ddec9f0221ec907bd6ec85e6b5ec663512ec4ae460ec31def3ebe13684eb7d2b56eb2014dbeb047504eade399aeacf38b1eace13c6eaa4dc92ea5d0618ea483678e9f6ba3be9e3dfc4e9430aa7e892c0b4e88d9bf5e78c552be7311744e6a45857e6918e0be62388c3e5685c65e4ee680be44ff14fe4386609e3412cc1e27df1c3e260d469e2182b15e1f09bdde1edd638e1c02f6ee0fcdae2e0b0bd65e03fa7b4df1b03fdddce86eeddb2f137ddae2572db7c6105dae80bf1dae1e332da067d68da025fd3d9e2caf7d99ad6ebd7593a2f
  | 8, 10 => 0xff89d50dff257e59ff123350fee73185feceb7ccfe87aae0fe09dc14fd210eb2fbadfa39fb8cf931fb25dc2ffb1f7172fabb6945fab21684fa5ed6e4fa359d84fa1398e4f879cc89f8437cc5f8037aa5f7a272fef779aaaaf6b22f67f63e7977f63b5758f5f81425f5380deef4da989ff4c886ecf4643038f3c7c4c5f3898ba0f29bf981f24622c7f1de1c4af1dccc71
  | 9, 0 => 0xfe971ab2f9554771f61649e1ee12c54deab44034e5f2c308c708d5a6c68acfd0c0a94172bc1d1430b40748eeb158ad0fa4234630a0e187959437159c8ff96af68302b3d677cbd18269904ec962a89ff75d017f515b40b6ca4e31041e46d9577144efaef6448b58423d084ce73ba45360358f846f1957081117a485a0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2020501c60200000020388140000000000018000040402205000008081c4080045514214c080000202621020000000006100000006080440a00164c0008c04000000000003800154040e301000140b2026020030406028c0400000826090200000000c010500000a218240a00620d5104c04006c82c429808000045440204000040b20260400104d4214c04008c12a20981000000000000600000000000040046002018c0800c090a01180800d535041301001b04a8826020000000000003b28002c80a01764c0058c1401
  | 1 => 0x290809826020036540214c04000000000002801180080a302000006200440800000c130081400c218201182801854040230200202030146020010402028c0800ca20a011810000035041205003026a10a6020000041404810000302c609808000000041100001828080c60200404d4008c04000000c071020005800812302001800b1826020061095008c0800a408260980800d91040e301000000b182408000001610481000c0a28429810000000806205002320b18a6020046540214c08002c828071808009905901302
  | 2 => 0x6080c408000000000840000809a84298080000150022040028aa418260200000c1300810004c882071808010115002302003284282460400304c0018c04000ca28011810018530441301000002081c4080036002028c04002aa02801810018435402301000006081c40800000410088080060a020518080145059013020022a209806020006915300c04000012a20901000580080e301001a82a0046020061095008c040082882051810010121500302000000a81c40800620c1038c04002a90a801810010140006302
  | 3 => 0x3280101c6020036495104c040000182209020018845441302001320100c6040026441048c08000702c80980800000001210000232010246040000000028400000028860902000c115002301003284281c6020000002018808000c9a8011808011950085301000000a01c40a0010514008c08002a982601808019400812302000006a0824080026402048c0800828040918100099058c1301000820101c6020000000000020000d0aa60180800060280e30100000208804080010514214c08000002c609028000000812202
  | 4 => 0x1b0428046020041416404c08002082c609808000030006204002320a01c6020010540314c04000008007102000580080a302001b00100c6020036441028c04000a88209181001014000a302000b28001460400000d4008810008c882091810018830402301002022a0046020000016404814000302c809808010141402302000826080460200000d51008100060a02601808011900806302000aa809806020002816304c04008c10a01181000851041230200082a020a604000000000002400209a801180800c125441301
  | 5 => 0x82a010a60200000020288080000202011020019440485302000006a00440a000000201881000a4082809810000030101205001aa6a0046020000115300814002c804091810000040406204000008081c40a0062101018c08002c0040518080101354413010010a808826040000041310810008c82c80981000151040e30100082a010a60400304c0028c04002ca80649808001a1040e301000b26001460200000c001881400002280110100000304022040012a808826040030416404c0400a402c609808000050085202
  | 6 => 0x328808146040046416214c0800c298201180801190080a30200082050246040000115300810008092a20980800000080e2040000060a0240a0061509104c08008c980011808000040441204000a8808046040030540314c04000a80c071808014145085302000008080440400650c1214c04000c82c80981000c10584130100000809824080010501038c040082804051810018850505302001b02a8046020010402028c04006c12a0118080188304063010000060a024080000115018800002082c8098080000404c1205
  | 7 => 0x8080c40a00104c1028c04000029a809020001a1040a301002326a082602000014c4048140042804091810000201812302000000b2024080026441008c08000000c0710280002058413020029aa620260200001150188140020a0205181000000540e20500000a2a0240800650c1028c040080a9060980801191040a3020008260a0260200000c10188140000000010828000031040204000340a024604001040a038c0400a282c6098080101510c1305000000300440800150c1008c04000c82c6098080000154c0204
  | 8 => 0x2080c40800610c1038c140060804031808008505901302000000b18840a0001816404c0800001aa03102801954048530200000000000020062101008c080000000000020018840500302000322a0046040016514008c080020a0280181000000010110000000a2a024040040485008c080020a020518080101008063020002a0101c60200454c1300c04000022a07102800150280e301000040301c6020000816304c04008c8820118100002058413010002a010246040000000020400002c804051810011930006301
  | 9 => 0x202010146040065002018c08004a982209808000051101205000002a0044040040540424c080060a02011808000015402205000002088040a000080a038c04000100c05181000414140230200000030044040045054008c0800c428a80981001010080630100232600146020045416104c0800010140918100194404853010032a8090a6020046485008c08000002401101001942140230200000000000140040402038c04008c82c4298080188304c0301000322a00460200104c1300c04004a82c209810018445402302
  | 10 => 0xa4022404000000a008808006c88201180800594000230200082a41826020040402028c04008282c209810010145002302002826a10a6020000041008810000018820102800d540441301000008098840a0010548404c080082a28011810014552101302000006081c40a0061501104c08008aa2820981000c10080a30100310a29826020000101300814000002c42901001940080630100230a090a6040002816404c080060a806498080101058c130100000a098840a0000054008814000100c0518080119500c5301
  | 11 => 0x2900b2026040010416404c0800001a802902001054040a30200000a6a0240a0025416104c0400c429a809808004140402302002324a8826040060505008c0800c2a028018100000454412020008242804604004140a048c0800c090a01181000d50584130100082010246040016416104c08000d0aa8018100144058c1305000006a80440a0051101304c14000028a609020014841501302001322080460200000c400881400c2a020518100000504c42040012a808826020040016404c080000288809020005905012302
  | 12 => 0x2020b0826020000000008410000d22842981001192141230200202a2982602000011510081400ca20262980800001500e2050030a608146020062101048c0800000220810100101254413020002a428246040040540414c08000a80c091810000005905202002020b08260400654c1214c04008c0aa011810000040002202002304a80460400000d51008140020a020118080085058413020022a8a0046040046540324c0400caa0262980800595010930200034208246040021514008c08004c8aa801810000031006205
  | 13 => 0x60a0240200001452048080000000030828000035002201000008081c40200000550088080000000070820000005841202000000001c20a000004120480400001822090080000059012010000001014402000004130081000000a8071020000035441204000006298840a0041548404c08000020280101001010180a3020020a808826040045501214c08000a8140918100181314023010030a60980602000000030441000002880110200006028123020020a208246040006841028c08000018001102801010180e301
  | 14 => 0x2aa004040000000104410000002c4090080000058c1201000000a01c4020000000008408000012a01100800000180a202000008a10a40400000c93048040000004071008000015002201000000b10a4020000101028808000012a20900800003240620100000050244040000000404414000018a0110080000104122020000020814402000011521480800002808490100000404022010000060804402000004140480400001a842900800001040e201000006000c40200000950088080000182409008000040441201
  | 15 => 0x60814402000001503880400002908090100000104c1201000000008220a000008500880800000828090100000404c1201000002a98040200001141048080000000030820000035481201000006001440200001000188080000280649008000040406202000008a98040200000c503881400000140710080000514c1201000000301c40200001090488080000202429010000015402201000006281440200000161048040000182601008000041412202000000018220a00001494048040000102011008000045402202
  | 16 => 0x8090240200000c10388040000192011008000000101104000000000a2080000000310410000018a609008000035441201000008080c4020000000310414000002c409010000010402201000006298240a00000c1018804000021280901000004040a20100000848044040000149304804000000403100800004150120200000809804020000095400808000010a0710080000000c5105000000301440200001013148040000212031010000021412202000000b2024040000148304804000018a071008000040485201
  | 17 => 0x18a20800000150488080000202629028000000010102000000b18a40200000c53048100000102031010000000100102000000008020a00000d5008804000000080881000000004010400000600044080000105008808000020a051010000020412202000006a082402000001632480400002000510100000404c920100000428824020000101048808000008205101000003140e20400000a62024020000105204808000020a209010000030002201000004a98040200000c12148040000102011010000021441202
  | 18 => 0x628824080000000204408000028042900800003044120500000a090a4040000041424808000010203100800000004110200000a4a0a404000004140080800001020710080000500c5201000002081c40a00001414148080000280829010000035485201000004280440200000d500881000002128290100000104c92010000080882404000014d4048040000202629020000051481201000000a01c40800000c9038804000028a8090080000104c0201000000302440400000c51048040000000600820000040481202
  | 19 => 0x1022020000000028404000000060080800000000a102000000020a2040000000324404000000042880800000000e10100000001822020000000008404000000009081000000000610100000000822020000000018408000028a8490100000504c5201000002a8044080000041008814000028a60902800005150120500000809804080000016424808000028242900800003140220400000a6202408000011520480800002928090100000314022050000042a0040400000412048080000202209028000005012202
  | 20 => 0x10a204000000040440400000008488100000000c5101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x80000400
  | 6, 0 => 0x781d0700806c0806819060170581503c0205013048110400f0380d0300b02809020070180501003
  | 6, 1 => 0xdc360203503c340cc320c4300bc080b80a0b42c0ac2a0a40f0a027098250702408c220842007c08
  | 6, 2 => 0x5c201304b0204a124301200811c071183a1144410c2010841100020fc3e0f4300f03b0e8080e438
  | 6, 3 => 0x280205c2c0a86017c5e1745c16c5a1645815c56020471545414c520785101c500204f0c04e0084d
  | 6, 4 => 0x1dc371d8271d4471d0731c8520b8711c06f1b86d0f06c00c6b1a86917c6819c661946418c6207c61
  | 6, 5 => 0x2144d03c0821033160830741e20855204801fc081f87d0207c1ec7a1e40808c701382709c7803c64
  | 6, 6 => 0x2709b26899260972586e044952501d0749302c92080911789023c8e0908d2308b228892208702486
  | 6, 7 => 0x2b42c2b0202ac602a8a92a0a729817090a525c1c290080785328ca2284a005c9f0201d06c9e0c89d
  | 6, 8 => 0x1c8082f4242f0bb2e8b92e0832dc20240b60201d1ac07008852d4b41ac532ccb22b8b1008b02bcae
  | 6, 9 => 0x1a018324c831cc6038171f4271208f314c40206130cc23042b120a72249821cc02fcbe1f4070200f
  | 6, 10 => 0x3780204c62374dc1acdb368d90e82c360d735860354d434cd20201e344d033cce334cc25ccb0a4ca
  | 6, 11 => 0x238ea03c5f3a408084e8054e7248e6394032ec08390e32ece203c7214824384e01b89f1080837cd1
  | 6, 12 => 0x3d408090e6088f4328cb3cc880c02e3c81c0c0f13c0683bca42043a3a45205cee3b4ec310bb3acbb
  | 6, 13 => 0x291034080803c3026c30404d43386b0d1003fcfe190f0260fd2f85e3f0fb3e8083e4f83dcf630008
  | 6, 14 => 0x25c283b4b603c9d0e8eb214b514cb1428ee2d909420bd0540841d0629452414972cc1c350764100e
  | 6, 15 => 0x4551402113448122f82e060084440d091102d8082dcf83600a43c570ecbb4390d4210c1690b3d0a1
  | 6, 16 => 0xf52047c1501c7f0501d25c084791d17808199034711b469194403a460480540845c6b0751612898
  | 6, 17 => 0x743e4b41d430114b12b4a92932c31164e14a1272400f370bd4985f061254912303c1101d224841c
  | 6, 18 => 0x1d9354d1332cc4f27cc73983d4c90d4c4c5458034c00f4bc754b84844cbb1185017085060bb184bb
  | 6, 19 => 0x2ac663053f4c447074cf1a0522993e4f5174f13b4e9394e0254800f074261581d05537074794d852
  | 6, 20 => 0x518d72953c2d811405451201520408074744d8733c126511101d8710094303d422346d5052d50008
  | 6, 21 => 0x50d1041d30544ce13c815414f1fd351494e534a25300f0b94b0554a00815525484c8bb020bc25947
  | 6, 22 => 0x783a269591d808138e20214d3dc2e419584e4fb55d56008f80e80f5545e4fd5454c863d03236152
  | 6, 23 => 0x74153d4bb584b1010ff2b0aa5808129d5357c860c1440215e5740840d5c32d5b2ec5a27c0f2e95a
  | 6, 24 => 0x594c4458a455802074481689b3e81005cbf084bb5900816813500ac02163430300e8161841701d62
  | 6, 25 => 0x3a8262c415368794d95a3c015078ce5a129074291a167584f50455c3e827248152cd560ad32598a5
  | 6, 26 => 0x744602115388085c0e13a8305bc3d5b92d5b5335b0e00643906d6b11d6a5a41d4e0b63e8f20205f
  | 6, 27 => 0x21025d0672052919573290083dd35008ee03c1d05cf2020b43a8d75c84b07112310e65c52652c48
  | 6, 28 => 0x380300e97b5e8080096f179164cd2c09d79559784013f2057717408094c35d9750900826c1735c92
  | 6, 29 => 0x20bb6005e0708b0212941ccf42c5b4417f3b90a464540cd7e011044257d0701e3d5025f0e9558fe
  | 6, 30 => 0x2d8305e133618245781e2753842c081f1093fd850207a2cc113c85e61183608ea2c406604152406b
  | 6, 31 => 0x138cf4758c62d7952091628cb599892a4a80209f301090f45d620ef454970c0093a8e945987464a1
  | 6, 32 => 0xf45e0e8260803f0f594240d7075936480617d2464523640a463cb1488b70718e0218d0d87c4ecff
  | 6, 33 => 0x1e40f538d2020d123c6b090cc01c5a591971400807833658c131cc60395e1798a3152f05cb465431
  | 6, 34 => 0x819a61d990540819c3c624420c0e1128b263436355366604701d8b5801d0b923465500242d2b882
  | 6, 35 => 0x688080f5a103cc46603a49408680bb05d6f02192578215049b0205d67d9e00d9d11c8d03d106719b
  | 6, 36 => 0x196669c6a00da6055a5184152494c050da52d3b1d9486688a009a468c08170683fca21788551452
  | 6, 37 => 0xbc6606510208ae020080780f44064218473b05e1482e49c0837d993f1aa2ec3c01da96a18202c15
  | 6, 38 => 0x4245e6c01d6bc8e0900f2a0e967cee6b9ad0fd5b32c086b1666ad084185a25cde1887b591162901c
  | 6, 39 => 0x238611c48e26d866c46409cbc6819e
  | 7, 0 => 0x6e9c470cea709c1700026fcea6f8766f5bc6edba009b7079b96e1b4180cf009b76d9b5455b46cdb2
  | 7, 1 => 0x6cd17759d572db4699d474dd2745d073dcc021ce735cc72dca441c97209271da6640c3719c52941d
  | 7, 2 => 0x789e178008454606b5150f5bd77c07779c3721dd2f8da1c9dc75dd576dda6e59e0f5d96ddd875c07
  | 7, 3 => 0x21ed45db835dec33dd6021eb7a83d35ca50c1e9751e8301101d93b79dbd799e53a802791e3559bd
  | 7, 4 => 0x631e5699f70f5f633dc40c1ad7d5f4719f3721e31d9cf559f2715bc7b41d7c5d2679f0139ef7b8da
  | 7, 5 => 0x6f60480c5c80a010211573a006cdff4545e73dd57f9fd7f1bc009fb751fa168e06cc7245cbb7e5f8
  | 7, 6 => 0x73a090f5e66e5a680dad1ac1e78ce9009e37edfd3d5c74420881c4e819d202205021f9294026e802
  | 7, 7 => 0x6dc3a020bb0420d1803a041fb00a0c698be6cdeb75ccf82e087151072de36f1ed6ec3d82a077e83d
  | 7, 8 => 0x404e1d85f6b5e32499e77e134541d7fdbf455d41801b78ddc7a212844027161083dd52960e80dc8
  | 7, 9 => 0x85011820082958c45e0375c3d699e4859ef7f9f52ce155253b74807800023a5de851eb6cdff249ce
  | 7, 10 => 0x879ad4eddf3a9cc73a1d8707277a1b7561a7cde90205e85a1900956860726f002711b871c9202217
  | 7, 11 => 0x7d80874c070b5dc779c8179f80759e0093b82110889b9699de8862069808138263fc174543d87dc4
  | 7, 12 => 0x711cb89dc72fa030222682026751e56d9db714cf67808859f3894106e43077a24851dc88e12871bd
  | 7, 13 => 0x1820c819b435dde6cdc8749ef8a802699568a4023fce914c6b0f4020b43d8a06101e0f71e0d6f4cf
  | 7, 14 => 0x8bc492f9ce7b1da7d44971515631b4021c545db88b8a5041b47be140093b3a62d679158b22b6de14
  | 7, 15 => 0x785b53a4fd0401883a33009f901de52edf76e9bc01c5a8c9ca82dc74421c056148c5dc10e3080dbc
  | 7, 16 => 0x76dc88d5fb870a56985f021b7099bb6ea0975c1e7c1b76b5a68d00877d38751b76d092739fd7183d
  | 7, 17 => 0x1db3825fc13808182398addb7ec608e1b37141d7b61c781e6721f78ddce0f5a66e23675601455cc
  | 7, 18 => 0x92177799e78deb7b59e041157980800a3c834308edc37a0117983a0420217e3a139e7454026d174
  | 7, 19 => 0x75dc4238be3a5bc0f5de1c9dc01e406f2074ec2d022148fe3e880087320d86a3d7bd0f6f11523802
  | 7, 20 => 0x5edbf03e227bce98edad6f017819e303de6021d59045e455e37204901de50f5d3008e94edbb7be37
  | 7, 21 => 0x80008871ff77c76821747f408071d98501b8c5bb6e45371e27852193fdf93a5cc30ccf0f43d441e3
  | 7, 22 => 0x8a61e6e6427701c881b378c3d0f4267ee178adec7984e1801d8344e01e220f5a602115698cf6de02
  | 7, 23 => 0x7f6037ac1e710072d1f57e4024559e792416983d711bd0e9dc296438f9e66f1dd849cb74430041eb
  | 7, 24 => 0x7963f72db775c3d7dce96f1b98500890dfe5d1ce1ca466fe457f1102490206dda78dba91030009cc
  | 7, 25 => 0x701b76e1a60441b7e4e974a2b139fe041b829202721d4075e6454e916a12731fc731bc9160314dd5
  | 7, 26 => 0x6f1d5740cf6f229182302d2278d115055c590dc56f40891d1778dd11700843dd9679fd179bd754c3
  | 7, 27 => 0x8c8b49259e091fc6f5f0729c56d9c67cdde2960f75e12771e63bce983618679fa8704e73e486dd17
  | 7, 28 => 0x6d1db755b3809de79de5296297de4b9293b4559e84a14021fc786027adbd0ca140c03d7b5b70220c
  | 7, 29 => 0x93dfe939f902008009f571de667a16021e6054077c1da834be060d8751d61ca397f64d32dce3aa4c
  | 7, 30 => 0x930a6699ce90dba8825181e1e9420b78c1e1243d0f5bc09cc33a5c58ddeb911bd7303d7ae3017a2f
  | 7, 31 => 0x748d712654722062e9c794c073a63b6f616745c533e408d9ce022297c20d6ee520723573a182940f
  | 7, 32 => 0x181eb801fb8e6417ea0a3a5f77703d8403d7f9cb06c076f644021de6e01e915fe056367544e45c1e
  | 7, 33 => 0x5a656529fd172087b4027d6174561480dc77e6548d1d76d1eb3c1c43822a849ef7fde3838a5955ed
  | 7, 34 => 0x455bc6e5177e6250421278e404edde1385a075bb380be962576f20d3a45e6f11567802779bd870a4
  | 7, 35 => 0x78c088c43d0f5cb6edfb969dc7611592949281d46f017965fa81c5c180307fd1700a230407271a12
  | 7, 36 => 0x798170203d74c1773e1c021b70c9db77e5c8a4173a40205408179d981e5b440277443a3a6517e1ea
  | 7, 37 => 0x89c60881e804242294728a517705ff698e9850cf6cdb7180070f651761c485dce7be3f9040886007
  | 7, 38 => 0x6b407021c577dd800a57778617f8616dc153a64f711ff7b6056f65d045f185df87b4b67b1b97f1a6
  | 7, 39 => 0x1c9ed009de7dde5755e37c5150760133c4e8b015754086f04300a036cdbf1d9bc179f76d0302f9cd
  | 7, 40 => 0x20e977a1f739b4749b3171e3679bb456438622f73db8009d46f611960026fca513a247d5b872060
  | 7, 41 => 0x7a188fdda8360278e5e33e030224f799bc745fc3a4f76f0303a4a5009e014dd171e2518255361db
  | 7, 42 => 0x7b5eb09db96f214905b87fdbb2f82414e0d3a4027fe3e81e147a03d69a297b4cf181de178070f510
  | 7, 43 => 0x8908e779fe71de33a5b32ec8e09002785ed722037c460812590f64388e3812610739dc0219e53e08
  | 7, 44 => 0x796042963e7dda66ee1e076171251797c027521d678be750cf7fdbc455cc71e277c1e57dcbd8645e
  | 7, 45 => 0x8722469824061eb7700f699741ca600086f6ec117f5d375008295ed705a60201c7c9e67e4766fdf0
  | 7, 46 => 0x2f9b771008071cc7ea1d721d19881c33db9859fa80c49986103a40805ddc716367a8080f5e391607
  | 7, 47 => 0x7a607719ef8adc47c1bc809df7f99e3a402954020221f6b4088400269a1678e44074a56fdbd045f7
  | 7, 48 => 0x33c02074027d44e91a377564b72e4303e3e14e050210f78c613a6149093b6e5ff009b88691045ccf
  | 7, 49 => 0x455177fdb769a63738080f5de7c90f6796b020d87a5bc2f808631e3020e9861e56b64a7ddbc8de2b
  | 7, 50 => 0x6ce4192de57420d83df70f6036980887807799cf062111263e6d232849b96dc3d7ddc93d51771002
  | 7, 51 => 0x7f5c46b4612e80299460750be739e86983d7b5d4295bb7f5c69761514de7739e375db53a5e5991f7
  | 7, 52 => 0x734b3761c499c32009de4550f73d0f455f50f40780a410f4e94ee1070dd57f41d78e1c7b5da7f266
  | 7, 53 => 0x76617869ca7544e905bc7488e0900875ca4956667145e699d6849c76f1747c1d17e802849e4008bb
  | 7, 54 => 0x771d7749d47b5bb76225701bb699e38b60d809e5715b56e5bb7f0a5870a5021fe90e4f1c99e774a4
  | 7, 55 => 0x3dce933de68586078dff6fdf48a64c7ac7d965150c89c0080287dcc020271d9ed3a5e07b232730be
  | 7, 56 => 0x74830941da85c080c9c4859d777dc76f2027adb88b05e02117361d18c9fc78cf5071c2852166e4e9
  | 7, 57 => 0x67a1484030851ed6ee0b138d8988307045a80a076dc608e20c90c3d17a4a90dfc81d3b710fd075d7
  | 7, 58 => 0x980027fdef6ddcb771d76fd178b4b31d8a56f1c4441e2859c42e9b76fddc8a9cb7522900a320f515
  | 7, 59 => 0x778186b55685e122cdb0021fd2ea68525b70081500a107e5cc0f614369eb008727fe4b021cc8a8a5
  | 7, 60 => 0x679ce701ad7121277dd1009de988a57ee602921c2d8e97c0a03a9a673a1833c0701ccf870026d1eb
  | 7, 61 => 0x7180277460809e3884cf7385e711c26de69831f37c13b809cb6f1b77f23701c3d69808021b571252
  | 7, 62 => 0x8422c3a5c893dd513c27708e90226a3a5e5441f70f6248d8087fddc009bf2d9ff6dca4794b66e5de
  | 7, 63 => 0xf4d8185ad77c0880a506d9cb76c176f03d73408361b7139c5301fc381bc73cbe020fa295fc8b9e3
  | 7, 64 => 0x699f84541d0c1f401cd787231811f372df582dc093c104ee4b09da6848308600875db46cc072f41d
  | 7, 65 => 0x78c077b6108584e239b82e8d4955bd249eb7106168415679e4779d18b8f7835c60e9bf17de36f1e0
  | 7, 66 => 0x75629871e22ee41751b97d62978dc8699cf851cf699e69699e794cf3a643719f5841f79503d8681d
  | 7, 67 => 0x755bc2ee3e2f4088725467a59558a47b2233a5d9009d987de67d6360226b0760771c103a5d500a09
  | 7, 68 => 0x369a6009e9731da760a56ec2d859d16e26c24a41751cb3a51577a03021eb81c4e3a608454bb098f7
  | 7, 69 => 0x7f9fc021e01ca0c641ed1d9c24ee10836583ddc70226d771b7836106f5e57793b7d6326b43d77cbe
  | 7, 70 => 0x7480f295ec040bd80e5d7c0603a4ff138e96de1c72dba10dc47fdd183402909de85c078c9d270614
  | 7, 71 => 0x45cff7a049739d4139c571df76d808009cc889c78a6076e1e61c9c0698a56dd9e8751777dc400a17
  | 7, 72 => 0x780f57bcf08d4f77f612209c5799a671e41975d57e40801db43a5102f5d5699d973a04780b690d15
  | 7, 73 => 0x21b8295dc8f8082fa56009bc52408009dc0f418179f98fde36f1f87185f296217394f3c07273802
  | 7, 74 => 0x1ded181b5798606d1f66cde375ddc771e6709fb5d22e00a43755cb0c00885dc47544e881156f5e3
  | 7, 75 => 0x421c72d1577a3e7e4a57282645c026f1c25d1cf2cc490220196de3055bc6f59e809b7824cf2ee00
  | 7, 76 => 0x905c57de03755de8c43d779c7730e970802969d1739c73ea1c835e945c4e75604835f0885fd90dc5
  | 7, 77 => 0x2f5b400a6e6e4bb7d8086ec08751df454e97b63f7559e17802679c87e9db32d9e1c8026dca572db9
  | 7, 78 => 0x7bd747c03d6cdc778dce771fc7adc7282186e22a9be090093b6f5e86dc182965601c087600779808
  | 7, 79 => 0x9b878c9288a707105e020a573ccf7ae4c995908526a6f1c3061e0871b4786026cdba7addc0c015
  | 7, 80 => 0x77255859bb842718bce9869fe0080800a1290dd2442190b5566f05e80dc603e07021a683460871b3
  | 7, 81 => 0x6e5f9795cf3a4e9871fc884026e6038a407678087561e6f5e606de977a3e009f077244721e2994f5
  | 7, 82 => 0x9804f2edcb1c9ff75dc62edb971dfe8ee1a0f51783e02760e97223682602801da6d1c8905fc91a18
  | 7, 83 => 0x834b384a38812292d0e90620e4ece967a1201e14888a50765985cf5248f078ce9239ef2f9cc5d04e
  | 7, 84 => 0x260749ce8499e741cf021c27622f78e25008b302246
  | 8, 0 => 0x9da7b00a7a76a5e9d6728d6779e03d9ea1c9e678961da9de769ce7245e1c9d6589ce748d4079ce72
  | 8, 1 => 0x9d2589e27497a819e4e98fd9e9ce809fe359d9156dc079f83d9f67a9e2779e275979da9627d97a7c
  | 8, 2 => 0x9ea080227ba067f9f9da9de7d8e2770083d0f4e99d8e90f6738d51576a829ce7a8e27800a770f677
  | 8, 3 => 0x9d6739f915768086783d9ce769f23501e78a0e5ea09159ec3d76a7da0a7d455fb4567e00a7a78e73
  | 8, 4 => 0x8e235a09de9e43d00a353a658009de9fe75a0a799c9a645e769de7b76a7e9e280a0e5e9da789ec3d
  | 8, 5 => 0x9f675a059e9f6749e4029fa359ea836e6798e1b767a5e9de587ee7f9de7e6e4029e281768079ca73
  | 8, 6 => 0x9f1159e27d76a739e60845658679a69d5e3042809ea769ca83009a69dc3d0f6738e2830f67396115
  | 8, 7 => 0x9e278a0a5e8d67f4567a020079ce389f2809da739e6799d4079ee7ea0a81454109d9b99de3578e77
  | 8, 8 => 0x45c02a0a756783d9cc3d76a729ce748fd9e6f676455159d0029fe589da789fa76962759d67ea0a77
  | 8, 9 => 0x978088e2786de789f4029d9cea04079d2779ea359e002979ce9ce7776a779cc3d8d5fb7ec3d9623f
  | 8, 10 => 0x9e27e9de7f9de7f9ce7b454029e515a0e75a06779e1159e678a0276456768d43d9d9159eddaa0e80
  | 8, 11 => 0x9ce770f68377a750f673a05b7961b7a09f58d6809d03d9d9fba02589d8029e676454029f1b99ca5e
  | 8, 12 => 0x822759d80278de30f402906789627da01da0f6389d83d01e759c915962750f67a00a7b699da05638
  | 8, 13 => 0x9de819611700a759e2359e2389ce3500a7c45c10042580f67976a359fe81a02809ca76822739da35
  | 8, 14 => 0x45e77870029ddbd45e8276a5876a739f2759d1b73a67f9d2838e2359e43d9e6779d5159f9b79d9de
  | 8, 15 => 0x9ce759ee7d455da4543d9de088d67c73a7a73a38a0e3f78d159f5bd9067678e810f67a4567c8d658
  | 8, 16 => 0x9e6769fe7876a739f27697a750f67e9d2813a6839e0029eddaa011501c3da02589da35962780403d
  | 8, 17 => 0x9fc15009b9a0e7b73a7f0f43d9ee359cdda9f677768029d2794543d0f67a3a6786f5a645677a0e80
  | 8, 18 => 0x69a7501e7f45515769de6983d01e7577a5e7d51500a7377a78456837d67d45e586e6769fdb79ea77
  | 8, 19 => 0x961b78d64145e7b76a7e6e6809fd9ea0de39fe76a025800a760f6829e5159e2413a43d6e43d9f678
  | 8, 20 => 0x9f67d768070f63800a759ea788711577a7700a7869a8176a77a0a738d6733a4e99d6580f43d6de74
  | 8, 21 => 0x78de39d117
  | 9, 0 => 0x70f51701d1701d1745d1701d1745d1701d154551745d170f40745c0701c3d0f51545c0701d17
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 1 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 9 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | 4 => checkCutEntry dom_59 roots_59 8 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 8 s ws hint
  | 6 => checkCutEntry dom_62 roots_62 6 s ws hint
  | 7 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 8 => checkCutEntry dom_27 roots_27 6 s ws hint
  | 9 => checkCutEntry dom_29 roots_29 7 s ws hint
  | 10 => checkCutEntry dom_15 roots_15 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_384 : ∀ i, 384 ≤ i → i < 398 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 384 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 398 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 616 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 616 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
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
private theorem z8_160 : ∀ i, 160 ≤ i → i < 167 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 160 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 167 → Z 8 i = true := (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (6079296591360819278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 0]⟩, ⟨.and, [11, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129143__k11_aux

theorem PEqualNP.Outside.V_meta_129143__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6079296591360819278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6079296591360819278 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129143__k11_aux.upper, PEqualNP.Outside.V_meta_129143__k11_aux.lower⟩
