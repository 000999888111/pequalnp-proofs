import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102250__k11_aux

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

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffff0000aa000000cc00000000000000ffff0000aa000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffff0f0c000c000cc00000000000000fffff0f0c000c000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffff0f0ea00c000cc00000000000000fffff0f0ea00c000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(25, 89), (26, 58), (27, 59), (27, 91), (42, 58), (43, 59), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (73, 89), (75, 91), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (88, 89), (88, 120), (90, 91), (90, 122), (96, 112), (97, 113), (98, 114), (99, 115), (104, 120), (105, 121), (106, 122), (107, 123)]
def r1sG : List Nat := [25, 26, 27, 27, 42, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 73, 75, 80, 81, 81, 82, 83, 83, 88, 88, 90, 90, 96, 97, 98, 99, 104, 105, 106, 107]
def r2sG : List Nat := [89, 58, 59, 91, 58, 59, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 89, 91, 112, 89, 113, 114, 91, 115, 89, 120, 91, 122, 112, 113, 114, 115, 120, 121, 122, 123]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [91478967270000, 56192455503930, 91376288690265]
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
  | 0, 0 => 0xff000fff000ffcffcff0f03f03fccce20f3eaa0dbccadfffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffab4fff6ffffffffff0f4bf53fccce25f3eaa5dbccadfffffaac9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_126
def pairsG : List (Nat × Nat) := [(14, 78), (26, 58), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (48, 112), (50, 58), (50, 114), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 78), (70, 102), (74, 78), (76, 78), (76, 108), (80, 112), (82, 114), (84, 116), (86, 94), (86, 118), (88, 120), (90, 94), (90, 122), (92, 94), (92, 124), (96, 100), (96, 112), (98, 102), (98, 114), (104, 108), (104, 120), (106, 110), (106, 122)]
def r1sG : List Nat := [14, 26, 30, 30, 36, 38, 42, 44, 46, 46, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 70, 74, 76, 76, 80, 82, 84, 86, 86, 88, 90, 90, 92, 92, 96, 96, 98, 98, 104, 104, 106, 106]
def r2sG : List Nat := [78, 58, 62, 94, 100, 102, 58, 108, 62, 110, 112, 58, 114, 116, 62, 118, 58, 120, 62, 124, 100, 78, 102, 78, 78, 108, 112, 114, 116, 94, 118, 120, 94, 122, 94, 124, 100, 112, 102, 114, 108, 120, 110, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [116919114821732, 116780936356976]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x52132857
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x154015401540154015401540154015402222222222222222222222222222222255555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa000141414141414141414141414141414142200220022002200220022002200220055555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x23ca86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf0f838f03cfcc368e0db6fff0000ffff000ffc0ffc0e00c737ce3bdc030080034fffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf0fa3af4bcfcc769e5db6fffade5ffff6aaffc0ffd4e55d73fce3bdc0721a54b4fffffffab6b9
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 7 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 7 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(14, 78), (15, 79), (25, 89), (26, 58), (27, 59), (27, 91), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (42, 58), (43, 59), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (68, 100), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (73, 89), (74, 78), (75, 79), (75, 91), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 120), (90, 91), (90, 94), (90, 122), (92, 93), (92, 94), (92, 124), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 114), (99, 103), (99, 115), (104, 108), (104, 120), (105, 109), (105, 121), (106, 110), (106, 122), (107, 111), (107, 123)]
def r1sG : List Nat := [14, 15, 25, 26, 27, 27, 29, 30, 30, 31, 31, 36, 37, 38, 39, 42, 43, 44, 45, 46, 46, 47, 47, 48, 49, 50, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 68, 69, 70, 70, 71, 71, 73, 74, 75, 75, 76, 76, 77, 77, 77, 80, 81, 81, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 90, 90, 90, 92, 92, 92, 96, 96, 97, 97, 98, 98, 99, 99, 104, 104, 105, 105, 106, 106, 107, 107]
def r2sG : List Nat := [78, 79, 89, 58, 59, 91, 93, 62, 94, 63, 95, 100, 101, 102, 103, 58, 59, 108, 109, 62, 110, 63, 111, 112, 113, 58, 114, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 100, 101, 78, 102, 79, 103, 89, 78, 79, 91, 78, 108, 79, 93, 109, 112, 89, 113, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 120, 91, 94, 122, 93, 94, 124, 100, 112, 101, 113, 102, 114, 103, 115, 108, 120, 109, 121, 110, 122, 111, 123]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [67204650263610, 117884759729264, 116919114821732, 84796568582734, 95920431198297, 66169563207994, 95791582438478, 51811488195642, 91720324572272, 117781681814105, 60607748269114, 99218565446264, 118109106690404, 94687775647054, 115780950838884, 84796566561870, 84924913564260, 63133022244410, 115711509150320, 95894260759152, 67307730193978, 77163906423140, 91479032680304, 101616146346084, 118022921402980, 78267715304036, 95791582179417, 59833981756528]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 5
  | 5 => 51
  | 6 => 666
  | 7 => 2620
  | 8 => 1372
  | 9 => 63
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa2b69b8c676333f8633636cc2047d360057c0f60
  | 5, 0 => 0xfb08b831f6445f5af62b82b6f24c5355ef89f8d4ef258e9bebf3bb17ead0cbebea7ef4e4ea3748ade767c69de26895bbd6de0350d459ca9bcce12bc2cb3df25bbdfc236fb7a6ceeba294988a99cae7a496deb1b887747d607fba89967f6369517ee7926f7afe80317608df2a719456c76f72211c6ac31abd653aab2b630fbe2c5e49d2f3598136c458a2a48f54d9be6d53cd8ebb52bc02db400f7476376d907d3640ef3334160c0f2fe90ee32304d964208a3fef1f8d0ddf1ee6c543158b0d290c808a6b042f7099042bb80a
  | 6, 0 => 0x1486977c146de57c13d034a81374966b1348e38e12a568c0125e9257123a1861120ec92311ecef2f11cc76e7100e5818100e21bb0f1ac2ea0eed2fb10e7b9ce30e5ae9000e3b57f50e25b6e50d40be1b0cb597e10c70d6520b39fd0f0b2cbf290abdc0df0aa64aaa09dd5c2c09be91b708ca231c08842f720863b3ff08621c510808b1a8080250c20752ae670743aceb06e46e1a06df6196061ee6bc05e6434704eb2c55047c4d100453b61d0425aabe0420689403eb20ac0393412f02fb651402f3c74a024d9353022ffac6020811230207ef2c01c6b552014acbf401294fc501219ede0120ba69011f1a86010185fd00bef65100ba30b10094a7b900752650
  | 6, 1 => 0x30d6b87e30c287b330bd45bc3017fb3d2f71d9be2efaf5062ed93d622db2f07e2d01a0e22c6866752c5aabf92c3c3c5f2c1c2a962c0753bf2ae3a6f12a4aaae329923ba328d1a12728c897682803cf4127ffb37b27dcde3c27805fca270efaa7270d9af626ebbd4a26ba059f26b1db30260f106925a929652595c21125557ca62554cb7b25338ea124d2b3922416a13d22ab49f6227941a4222debe121b7d7222199be16213c20d7206e010520683ced1f8dc9211f45fbb01f2b51c31d7b666a1ca7590f1c4834851b5b26aa1a04ed1719bd7afb19160a37190401e317f6bf5a16bfea0e16acae381616782e15af0a03158b0d291560132814afcd8a149dbdfb
  | 6, 2 => 0x4a15ac964a0393fe49dc3b6c49c7fa9a490631db4712074446f2ac1646db48c5455c8fcf44e8b56a44d79c8d449d3c80442f1a9043ac03d64320af3f42d301d642d0373542b1ca5f423adf9041ddd314417d606e406b1781402e950c3fdc1ef93f7828203f1055763dfea3b33dc8c2183d9b85283d5c99593d4adaa13cc953333c279c9a3b82b2803b7c76223b49e89c3b24c8303ab1e5793a01d90439e5ff1839b001fd397204dc3909b27a38ea579d380da3c337ffb29037ea9a4a37dbcef537b555da37497a3f3711e03e3701c3713614c1333605044335f2943a358bcbd435881d4c343574fc342a783e3420832f340def003386fe5132a1291831ed7967
  | 6, 3 => 0x6324eb3c62cbe5c761a18665601e514f600f235a600862765fbf4c3b5f3556a65f34755f5ee5501b5ed28d295ec0473e5e6c85cb5e4e5a3f5e0cd01e5dcae3885cb45a425ca5c0405c7a160f5b222ae95a5f06865a1d800959efe2f359595037594311d4591270ca58b8397f58a6d218582a5edd573918ab5652389b554e3724554dd5db54bdbfda54b1a7b354414c9f5427557753f1e347535cc523535aabdf5268731e52079715514e6ec251235a23505926744ffc6e7e4febebbc4ed388a14dfd2a944de2c35f4dc54daa4d9787324cb5cd0f4cb546054c9379434c6d61ad4c489f864c1573b74a9bab1e4a8892a94a8557254a722e714a4150294a219f00
  | 6, 4 => 0x7aafd3727a7f1f7f7a78f95779cd74b1794e095b789afcba789ab80a783f905477d82229778bd4f677583f4c770b560376e0827276a5174875e2df49758fcc6f757427f17521280874ebca757480e067741a191f7416b20b73ff271973b7d4aa73036c7672e5d07f72299fe271fb1f467183a3307175992070565f5b701ff7b87009635a7002a95e6f6609b36f1c74b16f173d306effccc66eadc2756e61eaf86df368446dc456df6d9857e86d484e216ad7cd486a22ec2769c75f7a697a3cfc68a8a2df68a6cca36852994768223d0b6807925567b553d067a0e4976714447b66a95b50659bba5e651efa4e6450a70f6431294963b7d25963a85e7963562bd4
  | 6, 5 => 0x90faf03990952a70908421449018be528f9c8d7d8f54e99d8ebbb25c8e427e658d98c3308d817df48d7cbdaf8d6c38678d133eef8d0cbf178cf978fa8cdb9e198cd9deaa8c0acbba8bdb09aa8b72df238b6f5a7b8b24c0c48adc82fb8a36234e89c7999089c4c23389b993cf896030c8890e09fe881aec098806618487df844d874c89d38725aff187232fe3865e3c6785ba96b585876bed858214c68571c793852f5ed384ee62b48459a702836f92b4836b2d9e82038d5c81ff5c6d80f48f6b80a79a67808213eb7fc6f6717f54d1e87f298cbe7e7eda977e1fd1f37de191a77dd947b47d50f09b7c898fa87c7a740f7c2d56747b687da87b5e8ff67ad77db9
  | 6, 6 => 0xac7093ecac661f1eac5284bdabd9a06eaad9e5b4aad002d7a98b1a52a8b243dda895137ea725475ea71fe5b6a6f1829ba6f0d376a6b57597a6a10af6a6a06b6ba623f830a5338722a4df380ea49e21d2a4814d76a4416bbaa35e5e4aa33c3520a2e72c46a2bcef79a29efb85a294988aa29068e0a1ed4e54a1c28151a16a2909a0983b38a038174b9f754c0c9f10b2649ebbfd919d76816d9cfa0e329c731d839bac10fa9b55669e9b1d5a119aabe5bb9aab66da9a6f30e69a584fad9a36bbe999a49ff999a1eade99855f4399103c5697bb6318973eefdd965048c595dea7c295144a9a94e8becf9358e15692ce81da92a0a65291b4c06d915c244d91396382
  | 6, 7 => 0xc3390253c294fbe9c261d42cc214bec5c1ed8917c18e893ec18e6182c131fa22c11ed75ac0e6d7b1c0959df1c067cfb8c035b65dc001035dbfd86ed2bf7eb6eebf70a5f0bf557c39bf4ff015bf2e0c2ebea32e35be425b0fbe2bac87bdf8c20abd559667bd10509cbc3cd0ebbc27d564bbc4f864bbab6229bba7aac4bb746f17bb533072bb24717abae5f043ba0d62a4b9ddd3b2b96108cfb7dbe626b74d6607b71abd9fb63faacdb59a7deab4c423b5b37786e8b32de9fdb1c02771b1bb3701b169cf96b161aa75b14650f6b14341cfb138776db0927f6bb088981cb04f315cb02642bab01b2aa9afbbf4ecaf27f2bcaebc9169aeb91515adf4fb33acf1aac4
  | 6, 8 => 0xdd131935dcf7181ddce73d50dc32eee6db8943b5db5e45a6da425d24d872b425d7cb3584d755e02bd754db27d68bc355d5e26988d5c60785d4dca2e6d4c4d7aed434528ed3acbb56d3356cd7d32854d1d30d2bd4d2e1e150d24490aad1ef4e40d18caeb5d1658411d12d4ba0d07fd519d07e9df3d07810f2d04b4050cfc1700ecfa1caaccf8ef8eccf8dd257cec49cddcea29907ce28adb5cce65792cbdd043fcb5c71a2cb2effdacb21e7e3caca242fcab23545cab14746ca7bb90bca51d827ca132439c9bfff38c9aef955c9439cb4c85693b8c77fc5a7c74ebed6c6f4f36dc6e4d4dec69da9a5c5dab71bc5d69b55c5380e8bc4d737dbc405e489c34a0c9c
  | 6, 9 => 0xf5100085f4adb448f490ecd5f40471a1f3c46790f3853c73f3284a41f2f4f0fcf211666af1efd621f1e2949ff1c5a5a3f133acfdf0ee773ef0d1b410f0c0fac3f04f68deef67fb2aef63c25cef4a4cd2eecdd997ee46e8e8ee31b70fedfaf3c4edcda615edc4807eed45c57fec3fe5f6ebe6640ceb733f74eb071cfbea049afce9ee76b4e98ea022e97fc11fe8c2ccabe84a6a51e824142ae7ac0757e770e490e750de15e74f12ace704dad0e639d85ee60e52f0e546c071e4c9a588e468c864e395de76e3157cc8e2bd823fe272ef4ae131d703e11d200ce0a272b6e05d2cebdfeb046bdfe840bddf97470bdf754262df4548b4de5eda3edd74217bdd4f0ffa
  | 6, 10 => 0xffffe3b2ff64e739fed3f6a6feaaaf92fdb72b8dfd913e16fc492e09fbae7769fb4f0224fad98964fa9a7e07fa4bd933f9ef8ce0f9c0893ff8f912c3f8c7dfb9f8683c32f818ee87f6de033af60ccfdff5d78a13f5c92de8f581f97cf53e3bdff521a443f51ee0b1
  | 7, 0 => 0x5b0d54a05adbcb60593684105356f3f0534e27e052e909a052a474c052519cc0508f76c04e85f4804d04f7504c9cdcd04c274a204b758f4048b09aa047e33be044f8bc20406ef930402218f03d8d98203b4ae7b03ab2eb5039d8bc8037b898703652a72034829b803456bf6032b7c5c031330370308337902ebaa3b02e3c52702d6b59702cd2a1102c735ee02c3ed5002af72fa02a8b1740285c8da0279389402608f56025be6850217f6ea01db3ac101d9bbc601c8edaf01c7c30c01c0a2e7019d61e4019b0ddb0184448501701e9d016d22d9014b17eb0145ee08010d376b010903cc0104198300e3454100bde8f600bd3370006f46740026efe00013caee
  | 7, 1 => 0xbda75390bab3c220b5dff560b4e86960b37ca880b0bcbd80ac65b250ac3c2f00ac27edd0ab1d04f0a9cbbfd0a91bd830a91929f0a8559900a6e173a0a606dbb0a5779500a4627ff0a44ae240a448bfe0a35e04f09cbe13e09c48322098bc15f09892a5e0979dcf509380fd40935c21c09148d1e08ff05a508ff049108ba34af0891d3ec08756717086cb65f085d631f0854b33408439c0e083dc174081f8119080ed28007f0224907f001d107cf8fa407c812d807b3f6a5079798d6076ca8b50758499e072f7f9a072b3fc10703f3cf06eb86ba06eb5efe06e6a5af06de819706931115068504fc06702c4b06477c68062a64c9061b51f705cb050505b5f86d
  | 7, 2 => 0x13b7452f13b644a213b0aa6913a9910b13a5768b137d159a13525e14134bd769130fd46b13093ac91306919e12dfbd1b12d65d8612aa552812a578e8127d75521268faa012373fbc1217d2181217d09b120d0f3e11ed677b11bef239119b4df5118f859a11523d8b1145213711427efe11191dab1100ace410e7060f10c2f50510b8574d109402711090d49310856c47107ee145106aac061055792e0fd5fcfa0fa5401f0f944e600f544ec70f3ec5f50f2f0bd20e9ae28d0e9463140e7fe8620e262e370e18e35e0e150fb00e0758090e02eb100ddfc2d80d634f9d0cf472090ca67d530c8d03de0c7697f70c52c6710c3a54940c33e2950c22cb6f0c089357
  | 7, 3 => 0x1a4f9eb11a4307a91a3cd7d11a39ebfb19f6988819edad7f19d2b00a199cc2f119796659193f4ae4193520121919e2161910df2a190ee44f190d62d6190c087619011df918c6294d18c30b6f18b820461815c0da17f3691517c643f817bf34b417b4472e179f56e0178e88c91784a5ec175e0d31175808f0174f322d173b6ac01706d02816e0664516d9da4616d5794f16aed34e16a045db166030cc165ad6cc163044fe161db57d1610978315efc27f15e7beba15e1007b15c96317158ea45c1574470015670eae1566e6f21536f5a0152fb4ee152e3375152450981519bf4e14e9bf2214a27132146ac20b13f7d32513db80c413d5607813ce85ae13cca60e
  | 7, 4 => 0x1fd811c61fb56d7a1f5186ed1f3a81811ee633fa1ec9a6f71ec773911ebb6f221e89ccb61e6fda161e4bb9171e42d59d1e294cbd1e22fe391e164d8a1e15127d1e106b711e01f7391dff544b1df8bd821dcbd4a91daf3f791d821bb21d6f7c091d69b1791d1043301cf51ab41ceb37d71cdf080d1cdae5cf1cd9d5571cbc460c1caf01861cadccc41ca899fe1c9b82401c9097a41c8e841f1c8d0fad1c71e4881c463f541c1b4f211c0f84c21bf5e1041bd7173a1bb5f8361baa94c31b93884a1b9301401b8667f21b77b3c31b72578c1b71347e1b6db82a1b265ac11aefe2661ae869901ad32a771acda2741acd78dd1abab8251aa030a61a8af6b41a7a907b
  | 7, 5 => 0x259602d1254d36b02543d5b8253a3e04251ff9a024dbb8c024d2d63e24b64aa324b2ba81249ed592248f15d7246cacb8245a8f7724115f1d2409cb5223daaaca23d66c0123a2aace239b7b15237cdf752378220f231f07da231151c223100850230510b22303c0fb22ee679722e906b422cbbd57227764612271615e22508b89224177ba2238671a223317b121fd997521f97daf21e8668921c1a0cc2192358f218e6eda2170420621418647210f932220d7c66920d44a1520bfad6f20b904b820ae554020a5f12120a4bb5e20a3fdbf208e2214208cfc252086e9f0207ba2a320683ced205b4efb20525893202c29fd2014f6c62007b270200418631ff03635
  | 7, 6 => 0x2b57f9062b57d14a2b4d2cc72aeb6d2b2ae9ebb22ae907422adb17f52aafe87f2a9d14172a5c92ff2a529f2e2a23f4e02a01efe629ffda8d29e3487529d8b8d129c92c4f299da084294e8bb3293cc1c1293a71f92931c029291bb89a29118cb728fb3b4428f77bf628e7344628a985ec2899f5ac2891e9e228727a44285c4dd9283e12892839bed82831dca62829122c28025eef27fd4f1127e586f327dc8a7c27b71d7427b0a806279ef905279a9358278b7ca527848d53277ca5ed276c2f192757fe68274327e327240e7a27081a1826bde4b6268b5817267a268c267858ab26668a43265d7657263606932616ccf42604191425fbf88525c8bcd825ba81a2
  | 7, 7 => 0x31d1f65631cb1f3231b1172131a30c9731443710312e0fc930ff854030fe9cc530fdb59830f8a76830e893b330cc821c30c1874830be6335307f41a03065364c305d900f3043c96530166e86300855542ff316df2fce003c2fca71a22f9746aa2f622c852f4f3ae72f3605002f30353c2f2ce4cc2f01fb1e2efc0c8a2eeb9d9e2ed47f692ec3067e2ea2529b2e6d20802e31ebd12e2d98992e1b1a982df7d7e62df55b692dd1e7c02dc3e1b02dc2dfc42d920e5c2d8fa4172d4b4a562d4a41062d3c4e342d1f897c2d0125432cc663a72c9b14692c9af34c2c8ed7c32c8b66352c76e7bc2c6000622c5edd722c46766c2ba14e5f2b92157d2b895bc02b6264c4
  | 7, 8 => 0x38ae67c7386882fa386169bc38229624380da3c337ffac0337fc627937ed4d1737dbbf0e37970a7e378487de3783701d375409f4373c43c5372e54cc36ee023836e290ee36c96b7d36c2c61036ae2358367e9fd2367e3a47365c1b03365aa9d43652973f364a8554363581d9362166ce361e670235d2ac59352a8716351722073506e00b34fe19b334d71e5234c1eb7a34b1ebf234a6bbf334a3e2ec347febe2347ab70e3449c6413422af8e341521d8340361eb33fc8fad33a2557d339b8194336bcf10336af7b63352c3963347d5dc3315346132b0d2f132958d94328181fc327dfa053269850132607e9c325632be3233e70f32226dfb320592b631fa49f9
  | 7, 9 => 0x3ec585cf3ea6761b3ea0d5ee3e9706b43e80882b3e5784fc3e43a00d3e4151ca3e02b9c43e0109173dff59f23df1af803dc8c2183db910c83daeaf7e3dab0aa53da1925e3d8a41553d6d90453d6725923d459d153d3fa6333cef233b3cd1237f3cabcc2d3c799cf33c763adf3c7613233c58ab683c26095c3c1464d73be0fc763bdd40a63bbfd1513ba5b52b3b8dcaae3b801cbc3b772aa23b56b80b3b41eb9b3b24c8303af7f12a3ac8ab9f3a7aec1c3a7525353a73dc373a6e72be3a5a8dcf3a1647b43a15bdcf3a12801f3a04e4963a01d90439ab11f439a480be399419c33985b8d03976a0a93971f2543969f3d6395d73d23927368d390a1faa3900f2a8
  | 7, 10 => 0x46343317462bb23746168c2a46082a0d46000fd245c7f0564598f8e74594ea5f455c8fcf45553f884552fee7453e4e04453a480944f1f74244f1bd3d44e90a1544e89d0944db246f44c5664a446036eb445e0ad8444e344d4434ab2043d6d2d543c02be143a7e3b5438d9ffd4371731e436df6ca434e2aa4428bfec1427afdc5425cbab8421ddd71421a610e41e127b141dca50e417d606e416478b341551bd74128b8584108e50440d7e2fa40d2088b409b8bc2406ff8b6406732c94062af3140615e6b4055f5ed40438986402e194f401013193ff50f153fc7ecea3fa462ac3f8ec7693f84e48c3f61959f3f565a033f4904683f3f760b3f0ca2f23f002887
  | 7, 11 => 0x4d005ddb4cfd8d2e4cdeec904cd1460b4cc975b84cbfb1264cbf4ce24cafc42b4c83a5fa4c30b8a94c04f3214c0247bc4bf847314be803844be2eb4c4bda97b44bd606374b582f4a4b526d134b4d97c54b467cb24b1d24574af7ca634aa191504a80849f4a77870c4a7565e54a50ca294a38a5ba4a1e2fb049e0ab7349dd75b749d394c249a2a269498c6bec4982a83a496638ed493c112548eba98648d1af4748a6f85548a074f0485b9b8f485aadf0484b38dc48471d16483e998a483adfd1482c689d47f4ffc147c2e0ae47bfe513479248a7478b049c47839bf64776b23b47690df2472c79c2470492d146f2ac1646ec3db946eb99b4468e74ce467018b6
  | 7, 12 => 0x53b74a9a53a4f4655392541d53877f18536a91e253580fea535350b25340ee3e52f73cc452e892b352d7e4e852bede4352ab434552a8546b529eb812529265b75268731e52411d3d51bceae651b27c0b51a7b9e051920652517d8ba0517d032a5132e2df512a4ed85127d968510e3f3a510ba27b510786b550ffbcde50dcfa9550dcb16350d842ac508cb812505c8c795033f451502950cc4fd24aa64fce385c4f9ad1f84f794c924f3dc68f4f2f8ef04edfaee24ea8df604e350ad14e13807c4e04f6154deb8f024deb255e4dd2f6ac4daf738d4da15a284d9dd3c94d974eeb4d7ce0cc4d745a754d6c88044d5c95d24d5727714d568f574d4045134d1e7477
  | 7, 13 => 0x5a659f515a3f1ea55a25d2055a1bef285a18f8a05a0473665a022caa59fde2ca59dc7d0d59b96e7759a76ea159775ad45973576b594ce299593190ac5913de8958b8397f58b6388d58a89c8e586b5a9a58603fab5821f3d65810bbf357fe302e57bbc010577cac465756bf36573918ab5738a9f557105f8757070c4f56f8a74456c95de356bd3f8856b5173b56b3e7e056b3893556a319c9564e7ebe563cbfc755e5f96d55de241e5596417f55801ac5556ef3b35561a41a555b6abc554a7fa655440f99551bf51d54ff352254ff0d6654f0ea9854c5c3a154b6764c549851f05476faa35463fdb55462dc165442c4755410e65d53fe502253d021ab53b93c00
  | 7, 14 => 0x60171ebd601628c4600d8e46600c5bfc5feaad155fe8db155fd8ab745fd6473d5fbf91bb5fa1511e5f722f0b5f57bf115ef28c9d5ec6fa7f5ea479365e7a70745e3f459e5e2af37d5e21f32a5e087dba5e0501665dfd2e695ddd22a35ddd122b5dd98a345d8657255d378f395d2a089a5d2467545d2251fb5d2039a05cdf973d5cc5affb5ca815a85c911fb65c8581a55c7a160f5c6f7e7f5c6f06355c5f392f5c5e381e5c4423e25c2afb815c09abb45c03a08b5bf9ce315bf0fa2a5bc1c96e5bb8ca865ba8fc525b5bdba75b2f385c5b2601d15b222ae95aed484b5ae63bb05ad2b60c5ac05dc05ab5f5015aa9b1995a9eb6445a9addfb5a82492a5a6ac51a
  | 7, 15 => 0x675cdf696747949567429e4466fc8cd366e9484066e391a566c92d0466b815de669d7bca66991e536641906a6620dbfc661cab186602c52a66028f3c65f834e665a3f96a6566451d6522b22b64e7d4c564e4a61b64cfb056647651c364131d2e6401096263e67dd563d7187c639973c2637407306368653463598c066349f90963420ca263321bf2630aa442630a18df6309a56b62f2ad8e62ece91062d1bbfe62c3733962a326b5627dd0fd6279d8166252acaa6236c44d62369c9162270064621c3cdc620cfb8261c4ca09611354e8610e0eaf610723526105ed1760fcf78960ad96c660927ba86077c58e6062c174606293f3603d677f6039df88601d7ba9
  | 7, 16 => 0x6c80a4fe6c7766d76c543ca86c3955c36c30ddd46c0ef7276bd85afb6bd7c96d6bb3172d6bb242846b9f19b56b91a0936b7f01cc6b71051d6b5c883c6b40a50a6b34f9f16b2975c86b12ba756af45aa56af397156adc34cb6ad7cd486acca3e36ac05b686a7ae5b86a7750716a5d6d8d6a31dc946a22f4e86a09992e69fb154c69d17f0b69b6262069944ca76991849b6989a0f6698741c96983752669745b96694cec216937a9b76931d89668fdd11e68f996fa68e6710468e44eaa68cf74db68c920746884795d68825b34687ffb5a68631a7e68619d0b681828b06810395f67f995c067e462e867dfa94067be21136788e50e678286006770f19467626fc1
  | 7, 17 => 0x7321822a731e70dd73196ec27318b350731551ac72bce2ca72b66a1272562a0c72395a88722a8a6e722a6edb7228215c721be5d97219f05b71f9328571ee1d6671d1ec5d71c4e78171b922287199e6aa716ac3be713c407e70fde92470abd6ca709007b3708f8134708c04e070607915705eacfd7047e444703d20ac6fea429c6fe36aab6fe18a426fbcbc376fb99b076fb0790f6f8996a36f787f7d6f0d31046ee49ddb6ed9ebf36e93a4626e6c0d696e6463096e295eb96dff6f096def1a866dee6d9f6de910696de78ef06dd475796db19ede6da50fba6da1d0876d99b8cc6d3864836cf2dada6cf2899a6cc2c48c6cae71b66ca2f2a26c90cb956c844887
  | 7, 18 => 0x78cfeaa478c5d11c78af36c178a679a978975718787a04a678756459786ac26e785591a8783dceec77f5cd5477919002779100c677808246776d562d775bb9297756b3d0774daf857713c9a176f2570576a42ad4769aab27768628ac7671f94a76689af4765476527609b9cf7603029975fe789e75fda0f175e9fdec75e5f45875d861e675b65fd375ae762f759330d2757ec6317567283f7553ffb375517b82754e146e754a76b3753cd87c7516bf667514a64774ffc07c74dd188574ae44da7498330c746f70fc746eb09574679e54744c28c0744b2fc6742bb3077415c86473dba24373a42ebe73a2ad45736600f473631c91734c64ea7347d38f7332ee94
  | 7, 19 => 0x7f6653577f570ff07f20a91b7f16c98d7f0d5c5f7f0181c57ef8e5e47eeebb767ee2ae6c7ec36c387ebd748f7ea358697e1cc0b37e0913087d7f39fa7d6c15fc7d58310d7d475ee27d2177ed7d13eaf27d0d2faf7d0305217cff4c067caee35a7c8e66227c64985d7c6316e47c23b9497c09507f7bd4fcb57bcf65ff7bc7bc8f7b92d5907b7562417b6994847b6057077b4e4f277b4e07a07b35e3317b303ff87b2cdee67b2246947b205a2c7b0f8c157ada59fa7ab75ba97a9af9cf7a94adbc7a7d51517a7bde1f7a7180d97a618aea7a33cbf279f6d08479f31e1879a807f879945916797f781b796f7775796f10ab79473eb6792b006d7929a61479241d71
  | 7, 20 => 0x856969d5856331c085325e8684e422e884a2a9738496e31e848f9194847892e4845e76be84554d6184518e92844de2468447b52584408b868429fe2384219e82841b59318411c8bc840eb8c68406884283e2b03383d8973a83c5bdc983bdb7d783b5fb2483b3d10983af9dc383a1def08395fa12836a57f8834e727a8327345183134f6282f8a7a782cf094782c7909582afd57982af60f182a73afb829bc4ac828287ca82688dbc8266625e82649a2081f99a1681a401858168d1ec8159c9f08141899c8135f7ea81141d2980e6c36080d89b0680b06233809a223980980f6f8096d1e380761e00804fcc118040ebe58031dae57fbbfeb07f98942f7f774031
  | 7, 21 => 0x8a891d648a7e0f9d8a7a5d728a36db318a344baf8a30ebad8a0e8f9289fc154189f3052f89d827e989c1a6978995473f898c180c896d434e89517772894eb3d18949df09893d7c9f88f0527d88eb1ddf88dc4f8288db1f0e88bb8eed8850a225884a06e7883da61f883a1e28880cee86880affe887ef607b87e642ab87e6404787df43fd87de59af87b4eac2876cedde876543ae875bae168750cffc8750769e872572fa871c2c078706894b86e9adc286d4761386b9a16186a6bff686a4b7d68698f625868e9052868b433b868ac88b86815118867a875886721e108647bd1d8645f255861c2e0f860495ee85fcbcd385cbc2f485caad4c858695c5857a9b80
  | 7, 22 => 0x8f9cdb348f9c8d7d8f4c2bd98f4736618f212ce38f203fe48f1371988f0e14ce8ef38f198eef412e8ee289038ed7b53c8ebddac68eb62a0d8e8f31768e8552348e756af48e6aeefe8e51afca8e4e612b8e441ff08e1d882c8e112fb38e0bc07a8df2c8258de4625f8dc931fe8dc0fb368db185918da15e9c8d817df48d4c72af8d44168d8d38fc838d32f1478d31ab898d2a907c8d1b7e4b8d1a424e8d126c0d8d0967c28cd964bb8cc4c84d8c8f94688c5bedf68c4661908c3351a28c0003358befe1b18bee0bd78be79df08bd8affb8bd3b9018bcf54e98bcb13fc8bbf66068b8f72e68b313f378b05909f8ac96ee18aabbf458aa9e6148aa2b39f8a9de693
  | 7, 23 => 0x96cc2a1996908a20967128a0966c1a70966ae86f9661c83b965daa89965d80e29631d63d95ffada995d7360a957fab2195738f3a954ffe07954e69d195100f30950e478c9506cb2f94f202d494cd206b94b8725694b4569094b35c5a9430861d93ff3e4593da54a193b4f31693a5851b937bc7e49347b7de933652cc9334d6a19329b4689327b4eb9303171f92da636592cbdb9a928371ed928210369274984b9271097d92581d029254013c91e919b991d10b01919c8153919a97cf91945fd99181ceca9172b724913f8f67911aad1d9113a2ba9110daea90fe0fbe90fb7e4b90faa97290f27a0090f0952e90cb44529066cae39063591e901c17b58ff1716e
  | 7, 24 => 0x9dbc557a9d94ea5e9d833d0d9d8054429d7f04d19d6834e89d2c109c9d1992669d16fe069d1299bd9cf576d99cb6c4159ca404429ca0039b9c6c5b109c5450049c542b6c9bd8e9f99bc412cd9bab27c59b92527f9b8fb2109b7673659b31731c9b0e5f319b0d9c679ad50d409a9a9c9d9a8db0ae9a5d01ff9a552cae9a53094c9a383f6a9a36bbe99a1ae87b9a1a2efb99ffa31e99ed0e1c99eba47299d39a8b99a96ef699a7df6a999572f6998ff080998905879964da9a995eda82993a630598f6b6c898f0df7498d1428798d13235989825539886f9ef988348d2985e99ff984822e4981f8bc497b87b5b979656a2977eb8ed97248a2996ec295d96e4dc7b
  | 7, 25 => 0xa4c9cd0ba49e2640a49346cba49337c9a46037bda3f43a8ba3cfa49fa3c6529da3ba5e21a3b43106a3a292e9a39daa41a3307e98a3120dc9a30fcab5a2ed63c6a2da989aa2d4b0bba2d128c4a2c9a55ca2c6791ca2ac0e11a28f9fb3a1d88848a1d49452a1d039e3a1cdfa4aa1c4a359a1bba7cca1af4b50a1805d3ea17419bfa15a08cda147638ea13bc272a0ea9daaa0dff563a0d8e4b1a0c97d86a0a7deefa06a69f0a02cd5eda01da0619fe74f3f9fd7c7a49fd19a899f9ed0dc9f73db939f7181e09f55cc2d9f28fb8b9f017de09f0120089ef5815a9ef135449edd66de9eacf58c9e7e74ea9e6b8d929e176ecb9e103f359e0341399dede79d9dbfc3e4
  | 7, 26 => 0xab40e85fab392a54ab2b35feaafa63baaaf7b587aaf1eca6aaadbb11aa9420a4aa7b3ef3aa5056b2aa200ceeaa1d5a1caa011079a9f54c86a9e134e3a9cc75e1a9c9db72a9c19100a964a337a92d2baba92d13a9a920f00ca91b56bda90c755aa8f88e46a8dc3fafa8b65b9da8b2df49a8b243dda89574a1a872fa8ea84c7657a7be0285a7ac2d15a7a2c918a792c213a75f0fd6a75ba966a7506f60a7501816a71f4004a711bd3ba6f165d1a6eefa16a6d67604a6c3aad8a6a8f0bfa699e0a7a6971700a67bea5ba66ecf14a6572f44a6292400a626a7f1a5feb2c4a5ecd2b1a5b70c88a5a23351a56f79faa53e5d47a5151a39a4d55030a4d3afe8a4cde5cd
  | 7, 27 => 0xb151df95b14e0abcb13fee63b1225d74b0eb5c7fb0b93c27b096b845b05e22f7b0545d2cb044a1abb03607c1b01f7f16b00631f0affe681aaff6235baff3f7a7afdf39f1afc067caafb0dd90afa095e0af9c5338af95b2a8af7d8e39af7c2f46af750a15af4ca8e9af24759caef18a41aecd5a69aec5fbf8ae96cd4fae725cb0ae42d19aae322b3fae320383ae0157b3adf88a58adcaebecadc0bf04ad71511cad5428b2ad0468fbacbd1471ac9d4b7eac942925ac82173dac6b4aeeac65e7a8ac5bd2c7ac52b293ac523555ac2ccb35ac16f3faac124d99ac013418abd1ae2fabc4f88babb50135aba21d90ab951a5aab915a7fab8d39dcab74cbc3ab5b74a9
  | 7, 28 => 0xb78e6097b777c4cfb754e947b739b4d9b710088cb7006928b6d3c395b6d0dfbbb67b7475b678c9cab64e9fcbb6149251b5f12616b5e996d6b5c738d6b5c72fceb5a4d64fb5a276e4b5a174f8b59fa9bab57b861fb56e394bb55bb435b5582c3eb54488cab5371cfab530286ab51d1ea2b5179399b4ec0e2bb4dfba77b4d2b738b4c678f3b4b13997b4acccbbb47ea17ab40f1e9bb4098ec8b3f28450b3e0c6e7b3dd09e5b3a34628b398956eb350a29bb32dd002b30c7f63b2e1e5f0b2df2d80b2de4f3db2cbb00fb2b73e45b2b0923cb2ab3aa7b28eac9cb2754e97b2115aa0b21132e4b20a6775b2050e1db1e2c690b1a7239cb1a56d88b1935d20b17be717
  | 7, 29 => 0xbdc78934bdb112e4bdab94d2bda6d551bd816734bd71a336bd67066dbd34167abd093273bcf52ed7bcdf0d27bcb8b0f6bcb49530bc9c0c5fbc93dd40bc8f5deebc8c5f21bc53f60abc346a2ebc21c0afbc003497bbe8989fbbe8538dbbe2090bbbdb24e1bbce3566bbc864ccbbc3745abb907fecbb89f185bb77a7e4bb4021c0bb3418a8bb144307bb0557aabace1b3bbaa2c51eba97ccefba8f6825ba7e2584ba1b9cc9ba0d184dba0ae387b9b416a7b99e9bd5b94cd0e8b9375b9fb908a40ab8d73c9cb8cb82f2b89cf869b89a4bd5b88be143b87796e4b85cbcd7b84bc6d0b84b57f0b846c6edb8328c42b8160f6db7b1508bb7ae08a2b7abe818b7a1f54d
  | 7, 30 => 0xc45af3f8c41bf71ac4198dc8c3ede37cc3edbbc0c3931b8dc384fbabc3418c63c33e8f23c3246cf4c31dbbbfc313fc70c2e22cdcc2cd0c77c295c503c24e5a2fc2222bbac219a844c2043e02c1ef4465c1e6d52bc1dcdf04c1d2ac37c1ae50e5c18d666cc18604b2c17e92afc1746df2c1609695c15ab574c148890ac138de42c132c639c11c134cc0f11e14c0eda9cac0c99b53c0b3447cc0ad224fc0a6a639c07bc497c0773fa7c047c27ec035b65dc0116838bff34b80bfe2099ebfd91259bfba5442bfb78c9abfaf6f4bbf96f89dbf7ad17dbf40bc43bf16cc31beb18fb5beb062d7bea32e35be66af3bbe455becbe3befbebe3316a8be1895fcbdd7fd38
  | 7, 31 => 0xcb26e944cb214f4fcb176c72cb03894ccae3e5e9cac3a190cab28e00ca9d48a3ca9d12e7ca5cb037ca3efc4eca3cff01c9dbe0cfc9bb3a42c9b7449fc945605bc909674cc8f9ad78c8c84686c8c2d0b5c8b49109c871f6cbc861f688c8605c18c83be006c813aa97c7d6f5bac7d6cdfec7c61fb2c7a59af4c7560acdc745f76dc7383d11c7185bc7c6f6a9c2c6f4f36dc6db6c58c6ac3bd8c67ed741c66834e2c639282cc627700cc61e73d1c5f8d7a5c5eadf37c5c6048cc5bbbe75c5afee9bc59e4248c59b4121c577fa23c57678aac56d8e55c56630fac55a2346c537b917c5321e52c53154c8c506b13dc4d737dbc4a6e923c490a242c47e3942c47709d4
  | 7, 32 => 0xd0e5cc5ed0e5aa67d0dc7e4fd0af28cfd0aaf3fad0a2f2ecd09f043ed06dac55d0563805d04e8caed045cd86d02833bad0100f4bd0070b00cffcd5c1cfb91ec9cf8088dccf7d6142cf765337cf7262f4cf03fb04cf007eb0cefcf6b9cebd5b67ce9ae0cdce860bb7ce85770ace7c4248ce4da72fce26e691ce143b7dcdd1fc9ccdb5eb8acda6858acd886acdcd6d08c8cd6bcaf0cd679067cd57d5f0cd3d5fe9cd2dcdf1cd203388cd1e72efcd054cf1ccfe52ceccf1fc32ccbd058bccb0237dcc88d239cc669e25cc6544b9cc496e56cc478247cc057ca9cbedf5bbcbc5e90bcbba9cc1cbaf31f0cb8678e9cb82671bcb8040fecb4be2eacb37e1d1cb308965
  | 7, 33 => 0xd66adc9dd66a4724d64c5e49d63f6ad4d63b187cd6377cd4d633f60ad6324223d63069a2d62ee011d6037abbd600ba5dd5fe0f03d5d34a53d5c22955d582a74bd57fef5cd5723b89d54286e8d528abd2d515bb5fd4fca1f7d4e71ac7d4cce216d4c61c2dd4a2d4acd4a27a0dd46da0e1d43ee6d4d42dbc0fd42d09d5d42cda16d40d082cd3e17c61d3d7d611d3ce8abdd3c8e790d3c5372bd3bef083d39f0defd39c51fed39c40ead3984e2ad3628d8ed2bf91f9d2ba8ec5d28a48fcd275bea4d2514c02d24a3b68d2239776d202a09cd1f036bad1d9204fd1b12bfdd1a91410d168923cd1561b06d1534cfad1516c83d140e82ed10db601d0f9b3c2d0edb2b5
  | 7, 34 => 0xdbef145fdbbe72bfdbbbd8b2dbb49797dbb46fdbdbb380bfdba99926db9571fcdb8b9fa6db8828b0db80ec10db7056dcdb57c61adb2d59dedae8fa02da78f9f4da706628da222d67da208f12da17b84ada117184d9ec8cf9d9c529f5d9bea2ced9a59e3ad98c9dbad98405e5d969bdaed95f6dddd9541a87d9521e35d951f17bd92f797bd92e15f4d8faaf55d8d973fcd8c49050d8c02ba6d8b3a6c1d888c4b4d86b2c85d860e58bd84c0d0fd832cc93d818a4a0d7eff94dd7c464a3d7c38756d7c0e84fd7b888aed7b78622d7b762f6d7a28d68d79fc674d7835ce7d755e02bd74fbb92d74b9fccd739dc77d72631afd723b091d71006a7d6d19409d6cee20a
  | 7, 35 => 0xe1ed1569e1e899f6e1db0a1ce19c86b9e16874dae13de105e13c0a65e13b2f97e123dac1e11b01c6e0f8803fe0dd078ce08e32fbe06c77bfe062fcdbe02fe6a6e02ea024e0277a65e01c9ac7dff0c459dfe41a30dfdf8bdfdfdd4bbcdfda46e1dfc005fcdfa6d682df9b9c36df7e4a35df6f9a27df6be908df5840d7df565032df358e02df2ab0c3deea97d0decb2c63de8b973fde8292f4de635fcdde50faa1de471fb8de1a2cf5de0c226bde096a95dda7b50cdd8c6fafdd749ccbdd746627dd455094dd29083cdd2554b7dd1950dedd191330dd17d239dcd3cf97dcc2863adc9f5b07dc7f5a22dc71d6f2dc48edbadc2f9540dc198727dc185a64dc16dd87
  | 7, 36 => 0xe7e1bd1ee7d97a98e7d186bee7cf96f2e7c77049e7ab016fe7962871e776c717e772088ce74bdd42e6d0fdd1e69c1567e668c321e65905a8e651a75de603d098e602ac70e5fdd998e5eb0704e5e99108e5d83bd8e5d3c32de5d309aae5abbc3ae5a54dede574d706e528c86ce500e72fe4f43369e4d7559fe4cb9d88e4951a20e48f85b7e48cc53ee485ba91e4802607e47c4251e468c864e44b8c35e44924d3e441dd62e43dce63e42b306ce4205b86e3e840e8e3d9d697e3a64fdee3a2571ce38db4d9e38693b2e37b7936e36d6b55e36cade1e2dbfd61e2aa5bc4e2a5312be293de15e2446f84e2443485e23069f9e22c6feae2279065e2269ec9e2225662
  | 7, 37 => 0xed8889f2ed853575ed828e9eed7f06a7ed784389ed4a3ecaed36b700ed0e748aed0991efecdbbd2aecb0f16ceca9b022ec1a5c24ec18f9fbec0c0acfebedfa60ebea2dceebe9a055eba62559eb935a2deb7388ebeb693e5beb50b2f4eb4ed34ceb477ce2eb1ba777eb175827eaf3ab7dead661aceacb7e44eab89a10eab87239eab46117ea9f905bea86bbddea81bbe9ea7e72b0ea5ac554ea4dbb54ea34180ee9fc7404e9f35729e9ecc5f3e9e44460e9d6bf0ce9d2a346e9cf2f0be9c8c069e9a35f3de99d712be9963c2ee96eb876e969a5c0e95de944e8eb90d0e8e2a852e8bdf12de8b96856e89db55be85d8fffe83f33b2e824142ae811a6d8e7e545a2
  | 7, 38 => 0xf43337e1f41f13f2f3f424f1f3e928d1f3c522d2f3667ca4f2f1d780f2f19ae5f2d5091bf29d48ebf2801299f270447af264f621f2536c16f2366f09f22a66b7f1ee5b8bf1d41850f1c5a5a3f19ff405f180fe26f15d236df14c2303f12a388cf11a2739f116c312f0ca90eaf0c94cbff0b3f493f0af8180f0a4b23ff0a226bdf05a6807f008d9a9f007c874efeb3a30efd70c9eefd50b66efc2f81cef7bc3b0ef68ee2cef505835ef4a4cd2ef1f004ceefe3d26eecdd997eec41471eeb3e26fee9f484bee5ea42fee5c41c7ee587d50ee4b3756ee46e8e8ee23b6ebee232b98ee0f2c2aee090cfeedb5ee6dedb54efbedb4ffc6edb1d2a7edab5e4fedaa811f
  | 7, 39 => 0xf9573119f928661ef926833ff8f912c3f8e60afef8d8aad7f8d54773f8c94348f8c43025f8bf6ecff8b68fc1f8b10098f88ae061f86ff6def86e9ce7f85763bff8534844f84907b6f838a23cf7fd7f57f7db01daf7bb82e7f7ba4c32f7aedcd5f7ae3510f7a652a3f78595cbf780c77cf77e567bf77781f7f771dbe4f766e720f7610cd8f72cb833f71cb87af6be1b59f6ba9977f6b5523af65f197bf64e45d9f642f83df5ef83e5f5ef30d3f5aa601df5a8419df55246cef5353541f5240c81f51b9b1bf5100085f4f61812f4c4b163f4bd442bf4ba130ef4b52652f4a87c20f494a606f48dc47df486e4a0f47c8197f47418e3f4737d4cf4668ef8f44badfa
  | 7, 40 => 0xffed5e5cffdf9f6affd52eb8ff8e5b83ff68985bff5f177aff3d0c90ff3a73d5feff169ffe8e9fb3fe8323fafe6a0aaffe4ead68fe4df67ffe445f51fe3e28e3fe2f1eb1fe2600bafde618fefdb3b671fd9c6aa0fd8d0b63fd701dd3fd3b8b21fcb7da38fcb48e90fc868856fc792c06fc6ebbb2fc6db308fc67ec09fc5b1017fc5978d2fc29c4fafc26e643fc098cb2fc09642efbe72895fbcc198dfbc92630fb9fd784fb5e3d05fb48fb2efb44f4a7fb449628fb0291e7fafe024efaa06856fa6d2ca9fa6b5027fa5d340bfa4bd933fa0eb0fffa06cc4ff9deadd5f9ceb346f9c1622cf9b12052f9a9375ef992519b
  | 8, 0 => 0xb0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a350958a75709362f25091c8009090539cd08f35af2089092cb088e2d480833f08107c4f17b078c2302074f616d074f5184072f7f9a0703f3cf06f8520306eb5efe069910f8068a0226068504fc0542e9eb05133d1404d9263804c06354048b09aa04782a160455b23903c5ab72039fa6b5034fb32f0335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c022591170207384501dbcf0801701e9d0163536b012c952501203cb5011ae94c00ddf2a300cfb35b006724390028e6e600274461
  | 8, 1 => 0x1783eafc168f19c115ecdf7b15c9f8f41566e6f21526407d14e4c6381472a59a144d75e4143b447a13e03d4013d5d67113b9b29913b0aa691398ef50137f559c13741cbf136e7e0313525e14133beb4813172ba71306919e12afea6012859ef0127e084312125046120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7100673930ff72b020fd78a7a0fc3b1df0f8b0a810f597a970f3fa5900f3ad1d20f0eb80d0ebf39420ebc67fb0dcb36fc0dc84fe20dadfa5a0d3268a60d1f0d050ca67d530c96cc030c8c6ab90c773f860c61d3620c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bec28f30bb54045
  | 8, 2 => 0x2406283b23d66c0123d4433c23c8f7f12386ef39237cdf752337f35b22cbe4a52272cfa322643afd224ab559224177ba2192b39b2174613621462e59211ed87820e76f1520d7c66920d53b2f20d44a15209f6777207f55312073dbac20413c611f6c42e51f598dcd1f54e0291f233dd11f1de2f31e4a28f41d6cc1251d29cf891d12c60c1cf51ab41ceb37d71cca14431cb620801c4f9d401c429a3b1c21cf931bfa5e071b7a5e6c1afe2ed51acd78dd1ac0a6871ab270b81a8a871e1a80a4a91a69146e19d9378519cec22119adf71319532120194af0fa191da051190c087619056fde18f6971718d249fc18668b02182316f117beeb92179e92531795e897
  | 8, 3 => 0x2eeb9d9e2ee480802ed6cecf2ecb0af82e8161812e5ad0f42e4d59812de250752dc2dfc42d8fa4172d85324f2d5db3a82d137bb42d0125432c76797b2c6412602c54b4db2c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c1469029bd37e2299e18fb2993b03c29488055292cd5a028f77bf628e43b1e28d33cda28c93b4a28775138286ba29d283e128927dc96a027b71d74279ef9052795f4ba2770017727335ae826e82b0126516308263c19f42629e4ba2617efd52603f20d25cf8ed22592bbe8254a64ef252c39f925050bbd24bbdf5924582c84
  | 8, 4 => 0x39b588833969f3d63958a0f3394fb8b4392c4c5d38e1339038b59803386f3fd638066d9637db8c59379bce51378e462f37839df337599ab23758d8c136c21e2336b8da2f36703f8936650291360eea82360b263135d682b235c8138a357b3705351f4ba5351f28e73517af4534f2412834a6bbf3348ca959346eef69343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32f7a62632d3b47832b0d2f13281b02f327bf0533271372f32624d2e326090e23242a89b321af59831f62cad31e4c1ee31caa44b31b1172131a90883316461b0315b8c383158e5f731579351313616a930f8a76830ef0df930be63352f407caf2efb36e42efa4227
  | 8, 5 => 0x45c4a49d454ab35b453a4809451cc42c451c491b451304ac44cc331244a1f9124464ac9d443d19be43a7e3b54340ea8c4328eb01431145a44273a13c426ce24242315488422334834210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055141082a1640bb7374404f1c0b404bf1993fb6052e3f96d4a93f6bf1183f565a033f3c68383f236fb03f2081f13ea9d6383e8e344a3e70b6583dd5d1c13dc259163d79f0be3d6725923d4653de3d421e443cecc7523cd658e83c82caf53c72e43a3c5a87423c47a3c83c1a0eb13bef7fd43b772aa23b6409d33b6203c23b20111c3ac240543ac0c3fa3ab903833a3de66b39b9f006
  | 8, 6 => 0x52f4ce4052d9dbb352d7e4e852c743405288adbf528778155259d3f651e8ca4851b693ab5193eedc5148bef55146eedb5132e2df4fd860234fb656414f47666b4f3dc68f4f23b3f54ef8d9b44ee79c974ea4dd984ddd2f934d8b8bdc4d654bd94d625a1e4d4d1ae64d2c78994d1f0d0a4c976bcf4c197ce34beff0934bda97b44b8bd0864b7de2204b68370a4ad6c4c94a80849f4a3e124249d14abc4982a83a493fdda9490f85aa48c49ed04881287348729a87485d335648262bfc4824f9f147aa8650479eb2bf4747e7a84732c7a147311ff74729fcca4719203d46f7d7e6467d24f346710d20466ebc01465f8381462e36a1460f732745f2116545c7f056
  | 8, 7 => 0x5f0070025efb95e65ed814615ec4e5225e7a70745e7a48b85e76f40d5e46c38d5e10b92b5dfdfb1f5df314645d5a6afc5d2be6265d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c5f392f5c4f4d0e5c19f3645c09abb45b642e405b104e755b03cc9f5abc8ed05ab1743c5aa50f235a718fc25a659f515a5db14f5a3189ca5a07587a59ae2624595bcad858d9d41758afec955843cc1457fe302e57897d1857273c375709eed657071c3856e8bb2356d70d6f56cab36256bc14ea5628883b55ca6f1f55802c59555817c9551bf51d54faa4b654e7127f548865cf547a381d5464510053af9a6d53a138d5536d36bc53580fea
  | 8, 8 => 0x69a020e96990f250698745fb696c7d4d6905f1de68cac9576820446d67f995c067e462e867c38335679d2e7c670c27f966a83bea66a00faf66963696668492776633c4bb661c891c65c297b665ac0cb865a9e55465a3f96a65a07173658d4dec6589e6d0657e3cb1653f837665386bc5650d0185648b31c7642c250c640b0b2163edca6b63e0daa3637cf86f632cf89862fdb38362ece91062e4a82462df2e226256236e6252acaa623d59bb61ea5a3f61cbcfb861c4ca0961ba2ea661aab76f619d587e61705634615fcb7161437d3a611f4c956119ebcc610435b360de9ed76067bfc3600ff45b5ffebdc45fe8db155fdbcaf95faa0f485f9c88fb5f42f66a
  | 8, 9 => 0x7610422375ae762f75a33844757993917546e97a7506df3b75001a6b74b531aa749a9120744b2fc67433b9e77432ac4a74202eff73f5bfea73f2d57473d6544573c806ee739aba4d736600f4731551ac72f0848b7261ed79723112c2722f1a60716e180b712eded37124643070c409cc709f29e0709007b3702538916ffb47d66ff842d26fed42076fe72bac6fc605806efb5b9c6ecbe70b6e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16ce1db266ccba2d86c7230226c6fb5386c3fb0cc6c2af9786c236a166c21c35c6be756ea6be59fe46bdfc9916ba28d866b6945db6ab65cf36aad1ab56aa6156169f7689d69dfb634
  | 8, 10 => 0x7fc58d287f4e6f717f4caa8d7f3218677f07cb617ee8f9c37eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e22d36f7e1a41d17dbe67387d7af2fe7cd1c3137cc8d37b7caee35a7cacc4a47c5cd0ed7c5b23ec7c5139427bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b0689127b0410d47ae5581c7a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479e4cdcf79925e63796de2c778e8b0d578bbf1df789c2ad678684b4e781bbe88781b5a2d77f911f877e7dc9d7780824677666fac7761408c775fe21d771805597703944876f5200b769239d876808453767fbeac7656ba3b
  | 8, 11 => 0x8c2c63ac8c11d1b58bfe1f158bf9ac1f8bf8ef468bd8affb8bd5dd3d8b44b64e8b313f378af104c38addefd28abc432d8a80765f8a59084f8a31c075897f98c8891d8b73890870db887fc317887d9a7e8836d17687d44ae6878f7c00878bfb77873abcfc873a7812869920c3867a87588679d8ee863e8dca85e9baae85618e7784a4eb09848e733984833e2e847427a684554d618429fe2383f51b85838f11738379858d8335bccb8315e72a82af41db82912c538245fc6c81c436db81a96b4a81825f168166b812815e91d781544ac58135f7ea80f8674380bf2f298096d1e3808328c380761e008065600a805cdfa18059a2528040ebe5800163fe7fd0a08c
  | 8, 12 => 0x99563c299953801d98a02c339856c76d980b978697a08bf0973ed5bb973e1753971b78fa971576b396bfd52d969dce769676bde99631d63d95f6170295beaa3695b644f095a5e4029575775e9510fdda9501a08594c2039894ba15be946db52f9430861d93ef512a93ed392e93b4f316936e5d7d9354b5ac92e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090e1f93d90bdf75290bb5efa904481bd9016997d90063eec8fd5b8278f9c8d7d8f7e85b78f1371988ed83cbc8ebfc4d98e51afca8dbb17a38d8d8c8c8d7d2b808d7050208d6196138d3fc2168d217f1f8cf9d90f8cf5db518ca08ee28c39ef2c
  | 8, 13 => 0xa51d260fa4df6420a4df4548a4c972f6a4bc5e18a4b1058ea493f4f9a3bc95ada390573ea34944c9a2dc573ea2bcd0bba2b5914ca2ac0e11a2856c09a2801d8da250b03aa22ad984a1f93924a1b7ccb9a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9f7083209ea809f79e937c8b9e80c2f39e7fde839e57715f9e3da5289e2ebeaa9ddc40279d99e6009d88b8ae9d7dd3be9d74f3089d5b9bb69d5b548d9d4346a79cc887c49c8471599c702a6a9c5450049c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb1559a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d899b0d3c2999d40fd9980045f
  | 8, 14 => 0xb0ba412eb074c118afe6373aafb0dd90afb0ccd5af22ab5caedf1bd4aed3962eae97cbcaae42d19aae320383adeac070adb40031ad59fbe6ad3efc7bacfa78fdac857047ac6a2aeaac0707d9ac040c56ac03c689abd6dc81abd1ae2faba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa2928b5aa179779a9dcb0daa920f00ca9167427a90c755aa8a06769a89c5e09a8836763a87d0737a854886da850758ba8249728a7d86a90a7d6ccb2a7b45779a7451c10a7325707a729c84aa6c36e48a69ea38aa641cd3da637c91aa6132c8fa5bb94fba5b90342a5979a20a54897d8a53e5d47
  | 8, 15 => 0xbd919daabd29a123bcfc50b1bceb6dddbca76cc7bc61b383bc2f8825bc1bf5eebbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba193071b9a9397fb94a71c2b917cd8fb91526ddb8acea46b8a6039ab89cf869b893fc46b88be143b87c35b6b7f3667ab77b7096b777c4cfb7687b7fb7304f88b6e81122b6d8d75bb6c6f64cb6b87180b6ad522db68da774b64c94f2b54ee1f2b5416367b4c678f3b4bc9425b3a73663b398956eb36f1e86b359fd8cb3491b5db3294770b2fefee4b2eae545b2de2e72b29d1a79b2840b19b2716118b270e6dfb21132e4b1c7f7b8b1b9b89cb1935d20b1835a13b12b8a76
  | 8, 16 => 0xc9544dabc93813c2c8f9ad78c8df9adec88e04d1c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c78ef939c74fc98cc749d4ecc6ff1725c665ab70c65c11b6c5b466f5c5abd77cc5abd254c57e8c6bc577fa23c57678aac56e85b2c541960cc520b378c4fea445c4c3a943c401c7bcc3fbbc62c3edbbc0c397ce49c35c2706c33e8f23c31a71ffc2f82f95c25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1c2c016c1a17268c18d666cc1666d39c1162fb5c0b1d38bc05ae385c01f313fc007f3c7bf932072bf344d4bbea0b357be91cc00be9151c1be46a967be3cff8dbe33af47be28080dbe137c31bde04f65bdadf2e6bdab94d2bda79e73
  | 8, 17 => 0xd4f48d21d4e71ac7d4a2d4acd4950c5cd46d5c29d4289873d4029aa7d3803890d3261dd9d303e22ad2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed2239776d220727dd2093797d18f0176d170931fd134612bd0cad57cd0c5d5bfd0a58c92d0198869cfeaf2a6cfe6e6c3cfe6bf07cf7e006acf3c511ccf2bfc21cf2a06eacee4c0d7ce88a557cdfdc547cdf784aecd8669b3cd75390ecd3d5fe9cd2c68a3cd221a8ccd1d64afcd087d4bccf611f9ccc2315bccb1442ecbf8a2e1cbc2a3a1cbba9cc1cb9ed109cb644391cb56f0a8cb4cccc0cb0bf4d2cb078035cacc134fcaada87dcaa8a944ca6f605dca61dc07ca247a61c9a9074bc9723d2ac95ae30e
  | 8, 18 => 0xe15a8946e145aa89e11b01c6e10884fde0ad28e6e052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df995cf2df7e4a35df752a01df632782df4c7c1bdf333469df3041e7deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc73032bdb9cc1d4db9571fcdb22e5a3db1f1e4fdb1011a3da67937eda3e4308da3bba91da117184d980a4dad965f631d96314cbd92f797bd909a4cbd8bf007fd8a058a1d866e599d76b586dd7575791d744e4e4d70629ebd702bf77d6d9413cd64c5e49d6324223d6069045d5a17579d58cc4afd56e1b5dd56a2110d54d50f2d513ef94d4faffb6
  | 8, 19 => 0xee5c5056ee43f5cfedaebc5ded529dd5ed4cb68ced407379ed235708ec4d3744ec49cb77ec02065cebedfa60ebbf6fd7eb9a0147eb937f53eb6e52dfeb693e5beb5d2db6ea5ac554e9f35729e9ece1f0e9c11186e9b0e5b2e98d012ee98519f3e955a311e90c618ae8b74285e87f2d23e857eb01e815afe5e8083267e7b46f4be7ab016fe7a23e5ee79942e3e7919837e7484ecae6c9add1e6b6c017e682d354e646e807e60659a2e5e6e061e5d309aae5b9d19ce5b3348ae59bb07ae591dc4ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee48b24f7e444d4e2e42de242e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1daa23be1b418c1e17f6a1e
  | 8, 20 => 0xfa15893bf9cf5244f98822def9305a69f886cad6f8213c27f7e6fda7f7e6f7f4f7705476f6ba45b7f6b1a46cf65a6128f649ea54f60d202bf5fca222f5d284e5f5b7f4c5f589f083f52ca743f518ded3f50052a3f4ea3e47f4e5aef1f4c26ffbf4a87c20f43ab31cf42ebc7ef42190f3f412b20ef3f7ad9df3e99500f3481209f2d80fa1f2d2750bf2b86089f29d48ebf284aa95f2806609f2721ab8f2355aabf2301733f1c5a5a3f1c13b9ff1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf11ca230f0fd7c3cf0fa02bdf0ca0198f0c94cbff09436cef02010b5efd70c9eefa22a00ef8f5aa1ef83ac5cef602a22ef56e089ef463ff4ee9ef714ee7ae469
  | 8, 21 => 0xffdc5800ff4ee851ff42f187ff27f417ff26a433fea82cddfe4a5a22fe2600bafe1aa226fe02d276fde618fefdcbb131fdae81a5fd7c02acfcfd74c7fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb692170fb443382faea3f8cfad91c3efa8ae9a3fa3b72c5
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd867a875885e9baae7be7163e7b9511f56aa615616992b6f763e0daa35e7a48b85c4f4d0e5c19f364586cdc5d4d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa00000000000000000000ffff0000aa000000ffff0000aa000000fffff0f0faf0f0f00000000000000000ffffffff00000000ffffffff00000000ffff0000ffff0000ffff0000ffff0000cc00cc00cc00cc00cc00cc00cc00cc00ffffffffaa0000000000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 1 => 0xff000000aa000000ff000000aa000000fffff0f0fafaf0f00000000000000000aa000000aa000000aa000000aa000000ffffffffffffffff0000000000000000fffff0f0f0f0f0f0ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccffffffff000000000000000000000000
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000ffffffffaa00aa000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0faf0f0f0fffff0f0faf0f0f0ffffffffaa000000ffffffffaa000000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000
  | 0, 3 => 0xff000000ff000000ff000000ff000000ffffffff00000000ff00ff0000000000ff00ff00ff00ff000000000000000000ffffffffff00ff000000000000000000ffff0000aa880000ffff0000aa880000ffff000000000000ffff0000000000000000ffff55ffffff0000ffff55fffffffffff0f0fafaf0f0fffff0f0fafaf0f0
  | 0, 4 => 0xaaaaaaaaaaaaaaaa0000000000000000ffffffffaaaa000000000000000000000000000000000000ffffffffffffffffff00ff0000000000ff00ff000000000000000000ffffffff00000000ffffffff00000f0f05050f0fffffffffffffffffff00ff00ff00ff00ff00ff0000000000ff00cc00ee00cc00cc00cc00cc00cc00
  | 0, 5 => 0x33ff33ff33ff33ff33ff33ff33ff33ffffff0000aaaa0000ffff0000000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0faaaa0000aaaa0000aaaa0000aaaa0000ffff0000aa000000ffff000000000000fffff0f0fafaf0f0ffff0000aaaa0000ffff0000aaaa00000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00
  | 0, 6 => 0xcc00cc00cc00cc00cc00cc0000000000aa00aa00aa00aa00aa00aa000000000000ff00ff00ff00ff00ff00ff00ff00ff333333333333333333333333333333330000ffff5555ffff0000ffff5555ffffff00f000fa00f000ff00f000fa00f000ffff0000aaaa0000ffaa0000aaaa0000ccccc0c0c8c8c0c0ccccc0c0c8c8c0c0
  | 0, 7 => 0x55ff55ff55ff55ff55ff55ff55ff55ffffffffffaaaaaaaaff00ff00aa00aa00aa88aa88aa88aa880000000000000000eecceeccaa00aa00eecceeccaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00cc88cc88cc88cc88cc88cc88cc88cc880000ffff0000ffff0000ffff0000ffffffff0000aaaa0000ffff0000a0a00000
  | 0, 8 => 0xffff0000ffcc0000ffff0000ffcc0000ee00ee00ee00ee00ee00ee00ee00ee0088888888888888888888888888888888ffccffccffccffccffccffccffccffccffffffffffffffffffffffff0000000055555555555555555555555555555555ffff0000ffff0000ffff000000000000ff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 9 => 0xffffffffff000000ffffffffff000000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaa00aa00aaaaaaaaaa00aa00aa008800aa008800aa008800aa008800cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33
  | 0, 10 => 0xffffffffaaaaaaaaffffffffaaaaaaaaffffcc00ffffcc00ffffcc00ffffcc00cc000000cc000000cc000000cc000000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffff0000ffff0000ff000000ff00000033333333cccccccc33333333ccccccccffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000
  | 0, 11 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f0f0f0f0f0f0ffffffffffffffffaa00aaaaaa00aaaaaa00aaaaaa00aaaaaaaaaaaaaa00aa00aaaaaaaa00000000ffff0000f0f00000ffff0000f0f00000fffff0f0fffff0f00000000000000000aa88aa88aa00aa00aa88aa88aa00aa00ffffffffffffffffffff0000ffff0000
  | 0, 12 => 0xffff0000ff000000ffff0000ff000000aaaaaaaaaa00aa00000000000000000033773377337733773377337733773377ffffcccceeeeccccffffcccceeeecccccccc000088880000cccc000088880000aa888888aa888888aa888888aa888888cccccccc88888888cccccccc88888888ffffffffeeeeeeee0000000000000000
  | 0, 13 => 0xffffffffffaaffaa0000000000000000ccccccccc0c0c0c0ccccccccc0c0c0c0ff00ff00ea00ea00ff00ff00ea00ea0033003300330033003300330033003300ffffffffff00ff00ffffffffff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff00ee00ee00ff00ff00ee00ee00ffffffff00000000ffff000000000000
  | 0, 14 => 0xcc00c000cc00c000cc00c000cc00c000ffffffffaa00aa00ffffffffaa00aa00ffff0000ffff0000cccc0000cccc0000ffff0000aaaa0000ff000000aa000000aa00aa00aa00aa000000000000000000f0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffaaaaaaaa000000000000000000000000ffffffffffffffffffffffff
  | 0, 15 => 0xffffcccceeeecccccccccccccccccccca5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0aa00aa00aa00aa00ff00ff00ff00ff00cccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000cccccccccc00cc00cc00cc00cc00cc00aaaaaaaaaa00aa00aa00aa00aa00aa00
  | 1, 0 => 0xcc00cc00cc00cc00cc000000cc000000ff00ff00fa00fa00ff00ff00fa00fa00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a03333cccc3333cccc3333cccc3333ccccffffffff00000000cc00cc0000000000ffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00cccccccccccccccc0000000000000000
  | 1, 1 => 0xaaa0aaa0aa00aa00aaa0aaa0aa00aa00fafafafa00000000fafafafa00000000ff00ff00aa00aa00aa00aa00aa00aa00faf0faf0aa00aa00faf0faf0aa00aa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0aa55aa55aa55aa55aa55aa55aa55aa55fffff0f0fafaf0f0fffff0f0f0f0f0f0aa88aa00aa88aa00aa88aa00aa88aa00
  | 1, 2 => 0xaa00aa00aa000000aa00aa00aa000000ccccccccc8c8c8c8ccccccccc8c8c8c8ffaaffaaaaaaaaaaffaaffaaaaaaaaaaaa00aa00aa00aa00ffffffffffffffffffff0000aaaa0000ffff000088880000ffff0000ffff00000000ffff0000ffffaaaaaa00aa00aa00aaaaaa00aa00aa00f000f000f000f000f000f000f000f000
  | 1, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaa00000000ffff0000aaaa0000ffff0000ffff0000f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a0fffffffffffffffff0f0f0f0f0f0f0f0ffff0000aaff0000ffff0000aaff0000ffffffffaa00aa00aa00aa00aa00aa0000ff00ff55ff55ff00ff00ff55ff55ffffff0000ff000000ff000000ff000000
  | 1, 4 => 0xf0f00000a0a00000f0f00000a0a00000fffff0f000000000ffff000000000000fff0fff0fff0fff0fff0fff0fff0fff0cccccccccccccccccc00cc00cc00cc00cccccccccc88cc88cccccccccc88cc88fffff0f0fafaf0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0cc00cc00c000c000cc00cc00c000c000
  | 1, 5 => 0xf0f0f0f0f0f0f0fffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0ffffff0f0fffff0f0fffff0f0fffff0f0eaea0000eaea0000eaea0000eaea0000ffffffffaaaa0000ffffffffaaaa0000ffffffffaaaaaaaaffffffff00000000aa00ffffaa00ffffaa00ffffaa00ffff
  | 1, 6 => 0xaaaaaaaaaa88aa88aaaaaaaaaa88aa88fafaf0f0fafaf0f0fafaf0f0fafaf0f0ee00cc00ee00cc00ee00cc00ee00cc000000ffff00ffffff0000ffff00ffffffff00ff00aa000000ff00ff00aa0000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f0a000a000a000a000aa00ff00aa00ff00aa00ff00aa00ff00
  | 1, 7 => 0xcccccccccccccccccccc0000cccc0000aaaaaaaa55555555aaaaaaaa55555555f0f0f0f0f0f0f0f0f0f00000a0a00000ffffffffffff0000ffffffffffff0000aa00aa00aa00aa00aaaaaaaaaaaaaaaa00000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00ffcfcf0f0f8f8f0f0fcfcf0f0f8f8f0f0
  | 1, 8 => 0xaa88aa88aa88aa88aa88aa88aa88aa88aa00aa00aa00aa008800880088008800ff00f000ff00f000ff00f000ff00f000f0f0f0f0f000f0000000000000000000ffffffffffffffffffff0000aaaa000000000f0f05050f0f00000f0f05050f0ffff0fff0aaa0aaa0fff0fff0aaa0aaa0ffffff00ffffff000000000000000000
  | 1, 9 => 0xffffffff00000000ffffffff0000ffffffffffff00000000000000000000ff00ff00ff00ff00ff000000aa000000eac0eac0eac0eac0eac0eac0eac0eac0f0f0f0f0f000f000f000f000f000f0005555555555ff55ff5555555555ff55ffff00ff00ff00ff00ff00ff00aa00aa00ccccc0c0ccccc0c0cccc0000cccc0000
  | 1, 10 => 0xcccccccccccccccccccccccc88888888ffffffff00000000ff00000000000000aa00a000aa00a000aa00a000aa00a000ffffffffaaaaaaaacccccccc88888888ccffccffccffccffccffccffccffccffcccccc00cc88cc00cccccc00cc88cc00f0f00000f0f00000f0f00000f0f00000aa00aa00aa00aa00a000a000a000a000
  | 1, 11 => 0xffffffffcccccccccccccccccccccccc00000000ffffffff00ff00ffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0cccc3333cccc3333cccc3333cccc3333fffffffffafafafa0000000000000000ee00ee00ea00ea00ee00ee00ea00ea00ffff0f0fafaf0f0fffff0f0fafaf0f0fcccccccccc00cc00cccccccccc00cc00
  | 1, 12 => 0x11ff11ff11ff11ff11ff11ff11ff11ffcccccccccccccccccccc000088880000fa00fa00aa00aa00fa00fa00aa00aa00ffffff00ffaaff00ffffff00ffaaff00ffffffffaaaaaaaaffaaffaaaaaaaaaaaa80aa80aa80aa80aa80aa80aa80aa80aa00aa00aa00aa00aa000000aa000000000000005555ffff000000005555ffff
  | 1, 13 => 0xf0f05050f0f00000f0f05050f0f0aa880000aa880000aa880000aa880000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaf0f0f0f0c000c000f0f0f0f0c000c000ffff0000aaaa0000eeee0000aaaa0000ffffffffcccccccc0000000000000000ffffffffaaaa0000aaaa0000aaaa00000000000000ff00ffffffffffffffffff
  | 1, 14 => 0xeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeafffff0f0f0f0f0f00000000000000000ffffffffff00ff00ff00ff00ff00ff00f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0c000c000c000c000c000c000c000c000
  | 1, 15 => 0xcc00cc00cc00cc000000000000000000fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000ccccc0c0c0c0c0c0ccccc0c0c0c0c0c0ffffffffcc00cc000000000000000000f0f0f0f0f0f0f0f0f000f000f000f00055775577557755775577557755775577ff00ff00aa00aa000000000000000000
  | 2, 0 => 0xfafaf0f0aaaa0000fafaf0f0aaaa0000c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c800ff00ff00ff00ff00ff00ffffffffffaaaa0000aa000000aaaa0000aa000000ffff0000aaa00000ffff0000aaa00000aaaaaaaaaaaaaaaa888888888888888855ff000055ff000055ff000055ff0000ffffffffffffffffcc00cc00cc00cc00
  | 2, 1 => 0xffffffffffff0000ffffffffffffc3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ee00ee00aa00aa00ee00ee00aa00aa0000000000aa00aa0000000000aa00aa00f0f0f0f0f0f0f0f0c000c000c000c000ffffffff00000000aaaaaaaa00000000ff00ff00aa00aa00ff00ff0000000000ffffffffeaeaeaea0000000000000000
  | 2, 2 => 0xff00f000ff00f000ff000000ff000000ff00ff00ff00ff00cc00cc0000000000cccccccccccccccc333333333333333300ff00ffffffffff00ff00ffffffffffccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ff00ff00ff00ff00ff000000000000000000000055555555ffffffffffffffffff00aa00aa00aa00ff00aa00aa00aa00
  | 2, 3 => 0x99999999999999999999999999999999ffccffccaa88aa88ffccffccaa88aa88ffffffffffffffffccccccccccccccccffffffffaa88aa88ffffffffaa88aa88ffff0000ff000000ffff000000000000ff00ff00ff00ff0000ff00ff00ff00fff0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0ffff0000aaaa0000cccc000088880000
  | 2, 4 => 0xffffffffff00ff00ffffffff00000000ffffffffcc00cc00ffffffffcc00cc00cc00cc0000000000cc00cc000000000000ffff0000ffff0000ffff0000ffff00ffff0000aaaa0000ffff0000aa000000ffffaaaaaaaaaaaa0000000000000000cccccccc33333333cccccccc333333333333333333333333cccccccccccccccc
  | 2, 5 => 0xffffaa00aa00aa00ffffaa00aa00aa00ff00ff00cc00cc00cc00cc00cc00cc00fafaf0f0eaeac0c0fafaf0f0eaeac0c0f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00cc00ee00cc00ff00cc00ee00cc00ffffffffcc00cc00cc00cc00cc00cc0033cc33cc33cc33cc33cc33cc33cc33ccaaaaaaaaaa000000aaaaaaaaaa000000
  | 2, 6 => 0xff0000ffff0000ffff0000ffff0000ff0000000055ff55ff0000000055ff55ffaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffaaaaaaaaf0f0f0f0a0a0a0a0aa88aa88aa88aa88aa00aa00aa00aa00ea00ea00ea00ea00ea00ea00ea00ea00ffffffff0000000000000000ffffffff55ff55ff55ff55ff0000000000000000
  | 2, 7 => 0xffff0000eaea0000ffff0000eaea0000ffff0000ffff0000cc000000cc000000cccccc00cccccc00cccccc00cccccc00f0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c0aa88aa88aa88aa888888888888888888ffffffffffffffffff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff00ffffffffff00ff00ff00ff0000000000
  | 2, 8 => 0xffff5555ffff0000ffffffffffff0000ffff0000ffffffff0000ffff0000ffffffffaaaa0000ffffffff00000000fff0f0f0faf0f0f0fff0f0f0faf0f0f0ffffffffaa00aa00ffffffff0000000000ff00ff00ff00fffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 2, 9 => 0xaaaaffffaaaaffffaaaaffffaaaaffffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaafafafafaaaaaaaaafafafafaaaaaaaaaf0f0f0f0f0f0f0f0fff0fff0fff0fff0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafafaf0f0fafaf0f00000000000000000aaaa5555aaaa5555aaaa5555aaaa5555ffffffffffccffcc0000000000000000
  | 2, 10 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a55005500550055000000000000000000cc88cc00cc88cc00cc88cc00cc88cc00cccccccccccccccccccccc00cccccc000000ffff000000000000ffff00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 2, 11 => 0x333333333333333333ff33ff33ff33fffffffffffafafafafffffffffafafafaaaaa8800aaaa8800aaaa8800aaaa8800000000005500550000000000550055005555ffff5555ffff5555ffff5555ffffffff0000ffff5555ffff0000ffff5555aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccc000000000000
  | 2, 12 => 0xffffffff00000000ffffffff0000fffffffff0f0fffff0f0ffff0000ffff0000ffffffffaaffaaffffffffffaaffaaffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8aaaa0000aaaa0000ffff0000ffff0000ff00cc00ff00cc00cc00cc00cc00cc00fafafafaaaaaaaaa00000000000000005500550055005500ff00ff00ff00ff00
  | 2, 13 => 0xffffccccffffccccffffccccffffccccaaaaaaaa00000000aaaaaaaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffaaa0aaa0ffffffffaaa0aaa0fffffafaaaaaaaaafffffafaaaaaaaaaffffffffffaaffaaffffffffffaaffaaeeeeeeeeaaaaaaaa0000000000000000
  | 2, 14 => 0xccccccccccccccccccccccccffffffffaaaaffffaaaaffff0000ffff0000ffffcccccccccccccccccc000000cc00000000000000555555550000000055555555ffffffffaaaaaaaaffffffffaaaa0000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaffaaffaaffaaffaaffaaffaaffaaff
  | 2, 15 => 0x333333333333333333333333ffffffffeaaaeaaaeaaaeaaaeaaaeaaaeaaaeaaaff00cc00ff00cc00ff000000ff000000ff00ff00cc00cc00ff00ff00cc00cc00ffffaaaa00000000ffffaaaa00000000ffffffffffffffffcccccccc000000005550555055505550555055505550555000000000aaaaaaaa00000000aaaaaaaa
  | 3, 0 => 0xf000f000f000f000f000f000f000f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222aaaaaaaaaaaaaaaaffffffffffffffffcc00cc00ff00ff00cc00cc00ff00ff00ff00ff00ff000000ff00ff00ff000000ffffffff555555550000000000000000
  | 3, 1 => 0xcccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffffffffffffaaaaaaaaf0fff0fff0fff0fff0fff0fff0fff0ff
  | 3, 2 => 0xffffff00ffffff00ffffff00fffffffffff0f0ffff0000fffff0f0ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaffffff00ffffff00ffffff00ffffff00ffffffffffffffffffff000000000000ff00ff0fff00ff0fff00ff0fff00ff0fccc0cc00ccc0cc00ccc0cc00ccc0cc00aaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee
  | 3, 3 => 0xfafafafafafafafafafafafafafafafa33333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaa00ff0fff00ff0fff00ff0fff00ff0fffffcc0000ffcc0000ffcc0000ffcc0000aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0fffffffffffff0f00000000000000000
  | 3, 4 => 0xff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffffffff00000000ffffff0000000000aaffaaffaaffaaff00ff00ff00ff00ffffff0000fafa0000ffff0000fafa0000ffffffff55555555ffffffff55555555
  | 3, 5 => 0xaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccc0c0c0c0c0c0c0c0ccccccccccccccccf0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f088008800880088008800880088008800ffaaffaaaaaaaaaaff00ff0000000000
  | 3, 6 => 0xffff0000ff000000ffff0000ff00aaaaaa00aaaaaa00aaaaaa00aaaaaa0055554444555544445555444455554444ffff0000ffff0000ff000000000000000000000000000000f0f0f0f0f0f0f0f0ccccccccc000c000ccccccccc000c00005050505050505050505050505050505aaaa8888aaaa8888aaaa8888aaaa8888
  | 3, 7 => 0xf0f0f0f0f0f0f0f0f0f00000f0f00000000000000000000aaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff0000003333303033333030333330303333303055555555555555550000000000000000cfcfcfcfcfcfcfcfcccccccccccccccc00000000ff00ff0000000000ff00ff00
  | 3, 8 => 0x5050f0f05050f0f05050f0f05050f0fff33ff33ff33ff33ff33ff33ff33ff33ccccccccccccccccccc0ccc0ccc0ccc0eeeeeeeeeaeaeaeaeeeeeeeeeaeaeaeaffffaa00ffffaa00ffffaa00ffffaa00aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a005050505555555550505050555555555fe00fe00fe00fe00fe00fe00fe00fe00
  | 3, 9 => 0xccccccccc0c0c0c0cccccccc00000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffaaaa0000aaaa00008888000088880000ccccccc0ccccccc0ccccccc0ccccccc0ffaaffaaffaaffaaffaaffaaffaaffaa5500550055005500550055005500550011111111111111111111111111111111
  | 3, 10 => 0x5555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaf3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030aaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceeccccccccccccccccccccccccccc0c0c0c000aa00aa00aa00aa00aa00aa00aa00aa
  | 3, 11 => 0xafaf0f0fafaf0f0fafaf0f0fafaf0f0feaeaeaeaeaeaeaeac0c0c0c0c0c0c0c055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa555500005555000000000000000000005555555555005500555555555500550000000000ffffffff0000ffffffffffffffffffff333333333333333333333333
  | 3, 12 => 0xff00f000ff00f000ff00f000ff00f003030303030303030303030303030303ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffffccccc000ccccc000ccccc000ccccc000f3f3f0f0f3f3f0f0f3f3f0f0f3f3f0f0aaaaaaaaaaaaaaaa0000aaaa0000aaaaaaaa0000aaaa0000aa000000aa000000
  | 3, 13 => 0xaaaaffffaaaaffff0000000000000000ffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff00003333333333ff33ff3333333333ff33ffffffffffaaaaaaaaffffffffa0a0a0a055000000550000005500000055000000fffffafa00000000fffffafa00000000fffffcfc00000000fffffcfc00000000
  | 3, 14 => 0xffffffaaaaaaaaaaffffffaaaaaaaaaaffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaaffffccffccccccccccccccccccccccccccff000000ff00ff00ff000000ff00ff00
  | 3, 15 => 0xffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff000005555ffff5555ffff0000000000000000ffffffffffffffffcccc0000cccc0000aaffaaffaaffaaffffffffffffffffffffffffff55005500ffffffff55005500cccccfcfcccccfcfcccccfcfcccccfcfffccffccffccffcc0000000000000000
  | 4, 0 => 0x55555555555555555555555500000000ff00ff00ff00ff00ff00ff00ffffffff0000ffffffffffff0000ffffaaaaa0a0aaaaa0a00000000000000000ccccccccccffccffccccccccccffccff00000000000000005555555555555555ffffffffffffffffaaaaaaaaaaaaaaaaaaffaaffaaffaaff0000000000000000
  | 4, 1 => 0xffaaffaa00000000ffaaffaa0000000000003333000033330000333300003333fffffff000000000fffffff000000000ffaaff00aaaa0000ffaaff00aaaa0000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffccffccff00ff00ffccffccff00ff00ffff0000ffff0000fcfc0000fcfc0000ccffccffccffccffcccccccccccccccc
  | 4, 2 => 0xffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaa0000aaaa0000aaaa000000000000555500005555000055550000555500000000000000ff00ff00ff00ff00ff00ffffffffffaaaaaaaaffffffffffffffffffffffffaaaaaaaafafafafaaaaaaaaaffff0000aaaa0000aaaa0000aaaa0000
  | 4, 3 => 0xffff0000ffff3333ffff3333ffffaaa0aaa0aaa0aaa0aa00aa00aa00aa00aaaa00aaaaaa00aaaaaa00aaaaaa00aaccccffffccccccccccccffffcccccccca0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaa3333333333333333fffffffffffffffffcfcf0f0f0f0f0f0fcfcf0f0f0f0f0f0cccccccccccccccccc88cc88cc88cc88
  | 4, 4 => 0xccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafaaff00ffaaff00ffaaff00ffaaff00ff33333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeffffff00aaaaaa00ffffff00aaaaaa00aaffffffaaffffffaaffffffaaffffff00000f0f0f0f0f0f00000f0f0f0f0f0f
  | 4, 5 => 0x3333333333333333ff00ffffff00ffffff00ffffff00ffffffffffffaaaaaaaaffffaaaaaaaaaaaaffff0000ffff0000cccc000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaafc00fc00fc00fc00fc00fc00fc00fc00cc00cc00cc00cc00ccccccccccccccccffff0000ffff0000ffff0000cccc0000
  | 4, 6 => 0xffaaffaaaaaaaaaaaaaaaaaaaaaaaaaacc00cccccc00cccccc00cccccc00ccccffeeffeeaaaaaaaaffeeffeeaaaaaaaacc88cc88cc00cc00cc88cc88cc00cc00ffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee00ff000000ff0000000000000000000000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0
  | 4, 7 => 0x55555555555555554444444444444444afafafafaaaaaaaaafafafafaaaaaaaaeeeeeeee00000000eeeeeeee00000000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000f0f0f0f0f0f0f0f0a0a00000a0a00000fafaf0f0fafaf0f0aaaa0000aaaa0000
  | 4, 8 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3ff11ff11ff11ff11ff11ff11ff11ff11fafafafafafafafa0000000000000000ffff0000eeee0000ffff0000eeee0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0ffffffffaaaaaaaaffffffff88888888cccccccccccccc00cccccccccccccc00aaaa0000aaaa0000ffffffffffffffff
  | 4, 9 => 0xffff0000ffff0000ffff0000ff000000ff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa000000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccffffffffffffffff0000ffff0000ffffcccc0000cccccccccccc0000cccccccc
  | 4, 10 => 0xff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff0000000000000000ffff0000ffff0000ffffffffaaaaaa00ffffffffaaaaaa00fffff000fffff000fffff000fffff000bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00aafcfcfcfc00000000fcfcfcfc00000000
  | 4, 11 => 0xffffaaaaaaaaaaaaffff000000000000aaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 4, 12 => 0xffff00f0ffff00f0ffff00f0ffff00f0ffffffff00000000ffffaaaa000000000000ffff0000ffffffffffffffffffff55555555555500005555555555550000ffffffffffccffccffffffffffccffccccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fffffccccffffcccccccccccccccccccc
  | 4, 13 => 0xff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ffff00ff00ff00ff00fffffffffffffffffff0f0f0f0f0f0f0fff0f0f0f0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaa11111111555555551111111155555555ffffffffffffffff0000000000ff00ff33333333333333333333000033330000
  | 4, 14 => 0xffffffffffffffffff00ff0000000000ff00ee00ff00ee00ff00ee00ff00ee00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0aaaa2222aaaa2222aaaa2222aaaa2222ffaaffaaaaaaaaaa0000000000000000ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300
  | 4, 15 => 0xffffffffaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00ff00ffccc0ccc0ccc0ccc0cc00cc00cc00cc00ffccffccff00ff00ff00ff00ff00ff00cccccccccccccccccccccccccc00cc00ccc0ccc0c0c0c0c0ccc0ccc0c0c0c0c0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33
  | 5, 0 => 0xf0fff0f0f0fff0f0f0fff0f0f0fff0f0ccccc8c8ccccc8c8ccccc8c8ccccc8c800cc00cc00cc00cc00cc00cc00cc00ccffffffffaaaa8888ffffffffaaaa88885555555555555555ffffffffffffffffcccccc00cc00cc00cccccc00cc00cc00ffff0000ffff0000ffffffffffffffff0000ffff0000aaaa0000ffff0000aaaa
  | 5, 1 => 0xaaafaaafaaafaaafaaafaaafaaafaaaff0f0f0f0f0f0f0f0f0fff0fff0fff0ffcc80cc80cc80cc80cc80cc80cc80cc80eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaa0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000f0f0f0f0f0f0f0f0303030303030303033223322332233223322332233223322
  | 5, 2 => 0xf0f0f0f0f000f000f0f0f0f0f000f00aa22aa22aa22aa22aa22aa22aa22aa223333ffff3333ffff3333ffff3333ffffccffccccccffccccccffccccccffcccc5500ff005500ff005500ff005500ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ff
  | 5, 3 => 0xf0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000cccccc00cccccc00cccc0000cccc0000aaaaaaaaaaaaaaaafafafafafafafafaff00ffffff00ff00ff00ffffff00ff00ff00fc00ff00fc00ff00fc00ff00fc00ffff0000ffff0000ffaa0000ffaa0000
  | 5, 4 => 0xff88ff88ff88ff88ff88ff88ff88ff88ff00c000ff00c000ff00c000ff00c000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ff00ff0055005500ff00ff00550055000000ffff0000ffff0000ffffffffffffffff0000ffff0000eeee0000eeee0000ffffffffaaaaaaaaeeeeeeeeaaaaaaaaffff0000ffff0000ffff0000ffffffff
  | 5, 5 => 0xffffffffeeeeeeeeffffffffeeeeeeeeaaff0000aaff0000aaff0000aaff000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaaffffffff33333333330033003333333333003300fffffffffff0fff00000000000000000eaeac0c0eaeac0c0eaeac0c0eaeac0c0
  | 5, 6 => 0xfefefefeaaaaaaaafefefefeaaaaaaaa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000cccccc88cccccc88cccccc88cccccc8800000000aaaaaaaa0000000000000000aaaaaaaaaaaaaaaa880088008800880000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 5, 7 => 0xccccccccccc0ccc0ccccccccccc0ccc0ffffeeeeaaaaaaaaffffeeeeaaaaaaaacccccccccfcfcfcfcccccccccfcfcfcf00000000555555550000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c0aaaafafaaaaafafaaaaafafaaaaafafaffffccccaaaa8888ffffccccaaaa8888
  | 5, 8 => 0x5555555555555555505050505050505000000000555500000000000055550000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaa00000000ccccccccccccccccccccccccfffff0f0aaaaa0a0fffff0f0aaaaa0a0
  | 5, 9 => 0xcccccc00cccccc00cc00cc00cc00cc00fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0ffffffff00000000eeeeeeee00000000ff00ff00ff00ff00cc000000cc000000ccc0c0c0ccc0c0c0ccc0c0c0ccc0c0c0ffffffffaaaaa0a0ffffffffaaaaa0a0ffffffff55550000ffffffff5555000055445544554455445544554455445544
  | 5, 10 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000eeeeccccaaaa0000eeeeccccaaaa00000000aaaa0000aaaa0000aaaa0000aaaaffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ffff00aa00ff00aa00ff00aa00ff00aa00
  | 5, 11 => 0xeaeaeaeaeaeaeaea0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f000000f0fffffffff00000f0fffffffffffffffff00000000ffffcccc000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000
  | 5, 12 => 0xff00ff0000000000ff00ffccccccccccccccccccccc0c0ccccc0c0cc88cc88cc88cc88cc00cc00cc00cc00ff00ff00ff00ff00ff00ff00ffffffff88888888aaaaaaaa88888888aaaaaaaaffffffffeaeaeaeaffffffffeaeaeaeaffffffff00000000ffaaffaa00000000eeeeeeeeaaaaaaaacccccccc00000000
  | 5, 13 => 0xffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffccffccffccffcccccccccccccccccc00005555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff33ee00ee00ee00ee00cc00cc00cc00cc00aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff000f000f000f000f000f000f000f000f
  | 5, 14 => 0xaaaa0000aaaaaaaaaaaa0000aaaaaaaacceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc000000005555555500000000ffffffffffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000
  | 5, 15 => 0x15151515151515151515151515151515ffffffff00000f0fffffffff00000f0f55555555555555555555555500000000ffffffffffffffff00000f0f00000f0f0055005555555555005500555555555500000f0f00000f0fffffffffffffffffffffffffaaaaaaaaffff0000aaaa0000ffffffff00ff00ffffffffff00ff00ff
  | 6, 0 => 0xaaaaa0a0aaaaa0a0aaaa0000aaaa0000ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00aabbaabbaabbaabbaabbaabbaabbaabb00000000aaaa000000000000aaaa0000ffff0000ffff0000ffcc0000ffcc0000333333333f3f3f3f333333333f3f3f3ff0f0f0f0f0f0f0f0f0f0f0f0ffffffff
  | 6, 1 => 0xffffffffaaaaaaaaffffffffaa00aa00f0f0f0f0f0f0f0f000f000f000f000f0f000f0f0f000f0f0f000f0f0f000f0f0ccddccddccddccddccddccddccddccddffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000aaaaffffaaaaffffffffffffffffffff
  | 6, 2 => 0xf0f0f0f0f0f0f0f5555000055550000ffff0000ffff0000ffffffffffffffffaa00aa00aa00aa0033333f3f33333f3f33333f3f33333f3fffffffff55555555ffffffff00000000ffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cceeeecccceeeecccceeeecccceeeecccc
  | 6, 3 => 0xaaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa0000000000000000ffffc0c0ffffc0c0ffffc0c0ffffc0c0cccccccccc00cc00cccccccc0000000033333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000
  | 6, 4 => 0xff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0ffffffffffff0000ffffffff00000000
  | 6, 5 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffff00ff00ff00ffffff00ff00ff00ffff0000ffff0000f0f00000f0f00000ffaaffaaff00ff00ffaaffaaff00ff0000ee00ee00ee00ee00ee00ee00ee00ee0000ffff0000ffff00ffffff00fffffffafa0000fafa0000fafa0000fafa0000
  | 6, 6 => 0xff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000f0f0f0f0f0f0f0f00000f0f00000f0f000000000333333333333333333333333fff0fff0ff00ff00fff0fff0ff00ff00333333ff333333ff333333ff333333ffffffaaaaffffaaaa0000000000000000ffffffffccccccccffffffff00000000
  | 6, 7 => 0xffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000ffffffffffffaaaaffffffffffffaaaaff00ff00ff00ff00f000f000f000f0000000000000000000ffffffffff00ff000000ffff0000ffff0000ffff00000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 6, 8 => 0x550055005500550055005500550055ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000333f333f333f333f333f333f333f333f0000ffff0000ffff0000cccc0000cccc00ff33ff00ff33ff00ff33ff00ff33ff33303330333033303330333033303330
  | 6, 9 => 0xffffffffffffffff333333333333333333333333333333330000000000000000ffffffff00000000cccc00000000000033333333ffffffff33333333ffffffffffff000055550000ffff000055550000ffffccccccccccccccccccccccccccccffffff00ff00ff00ff00ff00ff00ff00cccfcccfcccfcccfcccfcccfcccfcccf
  | 6, 10 => 0xaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaff33333333303030303333333330303030ff00ff00ffffffffff00ff00ffffffffaaaa0000aaaa0000aaaaaaaaaaaaaaaafafa0000aaaa0000fafa0000aaaa0000fafafafaaaaaaaaaf0f0f0f0000000000000000000000000fffff0f0fffff0f0
  | 6, 11 => 0xffffffff00000000eeee0000aaaa0000eeee0000aaaa0000aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffff0000cccc0000ffff0000cccc0000555555555555555555550000555500005555550055555500555555005555550000000000fffff0f000000000fffff0f0
  | 6, 12 => 0xcccc000000000000cccc00000000000000ff00ff00ff00ff33ff33ff33ff33fffffffffff0f0f0f00000000000000000fffffcfcfffffcfc0000000000000000ccc0ccc0cc00cc00ccc0ccc0cc00cc000000ffff0000ffff0000000000000000faf0faf0faf0faf0faf0faf0faf0faf0ffffffff00000000ffffffffffffffff
  | 6, 13 => 0xfafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fffcfffcfffcfffcfffcfffcfffcfffcfafafafafafafafaaaaaaaaaaaaaaaaafcccfcccfcccfcccfcccfcccfcccfcccfcfcfcfcfcfcfcfcccccccccccccccccffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 6, 14 => 0xffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000ffffffffffffffffc0c0c0c0c0c0c0c00f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffaaffaaffaaffaa0000000000000000
  | 6, 15 => 0xffffff00ffff0000ffffff00ffff0000ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0ffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaa
  | 7, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff000f000f000f000f000f000f000f000f00
  | 7, 1 => 0xffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccfffffffff0f0f0f0ffffffff00000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe
  | 7, 2 => 0xffffffffffffffffffaaffaaffaaffaacccc8888cccc8888cccc8888cccc88880f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff000000000eeeeeeeeeeeeeeee0000000000000000fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcffaaff00ffaaff00ffaaff00ffaaff00
  | 7, 3 => 0xfffffafafffffafafffffafafffffafaffffffffffffffffffffccccffffccccffffffffffffffffaaaa0000aaaa0000ffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888fffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc00000000
  | 7, 4 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff00cccccccccccc0000cccccccccccc0000ffffaaaaffffaaaaffff0000ffff0000fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000fff00000fff00000fff00000fff00000
  | 7, 5 => 0xffffccccffff0000ffffccccffff0000ffff0000000000000000000000000000ffffa0a0ffffa0a0ffffa0a0ffffa0a0ffffffffffffffffaaaaaaaa00000000fffffff0fffffff0fffffff0fffffff0fff0fff0fff0fff00000000000000000ccccccccccccccccc0c0c0c0c0c0c0c0fffffffff0f00000fffffffff0f00000
  | 7, 6 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f055555555000000005555555500000000ffff0000ffff0000aaaa0000aaaa0000eeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888
  | 7, 7 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaacccccccccccccccc8888888888888888fffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeeecececececececececececececececec
  | 7, 8 => 0xffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000cccccccc000000000000000000000000ffffffffcccc0000ffffffffcccc00000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0afffffffffcfcfcfcfffffffffcfcfcfc50505050505050505050505050505050fcfcfcfcfcfcfcfc0000000000000000
  | 7, 9 => 0xfafaaaaafafaaaaafafaaaaafafaaaaafff0ff00fff0ff00fff0ff00fff0ff00ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0fffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0eeeeeeeeeeeeeeeeccccccccccccccccffffffffffffffffa0a0a0a0a0a0a0a0ff00ff00000000000000000000000000
  | 7, 10 => 0xcccc0000cccc00000000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x100f0080e40100b0080d03140b02809020075000040180201500400c02004005
  | 5, 0, 0 => 0x10078140241d500012068140080c500004040140081c50000406c140080c50100b028090300760100b028090340c60101a0080d0300060680a0240800007600004050020640c5000040600f0080c502c0a024170201660000400c0205400500004018140080c50000404c060080c50480400c02030006000110400a0240e5
  | 5, 0, 1 => 0x40ac140080c5000040a80a0242950100302c020a00c600c0b028090202760001a028090980050002501006050025000040180203000500010090140241c5000040280f0240e5000100280908c0e500022010100280950001008414024085010030500203001600004040140800c5000040400a0080e50100b07c0205c0c6
  | 5, 0, 2 => 0x40400a0d00e502c0a0242c030086000040180a02405500004028090cc0e5000040b80a0240e500004040320240e500031078140241d5000110400a0c00c5000060500208c0c5000040400a0c00e5010030280900400600004018140bc0c50002e0280902000500004018020b40c50100b028020b00c6000040400a0240e5
  | 5, 0, 3 => 0x11040320240c500003050370d808500004040090d40e5
  | 6, 0, 0 => 0x101a028090340c001c0001003118450b40c600004040440500203180010c03050020a00860000400c1400842071800104210500905c086000040404005009031800010030083f0b40c60000400c3e0500907580001003050020303d60000400c140f002031800010030ec140e80c60000400c140dc280318000100b028090b00c600004050020343903180001038028140240c6
  | 6, 0, 1 => 0x40504611439031800028140243308c0c60004f0681400817031800010030e82803000600004050020fc390318000b80a0500908c0c60000400c4e0084d03180001003050021300c600003008280b4230318001040a0504b05c08600004128490241705980000c1e050091081d60101a028090300001dc00010030504805c0c60002501010028090b5800010470500205c0c6
  | 6, 0, 2 => 0x10028140d023031800010140085d0e40c6000040400a0080c00180001003050021700c60000416c0a0241716980001003050021640c60000416014008280598000940400c140e82860005700c2405009071800050020a03908c0c6000041581415428031800010030500d0bc0c6000040400a15009031800010530500905c1c6000030281405c5203180014410028141400c6
  | 6, 0, 3 => 0x3084140244202180001003050281940c600003050280bc23031800010640281418c0c60000400c021342d03180400c0b0280205c0c70000400c1400862031800040140243508c0c60002501010028140098000100302814184606000030845f02417021800010030503f0bc0c60000400c0a0242900180001010028090580060000406c0a05009031800178040400a0240c6
  | 6, 0, 4 => 0x400c3b050091bd800010030286e05c5a60000400c6d050090318000101003c140080c6000040400a0506c0318001ac10090140240c600004050021343903180000c6a0500905c0c600004040690500903180000c1e050170d01d6000031a01400828031800178250100300828600000010060500203140001067050020b00c60000400c0a024170398000100305002070666
  | 6, 0, 5 => 0x309014024420718000100a1507505c0c6000680280905c160018000400a02423030006000120680a050090318000100a1d0140240c60000400c141342f03180000c210504b05c086000040400a0500907180000c1e050090747360000400c0a1c8091c5800010180400a0240c6000410280905c0800180000c140080d08c0c60000407c14008171698001c00308414024176
  | 6, 0, 6 => 0x251d80400c140098000b80a050090300860000419c4e0081703180001010028091f40c6000250400a0500908d800010031f0140080c60100b0281f02417031c000100a1ec171e8006000030841405c3402180001003050791e00c600003050461142303180001003050770a00c6000040400a050300318001d80400c0203000600003050020fc230318040681f00817030007
  | 6, 0, 7 => 0x400c140248a031800010890b80a0240c60000402c0a0241705980001003050022200c60000400c1421c2803180001006050090080c60000400c86214090318000100a050172100c6000030500220c2803180000c1e02417074006000030508220417201800010100285f0240c6000040400a0507f03180001003028091f80c60000400c4e008280318000100300817070006
  | 6, 0, 8 => 0x3050021342303180015c0400c0a0240e60000424c0a050090318000100a0500905c9260000400c14008910318000441f2400905c0c60000419c0205c2d031800010030500223c0c6000100288e0500903180001003050022340c60000400c8c0500203180001006028140d00c6000040403b0500203180001010028091c4006000040400a0248b03180400c0a05009030017
  | 6, 0, 9 => 0x40400a0504b03180001003050022640c6000042601402417071800010030500225c0c6000040281402433031800010031a4141840c6000040b80a0500903180001010028142580c600004040320500903180001010084140240c600003254240500907180025025010030500260000400c020a02d03180001006050090d40c600003090140241c19980000c24050170d01c6
  | 6, 0, 10 => 0x40400a28809031800010a107c0205c0c60000400c142802803180001003024351c4006000040400a0503403180000c210500927c086000042780a05009031800010030ec9d0240c6000100281402482031800010100289c0240060000400c0a0d07100180001014008280e40c60000426c140243503180001003050022680c6000030500220c1707580000c2102417020006
  | 6, 0, 11 => 0x42b00a2ac090318002a81a028140d00c6000040180a0240c0018002a403028090200060000414c0905c1d00180001003050022a00c60000400c140a02f03180001018028a70240c60000404014024350318002980a0242c0300060000419c1405c2f03180001010294900240c6000030781429017075800010100281428c0c6000030281412c9f02180001010028140240e6
  | 6, 0, 12 => 0x400c14008281698002a81a050090d40c600025010060281402580000c24024170700060000400c140082c071800010032cc140080c60000400c020a00c2c98030680a024080002770000400c020a0b103180019c241380905c0c60000400c14008b003180302c0a02417030087000af01003028091c5800010032b8140241760000400c3a0a02d03180000c0a2b40905c0c6
  | 6, 0, 13 => 0x40400a2e009031800010030080c000736000040601002830031800010030ec0203000601003068020a00c001c0400c0b02809030277000110400a05009031800010141d4020a00c60000400c140080d03180001003050022dc0c6000af010030082803180001010028020b40c60000400cb62d409031800010140e8280e40c6000040500205cb403180000c1e050090b01d6
  | 6, 0, 14 => 0xbc06814008280318000100a1d47d05c80600003050020a023031800094040400a050096000670500205c230318000940400c14008bb6000040400a0241703980001003050020d80c6000ba00c0a0500905d800010032e40905c0c60000400c140083f0318000940400c1400873600025010030ec1400980001010028090300060100302c0a02428031c0001010028090a4006
  | 6, 0, 15 => 0x400c14008c603180001010314140240c60000400c0205c1c311800010031380205c1c60000400c140085d03180001010028140bc0c6000aa0680a0240c001800010c30281402429600003084140242c02180001010028093080c60000400cc1240090318000101f024173000060002501003008280018000100a2fc170580060000302814024be03180001010028bd0240c6
  | 6, 1, 0 => 0x40ac0a050090318001d80400c020b40c600004060100c80903180001003050023280c6000041280905c16001800010030ec140241c600025010030500231d8000400a0242d08c0c600004040c90500903180001010028090300e6000310281e050090318000100a32017058006000430400a0500902180001003008c7030006000252a81a0281402580001067050021340c6
  | 6, 1, 1 => 0xa0500905ccf03180000c24050090b01c6000030780905c2d0758000680a0241733800600004040cd0500903180001010028142900c6000030503a0a0230318001d804050020e40c60000400c143300203180001010050092040c600003078140082803180001003008170b41c60000400c140084d0318000109832c0905c0c6000040600a0243303180001010050460240c6
  | 6, 1, 2 => 0x400c141dcd503180007814024170e41d6000a60280905c1600180001010218140240c60000a050821d4172018000100302814350806000040601002435031800010100281434c0c6000040500205c3907180001010028143480c6000040400a2d809031800044c53440905c0c6000042840300828031800010180400a0240e60000400c14008d0031800010180400a0d00c6
  | 6, 1, 3 => 0xaa0680a2d8090318000680a050093800c6000030841437c1702180000c14024173781d6000040400a050dd0318000100a050dc05c0c60000400c0a2140936d80004068028140240c60005e094040400a0258001d80400c140bc0c60000400c143686e031800010d90400a0240c6000030901436017071800010030281435c7160000335814024170758000400a0500208c0c6
  | 6, 1, 4 => 0x400c14114e703180001010028143600c6000030840905c2d0218001a00a050bf05c166000040400a050e603180001003394140080c60000407c0205c1600180000c1e0500205c1d6000043900f0500903180000ce3078140241d600057010100280903980001003050020301560000400c1405c2f07180001003050023880c60000400c1421ce103180400c0a02408000077
  | 6, 1, 5 => 0x400c14008ee03180000c21050093b4086000040c40a0500903180000c140248305c1d60000419c140080c09d800010033b0020a00c6000210500905c39021800010030400a0240e600004028143ac0903180000c2402417070c460101a028020b00c001c00010030508105cea6000030904e024170718000680a050093a40c60001804410028090318003a00400c14008176
  | 6, 1, 6 => 0x40180a0242d03180001010028141b80c6000040287505c002018000100302814024f260000400cf13c02803180001003050a405c1c600004028140d03303180001053050020a00c60000400c3b050a30318000940406010028096000040b80a0503403180001010028720240c600068128140241705980001067050020a00c6000040400a024ef03180001003050021c41d6
  | 6, 1, 7 => 0x400c140080c3e180000c24024170b41c60000400c0a3dc091698040680a0242c030f670000400c1400828031800010103d4140240c600004050090d43303180000c210500205c086000040b81402435031800010670500205c0c60680a050090300801dc0001003050461840c60007600c1400823031800010100284e0240c600004028f4024170318003cc0a0500905c0c6
  | 6, 1, 8 => 0x400c140090103180001003051000a0ff6000fe00cfd0082803180004403028fc05c0c60000400c020b40c1cd800010030ec020b40c6000240500905c3907180400c1400828030fb700004040140d035031800010100281437c0c60000400cfa008280318000101f2400905c5a60000400c14008f903180000c140081708c1c60000400c49008280318000940400c7c050026
  | 6, 1, 9 => 0x4028090cc0c00180000c1402417414086000040b80a0240c00180000c240500205c1c60001201003050020318000101400839030736000040ec14008390318000100a024391c400600003084140243602180001006028140080c60000419c140090403180001003050021341c60000440c0a050090318001d803090140080c600003028142090220180001010028090b40c6
  | 6, 1, 10 => 0x400c3b0502f03180001003028021c400600010028140250a031800010032d8460240c6000250100a050090cd8003a00309014024176000250102e02814025800010020a0390300060000400d09050020318002a81a028090b40c60000400c1400904031800000040400a0240e50000400c0a050094218000680a41c140240c60000400c14119060318000940400c020a02d6
  | 6, 1, 11 => 0x40500231c39031800010030a02f0300060005e0100300828031800010030510d0080c60002501010028140d18000101002435030006000250109e0281402580001010028140080c600003028142088009d80009404050020a0396000030500208d0c031800010030090b0a00c6000040400a0d00c00180001003008c70b40c60000400c5400828031800010030502f030736
  | 6, 1, 12 => 0x30500905d14071800010100281444c0c600006028140242303180000d120500905c086000aa0680a050020318004440400c0a0240060000400d10050020318000940400c140a02f6000040400a0500916980015c0419c140080c6000aa028140250f03180000c0a1508205c0c6000040400a0240c2c980009404040140243560000400c0a438170318000100300828058006
  | 6, 1, 13 => 0x11c010030500203180000c0a024231c4006000040400a0503a03180001041050020a00c60000446c1400817031800010030500905d1a60000400c020340c00180001010029190240c600004028140251803180001117024170580060000400c1431c2f031800010ac344020a00c6000af010100280903180000c140251605c0860000400c0a0501745580001010028142fc0c6
  | 6, 1, 14 => 0x400c14008280718000440a3440905c5a60000400c461140c00180000c1e050090742760001002814024230318000101002814024db60000400c020fc0c00180000c24050091341c60000419c140081707180001003050020702760680a0242c03008001c0000c140082303073600025010030500203580000c3b0500208c0c6000040400a0511d20180001010128140240c6
  | 6, 1, 15 => 0x250100305046115800010980500205c0c60001107c14008170318000940400c140083f6000030082808c0c001800078530500905c1d600003078140242807580001003028093d82760006802849024170598000102a0400a0240c60002501010028090018000100302814480176000760100305002031800010030281447c0c60000400d1e05002031800044030286e05c0c6
  | 6, 2, 0 => 0x400c5f0082803180049803051250a00c60000400c0a0248b1c580001014024174900c60000400c141e42803180001006050020a00c6000040401434c3503180000c1e0500905c1d60000448c0a05009031800010030ec143600c60000400c021f42803180009403050020a02360000400c0a02522001800010030500205c1c6000030281448417031800010030285f024716
  | 6, 2, 1 => 0x400c144a82803180000c2105009020276000940100305002031800010c53440905c5a600004068140080d03180000c0a050503a827600004018140081703180001003050174a40c60000400c14009280318000100a0507505cea6000030500231c2303180049c030500205c0860000419c140084203180000c1e3e80905c1d60000400c140dc360318000100302809098006
  | 6, 2, 2 => 0x250100305002135800010a10400a0240c60000400c0a0504b1c5800010030ec4e0240c60480400c0a0240c001c00028143ac092080c6000030281412c0809d80000c21050090a0086000040401f050020318000100a024333bc0c60000400c0a024174b18000100308414024716000040412b05009031800010030082822c0c60000400c021340c0018000400a078140240c6
  | 6, 2, 3 => 0x400c14368090318000680a050090302660000400c9c008280018002a8a10680a0240c60000400c14008e1031800010130180a0240c60000400c140090c0318000100305002031306000044bc030500203180000c210500905c08600004060100280203180001010028140246f60000400c144b828031800010030292d0240c60000404014008280318000100303c140080c6
  | 6, 2, 4 => 0x4028090b43303180000c1e050094d41d60000309014024280718000102e028090b40c60000400c0a4d00900180001003050024cc0c600067090140241707180000c24050090702760000400c144a81707580001003051320080c6000040400a050d70318002980a050090b00c60000302814024174c580001003050023540c60000400c542041703180000c14208020a00c6
  | 6, 2, 5 => 0x40400a0d02d03180015c03078140241d600003028824f01703180001003050024ec0c6000040413a0500907580000c240500905c1c6000030500905d3903180015c0400c140081c6000034e01402417021800010533e80905c1d6000044dc1402417031800010020a02d0e40c60000400c14009360318000100a344dd05c5a60000400c140080c19980001006028140240c6
  | 6, 2, 6 => 0x44fc0a05009031800010180280f0240c60000400c280bc2d03180001003050020307360000400c3b0500203180001003028091c40060000400c1400878031800010100281402460600004040090b4350318000100302809054006000180400a0242303181a0280905c08058007000030781402417071800010140093e0a00c6000040400a0513d0318000109b028140240c6
  | 6, 2, 7 => 0x400c020a00c001800010105100a0240c6000410285f0241702180050c0400c140080c60100b0280905c0c059c0001010028490240c60014200c1e0500905d800010670081703000600004028140083303180001010029415000c600004028140241903180001010028140240c60001100c14008280318000102e028140080c600004040140080c07580001003050022ec0c6
  | 6, 2, 8 => 0x4028492fc170598002a81a028140240c60005700c2105009021800010100289d0240c60002501003050020a180001014008b00e40c60000400c06050020318001d804018140080c600025010670500205d8000100a0500951c0c6000045180a0500905d8001ac04040140080c6000040400a3e80903180001014008a80e40c6001450680a05009031800010140a02f0e40c6
  | 6, 2, 9 => 0x101a028090b00c529c0000c210503705c086000040281402549031800010030500205d4860000400cc9050091c5800010030507905c1c60000404014008350318003f810028fd0240c600004260141e417031800010030080d0b40c6
  | 7, 0, 0 => 0x400c0a050df0a00c7000045400a050090b00c700057028140243908c0c70000400cf50500905c0c700004028140094f0e40c70000302814208170d00c700003028140248305c0c70000400c1f050020340c70000400d3a050020a00c70000402814538090e40c70000400c0a270170d00070000400c0a534140080c7000431040a0500905c0870000400c0a008420b40c70000400d4c0280905c0c70000400c1452c090a00c7
  | 7, 0, 1 => 0x400d3a024170b41d70000400c0a0515505c0c70000400c0a050020307170000400c0a150090b00c70000400c3b050900240c70001100c0a050091080c70000400c0a0515405c0c70005701003050092040c70000400c140241739c0c70005100c0a050500b00c700057010580281402416700004028140242c54c0c70000400c1412c170d40c70000400c140a0340d40c70000400c0a0254f0300070000454814024175440c7
  | 7, 0, 2 => 0x400c0a050095700c70000400c0a0255b030007000570115a028140240c70000400c0a050095640c70005701003028142900c7000041581f0500905c0c70000400c0a0515805c0c70002501003028091f41770000400c0a0241755c0c7000250100a050090b039700004060030400a0240c70006b010031380205c0c70000400c0a050092340c70000400c0a230140240c7000040400a0ec140240c70000400c0a05009031567
  | 7, 0, 3 => 0x2501003028140254f70000400c0a0516405c0c70000400c0a4f4170b40c7000250100358c0a0500970000400c140256205c0c70000400c0a050090316170000305009208170d40c70000400c0a580140240c70000400c0a0501757c0c70015e01010028140240c70000419c0a024170b40c70000400c0a050024080c70000400c9c024170d40070000400c0a050025740c70000400c0a0242d0302770000400c95028140d00c7
  | 7, 0, 4 => 0x400c0a050090316870000400c1405c340d40c701003028090b00c0200080000400c0a050df05c0c70000402853024170b40c70000400c0a024280b40c70016700c0a0500905c0c70005701003028b60240c700003028140244d08c0c70000400c0a024420300070000400ca5240170d00c700003050d305c3508c0c70000402814008420e40c7000045980a0242c0300070000400c3b050090301d70016501003028140240c7
  | 7, 0, 5 => 0x44e814024170e41d70005e01003028090b00c700057010030281434c0c70000400c95050090d40c700003028140b03408c0c7000a901003028140d00c70000400c3b050090080c70000400c0a0082c030007000fe00c0a3f46e05c0c7000045a803028140240c70002501003028140255b70016901010028140240c7000940940400c0a05009700025010030285f024177000041580a0507b05c0c70000400c0a17c0927c0c7
  | 7, 0, 6 => 0x3028140257108c0c70000402814024390302770005700c0a0500208c0c70000400c14025700a00c700004028170d02d0e40c7000bc01010028140240c70000400c0a0514e0080c70000400c0a0514b1140c7000045bc03050020a00c7000040400a050095b80c700003028145b44508c0c70005701003218140240c70000400c0a0242c058007000041600a050095b01670016b01003028140240c70000400c1402402030737
  | 7, 0, 7 => 0x400c0a050095e40c70000400c0a025780300070000400c0205c2d0301d700004028144f4170e40c70000400c0a0517705c0c70000402814025760e40c70000400c0a0517505c0c70000400c0a0242d5d00c70006b010030ec140240c70000454003028090300070017301003028140240c7000bc0680a050095c40c70000400c0a051720080c70000400c14008280301670002501003028140244270000400c0a050092640c7
  | 7, 0, 8 => 0x11101003028140240c700025010030280905c8b700004024170b4350e40c7000045ec0a050090b00c70005701003028143740c70000400c0a050340307370000400c0a0ec140d00c70005700c68028140240c70000402814024280e40c70005e09457010030280970000400c0a0517a05c8070000400cf50500905c1d70000400c0a050092680c700003050090b03508c0c7000a901003050090d40c70002501003028140082c7
  | 7, 0, 9 => 0x400c0a3b00205c0c70000400c0a0517e0080c7000042b00a344dd05c0c70000307c140081708c0c70000402814024395d00c7000040680a0242c0b40c70006b01003008170b40c7000fe010030280905c5a70000400d7d0500905c0c70002501003028140257870000400c0a050420bc0c70000400d7c050090a00c70000400c142d4090b00c7000250115000c0a050097000040400a024170300070000400c0900828030007
  | 7, 0, 10 => 0x2501003050090082870000402941500170e40c70000400cc5050091080c7000aa00c0a0500908c0c70000402814024170e40c70000400c0a050175fc0c70000400c14024350307370000402814024754080c7000042840a07c0905c0c70000400d3a0500205c1d70000400c0a0d00c0002770000400c3b050090d40c7000040500205c390301d70000400c2102417030007000042b00a344090b00c70004300c0a17c0905c087
  | 7, 0, 11 => 0x400c0a0502c1b00c70000400c0a12c170300070000400c0a050093b40c70000400c0a051856100c70000400c0a0a0340300070004300c0a050091080870018301003028140240c70000419c0a0500205c0c70006b00c24050090b00c700003050096081708c0c70000400c0a05002030277000bc2841a0280905c0c70000400d810500205c0c70000400c0a05009031807000a100c0a0241708c0c7000250101002814024177
  | 7, 0, 12 => 0x18901010028140240c700004028530500205c0c70000400c0a050020a00c70005701003028143600c70001100c0a050170d00c70002501003028140d02770000400c090d40c000277000570100a050090cc0c70002501003084140241770000400c210500927c0c70000400d880241761c0c70000400c0a6194005c0c7000031a00a050095b00c7000030500205c2808c0c7000040400a504140240c70000402849024170e40c7
  | 7, 0, 13 => 0x302809208170300070000400c0a050096400c70000400c0a0518f05c0c70000400c0205c2d0d40c7000030294d0500908c0c70000400c0a3c4f005c0c700003028091082d08c0c70000402814638176340c7000041040a050090b00c70000400c092047d05c0c70006b01014008170e40c70000400c0a050092a00c70000400c14024176300c70000400c0a0241762c0c700004028fa024170e40c700004028140258a0e40c7
  | 7, 0, 14 => 0x46501f024170b40c70000400c14118091080c70000400c0a024173000070000302814024230307170000464c0a0500905c1670000400d920500905c0c70000400c0a0519105c0c70000400c0a0511d4088070000400c140240231c0c700025010030281412c1770002501003028140a03470000400c090a0350300070000a0500953c3908c0c70000400c0a0504b27c0c70000400c14008280bc0c700c1a0280905c0c020008
  | 7, 0, 15 => 0x4028b60242c0e40c70000400c1405c2f0301d70000400ce3028140240c70000400c950280903000700004650140241765c0c70006b00c24050d805c0c70000400c0a0254005c5a7001960680a0500905c0c70000400c0a050092c00c70000400c0a050025d00c7000046540a0242c0b40c70000400c0a050093a82770000400c0a0240c09cb270001100c14024170d40c70002501003050090d42770000400c0a05c34030007
  | 7, 1, 0 => 0x400c0a2cc140240c700003028090b4235e00c70000400c1f050d805c0c70005701010028140d00c70000400c0a02428030b270002501003050090a03570000400c0a024282c40c70002500c0a050092081770000400c140241766c0c70000400d9a0500205c0c7000040680a0500956c0c70000400c0a0500205c0c700003028140250208c0c70000400c0a025990b40c70000400c0a0500905d9870000400c0a05009168277
  | 7, 1, 1 => 0x41600a050091081670000400c0a0509f0d00c70000400d9f050460240c70000400c0a050176780c7000040500205c350e40c7000046740a0500905c0c70000400c0a1240205c0c70007010c0302814024177000570400a050095b80c70000a050091083908c0c70000400c0a050bf030277000fe028fd024170e40c70000400c40024170b40c70000400c0a051130302770000400c140259c0d40c70000400c0a050090b01c7
  | 7, 1, 2 => 0x3028090b0230300070000400c0a050090cc0c7000a901003028090300070004300c210500905c087000af0100302809030277001a001003028140d00c70000400c0a1240905c167000fe01003050020a00c700004028140242c43c0c70000400c14024811080c700025010030281405c3470000400c0905c350300070000400c2e028140240c70000400c0a050090a05a70000400c0a050c70d00c70000400c44008170b40c7
  | 7, 1, 3 => 0x4028140247503027700003028145380908c0c70005701010050090d40c70006b01003050170bc0c7000040680a050020b00c70000402814024172d00c70000400c14025a20d40c7000046840a0500905c0c70000400c0a3e80205c0c70000400c0a050bf0a00c70000400c0a050a41080c70000400cc5050093540c70002501010028140240c700025010032540a0500970000400c0a051130a00c70005701003028720240c7
  | 7, 1, 4 => 0x4300c0a0504b05c0870000400c14008280e40c7010030680a0240c0002780000400c0a6a0140240c700004028143dc090e40c70000400c140249f0d40c70000400da70500905c0c700004698030280905c0c700000010180400a0240c60000402814025990e40c70000400da5050090a00c7000af01003028090a00c7000250100329490024177000040400a050096900c7001a300c0a0500905c0c7000045bc0a0507b030277
  | 7, 1, 5 => 0x400c0a0500905c5a70000402814024750a00c70000400c14008171340c70000400c0a0247d0b00c70002500c0a050090b0237000252a40400c0a05009700057010030284e0240c70000410014024170e40c7001a001003050090d40c70000400c0a0514b6a40c70000a050090e4235e00c7010030281400817030fb80000400c0a02417030b2700025010030500905c3570005701003028141b80c70000400c14024c70d40c7
  | 7, 1, 6 => 0x400c0a050bf05c0c70000400c140082808c0c70000400c0a0240c0007370000400c0a0511305c0c70002501003028146b01770000400c0a0ec0903000700004029ab024176a80c70000400c0a2d8020b00c7010030680a024280300080000400c0a050d31080c70005100c0a140170b40c70000400cc50507705c0c70000400c0a050090312270000411014008170e40c70000400c0a050d805c1c7000045bc0a0507b0a00c7
  | 7, 1, 7 => 0x400c0a124bf05c0c70000400c0a025a46c40c70000400c14140020a00c70000400c0a0503a030277001830940400c0a0242d700003028140084208c0c70000400c0a0510005cff7000fe00c0a3f40205c0c70000400c0a051b00d00c70000400cc5050170d00c70000400c0a050346bc0c7001ae01003028140240c70000400c10028140d00c70000302814024176b40c700057010033d4140240c7000250100a024170b4397
  | 7, 1, 8 => 0x402814024176dc0c7000034e8140241708c1d70005e0940400c0a02442700025010030283b0500970005700c0a0516e0d00c70000400c0a025b60b40c70000400c0a050096d40c70006b00c241380905c0c700004029b40500905c0c70005e01003029b30241770000400c0a17c090b00c70000400c0a051b205c0c70004300c0a050170d00870000400c0a0511d2002770000400c4a050090302770000400c1405c2f0d40c7
  | 7, 1, 9 => 0x400c0a05009031ba70000400c10050090d40c70000400c0a051b905c0c70000400c4a050090a00c70000400c1f1380905c0c700051010030508105c0c70000400c0a050090302670000400c14008176e00c7000045bc0a0507b05c0c7000046540a050020b00c700004028140247505c0c70000400c0a0503a0a00c7000031a00a050091080c7000250100302814024737000046501f0500205c0c70000400c14009400a00c7
  | 7, 1, 10 => 0x5701003050340d40c700057010030281437c0c70000400c0a050f70080c700067028140241708c0c70000400c14290170301d7000bc0680a050090302770000400c0a050026640c70000402854024170e40c7000250100302814024bb700003028140242303027700003028170d02d08c0c70005102814140170e40c70000400c0a050dd1080c70000400c14025b00d40c70000400c0a025350b40c70000400c0a0511d0a0807
  | 7, 1, 11 => 0xa14c140241708c0c700003028140242808c0c70000400c14118170d00c70001100c0a02417030007000250100302809000277000046f40a0500905c0c70018309404028140243970000400c140250005c1d70005700c140256e0d40c700004029bc0500905c1670000400c400500205c0c70000400c0a050176ec0c70000302814008235e00c700003028144f41708c0c70004300c14024170d40870000400c0a050c805c0c7
  | 7, 1, 12 => 0x400c0a051c505c0c70000400c0a051c41b80c70000400c0a0503a05c0c700003024170b43508c0c700025010030280205c2d70000400c0a0242c22c0c70000400c0a1511d05c0c70000470c03050020a00c7000042b00a344097080c70000400c0a050097040c70000400dc00500905c0c70000402814025b60e40c70000400c44050170bc0c7000bc0680a050090a00c70000400c0a024176fc0c7001830100302814025be7
  | 7, 1, 13 => 0x2504403028140241770005e0100a024170e40c70000a050170d03908c0c7000040280205c390300070006b01003050a405c0c70000402814025350e40c70000400c0a051c90d00c70000400c0a050457200c7000046501f050090340c70000400c0a051700d00c70000400c0a0241771c0c70000400c0a0511d05c80700003050092088105c0c70000400c4a0500905c0c70000400dc6050090a00c70002501003028090a0007
  | 7, 1, 14 => 0x400c0a0500905cdb70000402814024757300c70000400c0a051cb05c0c70005e60c0400c0a0240c700003028142094005c0c70000400c0a050d81080c7000030500205c230301d70000400c14204170d00c7000040280905c390580070000400c4a1240905c0c7000041600a050170d01670000302814024235d00c70000400dca050280d00c7000043d4980500905c0c70000400c0a1380905c1c70005701003028090b40c7
  | 7, 1, 15 => 0x400c0a1500205c0c70000400c0a051136640c70000400c14025700d40c70000400c1434c350302770000400cf50500905c1c7000570101002809030007000040400a050090b00c70000400c24050020a00c70000400c0a051cf05c0c7000bc0680a0500905c0c700003029415001708c0c70000400c0a051ce05c0c70000400c14024177341d700003028140241708c0c70000400c0a02417070c470000400c1434c0205c0c7
  | 7, 2, 0 => 0x400c21050090b00c7001a001003028090300070000400c0a0500974c0c70000400c14748020a00c70000416014024170d416700025010030280905c0070000400c0a024c703000700014024170d43908c0c700003028490241708c0c70000400c0a0249f0300070000400c0a051d105c0c7000250100a0500205c3970000419c0a050091340c70000400c0a0090b05c0c70000400c14008177400c70000400c14025c90d40c7
  | 7, 2, 1 => 0x400c0a050026d80c70000400c0a050177600c70001a028140242c08c0c70006b00c140081708c0c70000400c14290170d40c7000570100a050090e40c70000439010028140240c700004028140242c75c0c700003028fa0241708c0c70000400c0a05c6c0b40c70002501003029d60241770000400c0a754177500c70000400c1434c280d40c70000400c0a2d8170d00c70006b00c24024170b40c7001830940400c0a050027
  | 7, 2, 2 => 0x400c0a025df0b00c70000400c0a050097780c7000041040a024170b40c70000400c0a050097740c7000250100302814024c770001100cc50500905c0c70000400c0a050097700c70000400c0a05009031db70002501003028140249f70000400c0a050097680c70000416003050020a00c70000400c0a0504b0b00c7000045980a024170580070000400c0a0256c0b40c70000302814024177640c70002515c040400a050097
  | 7, 2, 3 => 0x400c147480205c0c70004301010028140240c7000034e81e0500905c1d70000400c0a008170580070000001003008280b40c6000042b05b0280905c0c7000040400a050091ec0c70000402853050097800c70000400cb6024170d40c70000400c0a05c2f0300070007601003028090b40c70005e010030280205c0c7000256800400c0a050097000045bc400507b05c0c7010030280905c080580080000400c0a050024d40c7
  | 7, 2, 4 => 0x400c1002809030007000030281e05009030277000031a00a050170d00c7000040281405c6c0e40c7000000102e028140240c60005e0940400c0a05c3470000400c0a788170d00c70005700c0a050094280c7000aa0680a050090b00c700003028140257a05c0870000302814024820b00c70000400c1434c170d40c70006b09014024170e40c70000402814024397840c70000400c0a270090b000700003028b60242c08c0c7
  | 7, 2, 5 => 0x400de50500905c0c70004300c0a0241702000700057010030283403000700004028140256c0e40c700025010030281405c2f70000400c0a0502c0d00c70000400c0a0506e1080c7000030500205c3508c0c7000000100a050090cc0c60000400c0a051e405c0c70000400c0a051e305c0c70000400c9c050020a00c7000040400a050090b40c7000032980a0500905c0c70000400c0a025b00300070000400cc502417030007
  | 7, 2, 6 => 0x195028140242c08c0c70005e0940400c0905c3570019407c140241708c0c70005701003028140080c70012600c0a0505005c0c7000760100a050090e40c70000400c14009250a00c70000400c0a050cc0240c70000400c140241779c0c70005700c0a0256e0300070000a078530500905c0c7000030281e050090a00c70000400c0a138091080c70000400c0a024170b41c70000400c0a500177980c70000400c1f05002030277
  | 7, 2, 7 => 0x400c0a051340240c70000400dca0ec140240c70000400cf5050091080c70000400ca5240090b00c70000400c0a050097a80c7000250100302814025b070002501003314140241770000400c1f050020a00c7001e900c0a0500905c0c700004284030280903027700025010030400a050097000031a014024170d40c70000001014008280e40c60006b01003050021340c70000400ca5050020a00c7001e800c0a0500905c0c7
  | 7, 2, 8 => 0x428403028090a00c7000040400a050a70240c700003100140241708c0c70005e0940400c0a6b01770014501003028140240c7000042b00a3440205c0c70000400c0a024160000770000400c0a050177b00c70002515c0400c0a0503470005701003024350300070004300c0a0500927c0870000400c140242c0d40c7001eb01003028140240c700003028143dc0908c0c700003028140259908c0c70000400c14374170d40c7
  | 7, 2, 9 => 0x4028090b02d0e40c70006b00c240500205c0c7000037c0140241708c0c70000402814024170e41c7000030281e0500905c0c70000001010028140d00c60000400c0a3f46e05c0c700057011a1028140240c700003110140081708c0c70000400c4602417030007000040400a050091140c70000400c0a05009031ef70000400c0a3440905c5a7000047b80a0500905c0c70000302814024177b40c70002515c03028140256e7
  | 7, 2, 10 => 0x400dca024280300070005701003028140245a70000400c0a0254f0b40c70000400c14108340d40c70000a024170e4230300070000400c0a050025b00c70000400c0a050df1080c70000400c0a025c90300070000400c0a051f305c0c70000400c1f0500205c0c70000400c0a02570030007000570100302809030b270002515c0400c140243570000400c0a050097c80c70002500c0a024170b42370000400c0a051f105c0c7
  | 7, 2, 11 => 0x400c14360170d40c70000400c140258205c0c700057010030281444c0c7000a90102e028140240c70007601003028140080c700004284030280905c0c7000030281e3e80905c0c70000400c14008280300870000001010050090d40c6001f602814024177d40c70000400c0920417030007000041040a0500205c0c7000aa01003028140240c7000250100305046024177000041600a024170580070000400c0a051f40240c7
  | 7, 2, 12 => 0xaf15c0400c0a0240c70000402814025fc05c16700003028540241708c0c7000250100302814025c97000042b0030286e05c0c7001fb01003028140240c7001fa01003028140240c7000250100302814025707000042b00a3440905c5a70000400c0a051f905c0c70000400c0a0255b0b40c70000001003050280bc0c60000400c1400817031f87000047dc03028140240c70000400c0a290170300070005701003028142fc0c7
  | 7, 2, 13 => 0x680a0500905c0c0201680000400c0a0500916a0470018309403028140242370000400c0a024420b40c70000400c0a0520305c0c70002501003050092041770000400c0a050098082770002501003728140242870000400c0a0500905c6f70000400c0a0260122c2770000400c1402435032007000047fc0a0500905c0c700004028091f4170e40c70002502814024170e4237000047f80a0500905c0c70000400c0a05009031fd7
  | 7, 2, 14 => 0x402a090500905c0c70000400c0a050090301570000400c14820170d40c70000400c0a0500981c0c70000400c0a34c170300070000400c0a0082c0b40c70000302814025b608c0c70000400c0a0500205c1c700004028140254f0e40c7000250100302814290177000042b01f0500205c0c7000570116f028141ec0c7000570100a050091d40c70000400e060500905c0c7000042841a028090b00c700205028140241754c0c7
  | 7, 2, 15 => 0x1100c0a050dd05c0c7000040281f0241705800700003028140253508c0c70000400c0a2400905c5a70005700e0f028140240c700004028140255b0e40c7000030281e0500905c1d700004028141ec178380c7000040285f024170e40c70020d00c0a0500905c0c70000400e0c028140240c70005701003029190240c7000040400a0516d0240c70000400e0b028140240c70000400e0a0500205c0c70000400c0a05009030717
  | 7, 3, 0 => 0x485c0a0500905c0c70000400e160500905c0c700169010030ec140240c7000041040a050098540c70000454003028090b40c70002501003028b60241770000400c0a052140d00c70000400c140241784c0c7002120940400c0a0500970005e00c0a0241708c0c70000400c0a844140240c70000400c0a394140240c70000400c0a050bf5b00c70001100c0a050090b00c70000400c0a050098400c7000030280205c23030007
  | 7, 3, 1 => 0x400c0a3741703000700004028140082c0e40c70021a01003028144741770005701003028144748070000400c0a8640905c0c70005701003128140240c7000e80100302814024177000031a00a024170300070005701003028140e80c70000400c0a0521805c0c70000402814024420e40c700025010030281434c1770000400c0a138170d00c70000400c0a0242d5e00c70000400c14344020a00c7000030280905c23058007
  | 7, 3, 2 => 0x1003050020340c60004f010030500205c0c70000400c141b8170d40c70000400c0a050d705c0c70000400c0a0261e030007000040400a024170b40c70000400c09008280b40c70000400c14026140d40c70000400c0a0242c0300070000400c140261d0d40c70000400cf5050170d00c70000400c0a0521c05c0c70000400c0a0087d05c0c70002500c0a0500205c23700003028140261b08c0c7000040401a028140240c7
  | 7, 3, 3 => 0x2500c68028140241770000400c0a051720240c7000bc15c1a028140240c70000400c0a0507905c0c7000045400a050090e40c70005700c0a0500908c0c70005101010028140240c70000400c0a0500253c0c7000570100302814024db7000040280905c8b0e40c70000400c0a0514e0240c70000400c4e024170d40c70000400c0a024178800c70000419010028140240c70000400d3a0500907427700004028140241787c0c7
  | 7, 3, 4 => 0x400c0a17c0205c0c70002501003028140242c7000044e8530500905c1d70000400d3a050090a01d70012600c0a0512505c0c7000250100302814374177000030281437c8205c0c70000419c0a050090302770006b00c14024174500c70000402814024395e00c70000400c0a050178900c70000400c0a0d02d03027700025010030281488c0970000400c21024170b40c70000488803028140240c70000400c0a050098840c7
  | 7, 3, 5 => 0x1a028140242c0300870000400c0a050091c41d7000048a00a0500905c0c70000400c0a12c170b40c70000402853050090302770000400c0a0a0340b40c70000465003050020a00c70000400c0a10834030007000ac028d10241708c0c70000400c14008170201d70000400c0a0522705c0c70000400c0a0500256c0c70000400c0a050098980c70000400c0a050098940c70000400c0a0513d0302770002515c0400c0a024007
  | 7, 3, 6 => 0x1003050020fc0c6000030281405c6c08c0c7001f6028140242c08c0c70000400e2a050090a00c70000400c0a37d3c05c0c70000400c090b4350302770000400c0a360170300070000400c0a050021080c70000400c0a0513d0a00c70000400c0a052010d02770000400c0a0522905c0c70000001010028090300060000405009008280e40c70000400c4a050095b00c70000400c0a051c20d00c70000419c0a050090a00c7
  | 7, 3, 7 => 0x400d3a0500905c1d700003028140256c08c0c70002501003028141083470000400c09108350300070022d00c68028140240c70000302809208170b40c70000400c0a0502c0bc0c700004028140d0390302770000001003050461140c60000408414024170e40c70000465410028140240c70000400c0a3c54005c0c700004028140262c05c0c70016501003050090d40c7000250122b00c0a0500970000402853050090a00c7
  | 7, 3, 8 => 0x400c0b0280905c0c70000400c0a0081722c0c70000400c14026010d427700041028140241708c0c70000400c140080c07427700000094040400a050096000040400a050090d00c70000400c14025c20d40c70000400c0a0512a05c0c7000048b814008170e40c70000400c14474020a00c70000400dc6050171b00c70000400cf5050091e00c70000400c1437c170d40c70000400c090a02d0d40c70000400c14240020a00c7
  | 7, 3, 9 => 0x400cc5050090b00c70000400c148c80905c0c70000400c14008170323170000400c0a270098c00070000000c140082808c0c60000400cc5050dd05c0c7000040281412c170e40c70000419c0a0500905c0c700004028140a0340e40c70000400c0a505400302770000454003028140080c70000400c0a05c340b40c70005701003050d30d40c70002501003028143601770007600c0a0500908c0c70000400c0a050178bc807
  | 7, 3, 10 => 0x400c142054005c0c70004300c0a050090b00870000400d3a3e80905c1d70000400c0a02442030b27000250100305009108357000030281e050094d40c700004028091d47d05c0c700004050090d4390302770000400c0a124090302770000400c14008280301d70000400c95028090b40c70000400e330500205c0c70000400c0a050025e00c70000400c0a0513d05c0c700003028210500905c0870000400c0a050095d80c7
  | 7, 3, 11 => 0x25010030287c0500970000400c0a0500905c607000040400a0500205c0c70000400c0a050d35c00c70000400cf532c0905c0c70000400c0905c2d0d40c70000400c0a05009030f870000400c0a3e8090302770000a05009208170e40c70000400e35028140240c70000400c0a050091085a7000040289c024170e40070000400c0a052300d00c70000400c0a0523405c0c70000400c0a505400a00c700004028530500905c0c7
  | 7, 3, 12 => 0xa100c0a3f40905c0c700004028148d8170e40c7000040281405c340e40c70000400c0a0512e05c0c700003028090b02d08c0c70000400c0a050bf1080c70006b00c24050091340c7000a901003028090b40c70000400c0a051131080c700003028140241708c1c7000040400a050098040c70006b010670500205c0c70000400c14024280bc0c700004050090a0350e40c70000400c0a124090a00c70006b0100305002030277
  | 7, 3, 13 => 0x40400a050090cc0c7000040413a028140240c70000400c0a0242c8e40c70018301003028140d00c700057011ee028140240c7000042540a050090e40c70000400c14008170301d70000400c14026300d40c7000af01003028091080c70000400c0a024178e00c70006b01003050020a00c70000400c210500205c0c70000400c0a050095d00c700004028533e80905c0c70000400c0a3e8090a00c70000400c0a050098dc0c7
  | 7, 3, 14 => 0x40500905c350e40c70000400c0a0263e0b40c70005700c0a0523d0240c7000045bc0a0507b1080c70000429490024170e40c70000402814024751080c70005700c0a078140240c70000400c0a050091c48070000400c0a4747d05c807000048f00a050178ec0c7000038e80a0500905c0c70000400c0a1b8170300070000400c14118090b00c70000400c0a050ed0d00c70000400c0a026140300070000400c14008550a00c7
  | 7, 3, 15 => 0x41600a050090b01670000400c14024ed0d40c700025010030281402614700003028091f41708c0c70018301003050090d40c70000400cf5024170300070000a050090b03908c0c7000a90100a050090e40c70000400c14008350302770000400c0a0242d030737000570100307c140080c70024001003028140240c70000400c0a0ec090b40c7000fe00c0a3f4090302770000400c0a050098fc0c7000581a00a0500905c167
  | 7, 4, 0 => 0x46501f0500903027700025010030284e0241770000400c0a050094040c700003028142080205c0c7000fe00c0a3f4090a00c700057010a100c0a0240c70000400c0a2700205c007000049100a0500905c0c7000040680a050090b00c70006b010030500205c0c70002590c0400c0a0241770000400c14024810b00c70024201003028140240c70002501003028141b81770000400c0a0524105c0c70000400c0a050096280c7
  | 7, 4, 1 => 0x46501f0513d05c0c7000040280905e490e400700003028149201708c0c70005701003050020a00c70000400c0a050091341c70016a04403028140240c700025010035300a0241770005100c0a0514e1400c70007600c0a090140240c70000400c0a91c0905c0c700003028140254f08c0c70000400c14008280d40c70000400c0a050a40b00c70001100c0a050097080c70000400e460500905c0c70000400c0a025a4032457
  | 7, 4, 2 => 0x30285f0241708c0c7000046501f050090a00c70000400c0a0524d05c0c700057011ff028140240c70000400c0a0511d1088070000400c14008280308070000001003050021340c600025010033d4140241770000400c4a050091080c70000400c14008179300c70000400c14025900d40c7000048b8140241792c0c70000400c0a0503a1080c7010030281402417030fb800003028149281708c0c70000419c0a050094100c7
  | 7, 4, 3 => 0x25401003028140240c70000400c0a37c170300070000402814024390307370000494c1f0500905c0c70000400c0a050099480c70000400c14024359440c70000400c14024020340c7000040283b050090e40c70000400c95028140080c7000045bc10028140240c70000400c40050090302770000400c0a9414005c0c70000493c0a0500905c0c700003028140255b08c0c70000400e4e0500905c0c70005701003028140246f7
  | 7, 4, 4 => 0x3028240500905c1c70001100c0a024170b40c70002501003028090b42770000400c0a9600905c0c70000400c0a050d30b00c70000400ca52400205c0c70000400c0a050090302970001201003028140240c70000400c0a026010002770000400e570500905c0c70000302814024179580870000400c0a025c2030007000040400a050090301670000400c170d0350300070000400e550280905c0070000400c4405002030277
  | 7, 4, 5 => 0x400c21050090d80c7000250100302809108007000510100a0507505c0c700004028090e40c0002770000400c14008170325c700003028140082c08c0c7000a901003028140080c700004028140241796c0c70000400c44050020a00c70000364c0a0500905c0870000400c0a050099680c70000400c0a0525905c0c70000400c14008170d40c7000bc0680a050091080c70000400c40050090a00c700003028140244208c0c7
  | 7, 4, 6 => 0x5e0940400c0a0242c70000400c0a424140240c70000400c0a051fc05c807000030280905c8b08c0c7000040280205c2d0e40c70000400c0a050099780c70000400c0a0500d0d00c7000250100302814025c27000046501f0500905c0c70000400c0a05c34030b270002501003050170d035700025010030281437c1770000400c670500205c0c70002501003028090a02d70000400c0a024179740c70000400c0a0516d1840c7
  | 7, 4, 7 => 0x400c14988170d40c70000400c0a150090302770000400c143f4020a00c700004028d1024179840c70000302814024235e00c700004028149807b05c0c70005100c0a05050030277000bc5401a028140240c7000031a00a050090b00c70000400c0a050340300770007601003050020a00c70000400c14024020fc0c70015000c0a0500908c0c700004028090a0390300070000400c0a050170d05a70000400e5f028140240c7
  | 7, 4, 8 => 0x400c0a0ec140080c70000400c14024174140c70000400c0905c35030b27000040400a050091840c700057010030281435c0c70000400c440500205c0c70005701010028090b40c70000400c4a050093840c70004300cf50500905c0870001102814024170e40c7000250100a050090e42770000400c400500905c0c70000302814208170308070000400c14118091140c70000400c0a050dd0b00c700263010030500205c0c7
  | 7, 4, 9 => 0x400c14024170d45a70026600c0a0500905c0c700025010030280905c2d70000400c0a024c70b40c70000400c0a150090a00c70000400c0a0249f0b40c700265010030280905c0070000a050092087505c0c70000400c0a050093500c7000af01003028170d00c70000400df00500905c0c70005100c0a050500a00c70000400c0a050020307370000400c0a050099900c70000400c140240d0d40c70000400c0a02630030007
  | 7, 4, 10 => 0x4028141d4170d00c70000400c0a0503f0d00c70000400c1444c170d40c70000400c0a050179a00c700004028140093e05c0c70000400c1434c420d40c70000400d3a050094d41d70000416c0a050090b00c7001a001003028090b40c70000400ca52411305c0c70000400c1402435030077000250100a050090a039700010028140241708c0c70000302814024234300c700003050090082808c0c70000499c14024170d40c7
  | 7, 4, 11 => 0x5e010030280903027700183010030280903000700003028140d0230302770000400e6c0280905c0c70002501003028140263070000400c0a0080c0002770000400e6b028140240c700003084140241708c0c70000400cc5050097080c70000400c0a050099a80c70000400c0a05034031ba70000400c0a0500905e69700076010030500205c0c7000040280905c390300070000400c142fc170d40c70000400c0a0513d6d80c7
  | 7, 4, 12 => 0x5100c0a0505005c0c70000400c0a050d80b00c70000400c0a67c0905c5a70000400c0a052740d00c70000400c0a050090327370027200c0a050179c40c70000400c0a050179c00c70000400e6f0500905c0c70000400c0a9b80905c0c70026d010030500205c0c70004300c0a050df05c0870000400c0a02416000277000042b003050020a00c70000309014024170201d7000af01003024170d40c70000400c0a024ed030007
  | 7, 4, 13 => 0x400e760500905c0c700003028144748205c807000250100a0500905c3970000400e750500205c0c70000402814024c70e40c7000045bc141ec170d40c700004050091d4170d40c70005e01003028090a00c70000400c140243f0d40c700004028140249f0e40c7000030281412c1708c0c700003028140a03408c0c70000400c0a008280300070000400c0a0510d0240c70000402853050094d40c70000400c0a05c2f0b40c7
  | 7, 4, 14 => 0x400cc5024170b40c70000400c4a050170d00c70004102814024170300870000400c10028090b40c7000250100302814024ed70000400dc6050280d00c700057010034e8140241d7001830940400c0a05009700003050090d4230302770001100c0a0500205c0c7000250100302814008277001a00100a050090e40c70000400c0a0f8140240c70000400c1402435031ba70000400c0a024280580070000400d170500905c0c7
  | 7, 4, 15 => 0x400c0a440140240c70000400d3a0500905c1c70000400e7c0500905c0c70000400c0a0527b05c0c7000030281e050091080c70000400c0a0527a05c0c70005701067028140240c700003050090a03508c0c70000400c0a9e40905c0c70002501003028140082870004300c0a024170b40870005701003028340b40c70000400e780500905c0c7000030289c0241708c0070000302a770500905c0870000400c0a025b00b40c7
  | 7, 5, 0 => 0x42b00a344090302770000400c0a02417058007000570100a14c140240c70027f0100a050090e40c70000400c1f050021080c7000bc0680a050170d00c70000400c14024179f80c70000400c140e8170d40c70005e010030280905c0c7000030281405c3408c0c7000040281405c2f0e40c70000400c0a008170300070000400c0a0527d05c0c70005701003028144f40c7000fe01010028140240c70005700c0a0256e0b40c7
  | 7, 5, 1 => 0x431414024170e40c70000428403028091080c7000040400a050090e40c70028301003028140d00c70005701003028140246070000400c0a67da40d00c70005701010028140080c70000400c0a0528205c0c700057010030242d0d40c70002501003028170d0007000680281402417030167002810125502814024177000040281402417a000c7000032540a0500908c0c70000400c145c0340d40c70000400c14474170d4807
  | 7, 5, 2 => 0x400c0a0247d4080c70000400c0a0506c0302770000400c0a0500231c0c70000400c46024170b40c70000400c0a0500227c0c70001100c0a0500905c5a70000400c0a0242c0314a70000400c0a3e8094d40c70000400c0a0528605c0c70000400c1434c17a140c70006b19c240500905c0c7000042b00a344090a00c700003294900241708c0c70006b00c24050090302770028401003028140240c70000402814025b00e40c7
  | 7, 5, 3 => 0xa900c0a0500908c0c70000400c0a05c34a240c700057028140256e0e40c7001a001003028140080c700004028141ec170307a70000400c0a05017a200c7000bc06814024170d40c70004302814024170e4087000570100a050340e40c7000030500905c3508c0c70000400c4a0508705c0c70001a028143f4090b00c70000400c14024021340c70000400c0a0516d4180c70002501003028140081770000400c0aa1c0905c0c7
  | 7, 5, 4 => 0x142010034e8140241770000400d9f025a40d40c70000400c0a025700b40c7000041040a050090302770000400c0a02417a2c0c70005701003028140240c70000400c0a050281b00c70002501003024170d40070028a0680a0500905c0c70004300c0a050093b40870000400c0a0506e0b00c70000400c1f0513d05c0c7000040400a0500908c0c70006b00c24050090a00c70005701003050020301d70000400d120500905c0c7
  | 7, 5, 5 => 0x400c0a0528d05c0c70000400c14008170301c70000400c0a02417168007000040400a050091400c70000400c140251605c0c70000a024170b43908c0c70000400c0a05009a300c70000400c142d40905c0c7000042855000c0a0240c70000400c0a2d96d0240c70000400c0a138090b00c70000400c14025d30d40c70000400c0a025c90b40c70000400c0a0240d0300070028301003050090d40c70005701003029415000c7
  | 7, 5, 6 => 0x400c0a2fc170300070000430c10028140240c70000400c0a44c17030007000041040a050090a00c700004a400a0500905c0c70000400c690500905c0c70000446c0a0500905c0c70000400c09204170b40c70000400c0a05009a3c0c70005701014024350e40c70005701003028490240c70000400c0aa380905c0c70000400d9f050020a00c7000041600a024170b41670000400c0a0240c0000770000400dca024280b40c7
  | 7, 5, 7 => 0x30283b0500908c0c70006b15c0400c140080c7000aa01010028140240c70005701003028fa0240c700025010030280905cb270011c01003028140240c70000400c0aa480905c0070000307814024170301d70000400c14025dc0d40c700025011a600c0a0241770000405046024170e40c7000040400a050095000c70000400c0a290170b40c70000400c0a0504d0d00c70000400c0aa440905c0c70000400cf5050090b00c7
  | 7, 5, 8 => 0x400c0a0503705c0c70000400c0a050090702770000400c0a050026c00c70000400c0a050171b00c70000400cc50500205c0c7000250100302814024077000047d80a050090b00c70000400c0a0529405c0c70000400c10028140080c70006b00c240500905c0c7000030281402423030737000046501f050096d80c70000400c0a051550b00c70005701244028140240c70002501003028140240d70000400c0a05009a4c0c7
  | 7, 5, 9 => 0x4a600a0500905c0c70004300c0a0500205c0870002501003028142fc1770000400c0a051710d00c7000045bc0a1ec170300070000400c14118020a00c70000400c0a02417a5c0c700004028091d4170300070000400c0a0243f03000700025010030281444c1770000400c0a052960d00c70000402814025c90e40c7000045bc0a05017a540c70000402814025700e40c70000419c0a0500905c1c70000400c0a02417030f67
  | 7, 5, 10 => 0x57010030289d0240c7000030280908c0c000277000041040a0500905c0c70000400c0a050090a01c70000400c0a34c170b40c70000400c1e0500905c1d70000400e990500905c0c70000405009204170e40c70005700c0a050025b80c70000400c0a138d805c0c7000256b80400c0a0500970000400c1405c2f1b00c70000400c0a0240c001ba70000472814024280e40c700000010670500205c0c60000400c140244d0d40c7
  | 7, 5, 11 => 0x400c0a0529c05c0c70000001003050020a00c60000400c0a320170300070000402814290170e40c70000400c0a124095b00c700142010030500205c0c70007601003028140240c70000400c140b0340d40c70006b00c1e0500905c0c7000af0940400c0a0241770000400c0a050df0b00c70000400c0a050dd7080c7000250100302a9b0500970000400d1e028140240c700004a6814024170e40c70000400c0a050091c4007
  | 7, 5, 12 => 0x5100c0a1505005c0c700004028980500905c0c7000110281f0500905c0c7000040400a05009030717000250116f028141ec1770000400c14025710d40c70005701003050020d40c7000250100a050091d417700003028fd02417a7c0c70002501003028140243f700004a780a0500905c0c700003028090a02303000700004a740a0507b05c0c7000fe15c03028fd0240c7000030280205c2d08c0c70000400c145b4450d40c7
  | 7, 5, 13 => 0x570119407c140240c7000040400a090140240c70000400c4a024170300070000400c0a051c40240c7000031a00a024170b40c700004060030280905c0c70000400c141180205c0c70000400c0a0e81703000700004028b6024170e40c70000400c0a0247d0302770002500c0a0500908c2770000400c0a052a10240c700004a800a0500905c0c7000040400a050850240c7000250100302814025ba7000030281e050170d00c7
  | 7, 5, 14 => 0x41580a0505505c0c70000400c0a050025c00c7000aa01003028140d00c70000400ea60500905c0c70000400c0a0247d0a00c70002500c0a050090a02370000400c0aa940905c0c70000400c0a0242c0b40c7000040281434c170e40c70000400c0a374170b40c70000400c0a0500905c1c70000400c0aa90140240c7000040281402417a8c0c70000400cc50500905c5a70000400c0a474170008070000402814a880905c0c7
  | 7, 5, 15 => 0x400c142040205c0c70000400c0a17c090302770000400c0a73c17030007000bc0680a02417030007000041600a0500205c1670000400dca050020a00c70002501003028140e8177000040180a050090a00c7000030280905c230300070005701003100140240c70000a0500205c3908c0c70000428403028170d00c70000307814024170d40c70000400c0a050027240c70000400c14008280300070000400ea70500205c0c7
  | 7, 6, 0 => 0x30281414017030ea70000400c0a17c090a00c7000045bc0a0507b6c00c7000aa01003050090d40c7000570400a0500908c0c70006802814024170e40c70028301003028090300070000416010028140240c70002515c0400c0a0242d70005e094040280905c3970006b010030500205c1c70000400d3a050091081d70000400c0a052a80240c70000400c095c0350300070002501003128140241770005701003110140080c7
  | 7, 6, 1 => 0x40281453c340e40c70000001010028090b40c60002500c0a0500905c237000570100a024390300070000302814024c708c0c70000400c14008175440c700004028140242c0e40c700003028140249f08c0c70000400c0a0500905ea970012700c0a0500905c0870000402814374170e40c70000419c0a050091080c70000400c0a534140d00c70005e60c25010030280970000428403024170d40c70000400c0a108340b40c7
  | 7, 6, 2 => 0x25010030299f025a470000400d63028140240c7000040180a0500905c0c70000402853050091080c70000400c0a050340307170000302814024824080c70000402814026ac0e40c70000400c0a2d80205c0c70000400c0a360170b40c70002501003050095c0357001a000c0a0500908c0c70000302814026ab5e00c70000400c0a05017aa80c7000030841402417030087000252f01a028140241770000400c0a0513d1080c7
  | 7, 6, 3 => 0x2af01010028140240c70000400c0a051020d00c70000400c0a05009ab80c7000040680a050090340c70005701003028540240c70000400d4d050090d40c70000400c0a0524a05c0c70000400c091082d0d40c70005115c03028141400c7000030281412c170300870000400c0a0248b0302770000400c0a0524805c0c7000040400a270140240c7000030281402417ab40c7002830940400c0a0500970000400c0a0500953c0c7
  | 7, 6, 4 => 0x400c14024350307170000400c0a0242822c0c70000400c0a0244d03000700127010030500205c0c7000030281405c2f08c0c70000402814108340e40c70000400c0a05002ac80c70000400cd305c35030007000040680a050090300770000400c210500905c0870009401003028140240c7000040500953c350e40c7000041600a050090580770002515c04028140243970000400c1400817ac40c70000400eb00500905c0c7
  | 7, 6, 5 => 0x40400a05009030277000031a00a0500205c0c70000400c0a505401080c70000400c0a0b0340300070005e0940400c0a0081770000400c0a052b405c0c70000402814360170e40c7000045980a050090b00c7000040400a07c140240c70000400c400507b05c0c70000400c14008420301d7000032980a0241703000700004040a5028140240c7000030281402423032b370000400c0a050171940c7000041600a050bf05c167
  | 7, 6, 6 => 0x5701003028020300070000405009108350e40c70000400c0a124091080c70000400c0aadc140240c70002501003050d305c3570000400c0a050020b00c70000400c0a0514e0d00c70000302814025b008c0c70000400c0a02417ad80c700000010030503a0a00c60000400c0a5b44503000700003314140241708c0c7002b500c0a0500905c0c70000400c1420417030807000030400a0500908c0c70000400c14025020d40c7
  | 7, 6, 7 => 0x400c090b035030007002ba00c0a0505005c0c7000570100a05009a000c70000400cf5050df05c0c70000400c0a0510005c8070000402814026b90e40c70005701003028090580070000400c2105009030277000040400a050090a00c700004ae003028140240c70000400c0a03c140240c700004050091d48105c0c70005e15c0400c0a0240c70002501003028140244d70005700c0a0503408c0c70000400c0a02571030007
  | 7, 6, 8 => 0x400c0a1b8170b40c70000400c0a0504b0302770000400c14538090d40c70000400c0a026140b40c70000400c3b0500205c0c70000400c21050090a00c700004028141d54005c0c70000400c0a052bd05c0c70002501003028145b44570000400c0a024171c40070000400c0a05009032bc70000454003028140240c70006b01003050021080c700004aec1f0500905c0c70002501003028140b03470000400c0a3e8091080c7
  | 7, 6, 9 => 0x40400a050090300870000400c0a1507b05c0c7000bc01003050020a00c7000040400a050095d00c7000a1044030280905c0c7000a900c0a050090300870000400c0a05009031307000030281e0241703000700004af803028140240c70000400cf1050020a00c70000419c140240205c0c70005700c140243508c0c70002501003028140257170002515c0400c0a050027000044bc03028140240c70000414c14024170301d7
  | 7, 6, 10 => 0x400c0a050dd05c5a70000400c144748105c8070000400c0a270090002770000400c1489c170d40c7000041604a0500905c167000040400a0500905c0c70000400c1f008170300070000400c14024020a00c70000400c14026250d40c70000400c0a0504b0a00c70000400c0a0242c030b270002501003050090b03570000001010028140080c60000400dca0503a0a00c700003050460241708c0c70000400c0a052bf05c0c7
  | 7, 6, 11 => 0x302814025c908c0c70002500c0a078140241770000309014024170301c7000fe00c0a3f4091080c700003028140257008c0c7010030680a05009030718000aa01003028090300070000402814026c20e40c70000400c0a052c105c0c7000031a00a050bf05c0c70000400c0a050090b05a70000400d3a050170d01d700c1a028140240c02027800004b0003028140240c70000400cf5024170b40c7000030281402482030277
  | 7, 6, 12 => 0x58028140241708c16700003728140242808c0c700004028141b8170e40c70000302814024820a00c70000419c0a050170d00c70000402814026140e40c70000400c0a0509605c0c70000400c0a050340302770000400c0a270090a00070000400c0a050bf0b00c700057010ac028d10240c70000400c14008420d40c70006b010530500905c0c70000400c210500905c0c700057010031a4140240c70000400c0a051130b00c7
  | 7, 6, 13 => 0x400c0a0504b05c0c70000402853050170d00c70000400c0a050280d00c70000400c14024813180c700003028142901708c0c70006b15c03090140240c7000046501f050091080c7000af01003028090b00c7000040284e024170e40c7000250100307c1400817700003050092041708c0c70000407c1402417b140c70000400e2e0500205c0c70018901003028140247170000400c0205c28030007000030281402417b12c37
  | 7, 6, 14 => 0x400c0a05009b200c70000400c0a025c20b40c70000400c14024350302770000400c170d02d0d40c7000043d414024170e40c7000045bc0a0507b0b00c70000402814024750b00c70000400c0a05009b1c0c70000400c0a37c170b40c70000400c240500905c1c700025010a100c0a0241770000400ca5240090302770000400c0a05009b180c70000400c0a051320240c7000252a80400c0a0500970005701003028141b00c7
  | 7, 6, 15 => 0x400ca5240090a00c70000400c0a0240c1c40070000400cf5050093b40c700003028b60241708c0c70005701041028140240c70000400c144f4170d40c70000400c40050091080c7000040400a050d10240c700025010030500205c2870000400c14026cc05c0c70000400c0a026010b42770000400c0a052cb05c0c7002ca01003028140240c7002c901003028140240c70000419c14024170d40c7000040280953c39030007
  | 7, 7, 0 => 0x3028140256e5d00c70000400ed00500205c0c700004028090b439030277000030281434c1708c0c70000400c0a052cf05c0c70000400c0ab394005c0c70000302814b340905c0c70000414c14024170d40c70000400c14024280d40c70000400c0a050345d00c70000402814025590e40c70000400c0a0507705c0c7000aa0680a0500905c0c70000400d41050020a00c700003028140248205c0c70000400c44050021080c7
  | 7, 7, 1 => 0x400c95028140240c70000402809108390300070000400d3a050090747370000400c0a024080002770000400c145b4461140c7000031a04a0500905c0c70012601003050020a00c70000400c0a0523605c0c7000250100a0500953c3970000400c1434d700d40c70000400c0a050170d00c70000400c0a0250203000700025010030294d050097000fe044030280905c0c7000040400a050090302970002501003028091082d7
  | 7, 7, 2 => 0x400c1402417b465c70000400c0a0242c71c0c70000400c0a0511d0b08070000400c140081731c0c70000402814025c20e40c70000400c4a050090b00c700004050170d0350e40c70000400c0a124170d00c7000250100382c0a050097000250100302814024717000040281437c170e40c7000570101800c0a0240c700004028090a02d0e40c70000400c0a050094d80c70000400c0a0503a0b00c70000400c0a050028500c7
  | 7, 7, 3 => 0x400ed60500905c0c70000400c14024170d40c70000400c0a3e8170d00c70002501003028140250270000400c0a0500905ed570000400c1452c020a00c70000400c0a050df3b40c70005e094030280905c2370000400c0a052d40240c700004028140254fb4c0c70005701003028140241c70000400c0a1380205c0c70000402814026010e42770000400c14024355d00c70000400c0a050a305c0c70000400ed20500205c0c7
  | 7, 7, 4 => 0xbc0680a050090b00c70005700c0a0242303000700003028140242c08c0c7000250100a05009108397000a901003028140240c70000465010028140240c70000400cf50500205c0c7002d700c0a0500905c0c70000400c0a5380903000700003028143741708c0c700003028140088305c0c70000400c0a150091080c7000040680a0502c0d00c70005100c0a050501080c70000400c0a026300b40c70000400d41500170d40c7
  | 7, 7, 5 => 0x400cfa024170d40c70000400e4e050170d00c70006b00c240500905c1c70026d01003b68140241770000400c0a0508705c0c7000041581f0500205c0c70002501003028090b0007000040280905c2d0e40c70000400c0a051ac05c0c70000400cc1028140240c70000400c0a02417338007000040680a050095c40c70000428403028fc05c0c70000400ed90500905c0c70000400c49024170d40c70000400ed8028140240c7
  | 7, 7, 6 => 0x402809b74170e40c70000407c1402417030c070002501003028145380970000400c0a024ed0b40c70002501003050020a00c70000400c0a052520d00c7000030281402417b700c700004028142fc170301670000400c0a2d82c0d00c7000042b003028f70240c7002db00c0a0500905c0c70018301003028090b40c700004068140242c0d40c70000400c0a024179240070000400c0a0082d0302770000400c140243a0a00c7
  | 7, 7, 7 => 0x5e01003028091080c70001100c0a050090302770000400c0a0ec140240c700003028141083408c0c7000fe00c0a3f4170d00c70000400c0a008420300070000402814026300e40c70000400c140080c0747370001100c0a0254005c0c70000400c0a050098f80c7000040400a0511d0240c70005701003028091f40c70002515c0302814024237001a000c0a050095d00c7000040400a050900240c70000400c1f0500905c1c7
  | 7, 7, 8 => 0x400cb60242c0d40c700004028140253e05c0c7000040400a050090301d700003b840a0500905c0c700003028143601708c0c70015e01003028850240c7000030281e050a405c0c70000400c0a050028042770000400c0a05009b800c7000000400a0500908c0c60000400c0a024420580070000400c0a05009032df70000400c0a050027080c7000030280905c23b780c7000042b01f2400905c0c70000400c0a008280b40c7
  | 7, 7, 9 => 0x402814008390302770000400c0a052e605c0c700057010030285f0240c70000400c0a052e50302770000400ee40500905c0c70002501003028148a41770000302814026e308c0c70000406010028140240c7000046540a0502c0d00c70101a0280905c0c058008000046501f050170d00c7000001d80400c140080c60001100c0a050090a00c7002e201003028140240c7000040681f0500205c0c70000400d3a02417074007
  | 7, 7, 10 => 0x40400a050090080c70000400c0a050f70d00c70100306814008170301d80000400c9002417ba00c70000400c0a051990d00c70000402814024ed0e40c70000419c0a02417030007002af01003028141840c70000400c0a0240c00027700003050091083508c0c7001830100a050090e40c7000aa0101a028140240c7000fe00cfd024170d40c70002501003028140084270000400c1434c2c0d40c70000400c1400817b9c0c7
  | 7, 7, 11 => 0x4654140242c0d40c70000402814024a80e40c70000400eec0500905c0c70000402853024170300070000400c0a024280300070000402814008280e40c70000400c14026eb0302770005e010030280905c0070000400c0a008170b40c70000400c0a05009ba80c70000400c40050170d00c7000030281402417ba40c70014301003028140240c700003028140d0235e00c70000400c0a4f4170300070012700c240500905c0c7
  | 7, 7, 12 => 0xaa01003028b60240c70000412814024170301670001100c0a0500905c0c70002501003028140242770000400c0a050093800c70002501003028170d02d700003bc80a0500905c0c70000400c0a05009bc40c70000302af00500905c0c70000400c0a05009bbc0c70000400ca5240096640c700000010030500205c1c60006b01010028140240c70000400c14bb80205c0c70000400c0a05009bb40c7000575ec03028140240c7
  | 7, 7, 13 => 0x4028170d039030007002f8010030500205c0c70007601006028140240c70000000c1e0500905c1d60000302814026f708c0c700003050090d4235e00c70002501003028144f41770000400c14bd8170d40c7000042b00a344091080c70000400c0a050028c00c70000302814bd417bd00c70000400c143dc090d40c70000400c0a05009bcc0c70000400c14025990d40c70002501067028140241770000400c0a050097085a7
  | 7, 7, 14 => 0x400c0a050421b00c70000402814008170e40c7000041040a17c0905c0c700057010030ec140080c70000400c0a052e505c0c70000400c0a050d81340c70006b00c24050091080c70000400c0205c0c0740070005701003028091c40070000400c0a050096700c7000250100a14c140241770002501003028140242870000400c0a025740300070000402814024b00e40c700057010030280922c0c70000400c06028140240c7
  | 7, 7, 15 => 0x40400a050090d40c7000250100a050170d039700004024170d43903000700003028141b81708c0c70000400c0a0242d03007700003028140261408c0c70000400c0a024170b45a70000400c0a050023b40c70000400c0a150170d00c70000400c0a0502f0302770018301003028140080c70005700c0a238140240c70000400c14024814080c7000030281e050090b00c70000400c0a0240d0b40c70002501003024170b4357
  | 7, 8, 0 => 0x400c0a05009bf40c7001830940400c0a0503470000400c0a0500905efc700025010030500205c1d70000400c0a2fc170b40c7000030284e0241708c0c70000400c0a44c170b40c70000400c0a05009bec0c70005701010028140240c70002501003028140257470000400c1f050020b00c7000041040a050091080c7002fa01003028140241770000400c14026eb05c0c70000400ef9028140240c70000400c0a050096880c7
  | 7, 8, 1 => 0x400c0a05017c040c70000428403028090b00c70000400c0a0500905d487000040680a0242c0300070000400c0a050a005c0c70002501003029415001770006b01003008170300070002501003028140241770000400c0ac000905c0c70000400cc5050090302770000400c0a05009bfc0c7000040400a05009030807002fe00c0a0500905c0c70000400c0a050093a40c70000400c0a050280bc0c70001a0281402417030ce7
  | 7, 8, 2 => 0x400cc5050090a00c7002400940400c0a05009700043010030281402471700004028140240d0e40c7000040280905c39030b270002501014024170d4397000250100302849024177000030281402423c0c0c70005701003028142580c700004c080a0500905c0c70004300c0a050090202770000400c54024170d40c7000033d4140241708c0c70005701003084140240c70005100c14140170d40c70000400c0a051b60d00c7
  | 7, 8, 3 => 0x4300c0a050090a00870000400c0a050091081c700057010030281412c0c70000400c0a0242d031ba7000045980a0500905c1670000400c0a6e4170b40c70000402814024390300770000402814024170e45a70000400c0a05009c100c70005e01003028170d00c7001830940400c14024357000045bc0a1ec170b40c700004028091d4170b40c70000400c0a0243f0b40c70000400c0a0503c0240c70000400c0a051350d00c7
  | 7, 8, 4 => 0x30801003028140240c70000400c0a027070300070000400c0a050170bc0c700004028142fc170e40c70000400f060500205c0c70000411c0a0500905c0c70000400c14025b60d40c7000040281444c170e40c700003028090b423030277000250101a028140242c70000400c14400020a00c70000400f050500205c0c7000251ac0400c140081770000404044028140240c70002501003028fa0241770000400c0a05c34058007
  | 7, 8, 5 => 0x3050170d03508c0c7000030281437c1708c0c70000400c0205c350300070000400c141180903027700003028090a02d08c0c700057010030289c024007000af0100a024170e40c7000048b403028140240c70026501058028140241770000400c210503705c0c70000400c14025350d40c70000302809108230300070000400f0a028140240c70027f01003028140240c70000400c0a0511d05cea70000400c1402417c240c7
  | 7, 8, 6 => 0x2501003028b60242c70000400c0a0e8170b40c7000040400a050fd0240c70030f01003028140240c70000400c0905c35c380c70000400c0a138091340c70000400cc50500905c0c70000400c0905c350580070000402b0d024170e40c70000400c10028140240c700003028140260108c2770000400c0a0530c05c0c70000400c0a0500905f0b70005e01003024170d40c70005700c0a050092080c70000302814025c208c0c7
  | 7, 8, 7 => 0x400c14008171b00c7000040281402439031ba70004300c0a0500905c0870004301003050020a00c70000400c0a2db100240c7000046540a0242c0300070000400c0a474170b48070005701003028140d00c70004f0680a0500905c0c70000400c14118090a00c7000046501f024170300070000400c4a024170b40c700004104210500905c0c70000400c141ec020a00c700004028140243f0e40c7000030281437c5005c0c7
  | 7, 8, 8 => 0x25010030500205c3570000400e87024170d40c70000400c0a050fc05c0c7000041600a050090582770000400c0a025990300070000400d3a050a405c1d70031301003028140240c70000000c210500905c0860000400c0a0247d1080c70002500c0a0500910823700004c481f0500905c0c7000253f803028fd0241770000a050090e4230302770000400c1402417c440c70005e01003029ac05c0c70000400e770500905c1d7
  | 7, 8, 9 => 0x30280905c2d08c0c70000400c0a0500205c5a70000400c1400b150a00c70000400c40024170300070000400cc90500905c0c7000042b00a344170d00c7000041040a0504b05c0c7000030280908d7803000701003028140240c02007800057010030281428c0c70000400c14008280b40c70000400c0a050020340c70000400c14024810302770000400c0a05017c500c70000400c0a00817030b2700004060100280905c0c7
  | 7, 8, 10 => 0x400dbc0500905c1d70000400c095c02d0d40c70002501195028140242c7000041600a050090a01670005701003050090d40c7000250119407c140241770000400c0a02417c5c0070000400c44008170300070007601003050090080c70000400f16028140240c70000a050090a03908c0c7000bc0680a024170b40c70000400c0a050020300770000400c0a050a40302770005701003294900240c70101a07c140240205c0c8
  | 7, 8, 11 => 0x402814474170e48070002501003028143dc0970000412814024170e40c70000402853050a405c0c70000400c0a050a40a00c70000407c1400817030167000033d4240500905c0c70000400c141180905c0c70002501003028140259970000400c0a17c091080c70028301003028090b40c7000042b010028140240c70000400f180500905c0c700004028140e8170e40c70006b00c24050170d00c70000400c14024810a00c7
  | 7, 8, 12 => 0x400c0ac740905c0c7000aa00c1a028140240c70000400c0a024171e80070000400c0a0516c0d00c700004028140245d0e40c7000570100a0242d0e40c70000400c0a0500905f1c7000250100310014024177000042b0d1024170d40c7000af010030280205c0c70002500c0a0500908d78700004c6c0a0507b05c0c70000400c0a0531a05c0c70000400c0a05017c640c700003028140263008c0c70006b00c95090140240c7
  | 7, 8, 13 => 0x3200680a0500905c0c70000400c0a05002031ba70000a0500905c3908c0c70007601003028140d00c700004028141d40205c0c70000400c0a050020fc0c70000400c0a050097240c70000400c0a05009c7c0c70000400c140240205c1c70000400c0a050095c00c70000400c0a050d3030277000041040a050170d00c70002501003110140081770000400c440500231c0c70000400c0a05009c780c7000af010030280905c167
  | 7, 8, 14 => 0x30281414017c980c70000400f250500905c0c7003240100302814c8c1770005100c0a140170300070000302814008230302770000400c140248105c0c700004050095c0350e40c7000045680a050095d00c70000302b2202417c840c70000400c0a050461140c70000302814a84092080c7000041600a0500905c1670000400c1405c6c0d40c7000033d41e0500905c0c7010030680a008170300080000400c14a50170d40c7
  | 7, 8, 15 => 0x400c0a0248b1080c70000410414024170d40c70000400cd305c2d0d40c70000400c144000205c1d7000045680a0500905c0c7000041600a1240905c167002830100a050090e40c70000400d1702417030007000040299f025a40e40c70000400c0a050a405c0c70000400c140256c0d40c7000250100a024170e40070000302814024ed08c0c70000400c0a050d30a00c70000400e9a0500905c0c70018300c0a0500908c0c7
  | 7, 9, 0 => 0x400c0a025b60300070000400c0a050ab0240c70000400c0a050090706670000400c1402417ca80c70000400c0a050170d01c70026d0940400c140081770007601003050090d40c7000040281402417ca40c7000031a00a0500903027700003028140082808c0c70000400d3a050090b01d7000042b00aca00905c0c70005e0940400c0a0242770000400c1402417c9c0c70000400c0a0244d0b40c7001830940400c0a024007
  | 7, 9, 1 => 0x4028091ec170580070005e0940400c0a024287000030901402417b9c0c70000400c40050096c00c70000400c4a0500205c0c70000001006028140240c600004cb4030500205c0c70000400c40050091300c70002501003028540241770000419c0a050090b00c70000400c0acb00905c0070021201003028140240c70000400c0a0b0340b40c70002514403028141401770000400f2b0500205c0c70000400c0a050dd030277
  | 7, 9, 2 => 0x400c0a050dd0a00c70033000c0a0505005c0c70000400c0a025710b40c700003028170d0230300070005701003028020b40c7000040281402417cbc1670000400c0a050d305c0c70000400c0a05009cb80c70000400c0a9f4170300070000400c0a025350300070000400c0a6e417030b270000400c0a0513d0b00c7000031a00a050090a00c70000400c0a3e8a405c0c70000400c0a5b4450b40c70000400c14008f00a00c7
  | 7, 9, 3 => 0x4028140244d0e40c70000400c0a05017cd00c700003028092087d05c0c70000400f330500205c0c70000400c090b02d0d40c700003028140081708c0c700004050d305c350e40c7000250100302814025b670000400c0a05017cc80c70000400c14024170d41c70000400c0a02417cc40070000400c860500905c0c7000bc028140241743c0c70000402853050090b00c7000040400a050091080c70000400c2117c0905c0c7
  | 7, 9, 4 => 0x4028140b0340e40c700025010030280205c007000040b80a0500903027700004028141d4170308070000415803050020a00c7000250100302814025357000040280905c39cd40c7000040400a03c140240c70000400c21050091080c70000400c0a17c4b05c0c70000400c14009700d40c7000040680a2d8090b00c7000250100302a790241770000000c240500905c1c60005704403028140240c7000bc0680a0500205c0c7
  | 7, 9, 5 => 0x400c0a052230240c7000ac0440a3440905c0c700004028145b4450e40c70000400c0a026380b00c70000454010028140240c7000031a00a0500905c0c7000030281e024170b40c7000040400a67c140240c70028301003028140080c70005e0940400c0a0241770000400c0a7880905c0c70000400c0a67c026900c70000400c0a1f4170d00c70002500c0a050170d02370000400c145b4020a00c700003024170d423030007
  | 7, 9, 6 => 0x400c14cec0205c0c70000400c0a505400b00c70000402814025710e40c7000570100a050020e40c70000400c0a0504b1080c70000400c0a050dd05c0c70033a01003028140241770000400c1400828030ff7000040281402417ce40c70000419c0a050d805c0c7010030680a02417030f680000400f382400905c0c70000400c0a050d80302770000400c140082c0301d70000400c1402417cdc0c70000400c0a0533605c0c7
  | 7, 9, 7 => 0x400c0a05017d000c70000400c4a050bf05c0c700004050090b0350e40c70000400c0a124090b00c70033f00c0a0500905c0c70000400c0a05009ab00c70000400c0a050d80a00c70000400c140081765c0c700003028140273e08c0c70000400c0a41c140240c70000400c0a0500905f3d70033c01010028140240c7000031a00a1240905c0c70000400c1f008170b40c70000400c0a0514f0d00c7000570100302809030007
  | 7, 9, 8 => 0x400f460500905c0c7000030281402423d140c70000400c0a27009108007002f800c1402417d100c70000400c0a0515b0d00c70000001003028091c400600003028140240d08c0c70000400c0a05017d0c0c70000400c0a17c170d00c7000040281f0500905c5a70000400c091f4170d40c7000030280905c23030b27000040281402417d080c70002500c14024170d4237000aa01003028090b40c70000400c1402417d040c7
  | 7, 9, 9 => 0x30281444c1708c0c70000a07814024170e40c70001100c0a2400905c0c70000400c140254f0d40c70002515c0400c0a050097000048ac03028140240c70006b01003050020b00c70000400c0a3e8090b00c70000400c0205c280b40c700003028140242303007700000010030500203073600003028140241708c5a7000040281402439031ef700000010030ec140080c60000302814024821080c70000400c1a050020a00c7
  | 7, 9, 10 => 0x400c5f024170d40c70000407c14008170e40c70000001010028140240c60000400c0a0534805c0c700004028144747505c807000040b80a0500905c0c70000400c0a05c6c0300070005101003050020a00c70000400c14026ae0d40c70000400cf50507905c0c700003028d60500905c0c70000400c0a050420d00c700003028142fc1708c0c70000400c1402428d1c0c70006b00c24024170300070000400c0a050021340c7
  | 7, 9, 11 => 0x101a0281f02417030008000040400a0500918c0c7000042840a024170e40c70000400ca5240091080c7000041040a02417030007000aa0100a050090e40c70000400f4b028140240c7000040280953c2d0e40c70000400c0a0256c0300070000400c0a050d805c0c70000402814024170cc0c7000af00c0a0241708c0c700025010ac028d10241770000400c0a0534a05c0c70000400f490500905c0c70000400c140255b0d40c7
  | 7, 9, 12 => 0x30281402423031ba70000001003008280300060000454003028140d00c70000400c0a050090320070005701003028140bc0c7000030500205c236e00c70000302814024173780c70000400c14024420d40c70016f028141ec1708c0c7000251ac03090140241770007601003028090300070000a050091d41708c0c70000400c0a05c8b0d00c700003028140243f08c0c70000400c0a050025c40c70000400c0a0242d030717
  | 7, 9, 13 => 0x400c0a138090302770000400c0a05017d3f4e70000400c0a1505005c0c70002501003028140256c70000400c0a1f0140240c700003028140274d05c0c70000400c0a0506e0302770000400c0a025020b40c70000400c140082c0d40c70000400c0a050345e00c70000400c210504b05c0c70005100c0a05017d300c7000fe00c0a3f4090b00c70000400c14025707400c700025010030281405c6c7000040500205c280e40c7
  | 7, 9, 14 => 0x400c0905c8b0d40c70002501003028140275370000338c0a078140240c7000040294d050090e40c70000400c0ad48140240c70000400c0a0520805c0c70000400c0a053510240c700004028091082d0e40c70002501041028140241770000419c0a1380905c0c70000400c0a050098047170005701003314140240c70000465403050020a00c7000040400a0500903000700004d400302814024177000041040a0500927c0c7
  | 7, 9, 15 => 0x400c0a05009d580c70000400c0a0241707000700004cb41f0500905c0c7000000940400c140082860005710c0302814024087000040400a050170d00c70000454003050090d40c7000030281e0500205c0c70000400c14008280d00c70000400c0a0506e0a00c70000400c0a05017d540c700004028140254f0b00c700004041ca028140240c7000251d80400c0a050097000046501f050090b00c700003d5014024176e00c7
  | 7, 10, 0 => 0x400c40050090b00c70000400c0a05009d640c70000400c1f050170bc0c700003028144741708c80700003128140241708c0c7000030281402417d600c700057010180400a0240c7000002a81a028140240c6000042b0c53440905c0c700004028140243903071700003028140e81708c0c70000400c14024355e00c70000400c0a138090a00c70005100c0a0508205c0c70000400cf5050090302770000400c14027570d40c7
  | 7, 10, 1 => 0x400c0a0535e0240c70000400c0a05009d740c70000400c0a05009b080c70000400c1402428a140c70001a0281402417d700c70000400c44050020b00c7000aa01003028140080c70000400cf5050090a00c70000402814025020e40c70000400c0a024170314a700004d6c0a050090b00c70005700c0a0242d08c0c70000400c0a05009d680c70005701003324140240c70000400c0a538090b40c70000400c21050170d00c7
  | 7, 10, 2 => 0x400c1400a010a00c70000400c1405c280bc0c700000010030500231c0c60000400c0a0500905f6470005701003050460240c70000400c0a0506e05c0c70000400c0a050098500c70000400c0a0536305c0c70000402814024179276270002501003028090b02d7000040680a024170580070000400c0a050a44d40c70000404014024170d40c700004284030280205c0c70000400f61050020a00c700360d7c0302814024177
  | 7, 10, 3 => 0x28300c0a0500908c0c7001830100302814024277000030299f025a408c0c70002500c0a0241708c0070000400c140d03503027700004028090b0390300070000400c0a050df0302770000402814870170e40c70000400c1402417d980c700003050095c03508c0c700243010030280905c0c70000400c0a05009d94277
  | 8, 0, 0 => 0x400c0a05017114340320001440400c0a050091080c80000400c0a05009d9c170320000100302814748090a00c80000400c0a052f5024170320000100a0500953c170e40c800000010033d41402417031c0015c0400c0a050090301680000400c0a5341402417032000010030281402417b100c800003028140240205c23032000010030280905c420b40c80000470c03028140241703200015c045bc03028140240c80000400c1a0281402442032000010030500905c2d0d40c8
  | 8, 0, 1 => 0x400c1402417114350320000000400c0a024420300070000400c0a09014024170320000105800c0a050090a00c80000400c0a0500937417032000010030299f024170b40c80000001003028090b40c09dc00010ac00c0a0500205c0c800004540030680a050090320002f00400c0a050090b00c80006b00c0a0500905c230320000100302b69024170300080000400c0a0500905c0c1c600001003da00a0500905c0c80000400c0a0500905e0e0320000105800c0a05009030278
  | 8, 0, 2 => 0x400c0a0500905f4403200015c0400c0a050091840c80000400c0a07814024170320000119500c0a050091080c80000400c0a0500905ef4032000010030280905c2c0300080000400dc60281405c340320000000400c0a050098042770000400c0a051d20241703200001003028140258505c0c8000000100302814025c2031c000000400c1405c340d40c700000010030281437c17031c00010030289c050090302780000001003028090a02d031c000100a0500905c420e40c8
  | 8, 0, 3 => 0x402814024170e553032000010030281f050090302780005700c0a0500905c230320000116f00c0a0507b05c0c80000400c0a050091d4170320000100a67c14024170e40c800004160030281402417032000000250100302814024427000000100a050090e40c09dc000100302814024420d00c80000400c0a0514e02417032000010032940a050090302780000302814024170d4230320000100302b6a0500905c0c80000400c0a0523d02417032000010030289c050090a00c8
  | 8, 0, 4 => 0x400c0a504140242c03200001003028140257a05c0c80000400c0a0531002417032000010030281f050090a00c8000000100a050090a039031c001ac0400c0a050091340c80000400ca502814024280320000940400c0a0500905c2c80000400c0a2d8140242c03200001003db00a0500905c0c800000010030280905c2d031c000105800c0a1240905c0c80000400c0a050093601703200000c0a0500905c23030808000042b003028140241716a0000100302809dac17030008
  | 8, 0, 5 => 0x32401003028140241703200001003028140252505c0c80006b00c0a0901402417032000010030281402417cbc0c8000031100a0500905c2303200010c0400c0a02417030008002af0100302814024170320000100302814026011080c80000400c0a0247b05c0c0020000100302814008171080c80000400c0a05009c8c170320000000400c0a050098c00c70000402814024170e6d3032000010030289c0500905c0c80000400c0a0500905e9503200001003028145b4170d00c8
  | 8, 0, 6 => 0x2501003028140247b05e00001003028098041722c0c80000060c0400c0a05009031c00010030299f0500205c0c80000400dca0280905c2d0320000000400c0a050020302770000400c1a0281405c34032000010030281f0500905c0c80000400d3a028140244203200001003028140240c020278000000100a0500905c39031c000136e00c0a0500905c0c80000400c0a05017d3c34032000010032940a0500905c0c80000400c145b40905c350320000100302b6d0500905c0c8
  | 8, 0, 7 => 0x570100302814024390320000100306814024170d40c8000250100302814024170b6000010030281402417031f8800000010030281400828031c001440400c0a050170d00c80000400c0a0500905e9f032000010030281402428030088000fe15c0400c0a0500903200000c0a050fd0241708c0c80002510c0400c0a0500905e0002f0030680a0500905c0c80000400c0a0500905e020320000000400c0a050093b40c70004301003028140249f0320000100302b6f0500905c0c8
  | 8, 0, 8 => 0xac00c0a0500905c2303200001003028140241703008800004029ab0500905c390320000100302814024175d00c8000042b00a07c140241703200001003029880500905c0c80000400c0a0500905e490320000000400c0a05c3403000700051010030500905c350320000100302814474094080c8000047280a0500905c39032000010030280905c450300080002501003028140242c0320000100a0500905c390300080000400c0a0500905c0c33a00001003028140246e05c0c8
  | 8, 0, 9 => 0x400c0a050d10242803200000025010030281405c3470000001003024170d40c001c00010030281402442031ba80000400c0adc814024170320000940400c0a0500905c4580000400c0adc4140241703200015c0400c0a050091400c80000400c0a050091080c05a0000119500c0a050170d00c8000045bc0302814024420320000000400c0a0500205c0c70000400e0a02814024170320000100302814344090302780000400c0a0500905c0cdc200015c0400c0a0500908c0c8
  | 8, 0, 10 => 0x400c0a0500905e710320000000400c0a02417030b270005e01003028140241703200000025010030500905c3570000400c14024170d0350320000100302814008170300080000400c0a050df02417032000010032940a050096640c80000400c0a05009aac170320000119500c14024170d40c8000040680a0500905c2c0320000100302ada0500905c0c80000400c0a0500905f7303200015c0400c0a050095000c80000400d3a0500905c0c076000010030281402417ba00c8
  | 8, 0, 11 => 0x400c0a024175b82d0320000000400c0a050bf05c0c70000465003028144f417032000010030281402417b440c80000400c0a5b40905c0c0020000000400c0a0511305c0c7000048f0030281405c340320000119400c0a050090302780000001003028140240c01dc001ac0400d3a0500905c0c80000400c0a0520105c340320000000400c0a0500905c5a70000400dca02814008170320000100302814024170580080000001003028140240d031c0013c0400c0a0500905c0c8
  | 8, 0, 12 => 0x1003028140243f031c000940400c0a0516d0241780000400c0a0511d0240c09e000010030281424009030278000570100302814214090320000125300c0a0500905c0c80000400c140260105c3503200001003028140277405c0c8000250135f00c0a0500905e00015c0400c0a05009030718000002bc0400c0a02417031c0000c0a0500905c4208c0c800004650030281402428032000010034e80a050170d00c80000400c0a0500905c080760002f00400c0a024170b40c8
  | 8, 0, 13 => 0x402814024175b83903200001003028143dc0905c0c8000048b80a0500905c390320000100302814474090a00c80000400c0a050900242803200000c0a67c140241708c0c80000000c0a0500908c0c09dc00010034e814024170d40c80000400c0a05260024170320000100302b750500905c0c80000400c0a0507b50017032000010030680a024170300080000001003028140240c6e9c0015c0400c0a090140240c8000000116f028141ec17031c0000004028140247505c0c7
  | 8, 0, 14 => 0x25010030680a0500905e000010038cc0a0500905c0c800004de4030281402417032000010030281402417032318002810940400c0a0500905e00000003028140242808c0c70000400c0a0500905f260320001440400c0a0241703000800004de00302814024170320000119400c0a0500905c0c800003028140241708d780320000100302814ddc0905c0c8003200100302814024170320002f00402814024170e40c80000400c0a050090301d09e0000137600c0a0500905c0c8
  | 8, 0, 15 => 0x15c0400c0a0242d031c003f80400c0a050091080c80000400c0a05009008280320000945101003028140241780000400c0a050170d00c05a0000100302941024170b40c80000400c0a0500910b7a032000d800400c0a0500905c0c800000010030281447417201c000000400c4a0500905c0c7000045bc030281405c3403200001003028140254f0e40c8000570105800c0a050090320000000400c0a0503a05c0c70000400c0a050090080c09e0000100302814024280301d8
  | 8, 1, 0 => 0x400c0a050091ec2c03200001003df00a0500905c0c80000400c0a0500905c0c0760000000400c14025700d40c70000400c0a0537b024170320000116f00c14024170d40c80006b01003028140242803200015c0400c0a270140240c80000400c0a08414024170320000119500c0a02417030008000002f01a0281402417031c00cc00400c0a0500905c0c80000000c0a0500905c23031c001ac0419c0a0500905c0c80006b01003028140240c09e00001003028144740905c0c8
  | 8, 1, 1 => 0x4029410500905c3903200060c2501003028140241780000416003028140256c032000010037280a0503a05c0c800025010039540a0500905e0000028301003028140240c700000010030299f025a4031c002f00400c0a0500205c0c8000000940400c0a02417001c000100302814008175b80c80000400c0a024170d00c002000abc5701003028140240c80004301003028140242c032000010030500905c350301680000400c0a3c414008170320000100302814024420e40c8
  | 8, 1, 2 => 0x400c0a050091404203200000c0a0500905c23030008000250100302814024170d200015c0400c0a050090302780002501003028146cc0905e00001003029860500905c0c80000400c145b4460241703200001003028140243503027800057010030281f050090320000940465403028140241780000400c0a05009108230320003f80400c0a3f40905c0c80000015c040281402439031c0015c0400ca5028140240c80000400c0a050090b02d03200001003028140240205c0c8
  | 8, 1, 3 => 0x1003028140244d031c000000400c1434c170d40c70000400c0a0500905e4c03200000c0a0500905c237d40c80000400f7d02814024170320000100302814025401080c800025010030280905c2d03200015c0400c0a050090a00c80000400c0a0260105c0c0020000100302814024280d40c80000400c0a0500905e6103200001003028140245505c0c8000037280a0500905c2303200001003028140240c2002780000400c0a0500905f170320001ac0400c0a0500905c0c8
  | 8, 1, 4 => 0x400c0a5041400817032000010032940a2400905c0c80005701003028140240c0220000000400c0a0516d1140c700057010030281402574032000010030281402417e000c80002501003028140260105e0000000400c0a0502c0d00c700004dfc030281402417032000010031100a05009030278000fe010ac00c0a0241703200001003df80a0500905c0c80000400d3a0280905c0c0020000100302814024170307a80000400c0a0500908d78032000010030281402428030808
  | 8, 1, 5 => 0x400c0a050fd0240c09e00001003e040a0500905c0c80000001003050090b035031c000100319c0a0500905c0c80012601003028140081703200001003028140241703080800025010034e80a0500905e0000100302814024170325c8000250100a0500905c3903200015c0400c0a0500905c0c80000400c4402814024280320000000400c0a050095c40c70000015c0400c0a05002031c000100302814024bf05c0c80000400c0a0500905c3503200001003028140251305c0c8
  | 8, 1, 6 => 0x400c0a0514b008170320000100a050091ec170301680026301003028140241703200001003028143f4090a00c80000000c0a0781402417031c000100302814cb00905c0c8000510100302814140170320003f80400c0a050170d00c80000400c0a14c14024170320000100302814024179580c8000045bc0a050091ec170320001d80400c0a050090a00c8003820100302814024170320000100a0500905da40e40c80000400c0a050170d23b03200060c2501003028140240c8
  | 8, 1, 7 => 0x42b003028140240c09e0003f80400c14024170d40c8000002a80400c0a05009031c00010ac00c0a0254005c0c80000400c0ae10140241703200015c0400c0a050d10240c8000046500302814025b6032000010030281405c340e40c80000400c0a0500905c0ccc6000010030280905c0c058008000000100307c1400817031c000116f00c0a024170300080000400c4402814024170320000100364c0a0500905c0c80000400c0a09014024420320000100302814e0c0905c0c8
  | 8, 1, 8 => 0x4160030281402442032000010030281405c3408c0c80000400c0a0500905f5c03200001003028144740905c80800025010030281400817032000094045bc03028140241780000400c0a024170b7870320000000400c14008170a00c700004a7403028140241703200001003028140243a05c0c80007601003028140241703200001003028140278605c0c80000400f3802814024170320000100302b850500905c0c80000400c0a0516d0242c03200000004284030280905c0c7
  | 8, 1, 9 => 0x400c0a024170b02d032000010030500905c3508c0c80000400c0a0514005c34032000010030680a050090b00c8000000100a0500953c39031c00010039d40a0500905c0c800000010030294d05009031c000000400c0a024420b40c70000400c0a0505005c340320000100302814008176900c8000bc00c0a0500905c23032000010030500905c350e40c80000302814024175b8230320009b40400c0a0500905c0c80002501003028140241705a000010ac00c0a050090a00c8
  | 8, 1, 10 => 0x100a0500910839031c00010032940a050091080c80038a0100302814024170320000116f00c0a050096c00c80000400c0a0500905db10320000000400c0a050094080c7000042b00302814024170320000100302b890500905c0c80000400c240500905c0c0760001440400c0a050090b00c8000570119400c0a050090320000100305009140170d40c80000402814024170e5aa0320000100302b880500905c0c80000400c0a27014024420320000000400c0a05009030717
  | 8, 1, 11 => 0x43010030280905c2d03200001003050d3024170d40c800000010030281453809031c0000c0a504140241708c0c80000400c0a0247b05c2d032000010034e80a050a405c0c80006b0100309014024170320000100a0518e024170e40c80000400c0a9dc140241703200015c0400c0a0511d0240c8000570100302814240090320000100a0500905c2c0e40c80000001003028090b00c001c00e2c0400c0a0500905c0c80000400c0a07c14024420320000100305009500170d40c8
  | 8, 1, 12 => 0x400f5b02814024170320000100302814024170301c80000400c95028240500903200001003028145b4091140c8000bc01003028140257103200001003029bc0500905c0c8000000940400c0a050090b1c000100302824050170d00c80000400c0a050090b034032000010030299f050090302780000400c14024170d5d003200015c0400c0a050090301d80000400c0a0500953c170320000119500c0a050090b00c8000046500307c14024170320000005700c0a0500908c0c7
  | 8, 1, 13 => 0x10034e81402417075c00010030280905c3903000800004160030281405c340320000100302814008170b00c80038c010030280905c0c0020001ac5701003028140240c80000400c240500905c3503200010c0402814024170e40c800004028140247b05c390320000000400c0a050021080c70000400c1f05090024170320003f80400c0a024170300080000400c0a050091080c0220000100302814614170d00c80000400c0a67c140242803200015c0400c0a050090080c8
  | 8, 1, 14 => 0x400c0a0500905e2f03200001003028140241754c0c80000400c14024170d7440320000115000c0a0500905c0c80000400c0a05100008170320000000419c0a0500905c0c70000400c0a67c14024170320000000400c0a050090302770000001003028170d02d031c00010030280905c450b40c8000253f80400c0a0500905e0000101a02814024170301680000402814024170b43903200001003028c50500905c0c80000400c1f0500905c0c0760000100302814026010b00c8
  | 8, 1, 15 => 0x30281402417690230320000100302809140170300080000400ebb0281402417032000cf00400c0a0500905c0c8000000100a14c1402417031c000000400c0a050090a00c70000400c0a2701405c340320000940400c0a0500905c39800004160030500905c350320005080400c0a0500905c0c80000400c0a0500905de6032000010030280905c230300080000400d3a028140242c0320000000400c0a0513d05c0c70002500c0a0500905c230320000100307c140240205c0c8
  | 8, 2, 0 => 0x400c0a0538f0241703200010c0400c0a0500205c0c80000400c0a05046024170320000940400c0a0500905c238000040281402417114390320000116600c0a024170300080000400c0a0507b00817032000e380400c0a0500905c0c80000400c140240205c2803200400c0a050091ec17030089000700100302814024170320000000400c0905c2d0d40c7000570100302814024350320000100302814344091080c80006b0100307c14024170320000100302b8d0500905c0c8
  | 8, 2, 1 => 0x400ea702814024170320000000400c0a0500905c0c70000400c0a0500205c2d032000010030281405c340302780000400f90028140242c0320000000400c14008170301d70002501003028140245005e000010037280a050090302780000400c9c0500905c350320000000400c0a050095d00c70000400c0a07c1405c340320008680400c0a0500905c0c80000400c0a050090300009e000000040281405c340e40c70005701003028140240c202000010032940a050170d00c8
  | 8, 2, 2 => 0x3028140241708c0cb0e0000100307c14024170d40c800057010031100a050090320000116f00c0a050090b00c80000400c0a0500920417032000000040500905c350e40c700000010030284902417031c00010030281405c280d00c80000400ca50500905c350320000115200c0a0500905c0c80000400dca0281402428032000010030291d0247d05c0c80002501003028140254005e0000119600c0a0500905c0c80000400c0a050090a00c0020000000400c0a5054005c0c7
  | 8, 2, 3 => 0x402814024170e64b032000010030281405c340300880000400c0a024170b40c2ca000010030500905c280d40c8000045ec0302814024170320000100302814024175440c8000a901003028140240c09e000000040680a050090b00c7000001ac0400c1400817031c000119400c0a050091080c80000001003028fa02417031c00010030500905c350302780000400c0a050090b00c05a000010030281402417b140c80006b010030281402417072000010030296d024170b40c8
  | 8, 2, 4 => 0x400c0a0500905df50320000100302b920500905c0c800004028145b40905c390320000100302814474091080c80000001003028b60242c031c00010032540a0500905c0c80000400c0a0507b05c0c202000010ac00c0a3440905c0c80000400c0a050900244203200001003029ab0500905c0c80000400c1a0280905c2d03200001003028240241703000800004e44030281402417032000010037280a0500905c0c80005701003028143f4090320000100302814008171140c8
  | 8, 2, 5 => 0x302814024170b0230320000105800c0a02417030008000a90100302814024170320000100302814008f005c0c80000400c0a050091080c076000010030288e0500905c0c80002501003028240500905e0000000400c14008170d40c70000000c0a0500910823031c001440400c0a024170b40c800127010030281402417032000000fe00c0a3f40905c0c70000400c0a0500905c0ce4e000010030500905c350300880000400d880500905c35032000010030281402417ac40c8
  | 8, 2, 6 => 0x400c0a024170b7950320001440402814024170e40c800000010031001402417031c000000302814024235e00c70000400c0a050097f0170320000000400c0a050f70240c70000400c0a050d105c340320000000400c0a050096640c70000400c0a0500900842032000010031040a0500905c0c8000040680a0500905c39032000000046540a050090b00c70000400c0a050170d271032000000046501f0500905c0c700057010ac00c0a0500903200001003e500a0500905c0c8
  | 8, 2, 7 => 0x400c143440905c3503200000025010030280905c2d70000400f970281402417032000010030280905c340b40c80000400c0a0500905c0cd3a000010030283b0500905c0c80000400c0a0516d00817032000010030281402417d300c8000041580302814008170320000000400c440500205c0c700004654030280905c2d032000010030289c02417030008000bc01003028140240c09e00001003028140279605c0c80006b010030281402442032000094041600302814024178
  | 8, 2, 8 => 0x400c0a0500905d0f0320000940400c0a27014024178000042b0030289002417032000010030281f024170300080000400c0a0505050017032000000040280905c390300070000400ca50280905c0c00200010c03028140241708c0c80000400c1402417b44350320001440400c0a0511d05c0c80015e01003028140241703200000c0a050091ec1708c0c80000400c0a050094f4170320002f00400c0a050090a00c80000400c0a0500205c0c3fe000010030281402417030c08
  | 8, 2, 9 => 0x402814024170d03903200015c0400c0a050091080c80000400c0a0260105c2d0320000000400c0a1500905c0c7003240940400c0a0500905e0000005100c0a0505005c0c70000400c0a05009108350320000119400c0a050170d00c8000046540a0500905c390320005a40400c0a0500905c0c80000400c1a02814008170320003f80400c0a050090b00c80000302814024170b423032000010030280905c0c0002780000400c0a05009208170320000940400c0a05009c8c178
  | 8, 2, 10 => 0x400c0a050090b039032000001830940400c0a050097000030281447409208170320000100305009008170301d8000510100302814008170320000100302814024420308080000400f9802814024170320002f00400c0a0500905c0c800025010030281f0500905e000010030281402417d1c0c80000400c0aca01402417032000010038b80a0500905c0c8000000940402814024170e5c0001003028f10500905c0c800025010032940a0500905e000010030280905c28030008
  | 8, 2, 11 => 0x400c0a050090b02303200000f54028140241708c0c80000400c0a02417030080020000940400c0a0500905c2880039b01003028140241703200015c0400c0a67c140240c80000400c0a0511d05c340320000100302814240170d00c80000400c0ae6814024170320000119400c14024170d40c80000400c0a0539902417032000010030294105009030278000000100302814025b6031c00010034e80a024170b40c80000400c0a50409500170320000940400c0a0500905c278
  | 8, 2, 12 => 0x400c0a050170d00c0760000100302814024500b00c80033c15c0400c0a050090320001ac0400c140240205c0c800000010030280905c16001c000100a0500905c396340c800004028140260105c390320000005e010030280905c0c70000400c0a5041402428032000000030281405c3408c0c70000400c0a05009e742c0320000139c00c0a0500905c0c80000400c4402814024420320000000400c0a0081703000700000010030281402535031c0000c0a0500905c4508c0c8
  | 8, 2, 13 => 0x400ed2028140241703200001003028143f4091080c80000400c0a2d814024170320002a80400c0a050090b00c80000000c14024170d423031c000002501003028140081770000400c0a0500205c340320000100302814025400b00c8000044e80a0500905c390320000940400c0a0500905c088000570101002814024170320000119500c0a0500205c0c80000400c144740905c350320000100305090024170d40c80000400c0a0500205da90320000100302ad00500905c0c8
  | 8, 2, 14 => 0x4e7c030281402417032000000042b00a3440905c0c7000250100302ada0500905e0000940400c0a05009030278001260100302814024170320000100305009008170d40c800189010030281402417032000010030281402417a140c80000400c0a024170b40c05a000010033d40a0500905c0c800004e780302814024170320000005701003028140240c70006b010030281405c340320000116f00c0a024170b40c80000400c0a5041402417032000010030500905c350301d8
  | 8, 2, 15 => 0x5701003028140240c00200001003028140240c0747380000400c1002814024170320000116f02814024170e40c8000fe01003028141b8170320000000400c0a050171b00c70002501003028143440905e000010030281452c0905c0c8000001ac030901402417031c0000c0a0516d0241708c0c800025010030281402428032000010ac00c0a050091080c80000400fa002814024170320001ac0400c14024170d40c80005e0940400c0a0500905e000010030281400a0105c0c8
  | 8, 3, 0 => 0x400c0a0500905dd70320000007601003028140240c70000400c0a050170d00c2020000101a0281f0500905c0c800000010410281402417031c0001003110140240205c0c800057010030281405c34032000013a100c0a0500905c0c80000400c0a94014024170320000000400c0a050095b00c700057010037280a050090320000100302824050090b00c80000400c0a050170d0350320000100a0500905c3903016800004044030281402417032000010034e80a0500205c0c8
  | 8, 3, 1 => 0x4c6c0302814024170320000105800c0a050090b00c80005100c0a0500905c230320000100302814024170324580000400c14024170d40c97200015c0400c14024170d40c800004c48030281402417032000160031a00a0500905c0c8010030680a0500905c0c076400010030281405c346100c8003a20100302814024170320000940400c0a0500905c0c80000400c0a0500905ee70320000119400c0a02417030008000030680a0500905c230320000000001003050020a00c6
  | 8, 3, 2 => 0x400c0a0500205c0c05a0000100302814027a405c0c80000400c0a050095c0170320000100302814c40090b00c800004e8c03028140240c09e00400c0a0500905c0c020169000045bc030281400817032000010030291d024170300080000001003028090b02d031c000940465003028140241780005100c0a05009140170320000000400c0a0500905c1c70000400c0a052ee0241703200400c1a028140240205c0c90000400c440281405c34032000010030500905c35030808
  | 8, 3, 3 => 0x400c0a0500905c0cb0e00010c0302814024170300880019500c0a0500905c230320000940400c0a0511d0241780002501003028142400905e00015c0400c0a0ec140240c8003600940400c0a0500905e000010030280905c0c074008003a601003028140241703200001003028143f4170d00c80000400c440500905c35032000010030289c050090b00c80000400fa5028140240c09e000000030280905c23030007002f80100302814024170320000100302814024177240c8
  | 8, 3, 4 => 0x400c0a05009ea4170320000940400c0a0500905c1d80000400c143f40905c35032000ea00400c0a0500905c0c80000400c0a5f01402417032000010030281f050090b00c8000fe010030280905c2d0320000000400c0a0247d05c0c70000009403028140241708dc0001003e9c0a0500905c0c8000000100a050090b039031c0000c0a0500905c3408c0c80000400ca5028140242c0320000100302809008170300080015e15c0400c0a05009032000010030299f050091080c8
  | 8, 3, 5 => 0x10030285f02417031c0001003e940a0500905c0c80005701003028140256e0320000100302814da40905c0c80002501003028140240205e0009c80400c0a0500905c0c800003028140241708f2103200010c0400c0a0500905c0880000400c0a050090301601e000010030280905c2d0e40c8000042b0030281405c34032000013a300c0a0500905c0c80016915c0400c0a050090320000100a0500905c390336280000001003028140254f031c001ac0400c0a02417030008
  | 8, 3, 6 => 0x400c0a050091ec0c09e00000d3a028140241708c0c80000400c0a0245005c2d03200001003028140242c030088000042b0030500905c350320000000400c0a050091080c70000400f060281402417032000010030280905c2d08c0c80000400c0ac1414024170320000946b0100302814024178000fe0100a0500905c3903200000c0a050098041708c0c80000400c0a0500905f870320000000400c0a0500956c0c7000bc15c0400c0a05009032000010030281402417033aa8
  | 8, 3, 7 => 0x4301003028140242803200001003e040a0241703000800004284030680a0241703200001003028140242d03027800000010030280905c8b031c0001003028140247b0a00c80000400c0a024170300020200001003028146380905c0c80000400c0a754140241703200015c0400c0a0241703000800004eac03028140241703200010c0400c0a050090302780000400c0a024170d40c0020000000400c0a050020b00c7000041600a0500905c0c05a0000100302814008170bc0c8
  | 8, 3, 8 => 0x400c0a05009c5428032000010037280a050091080c800004028140245005c3903200000c0ac88140241708c0c80002515c0400c0a0500905e0000100302814024280b40c80000400c0a050091080c0020000940400c0a0500905c3580000400c0a05009dac170320000000400c0a050095e00c70000402814024170e423032000010ac00c0a67c0905c0c80000400c0a0500905fac03200001003028140250005c0c80000400c0a0500905c6c0320000000454003028140240c7
  | 8, 3, 9 => 0x400c0a0500905c0ceba00010c0400c0a0500905c0c80000400c0a050d10242c0320006245701003028140240c80000400c0a050091ec170320000100a05009500170e40c800000010100281402417031c008140402814024170e40c800000010030500900828031c003f80400c0a0500205c0c80000400c440280905c0c00200015c0400c0a504140240c8000250100302814024172020000940400c0a0500905dbe800004eb4030281402417032000010030281405c420d00c8
  | 8, 3, 10 => 0x25010031100a0500905e000010031100a0500931c0c80000400c0a67c1405c34032000013b100c0a0500905c0c80000400c1402417108350320000100302814008170e40c80000001003028140d00c09dc000100302814024177340c800003028140241708c0c05a0000000400c210500905c0c70000400c0a6941402417032000010030281402417ec00c800004ebc030281402417032000010030511d0248105c0c80016f00c0a0500905c230320000100a07c1402417030168
  | 8, 3, 11 => 0x2501003028143f40905e00001003028141400205c0c80000400d9f0500905c350320000000400c14024350302770000400c0a0500905dc80320002b01100c0a0500905c0c80000400c0a053b30241703200001003028140081708c0c800057010030400a050090320000000400c0a0504b05c0c70000001003028140a034031c000100302bb20500905c0c80000400c0a0900905c2d03200001003028144754005c0c80000400c0a0500905f1503200017825010030280905c0c8
  | 8, 3, 12 => 0x400c0a128140241703200000d3a0281e0500905c0c800004cb4030281402417032000010ac00c0a0241703000800004160030280905c2d0320000945701003028140240c80000400c0a050025001703200001003cac0a0500905c0c80000465003028140242c03200001003d500a0500905c0c80000001003050090a035031c0000c1a02814024170300880026d0940400c0a0500905e00000003028140248205c0c70000400c6802814024170320000000400c0a2700905c007
  | 8, 3, 13 => 0x400cf50500905c0c022000010030289c024170b40c800025010ac00c0a0500905e0000100302814474090b00c80000400c0a0500905fb50320000000400ca52400905c0c70000400f3302814024170320000100302814240090b00c80000400c0a0516d0240c09e000010030281402417ed00c80000400c0a0500905e140320000000400c95028140240c7000570100302814025a40320007d803028140241708c0c800000010030281405c34031c000100a09014024170e40c8
  | 8, 3, 14 => 0x400ca50280905c2d032000010037280a050170d00c80000400c0a270140263003200001003028140242c0301d80000400c0a050170d00c0020002f00400c0a050091080c800004548030500905c3503200001003028145b4090a00c8000041600a0500905c3903200000003028140242c08c0c70000400c0aedc140240c09e000000a901003028140240c70000400dc60281402417032000013b600c0a0500905c0c80000400c0a050095c0350320000000400c14024170d40c7
  | 8, 3, 15 => 0x400c1a0281402428032000010030500905c350300080000400c0a050df05c0c0220000100a27014024170e40c800004d7c030281402417032000010030500905c355440c80000400c0a09014008170320000100302814024020b00c80000400c0a0500905d97032000010030280905c2d0302780000400c0a0500905e4b0320000100302814140170308080000400c1a028140240c09e000010030281f024170b40c80000400c0a0533b02417032000000040280905c2d0e40c7
  | 8, 4, 0 => 0x42940a0500905c390320001440400c0a050090a00c80000400c0a0500905c0c3fe000010030281434c170d40c80006b01003028140242c032000010ac00cc50500905c0c8000fe00c0a0500905c23032000010030280905c280b40c80000400dca0500905c350320000100302814ee00905c0c80000001003028140240c1cdc0001003028145b40905c0c80000400c0a024171080c0020000105600c0a0500905c0c800000010030283b05009031c001440400c0a05009030278
  | 8, 4, 1 => 0x10030280205c2d031c000100302941050091080c80000400c1a02814024170320000105800c0a0500905c1680000400c0a024170b40c022000010030281402417d3c0c8002810100302814024170320000940400c0a0500905c4280000302814024170e423032000010030299f024170300080000402814024170e40c09e0000000400c0a0240c00027700004160030281400817032000010030281402417030b28000040281f0500905c390320000100302bb70500905c0c8
  | 8, 4, 2 => 0x5701003028140242c032000010030289c0500205c0c800025010030299f0500905e0001ac0400c0a050d805c0c800000044030281402417031c00000250100302814024277000510100302814024170320000100302814024340302780000400c0a050090b035032000010030281405c340334e8003ba0100302814024170320000100a0500905c280e40c80000465403028140240c09e0000000400c0a0242803000700003028140241708db8032000013b900c0a0500905c0c8
  | 8, 4, 3 => 0x10030280905c0c001c00010030281402417033658000000100a0500205c39031c00010032940a0500205c0c800003028140254005c2303200001003028140092505c0c80000402814024170e40c0220000002501003028140242870000400c0a0500912c170320000100302814024280d00c80000400c0a024170b773032000013bb00c0a0500905c0c80000402814024179243903200001003028140242c03080800003028140245005c230320000119500c0a050090a00c8
  | 8, 4, 4 => 0x15c040400a05009031c002f00400c0a050170d00c80000400c0ad841402428032000010030281402417e540c80000400c0a050175b8340320000100302814024ed05c0c80000400c44028140242c0320000100302814026010302780018301003028140241703200001003ef40a0500905c0c80000416003028142fc170320000100302814008170302780000400e5502814024170320000100302814024ed0300880000400c0a07c14008170320000100302814ef00905c0c8
  | 8, 4, 5 => 0x302814bd40905c230320000100302814024174500c8000030281402417b1023032000001a001003028140240c70000400d3a028140240c09e0000940400c0a050091080c8000000940400c0a0500905dc000100302814026010a00c8000000100302814024c7031c0015c4301003028140240c80000400c0a0500905c340320000000400c0a0500927c0c70000400c0a0500205c2803200015c0400c0a050091ec0c80000400c0a0500905fbe0320000119500c0a0500905c0c8
  | 8, 4, 6 => 0x3028240500905c230320001ac0400c0a1380905c0c80000400ca50281444c170320000100316c0a0500905c0c800004a280302814024170320000100302b610500905c0c80000400c0a0500205c0c0220000100a050d1024170e40c80000400dca0280905c0c002000010030281f050090340c8000044e80a14c1402417032000010034e80a050090a00c8000bc010030500905c3503200001003028143f4090b00c80000400c14024175b83503200015c0400c0a050090b40c8
  | 8, 4, 7 => 0x430104102814024170320000000400cc50500905c0c700000010030400a05009031c00010030281402417033c080000400c0ab3814024170320000105800c4a0500905c0c800025010037280a0500905e0000123c00c0a0500905c0c80000400c0a05009efc170320000119400c0a024170b40c80000400c0a05009109c90320000940400c0a0500905c008002650100302814024170320000100302814024176340c80000400c0a05009804170320000000400c0a050170bc0c7
  | 8, 4, 8 => 0x400c0a4740905c2d03200016003028140241708c0c8003c20100302814024170320000005700c0a050095b80c70000400c0a050090301609e000010030281402442f040c80000010c030281402417021c000005701003028140d00c7000045bc03028140240c09e0000100302941050170d00c80005701003028140244503200000c0a0500905c23bd00c8000042b003028140242c032000010034e80a0500905c0c8000042b00302814374170320000000400c0a050096c00c7
  | 8, 4, 9 => 0x10030504602417031c00010030500905c35a140c80000400f900281402417032000f100400c0a0500905c0c80000400c0ac881402417032000010030280905c2df0c0c80000400c0a024170b40c0760000005701003050090d40c70000400d410500905c3503200001003028143440205c0c80000400c0a050090a00c05a000000030280905c2d08c0c70000400d3a028fa024170320000119402814024170e40c80000400c14024170d5870320000116f00c0a050090a00c8
  | 8, 4, 10 => 0x6b010030280905c2d03200001003f1c0a0500905c0c80000002814024170e423031c0000ca5028140241708c0c80000400c0a0500905c0c05a0000000400c0a050097240c70000400c0a0500905d0a0320000000400c0a050095c00c7000045bc0302814024170320000100302814f180905c0c80000400c0a0500905c0cf160000100a0511d024170e40c800004028142400905c390320000100302809008170b40c80005101003028540241703200000c0a270140241708c0c8
  | 8, 4, 11 => 0xbc010030280905c0c002000010030281402417f240c800000010030281429017031c00010030280905d6e0300080005701003028145b40903200000c0a0500905c230302780000400d3a02814024170760000940400c0a050170d00c80000402814024170e40c0760000000400c140248105c0c70000400c0a0500905c0cf22000010030281402417031ba800000010580281402417059c000000400dca050090a00c7000030281f0500905c2303200000c1a028143f40905c0c8
  | 8, 4, 12 => 0x400c0a0500905c0c16a000094bc010030281402417800043010030285f024170320000940400c0a0500905d6e80006b0100a0500905c39032000010030280905c2de000c80000001003028b602417031c00010030299f050090b00c80000400c0a0500905c0c3aa0000940400c14024170d40c80000400c0a8a8140241703200000c0a0500905c2808c0c800004028140240205c39032000010030281405da40d00c80000400c0a60414024170320000119400c0a0500205c0c8
  | 8, 4, 13 => 0xc0a0500205c23031c000100302a920500905c0c80000400c0a053ca0240c09e000010030280905c2d0308080000400c0a050091ec42032000011f600c0a0500905c0c800003028140241708c0c02200001003028140246105c0c800057010030280905c2d032000010a100c0a0500905c0c80000400c0a0511d008170320000000400c0a050d305c0c70000400c140241769035032000010030280905c2d0d40c80000400c0a050900081703200015c0400c1a028140240c8
  | 8, 4, 14 => 0x400c0a5040905c0c002000000031a00a0500905c0c70000017825010030280905dc003f80400c0a050090302780000400c0a050091082d032000010036680a0500905c0c8002f8010030500905c3503200001003f340a0500905c0c80000400fcc028140241703200001003050095c0170d40c80000400c0a0500205c0c0760000100302814538091400c800003028140245005c0c022000f2c0400c0a0500905c0c80005115c0400c0a0500903200010c0400c0a050091080c8
  | 8, 4, 15 => 0x570119500c0a050090320000100302814024170336280006b0100302814008170320000116f00c400500905c0c80000402814024170e40c2020009c80400c0a050170d00c80000400c0a050090e40c09e0003f80400c0a050090a00c80000302814026ab05c2303200015c0402814024170e40c80000015c0400c0a0240c001c000000400c0a050090b00c70000400c440280905c2d0320000100302814024170bc0c80000402814024170d4390320000000400c0a050dd05c0c7
  | 8, 5, 0 => 0x400c0a0500905f7a0320000100302bcf0500905c0c8000042b00302814025c203200001003028144741703080800000010030281410834031c000100302814024178ec0c80000400c0a0500908c0c09e0000002515c0400c0a05009700057010030281402434032000ae80400c0a0500905c0c80000400c0a050090a0390320000100302814f280905c0c800003028143440905c230320000940400c0a504140241780000400fce028140241703200001003028140085505c0c8
  | 8, 5, 1 => 0x3d0010030281402417032000010030281405c2c0d00c80000402814474091d4170320000000400c0a050d805c0c70000400dca028140242c03200001003028140242808c0c80000400c0a0500910a140320001440400c0a0507b05c0c8000430100308414024170320000000001010028140240c60000400c0a050091400c09e0003f80400c0a0500905c0c80000400c0a050090b00c002000010034e80a050094d40c80000400e0f02814024170320000104402814024170e40c8
  | 8, 5, 2 => 0x25010030280905c0c0020000100a050fd024170e40c80005701003028140260103200400c0a0500905c0c0208090000400c0a050170d06c0320000100302814024170e40c800043010030281412c1703200015c0400c0a0500205c0c800000010030500910835031c00e300400c0a0500905c0c80000400c0a0500205c350320000100302814024500a00c800003028240500905c0c022000010030281402442ed40c80000400c0a050095000c09e00001003029d5050170d00c8
  | 8, 5, 3 => 0x400c44028140081703200001003028141ec170d00c80000400c0a050091401703200001003028400500905c0c80000400c0a0500905f9d0320002f0040680a0500905c0c800057010034e80a0500903200001003028140241708c0c80019400c0a0500905c230320000100302814024176e00c80000400c14024170b035032000011940281f0500905c0c80000400c0a0500950028032000010030281400817030808000042b0030280905c2d032000013d100c0a0500905c0c8
  | 8, 5, 4 => 0x400c140247b05c35032000010030282405009030278003d20100302814024170320002a80400c0a0500905c0c80000400c0a050170d02d03200000c0a0511d0241708c0c8000042b00a0500905c390320000116600c0a0500905c0c800003028142400905c230320000940400c0a0500905da480000470c03028140242803200001003028145b4091080c80020501003028140241703200001003028140250605c0c80000400c0a050092901703200010c0400c0a050170d00c8
  | 8, 5, 5 => 0x400c0a0901402428032000010030281402417033d480000400c0a050d3024170320000000400c0a1380905c0c70000400c0a67c145b40903200000c0a0500905c230301d80000400c0a050fd008170320000000400c0a0506e05c0c700043010030500905c350320000100302814027d305c0c800000010030281402614031c00010030281405c347500c8
  | 9, 0, 0 => 0x3028140241708c0c701003028144740905c0c801003028142400905c0c80119400c0a0500905c0c801003028143440905c0c80000400c0a0500205c0c70100302814024170300880100302814024170a00c8010030281402417030278010030281f0500905c0c80000402814024170e40c7010032940a0500905c0c8010030289c0500905c0c80000400c0a024170b40c70105800c0a0500905c0c801003028240500905c0c8
  | 9, 0, 1 => 0x10037280a0500905c0c80100302814024170300080000400c0a0500905c0c70000400c0a050090a00c7010030299f0500905c0c80000400c0a050090302770100302814024171080c8010ac00c0a0500905c0c801003028143f40905c0c8010031100a0500905c0c801003028140241703080815c0400c0a0500905c0c80100302814024170d40c81ac0400c0a0500905c0c801003028140240205c0c80100302814024170301d8
  | 9, 0, 2 => 0x10030680a0500905c0c801003028145b40905c0c80000400c14024170d40c70000400c0a050170d00c70100302814024171140c80100302814024170b40c810c0400c0a0500905c0c801003028140247b05c0c80100302814024170b00c80000400c0a050091080c70100302814024176900c80940400c0a0500905c0c80005701003028140240c701003029410500905c0c82f00400c0a0500905c0c80100302814024175b80c8
  | 9, 0, 3 => 0x1003028140254005c0c801003028140245005c0c801003028140241708c0c80100302814024170e40c83f80400c0a0500905c0c80000400c0a050090b00c70100302814024170301680116f00c0a0500905c0c8010034e80a0500905c0c801003028140260105c0c80002501003028140241770100302814024170d00c80119500c0a0500905c0c80000400c0a024170300071440400c0a0500905c0c8
  | 10, 0, 0 => 0x400c0a0500905c0c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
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
  | 0, 0 => 0xcdb0000000000000000000000000001ffffe0019d0000383f81f0fc00000000007fff8000000007fffffff8000000fffff8000fffff000ff9e00038000070000001e61eeffffc00000000000000000000000707f03e1f80000000000
  | 0, 1 => 0xff000000ce80001c1ff6f87e000000000000000000000003300000033a7ffffffffffff800000000000000e0fe07c3ffffff000001fe01fe000ff81fe001fe1fffc3c073c700ef003cf3cf3ddffff80000000000000000000
  | 0, 2 => 0xcccc00cdb7372cccb2caacec0001fffff000000000000003fffc00001cd0000000000000000707f03e1ff87e07e7fc30000e0fe07c3fffffffcffeffffe000000001ffffffff9d00000000000003ffffff3c0000000066d80007ffff800674
  | 0, 3 => 0xff0000000ff000000ff9fffe000000001fe001fe0003fc03fc001ff0000000000007fffff8003fe000000000000000000c180000fffff000ce80000000000001ffffe000003ffffffffffffc00003ffcc58000707fdbe1fffffffe7ff7
  | 0, 4 => 0xcccc00cdb737200000000001fffe019b60000000000000000000000000003ffffffffffff800000000007f8007f80000000fffffffff00000000ffffffe3e0090781ffffffffffffc03fc001ff03fc003fc00078000e00001c0000007987bb
  | 0, 5 => 0xfffe3ffffc7ffffff0cf0880000019b60001ffffe000003fffc7c07e0f003c0fc0c01e00000066d8000666590006740000000000000fffff0000000001c1ff6f87fffffe0019d000000336c0000000000000066000000039a066000650676
  | 0, 6 => 0xf0001c000038000000f30001980000000e6819800194000003fc03ffe00fc03ffc03c000787f1871fe21ff861861844ffffff324ffff00000fff3160001c0000f801fe001f81fdc00000336c0003ff2c80033a00000078c001e0079e7867b3
  | 0, 7 => 0x33fffffff8cbf33fff35f313fffe019b6e6e5fe001fe19db330003061cdc000000000007e780000039a06679e7de676ff00000007340ff000ff0cede18039830076001861e71eeffffc00001fffc00003ffc0180000066d80007ffff800640
  | 0, 8 => 0xfff1c0000fffff000ff9f80038000e78198001f61fff0300030600cc0030c30a3197ff87ff8e3ffe7ff9e7fe7fffffffffffffffffffffff0006667fe649191a6669a6aa6240003ffffe0003ffffc0000078007f80001c07f8007987ff
  | 0, 9 => 0xffffff0000000ffffffffff80001c0000f801e1f81f9ff0f333000001cd03332cb2ab3b600000000018066000610676f0f01cf1c03bc00f3cf3c001fe01fe000ff81fe000001ff0000383f81f0ffc3f00003e078078e071c1c180061f99fbb
  | 0, 10 => 0xffff00cdb7372ffffffffcede001fffff0701fffffe61ffc000070000000000000003dc000000780001e787e07e7f830000fffff8000ff000000ff81e1e39e380779fe186187eeffffc73c700ef3ffffffffddf8780000000000079e79e000
  | 0, 11 => 0xe0fe07c3ff0fc0fcf0000001c1fc0f87ffffffffffff333000001cdcb300032ab3b66660000039a0666596550000000e0fe00000fffff000f800001ffffff87e00000000003330000001cd03330c32a33b7fffffffffffffffff8007fc
  | 0, 12 => 0xff0000000fffff000ff9999800000e680000000000003cff8cf9ff13ffcf3c31c2278780e7ef81de7fffff9e7ff000000c18000000f3c000c618180018300661998618519dbc3c0030600cc003cf3cf3197fff8e7efb9ff00000000000
  | 0, 13 => 0xffffffcdb7ff200000000001e1e001e00007801e79e79e0ffc0000001cd03fc003fc3fb8780718003e207f800060044ffffff0007fc0ffffffffffffe0001fff007ffe001fe0003fc0070001cf03fc003fc3ffffff8000000007ffff800000
  | 0, 14 => 0x1c000000000000f00f77fffe00000e681ffffffff9d80003ffffe000003cf0003dc00000066d80007f800000674cc00000007340000000000000001c1fc0f87fe1f81f9f90bfffc0336dcdc8000000000000007fffffffffffffffffff
  | 0, 15 => 0xf0f01cfdf03bc00f3cf3cf7666663f989e1658791b935928000383f81f0fc03c03c33c1e6000000039a07f8007f87ff00001cf1c000000f3c000f71e1e1fffff077800000000003c3c0700000e0000003cc3dde6660000039a066000650676
  | 1, 0 => 0xf0001c000038000000000f71fe01c0000fe81fe001fe1fdc000003301c0cbc3f03f3f21787871871c1de7f861f9e047ffff00000000000000f30001fffe00000000001e79e78003fc03fc001ff0000003cc3ddf8780e78e01de00000000000
  | 1, 1 => 0xcc00000007340ccc80caaced9998000000001f9fe5fde003fc0000001cd03300032833b66000000039a07e7e07f7e760000e0fe07c3fc0c80c8ac85986600649e69b9869b94b9d8000383fedf0ffffffff3fe1e6000060c39a066618650676
  | 1, 2 => 0xcc00000000000cc000ca0ce9e1e001e30067801e79e79ecfff300336dcdcbff2cbfeb3b66000000039a07ffffffffff000000cdb0000fffff000c600001fffff000000001ffe00f300000001cd03332cb2833b0000700003e00780007e07c3
  | 1, 3 => 0xcccc00cdb7372cccb2caa0000000019b60001ffffe001ff0000383301f0cbc3f03f3fe1ffffffffffffff87e07e7fc3000000fff8000fffff000ce9fffe00000e681980019419d803ffffffe32fc03ffc03cc480007f80000007f8000007fc
  | 1, 4 => 0xcc00000f0fc0000c800000000000001ffffe000003fc03fff81fffffff03ffffff8780e78e01de000007987bbf0f01cc1803b000f3cf3cf760001c1ff6f87fe1f81f9ff0c000383f81f0ffffffff3fe1f80000000000000000798783
  | 1, 5 => 0xffff1f01f83c0ffffffffffe01fe01fff007ffe001fe1ffc00007c07e0f03c3f03f3c1e00007fffffe1fffffffe7fff000000fdb0000ccfb2000fe9fffe019b60001ffffffff9d3fffc0336dcdcbfffffffc007fff800003fffe60007ffe77
  | 1, 6 => 0xcccc00c187370cccb2caacec0001c1ff6f87ff9fe5f9ffdfc000700000e0330003cc3ffffff807ffffff800007ff803ff00000000000ff000ff0ce9fffe3e03f078000000000000000383f81f0ff00003203217f80000003fe0660007f8677
  | 1, 7 => 0xf0f01cf1c03bc00f3c000f719999fe649191b99965954624000383f81f0ffc3f00003207ffffffffc0007fffffffffccc00000007340cccb2caacec0001ffffffffffffffffe00003ff8007ff003c00fff03e18000707fc3e1ff87fe7e7ff3
  | 1, 8 => 0xccc000c187370ccc30ca8ced980000000e680000018418c80003fc001f003fc003f03ff8000700003e0000000000000ffffffffffffffffff000ce9fffe3e009078000000060023fc0003301cdcbfff03fff3b7f807ffffffe000000000000
  | 1, 9 => 0xfffffffff800000000fffff9fffffffff000000000000003fc03fc001ff03fc0000033a66000078039be667807d67f70000e00007c00f0000fc0f866667fffff197e6669a6aa627fc03fc001ff03fc003fc33b00000e78e001e0079e0007b8
  | 1, 10 => 0xf0f01cf1c03bc00f3cf3cc65fffe000000001fe000000000000000001c003300032033b7fff8066db9b90079e79e632f0ff1cfff83bf00ffff3ff77e00039830070001e79e61eec000383f800003c3f00003e066000000039a060000640642
  | 1, 11 => 0xffff1cf1c03bc00f3cf3cf760001ffffffffe01ffe01fffc000073c7000f003cf3c33dd87878e78e3e218079e061fb8ffffe0ffb7f7f00000000001f80000000e68198001f61fdffffc7f37e0f03ffffc0c33e78780e00001c00079e79e7bb
  | 1, 12 => 0x3ffe3fff8c3f33fff04f001e1e039e38077801e780018c3300000001cd03f0003f833b7f807fe6dbfe07ffffff87ffffff00cdb7372ffcb2ffaced980001800e6e1998019519db300000001cd03300000033a00007f9927fff8000000018b
  | 1, 13 => 0xe03207c3f00000fcf3060000018300001998600019d3fffc0336dcdcb332cb2ab3b0000000000000787e07e7f83000000cdb0000ccfbe000ce9fffe39e38077800000000003fffc0336c0003332c80033a0000007ffc01ffffffffffff
  | 1, 14 => 0xcccc00fdb737eccfb2faefee0001c1fc0f87e00000000003fffffc001ff03fc003fc3fffffff07f001e0787e00187c00000000007ffffffff0000079998019b6e6e46669a6aa627c003f3f81feffc3f03ffffd800000000000000000780783
  | 1, 15 => 0xf0001c000038000000000001ffffc1fc0f87ffffffffff0c0000000000003c3f03f3c00000000780001e0079e786783ffff1c0000380000000000000001c1fc0f87fe0001f81f0cccfffcf9e323cccf3cd5cc4ff800000039a000000000000
  | 2, 0 => 0xcdb0000fcff2fcfce9818001e30067801e61e59ecc03fc03ffe00fc03ffc03fff800000000000066659000674000000cc00000fffff000ce99998019b6e6e4018618518c80003ffffe0000cfffc000c47ffffffffffff800007987bb
  | 2, 1 => 0xfffffffffffff00000fffffe1e1e07e0700f81fe07e19e1ff00000001cd0330003ec33b00000000039a0000000006760000e0fe07c3f00000f00f07fffe00000000199965954003fc0000001cd03fc003fc0007fff807edb9bf00000000000
  | 2, 2 => 0xff0007c00ff000000ff9fe01fe000ff8000001e60003c3c073c700ef3fc30c30c22007ffffffffff807ff807ffff0001cf0003bc00f00f3cf77fe01fe000ff81fe0000000000003fcc923237ffffffffffe6000000039a07f800650676
  | 2, 3 => 0xc3c3e3c388f3133c71c69c65ffe001830e6e1ffe79ff99dbffffffffffffc03cf3cf3ddffff8060c39b87fffffffe760000ff0000000fffff000001fe01fe000ff8001ffe01e000000003f01c0fbc3f03f3fe180000066d80000079e000630
  | 2, 4 => 0xffffff0007fc0ffffffff001fffe380000701ffffffffeefc00000000000000003cc0007f80007ffffe0007ffff8003000000cdb0000fffff000ce99998019b6e6e400000000003c3c38c38ff10c03cf3cf0220787f1871fe218079e79e7bb
  | 2, 5 => 0xcc00000007340fffffca0cedfe0038000070000001e61eec000003f6c00f3f3fcbf3ffb8000707f03e1f8781f81803cf0001c0000380ff000f30ffffffe38000070000001e61eec3fc38fc71f1f3ffcf033022666600000000066659655674
  | 2, 6 => 0xffff000003fff00000fff80001fffff197e0000000062733300336dcdcb300032833b7fff8066db9b9787e07e7e42ccc000c187370cc000ca0ced980000000e68198001f41fdffffc00000000000000003ff99fffffffc65f80000000000
  | 2, 7 => 0xfdb0000fffff000fe80001fffff000000000001ee3c00073c700e0003cf3cc3dd800000780001e00780786783ccc000c18737000c30c28c65ffffffffffffffe001fe1ffc03fffc001ff0003ffc03fffffffff8003fe07f8007f8000
  | 2, 8 => 0xffffff324ffff00000fffffffffe00000ffffffffe001ff3fffc0336c0003fffffffc000000707f03e1ffffe07e7ff7ffff000007340ffffffff00001fe01fff007ffffffffffffc3c3f3ff1feffc3ff3ffffd800000780001e00780786783
  | 2, 9 => 0xffff00cdb7fffcccb2fffceff9f8019b6e6e599f7df7d9db33300336dcdcbf3fcbfbf3b0000707f03e1ffffe07ffffffccc1ccdb73f2cccb2fbaffe0001c1ff6f87e00000000000cccc0336c3237332c8d573afffffff8e3ffe00000000000
  | 2, 10 => 0xffff1f01f83c00c0320200686601fe000190000000000003c000730600e00030c3cc3ddf8780e78e01de0079e7987bbffff00000000000000fff00001fffffff007fffffe01fff0000003ffe000003ffc0000066660066db9b97ffffe55676
  | 2, 11 => 0xf0fe30e3fc43fffff0cf089ffffc1ff6fefffffffffffdf00000336c0c03332cb0833b00007f800064000000000189ffffff324ffff3334dfff3160001fffff191bffffe001ff7f3f00336dcffb332cbefb3bf8780e78e01de0079e000000
  | 2, 12 => 0xffff000000000ffffffff0060001ffffff87fffffe001ff3fffc03fffcdffffffffff3b78600e78c01de0079879e7bb000000cdb0000fffff000ff9e001fe000070000001e61eef33300336dcdc8000000000019807f80006407f8007f87ff
  | 2, 13 => 0xf0f0fffff83bcffffff3cfff999800000000199965954003f3f073f7dcffb33efbefbffe6660066db9b966659000674ffff00cc07372ffffffffced9998019b6e6e5ffffffdf9dbffffff36dffcbfffffffffffe7e0066db9b900000000000
  | 2, 14 => 0xf0f01cf1c03bc00f3cf3cffffffe019b6fffe00001ffe00fc3c073c700ef000000003dc00007f992464680000000189ffff00cdb7372ffffffffce9f998019b6e6e599965f759db33300336c0003332cb2ab3a667f807fff9bfe67ffe57e76
  | 2, 15 => 0xf0fe30e3fc43ff0c30c3fff9998019b6e6e599965f55fdfc003fc0000e03fc000003fe7f800e00001c07f8007f87bbcccc000000000fffffcaa001ffffffffffffe01e79e78000cc03fcc803234ccd00d54c480000066db9b900000000676
  | 3, 0 => 0xfe0003f00fc000f0000001f9ff8f87fe1ff9f9ffef3f3f8f3effdcfff3cf3af3b060600061b82166041041044cccc00cdb7372fffffffffffe001fe000ff8000001e61ffffc03fc0000003fc003fc3fe7fffff992464680000000000
  | 3, 1 => 0xf0f01cf1c03bc00f3cc28f75fffe39e38fffe01e79fffeefc3c0000000ef000003cf001807f807ffc01f807fffff803ffff1f01f83c00f03f030001ff98019b6ffe599965ff59dffffffffffffffffffffff3b007ff07fffe1ff87fffe7fc3
  | 3, 2 => 0xffff00fffffff00ffffff0060001fffff0001ffffff9fff33333fffffcdcbfffff2abff7f807ffffffe07ffffff87ffffffffffffffffffff000001fffffe000ff81fe001fe1fffc00073c000e0003c03cc3dde67e007efb9bf667df657676
  | 3, 3 => 0xcccce0ffb7f7ffcff2feffee1e1fc61c7f887fe187ffe11c0003ffffe00ffffffc003fe667f807fff9bfe6659655676ffff00fff83ff00fff03f0000001ffe380001ffe78001ff3300003301cdcb332032ab3b7fffffffffe1f80000000000
  | 3, 4 => 0xff00ff0007fc0ff000f30ffe0001c1fc0f87fffffff9fffffc0380001f003fc003fc3e1800000660381960640645642ffff000000000fffffff000199fe01fffe6fe01ffe01e000000383fec0003ffffc003fa7fffff9924646ffffffff989
  | 3, 5 => 0xcccc00cdb7372cc0820820899998019b6e6e5ffffffff9d80003ffffffffc00000003dd800000780001e0079e79e7bbffffe0fe07ffff0fc0ffff86000000000f87e00001f9e00f0000000000c0000003083197fe60066db9b97f8007f8000
  | 3, 6 => 0xffff000007fc000000fff0079800019b6e681999659419d8c0c3fcc920230ccd34c50c480007ffffc0007f8000000000000000000000f0fc0fcff87e1e000000000001e79e79e0ccccc7c01202000c0340400460600066d819866659614676
  | 3, 7 => 0xffff1f01f83c00f03f0000780000000000001999659559d80003ffffe0003fff00003fe7ffffffffffffff8000007fc0000e30e3fc03ff0c30c30886667fe649191a00000000003fffc7fc7e0ff003cf3cf3dd80007f8003fe0000000007ff
  | 3, 8 => 0xffff1f00483c00300d030011fe1ffe1c7ff87fe187fe7fffc3c073c700ef003c03cf3ddfe7e007edb9bf667df7df7f7cc00ffffff340fffffca0ffc0000019b6e065999659159d8cccffcc9232340c034040c4fe007e0003fe07e0007f87ff
  | 3, 9 => 0xf0f000f00003c00f3cf3c001e1e039e38077800001e60000000000000000003ffc03c0000000066d800000618000630f0001cf1c03bc00f3cf3cf77ff99ff9b6ffe5ff965ff5ffccc03fc0003200cc000d40c48181f1810460099820820800
  | 3, 10 => 0x3333000000c8d000003550020001c1fc0f87ff9fe5fdffdc3c3f8ff8ff1fffff0ff3fe38000700703e01f8060061840cccc00ffff372ccfffcaacedf9e039e38e7f999e79f79fffc3c073c700ef003cf3cf3c180660066d801900659005000
  | 3, 11 => 0xffff1fcdf83c0cfcbf030cf9999801fb6e6fc01e01e19e0ccccffcc923234cc000d40c4e67f8066db9b9667ffe57e760000ff3248000000000000006667fe00019006669a6aa6240003ffffffffc00003ffffffffff1871fe21ff861861844
  | 3, 12 => 0xfff803f00fff00f0001e1e0600700801e0060000133003fc001fd03fc003f83fff8780e78e01de0079e7fffbb00001cf1c000000f3cf00f760001c7fc7f87ffff87f9ff1f33300336dcdc8000032a80100000066d800066000000674
  | 3, 13 => 0xffff00cdb7fff000000000000001ff9b60001ffffe001ff00003ffffffffc00000003fe0787f1ffffe3fff861861844ffff00cdb7372ffffffffc840001fe0000000660000006233330000000003ffffffbc0078780000000007fffffff800
  | 3, 14 => 0xffcc00cdb7372fffffffacec0001fffffffffffffe001ffc0003ffffe000000000003fe66660066db9b9667df655676f0f01cf1c003c00f3cf3cf779998019b6e6e599fff95f9dbffc073c700ef003cf3cf3dd80007f8003fe07f8000007ff
  | 3, 15 => 0xfffff8000fffff000ce80001fffc00001ffffe001ff3fffffcc93fffc00000000007ffffffffffff8079e0007b8ccff00ffff37fffffffffffffffffe0001901fffffffe627fffc73c700ff003cf3cf3ddfff87ff8e3ffe00000000000
  | 4, 0 => 0xff3248c8d3334d3553120001fe000ff81fe001fe1ffffffc00001fffffffffffc0180000066db81900000000000f0f01cfff83bf00f3cf3cf7600000000000006669a6aa627fffffffffffff332cb2ab3b667f807fff9bf80000000000
  | 4, 1 => 0xffcc000000000ffcb2ffa0001e1e00000f88600000186003fc00000000003fffffffc007f800066d80007fe597f8674cccc00cdb7372ffcb2ffafffffe1fe000ff81ffe79ff9ffc0003ffffe0003c3ff0003fc787f8e7ffc1df8079e79e7bb
  | 4, 2 => 0xfffff8000fffff000f81fe01fe000f801fe001fe1ffc00000336c0003332c80000000007f9924000199a6800188000000fff803f00fff00f001fffe019b6e6e5ffffffffffffffc0336dcdcbf3fcbfbf3b00000066d800066659000674
  | 4, 3 => 0xffff000007fffff0c3fff08f980001980e6e5980019419d803300336c00cb332c802b3a7fff8e78e01de0079e7fffbb000000cdb7372c0c80c8acec1e1fc61c7f887ffffffffffc000383f81f0ffc3ff3f3fe1f8780e78e01de0061879c7bb
  | 4, 4 => 0xf0ff1cf1c03bc00ffff3ff77fffe019b6e7e5999659759d803fc03ffe00ff33ffc03f3a078071871fe207f861860044cccc00cdb7372ccfbefbeffffe00019b6e681ffffffe19dbfffc03fffffff33ffffff3bffff8f80fc1e00000001803c
  | 4, 5 => 0xff0c30c3089fffffe000fffffe001fffffffffc0336dcdcbfffff2ab3b00007ffffc0000079e000000cccc00cdb7372fffffcaaffde001f8000ff01e0001fe1fefc000700000e0003cf3cf3dd80007ffffc0007ffff8007b8
  | 4, 6 => 0xffcc00cdb7372cccb2caacede1e038000077800001e79eeffff00336dcdcbffefbffb3b78600e00001c00061879c7bbf0f0fff1c03bcfff3cf3cffffe01fe000ff8198001f61ffc0003fc0000000000000000066660066db9b960640645642
  | 4, 7 => 0x3333ff3248c8d0030c314313fffe019b6e6e59f97f9759dbf3f000000000333efbef8000787ffffffe21fffff861ffc0000e30e38000ff0c3000089fffe000000001ffe79ff8000000383f81f0ff03200003200000707fdbe1fe6659000674
  | 4, 8 => 0xe3fe3fc7ff0fc0fcff8ffe07fe041ff83fe083fe3fff333383fedfdfc000000000000000e7ef80007ffff8007fc0000e0fe07c3ffffffffff87fffe019b6e6e5ffffffff8cbc3c073c700e0003cf3cf3dd80000066d80007ffffffffff
  | 4, 9 => 0xfffff8000fffff000ff9fe1ffe000ff81fe187fe7fffc3c073c700ef003fffcffddff807f8003fe066000650676ff00000007fc000000ff0007e00039e38077800001e61eefffffffffffffc00003ffc0180000e78e01de0079e0007bb
  | 4, 10 => 0xff00ff0007fc0ff000ca0ffc000000000000000000001ffc0000000000003ffffc003fe7fff8066db9a07fffffffe760000ffffffc00ffffffc0fff9f9e019b6e6e5ff9e79d79db33300336dcdc8032c8028007878000000000787fe7ff800
  | 4, 11 => 0xcccc00cdb7372fffff00000199fe019b6e6ff9996595f9dbfffc7c07e0f003c0000c01e007f807ffc01f80000000000ffff000007fff00000ff00079998019b6e6e599965fff9dfc3fc73c700efc03cf3cffdd8000707f03e1ff87e07e7fc3
  | 4, 12 => 0xfffff803ffffff00fff9fffe000000001fffff954003fffc00001ffffffffffffff9999ff9924000199a69aa988fffffff1c7ffcfffffffffffe1e039ff8077e01ff9e7feeffffc000000f00000000c00078787ffffc1de0079e79e7bb
  | 4, 13 => 0xff00ff0007fc0f0000ff0ff60001c1ffff87fe1f81f9ff0ffc03fc001ff03ffffffffff8000707f03e1ffffe07e7fc3ffcc00cdb7372ffff2fffcec0607fe649191a66082082627ffffffffffffc00000000000787f1871fe21ff861800044
  | 4, 14 => 0xfffffffffffffff000ff0001f801fe000e781fe001f61ffffc03ffc01fff3ffc03ff3ff86060066db82166659041674ffcc00cdb737200000000001ffffc61c7f887fffffffe1103c3c000000003fc30c30c000787f1871fe21ff800060044
  | 4, 15 => 0xffff00cdb7fffffffffffceffffe01fff007e01ffe01e003c00073c000ef000003cc3ddfff87f8003fe07f8007f87fff0f01cf1c03bc00f3cf3cf77e00001e00007801e01e79e0c000383f81f0ffc3ff3ffffdff807f8003fe07f861ff9fff
  | 5, 0 => 0xe0ffffc3ff0ffffcff87818039e38067801e79e59eec03c003c7000f003cf0030007fff8066d81987fffffffe763333ff3248c8dfffffffffffe00038000070001e79e61eec0003ffffe0003ffffffffffffff8000039b9000007ff802
  | 5, 1 => 0xccff00cdff372cccbfcaacec0001c1fc0f87fe1ffff9ff0fc000730000ec003003ce3ddfe7e0066db9b966659655676ffff1c01c03800f03f030071fffffffff0001ffffe001ff0000383f81f0ffc030030c20078671861be217f841061044
  | 5, 2 => 0xffff1f00003c00f03f030079981800186e685981059459dbffff8c38ffffffc30fffc23f8780e7ffc1de007fff9e7bbff00ff0007fc033000ff03160001ffffff87fe1f81f9ff0c000383f81f0fffff0ff3fe380007ffffc0007ffff807ffc
  | 5, 3 => 0x1f01f83c0000000000780001fffff0001ffffe187ff3c3c3ffffe0ef3ffffc003fe78000e78e01c00079e0007b8cccc00cdb7372fcff2feffeffffffe000ff81fe001ffffffc003fc001fe03fc003fc3ff80007ffffc0007fe590007fc
  | 5, 4 => 0xffc0ffc187ff0ffc30ff8ffe0001fe0000001fe001e01ffc000383f81f0ffcff37f7fe5ff807f80006407f8007f8189ffff000007fff00000fffffe0001fffff000199f7c001ff3fffc0336dcdcb33efbefb3b00007ffffc0007ffff8007ff
  | 5, 5 => 0xffff1cfdf73feffffffffffe000001fff000199ffe0019d00003ffffffffc00000003ffffff8066dbfffe6659655676ccccfffffffffcccb2caaffe1e1fc6000f881fe186186113fffffff81fffc00000000000000007ed801e667d97867f7
  | 5, 6 => 0xfcfc00cdb7372fcffefffcedfffe3e03f0780000780600e3fffc000000003ffffff3c0078600e78e01d80079e79c7bb000000cdb7372000000000019998019b6e6e4000018418c8003c0038e000c0030c00c007f807f8003fe07f8007f87bb
  | 5, 7 => 0xf0f01cf0003bc00f3cf3cf77f9f8019b6e6e5ffffff7d9dbc3c07fc7e0ff003cf3cf3df80007f992464680000000000ff00fffffffc0ff000ff0ffffffe01e000079ffffffffe0f33300336dfdff332cbfbf3bf8780066d81987fffff9e676
  | 5, 8 => 0x3333ff3248c8d303403453020001fe64900000000000062003fc0000000fc0000003c007ffffffffffff800000007ff0000fffffffff00000000001fffe019b6e6e599965fff9d8000073c700ef003cf3cf3dd80000066db8197fffffe7e76
  | 5, 9 => 0xf0001cf1c038000000f30f77e1e1c1fc0f87fe1ff9ffff0ffffc00000000333efbef8007f807f8003fe0000000007b800001cf00003c00f00f0cf77fffe019b6e065ffffffff9dbfffffcc920003fffffffcc419987f9820646199861aa189
  | 5, 10 => 0xffff000000000ffffffff001fe01fe000ff81fe001f81ffffc03ffffffffc000000000078780066d8000667df79e674cccc00000737200000caa005ffe1ffe38fff9fe001fe1fffffffffffffffc03ffc03c0066007f80039a07f8006507fe
  | 5, 11 => 0xcccc00fdb737e000000000000001c1fc0f87e00000001f0c000003c01f0fc03c03f3fc1fffffffffffff800000187ffffff000000000ffffff3c0000000000000001fe001fe1ffffc03fc001ff03fc003fffff80000066d80007fe59000674
  | 5, 12 => 0xfff803f00000000001e1e039e38077801e79e19eefc300730600ec000003cc3ddff807f8003fe07f8007f87ffc0c000cdb737200c30c28cedfffe01fb6e6fdfffffffffdffffc000000003ff2cbfe8007e7e0066db9b90079e79e000
  | 5, 13 => 0xcccc00cdb7372cccb2caacedffe1ffe38fff801e79e79eeccccffcc92323400000d54c4ff87ff8003fe1ff8007f9ffffc001c00073c000000f30f779998019b6e6e5ff9e79d79d80003ffffffffffc30c30fff807f8000fc0000001f800000
  | 5, 14 => 0xcdb7372cccb2000cede1f839fbe077c01f7de7deefc3c3ffffffffc03cf3cf3ff80000e78e01de000000007bb0000ff3248c8d00000000ffffffe000000001fff81ffe00333300336dffff332cb2ab3bffff800000000787fe7ff800
  | 5, 15 => 0x3333ff0248c813304d051011fffe000000781fffffffe000cccffcc923234ccd34d54007ffffffffffff800000180000033ff3248c8d0034d005313fffe000000781ffffffffffffffc0336dcdcbffffc0033a7fff807ffc01fffffffff800
  | 6, 0 => 0xcdb7032cccb2000ce9fe01ffe38ff81ffe79fe1fff300380001fd03f0003f83fbe6678067df9b9e6679e55e76000000cdb000000000000ce80001fffff0001ffe78001ff03c3ffc3ffff0ffc30c30c3e0000707f03e1ff87e07e7fff
  | 6, 1 => 0xffff00cdb7372ffffffffcec0001c1fc0f87e01f8001e000000380001f0ffc0003f3fe1f8798e79e41de807bef9efbbfffffffffffc0000000000019998019b6e6e5ff9659559d803fc03ffe00fc03ffc000007fff8066dbffffffffffffff
  | 6, 2 => 0xf03f0300780001fe6490001ffffe001ff3fffffffffffff300032833b7ffff1871ffe1ff861879844ffffff3248c8dffffffff001fe01fffffff81ffffe001ff003fc03ffe00fc03cf00300078780e7ef81de667df79e7ff
  | 6, 3 => 0xcccc00cdb7372cccb2caaffe0001fe649181a6669a68a624000383f81f0ffc3f03fffe1e6667ffffffbf800000000000000fffff803cffffff0cfffe1e038000070001e79e780003c3f8c38ff10ffc30c30c007f807f8003fe07f8007f87fc
  | 6, 4 => 0xf000fff803c00fff00c0000001c61c7f88600000000113fc03fc0000e03fc003fc3fff8780e78e01de7ffffffffff000000000000000f3cf3cf760001fffffffffe1f81f9fffc000383f81f0fc00000003e1fffffffffc0007fffffff800
  | 6, 5 => 0xfff0079998019b6e6e59f97f9759fbfc03fc001ff03ffffffc3ff80007ffffc000787e00007c0ffccff0007fc0ffcb2ffaffe01f801fbe007c01f7c01c003fffc00001fffc03fffffc018000707fd80007e7f90007f4
  | 6, 6 => 0xff00fff803f00fff00f001e1e039e38077801e79e79ee0000383f81f0fc00003f3c01800071871fe21ff861861844ff00ff0007fc0fffc0fffffe1fffc61c7f8fffe18619e1133333fffffcdc800000000007fff8e78e01de7fffffff800
  | 6, 7 => 0xffff000000000ffffffff0899800019b6e6e5980019419dbffffffffe0ef000000000007fffffffff9b97fffffffffeff00ff0007fc0f0000fc0f860000000000001ffffffffffffffc00001fffc00003ffc0000007fff03e1ffffe07e7fff
  | 6, 8 => 0x3300324800d0034d005001fe01fe000ff81fe001fe1f0f33300336dcdc8000000033b007f800000000007ff8078000fffe30fffc43ff0ff0c3089fffe00000fffe00001e7800c3ffc03ffff1fc03ffc33c000780718703e21ff860061844
  | 6, 9 => 0xfffffffffffffff0c30c30881e1fc61c7f88600000000003fffc00000000003cf0000000787fffffffffff861861fff0000ff3248000fffff000311e1e039e38077801e79e79eeffc03fc001ff03fc003fc3fff87f8e78fc1de0079ff9e7bb
  | 6, 10 => 0xcccc00ffb737fccff2cafced999801fffe6ff999659559d83c3f80381f00ffc30c30c207f807ffffffffff8007f87ff000000cdb0000cccb2caacec0000019b60001f9fe40019d333300336dcdcbc3f03f3c0000000000000007fffffe7fff
  | 6, 11 => 0xffffffff0000000019b6000199f7c0019d33f3c0336dfdcf332cb3af3b0000000003fff8000000000300001cf1c0000fffff000f706667fe649191a6669a000620cc03fcc923200ccd34d40c480007fffffe1f800000007ff
  | 6, 12 => 0xf3c00000001fe01fff007fffffe19e113ffff83f81f0fc000000000078787ffffffdf80000000000f0001c000038000f00f3cf77fffe00000fffe00000000003300383f81fdfff3f03fbffbffff8000000007ffffffffff
  | 6, 13 => 0xcccce0fe07c3ffcff2feff87ffe1ffffffff9fffffff9fffc3c3f3ff1feffc3f03f3fe1fff87fffe3fffffffe7fffffcccce0ffb7f7fcccb2caacede1e1f9e38ff79e1e79ff9fefc3c3f3ff1fefc03cf3cf3dde6667fe6db9b97fe596557fe
  | 6, 14 => 0xfffffffffffffccfbefbefffe1e039e380779fffffe79eec0003f3ff00003c3ff0003fc7ffffffffffff80780786783ffff0000000000f03f0300019999c19b6fee5f9965fd5fdf030383fe1fcffc3fc3fbff9ffe67fe6dbff900000000000
  | 6, 15 => 0xff00fffff8000fffffff0ff9fff9fffbefffdfff7dffdffffc0383f81f0fffff03fffe180007fe6d80007fe590007fccccc1cfdf7372ccfbecaaffc606038608011800618628627ff33fffffffcbffffffebffffffffffffffffffffe557fe
  | 7, 0 => 0xf0f01c01c03800003c030071f9f839fbee7fd999659559dbffffffffffffff3fcbfbffbfffff07f03e1ff87e07e7fc300001cfdf0000ccfbe000ff9fffffffc0ffffffffffffffffc03fff81fffffc003fc3ffff800f80001e00780001803c
  | 7, 1 => 0xffff000000000f0fc0fcf001fffffffff0779fffffffffffc3c073c700ef3c3ff3fffddfffff07f03e1fffffffff800ffffffffffffffffffffff87fffffffffffffffffffffffc0000000000003fc000000007e7e7e7ffbffffe7ff7fffff
  | 7, 2 => 0xfffffffffffffffcb2ffafff818039e38066001e79851ee800007c07e00003c0fc0001e7f800000000007ffe07ff800fcfc1cfdf73fe00000000001e1e1f9ff80779e1ff9e79fefc3c3ffffffeffffffffffffff807fe6dbfe07fe597f87ff
  | 7, 3 => 0xccccfffffff7fffffffeffffffffffffffffffffffe79ffffffffffffffff332c80033a78780000000007fffff9e000ffff00c180330ffffffffc65fffffffffffffe1ff9ffffeffffffffffffffc3f00003e07ff80000000007ff9e7fe000
  | 7, 4 => 0xffffffffffffffff3cffcffffffffffffff81fffffffffffff33ff36dffcbfc003fc3fff8780e78e00000079e79e7b8ccccffffff372fffff000ff9ffffc0000f801fffffffff0f3333ffffe0003fffff2abfe00007fff000007ffe00007fc
  | 7, 5 => 0xf0f0fffff8000ffffff3cff80000000000000000000000000003fffffc0cbfffff22bff7ffffffffffffe6659655000ff00fffffffffffffffffffffe01fffc0fffe00000000003c3c073c700ef003c03c33c1fffff07f000007ffffffffc0
  | 7, 6 => 0xcccce0ffb7f7ff0fc0fcff87fffffffffffffffffff9fffccccc000000000ccd34d540000007ffffc00066659000674fcfc1cf1c03bcccfbefbef77fe01fffc0ffffe1f81f9ff0f0303ffffe0cc3fffff0a3ff7ffffffffffff80618614632
  | 7, 7 => 0xffccffcdb7ff2cccb2caacede1e039e380778018618518cbffffffffffffffff03fffffffffffffffffff87e07e7800ff00000000000fffffff0001fffffffffffffffffffffff3f3f3fffffcffbfffffefbfff8780e7ee39df607de7df7fb
  | 7, 8 => 0xfff01cf1c03bcfff3cffcf77fffffffffffffe0001f81f0fc3c000000000000000000007fff8e78e00007ffffffffb8cccc0001b03400c032020069fffff9ff8ff7ffffffffffec000380c803034c0d00d14c0f8787e7fe3fdf80000000000
  | 7, 9 => 0xcccce0ffb7372fcff2caafedfe01fffc0ff81fff81fe1ffffc03ff301ffcbff203febffffe67fffdbfffffff97fffffffff00cc07032ffffffffc85f9f839fbee7fc01e79e79eeffffffffffffff0320322b217f8000000000000000000000
  | 7, 10 => 0xe78e000000000000000ccccffffff372cccb2caacedfffffffffffffffffffffeeffffffffffffffffffffc3ffffffffffffe1ffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x888825cdb2240888a20008c955556fdff4481ffffea61bf3ffffffffffffeaabaeb3eb3ffffc955b6415ffffffffa98aaaafffffa240fffff530ff9e000b8a102f28aaa29e61eeffffedfbffa9aeaabaeb3e322aaaf47f03edfd0560567d43
  | 0, 1 => 0xaa00b74492240ff514530df9fffffffffffff555d759f59e2000951248903310410833a7ffffffffffffd5575d67d67fffffaff6fdbffffffffffb7fe01fea92ffa9fea29fe1fffc3c173c705ef157cf3cf3ddffffc955b6415d5575d67800
  | 0, 2 => 0xcccc25cdb7372cccb2caaced5555fffff4481555d6001593fffedfbffedeeaabaeb3e332aaaf47f03edff87e07e7fc3ffffffffffffffffffffffffffff6fdffd4d7ffffffffbf3fffe4aadb20affffffffd4c55555bf7fd1207ffffa986fc
  | 0, 3 => 0xaa00ff5492240ff514530ff9ffff2556d9057fffffffea63fc03fd525ff52a8002b02b3fffffffffffffd5575d67d67aaaab7effa240fffff530df955552556d0001ffffea60a6155552040176fc00002b3c81ffffffffffffffffffffffff
  | 0, 4 => 0xcccc25cdb7372888a288a8cdffff6fdffd4d7555d759f1900000000000001554514c14c7f804900024007fa8a7f829800006d54937d400000000ace0000000000000aaa28a60a63fc03fd525ff53fd453fc3fffd007faa49bea7fa8a7987ff
  | 0, 5 => 0xfffa3af7e86baaaeb0cf08955556fdff4481ffffea61bf2aaa85c07e09003c0fc0c01e444412e6d912066659210674aaaab7effa240fffff530df9fffffffffffffffffffffffeaaaadfbfe8902aabac00232660012a24b9a866208650676
  | 0, 6 => 0xf0005c508179455514f30f7798004a892e6a1988219419d803fc02ada00ac02bac03c000787d1871f421d50618618445555481005dbf00000acf207fe01fea92ffa9fea29fe1ffeaaaadfbfe8903ffffd4c37e78782e78e0bde2af9e79e7bb
  | 0, 7 => 0x33ffdabb68caf33bef35f313ffff6fdfff6f7ffffffffbfb330097165cdc222082222337e781af2eb9bc6ef9e7de6feff00b74497b50ff514ff0dfde180b9a302f68aba69e71eed55540000176fc00002b3c01d5555bf7fd1207ffffa986fc
  | 0, 8 => 0xaaaafffffa240fffff530ff9f800faa92efa9baa29f61fff0300130604cc1130c30a3197ff87ffaebffe7ff9e7fe7fffffffffffffffffffffffffe6667b4649191a6669a6aa626aaabffffe8903ffffd4c3fe7d007faa49bea7fa8a7987ff
  | 0, 9 => 0xfffffffffea6bffffffffff8aaabd1fc0fb7fe1f81f9ff0f33309736dcdcb332cb2ab3b640012a2499a866208610676f0f05cf1c17bc55f3cf3cf77fe01fea92ffa9fea29fe1ffd5557a3f81f6ffc3f03f3fe1f807ae2d54bcbaaaebf99fbb
  | 0, 10 => 0xffffb7efffb7bffffffffdfdf555fffff6fa9fffffe61ffe8001714200801554514c3dc2aaae47d02edff87e07e7f83aaaafffffa240fffff530ff81e1f9cb55bf2f5418618748fffff7befb7effffffffffddf8780850a00142af9e79e298
  | 0, 11 => 0x5555e8fe07dbff0fc0fcff86aaabd1fc0fb7febfa9ffff6f311095125cdcb310432ab3b666612e6db9b966659655676aaaafaff6a000fffff530fb1fffffffffffff555d759f59f330097165cdc3330c32a33b7fffffffffffffffffffffff
  | 0, 12 => 0xaaaafffffa240fffff530ff999984b9b6e6e5111451151983cfe8cb9fa12ea8b2c31c227d7d7ffffdbfe7fffff9e7ffa0a014e1c020055f3c530d7191804b8b266e1998618519dbc3c0538704ce157cf3cf35d7ffffffffffffd5575d67d67
  | 0, 13 => 0xfffffffffffffaaaebacfacfe1e0b1e282b78abe79e79e6ffc03fd525ff53fd453fc3ff878051820b42055000060044fffffffffffffffffffffffffe01240009001fea29fe0a63fc03fd525ff53fd453fc3ffffffc955b6415ffffffffa98
  | 0, 14 => 0xf0005c508179455514f30f77ffff6fdfff6f7ffffffffbfaaaabffffe8903ffffd4c3fe55555bf7fd1207ffffa986fccc00254497350880008808ccaaabd1fc0fb7fe1f81f9ff0ffffedfbffedeeaabaeb3e33000036aa49bea2aa8a2987ff
  | 0, 15 => 0xfafafffffb7fcffffff3cffecccc65989e2658791b9359295557a3f81f6ffc3f03f3fe1e60012a24b9a86ea8a6d86fea0a05cf1c020055f3c530f71f5f5fffff6ff9555d741959fc3c173c705ef157cf3cf3dde66612e6db9b966659655676
  | 1, 0 => 0xf0005c508179455514f30f77fe01fea92ffa9fea29fe1ffd555683b81e4efc3f03f3f612d2d51871dafe55061d06047ffff92ab6c82bffffffff531ffff2556d9057fffffffea63fc03fd525ff53fd453fc3fff8782e78e0bde00514506523
  | 1, 1 => 0xcc4425cc97372ccc90caacedbbbb015649057f9fe5fdea43fc02dd125ed43b9043b833b6eaad2f74bdbdfe7e87f7ef65555e8fe07dbfe0ec0ecfe8798664acdbe6b398cb394b9dbfffffffffffffffffffffffe64012e2cb9a866618650676
  | 1, 2 => 0xcc00254496240cc410ca0ce9e1e0b9e382f78abe79e79eefff32df36dedcbff6dbfeb7f660012a24b9a86ea8a6d86feaaaab7effa240fffff530df95555fffff4481555d600159332209736dcd43332cb2833b2a80742a03eca782807e07c3
  | 1, 3 => 0xcccc25cdb7372cccb2caaced55556fdff4481ffffea61bf15557a3f81f6ffc3f03f3fe1ffffffffffffffd7f5fe7fe7aaaab7effa240fffff530df9ffff6fdfff6f7dddf7ddf9d803fd22eda12bc02bac03c80d5557ffffd1207ffffa987fc
  | 1, 4 => 0xa0ee02000f0fc0500d81ffff2556d9057fffffffea63fd57fffa5fffffff53ffffff8782e78e0bde2af9e79e7bbf0f05cf1c17bc55f3cf3cf77ffffffffffffff5fd7f9ff9fffffebfdbf6ffffffffffedf8002c2800aca2aa8a79879b
  | 1, 5 => 0xaaaa1701f82405f53f53057801fe0156d0056abffea7ea61555616aa529afc3f03f3d527fffffffffffffffffffffff88886dfdb2240dcfb2520fe9ffff6fdffd4d7ffffffffbf3fffedfbffedefffffffff7f6eaa92a24bfffe6208777e77
  | 1, 6 => 0xcccc25cdb7372cccb2caacedbbbbdbff6fffff9fe5fdffdfe001f5524df5375453cc3ffaaaa800002edf80000567803ff00b74496a40ff514ff0df955542e03f0480140560000915557a3f81f6ff83b03b3fa1ee8012a24bfea66208770677
  | 1, 7 => 0xf0f05cf1c17bc55f3cf3cf77999891324894d99965954c455557a3f81f6ffc3f03f3fe1ffffffffff535ffffffffffccc00254497350cc410ca0cec0000daa926fa8aaa28a61ffd56aba155bf653c14aff03e1fafafe7fe3fdffaffe7ffffb
  | 1, 8 => 0xccc025c597370ccc30ca8ced98004a892e6a1988219419dbfc03fd525ff53fd453fc3ffaaaaf47f03edfd0560567d43fffffffffffffffffffffffe000000000000000000000003fd56dfba5edeffff53fff7f7fd57ffffffea55575d60567
  | 1, 9 => 0x55556d5496a6b00000acfac9fffffffffd4d7555d759f593fc03fd525ff53fd453fc3ffee2836fa4bbfe6e7887d67f75555e8fe07dbff0fc0fcff866667b4649191a6669a6aa627fc03fd525ff53fd453fc3fff8782e78e0bde2af9e79e7bb
  | 1, 10 => 0xf0f05cf1c17bc55f3cf3cf77ffff2556d9057fffffffea63300095125cd43310432833b7fffdbf7ffdbdffffffffefef0ff5cfbe97bf55ffff3ff77e140b9e382f28abe79e61eec0003a3f808003c3f01403e0660012a24b9a864200640666
  | 1, 11 => 0xffffdefbedfbffffffffff760000daa926fa80000000159fc3c173c705ef157cf3cf3ddd2d2ae78e2501aaf9e2f9fb8fffffffffffffaaaebacfacff800faa92efa9baa29f61ffeaaaadfbfe8903ffffd4c37e78782e78e0bde2af9e79e7bb
  | 1, 12 => 0x3ff82ab6882b22aeb04f001e1e0b9e382f78abe79e79eef740295125ed43f1443f837b7fd57ffffffea7ffffff87ffffffb7efffb7bffffffffdfd98804b892e6e1998219519db300095125cd43310432833b0000240800aca00000000103
  | 1, 13 => 0x5555481005dbf00000acf20711004b8b24481998608419d3fffedfbffedefbbbefbbf3b2aaae47d02edff87e07e7f83aaaab7effa240fffff530df9ffffbdf7dbf7f555d759f48ffffedfbffa9afbbbefbbf3a00000000000002aa8a298298
  | 1, 14 => 0xdcdc6dfdb77fedcfb2faefeffffff5fedfb7f555d759f50ffffffffffffffffffffffff8000747f01000787e02807c0aaaa92ab69594fffff53053799984b9b6e6e53334d3353bbd557f3fa1feffd7f53ffffda800242800aca28280780783
  | 1, 15 => 0xf0005c508179400000a00a47fffff5fedfb7ffffffffff6d555602a8120afc3f03f3d4078782c78a0ade2af9e79e79bffffdefbedfbfaaaebacfa46aaabd1fc0fb7fe1f81f9ff0cccff68e9a323cccf3cd5cc4ff805ba24bda855000560466
  | 2, 0 => 0xdddda5efb6a6bfcff2fefde9a1a099e302f78a9e61e59ecc03fc02ada00ac02bac03c00444412e6d912066659210674aaaab7effa240fffff530df999984b9b6e6e5999659559d88aab6aeda0000cefbc440c47fffffffffffffffffffffff
  | 2, 1 => 0x55556d5497fff00000acfaceb4b497e072bf8b5e07e19e1ff000d5125cd4375453ec37f000012a2499a8000000004665555e8fe07dbff0fc0fcff87ffff2556d9057dddf7dde843fc02dd125ed43fd453fc37f7ffffffffffffd5575d67d67
  | 2, 2 => 0xff00ff5497fd4ff514ff0ffffe01fea92ffa9fea29fe1fffc3c173c705ef0028a283291807fb6fffdbff80575807d67f0505cf0817bc55f14f3cf77fe01fea92ffa9fea29fe1ffc0001204001211554514c1ccf7005ba24b9a87fa8a6d86fe
  | 2, 3 => 0xc3c386c389b3166c71c69c65ffe16fcbaf6f1ffe79ff9bfbfffffffffffffffffffffffffffdbf7ffdbdffffffffefeaaaafffffa240fffff530ff9fe01fea92ffa95400158159d5557a3f81f6ffc3f03f3fe1d5555bf7fd1207ffffa986fc
  | 2, 4 => 0xffffffffffffffffffffffffffffbdf7dbf7fffffffffeefc00040000000155453cc14c2ad50055b6eca00575d60003aaaab7effa240fffff530df9dddd6fdffe6e5555d711519bc3c0c695481a157cf3cf16e0787d1871f421ffaebaf9adc
  | 2, 5 => 0xeeaab7efff350fffffdb0dfdfe01bca10bf29fea29fe1eef7777b7fedfffff3fcbfbffbaaaaf47f03edfd2d6a57fd5bfa00ff54937d4ff514f30fffffffbdf7dbf7fffffffffeec3fc28e955a1a2aa8a033022666612e6db13166659655674
  | 2, 6 => 0xaa55ff549226bff51453fff800009020009080000000040733309736dcdcb332cb2ab3b7fffdbf7ffdbdfd7f5fe7ee6ccc025c597370ccc30ca8cedb800daa92efa9b8a21f41fdffffe4aadb20aeaabaeb3c0019ffed5db465791575927901
  | 2, 7 => 0xaaaafffffa240fffff530ff95555fffff4481ffffea61ff3c28173c705e5157cf3cc3ddaaaae47d02edff87e07e7f83ccc025c597370ccc30ca8cedfffffffffffffffffffffffc03fdb7ffedffc02bac03eb3ffffffffffffffffffffffff
  | 2, 8 => 0x5555481005dbf00000acf206aaaa00000bb7eaaa29ffea6ffffedfbffa9afffffffff7e7faaffff4bffffffea7fffffffffb7efffb7bffffffffdfc01fe0156d0056abffea7ea63d7d7f3ff1feffd7ff3ffffda828247800ade28780786783
  | 2, 9 => 0xdddd25cdb7fffcccb2eefceff9f86bdbee6f5bbf7df7dbfb777697bededeff3fcbfbf7b2aaaf47f03edffafea7fffdbfccc7dddb77f6dddb6fbafffbbbbdbff6ffff515c559f59e66649736cbb37332c99973afffffffffffffd5575d67d67
  | 2, 10 => 0xaaaa1701f82400e03b0200686601b4200190844000480407c201734605e51574d3cc3ddf8782e78e0bde2af9e79e7bb555500000482b00000acf00155fffffff44d7ffffea7fff002a802ada000002bac0000077775bf7ff9b97ffffedd6fe
  | 2, 11 => 0xf0fa30e3e843aa0c30c3089ffffffffffffffffffffffff22209736ccd43332cb0833b0000240800242000000001017777da324ddbf3334dbdf3175555fffff4d89ffffea61ff773709736ddffb332cbabb3bf8782e78e0bde2af9e79e7bb
  | 2, 12 => 0xffff92ab6c82bffffffff531fffffffffffffffffffffffffffedfbffedefffffffff7f78682e78c0bde2af9a79e7bb888825cdb2240dddb6530df9f401fea926fa9fea29e61fff777697bededeea2b8ab3e3319806d08006423ba8a3b8399
  | 2, 13 => 0xfafafffffb7fcffffff3cfff999801124804599965954843f3f1f7f7ddffb77efbefbffe66612e6db9b966659655676ffffb7efffb7bffffffffdfdffff6fdfff6f7ffffffffbfbffffffffffffffffffffffffe7e1af6fb9bd44555547466
  | 2, 14 => 0xf0f05cf1c17bc55f3cf3cf77bbba4b9b6ffff1114559f19fc3c173c705ef157cf3cf3dd800024080024200000000101ffffb7efffb7bffffffffdfdf9986b9b6e6e5bbb6df75bfb33309736d898b332cb2ab3a667f92f7ff9bde677de57e76
  | 2, 15 => 0xf0fa30e3e843aa0c30c3089b998dbbb6efedb9b65f55fdfe803fd524df53fd453cc3ffff806f2842fca7fa8a7f87bbeeee92ab6c022fffffdba531fffffffffffffffffffffffccc4768c803234ccd10d54c4800012a2499a800000000466
  | 3, 0 => 0x5500aa0002b00ac000f001ebebf9ff8ff7febff9ffffef3f3e9f3efedcfbb3cf3af3b060610861b02144041041044cccc25cdb7372dddb6dbadfde000faa926fa8aaa29e61ffffc03fd525a903fd453fc3fe7fffed5db6657d5575d67901
  | 3, 1 => 0xf0f05cf1c17bc55f3cf3cf77ebeab9e38bf7eabe79fffeed41400000056f00000283001807f8055b401580575807800aaaa1701f82400f03f030079bb984b9b6ffed99965dd59dffffffffffffffffffffffffaafff47fb7edff87f5fe7fc3
  | 3, 2 => 0x55ff00ab6ddbf00aebacf007fffffffffd4d7ffffffffff3bbbbfffffcdcbfffff6ebff7fd57ffffffea7ffffff87fffffffffffffffffffffffffffe01fea92ffa9fea29fe1fffc00173c205e5157c53cc3dde67e12f6fb9bd6675d657676
  | 3, 3 => 0xddddedffb7ffffcff2feffee1e1f461c7d08754186186112aaabffffe8903ffffd4c3fe667f92f7ff9bde677de57e7600ff00ab6802b00aeb00f0015541ffeba4481ffe78a61ff3311097325cdcb332432ab3b7ffffffffffffd5575d67d67
  | 3, 4 => 0xff00ff5497fd4ff514ff0ffeaaabd1fc0fb7febfa9ffff6ffc03e9501f653fd453fc3eda22210660389960640645642ffff92ab6c82bffffffff53199fe4bdffe6f7115d711f19aaaabffffe8903ffffd4c3fe7fffed5db6657ffffffffb99
  | 3, 5 => 0xcccc25cdb7372888a288a8cd99984b9b6e6e5bbb6db75bf80001b5524df5000000002b3a828247800ade2af8a79e79b5555e8fe07dbff0fc0fcff86aaaa00000bb7e0000159e00f0000110204c4111043083197fe65be6dbdb97fedb7fd6fe
  | 3, 6 => 0x5555000005dbf00000acf00799104b9b6e6a1999659419d8c8cb68c921230ccd34c50c4d5557ffffd1207ffffa987fc000000000000050500500501e1e0b1e282b78abe79e79e6c88884801200000c03404004646412e6d99b866659614676
  | 3, 7 => 0xaaaa1701f82400f03f030078000000000000088820840842aaabffffe8903ffffd4c3fe7fffffffffffffffffffffff0f0fa30e3e843aa0c30c30886667b4649191a4449248a407ebe97fc7e5ff17fcffcf3df800036aa49bea00000000567
  | 3, 8 => 0x22221200480000300d010011fe1ffebd7ffaffebaffe7fffc3c173c705ef157cf3cf3ddfe7e3efefbbff6efdf7df7ffeeaaffffff350fffffdb0ffd99984b9b6e6e5999659559d888896841212100c03404084fe807eaa4bfea7ea8a7f87ff
  | 3, 9 => 0xf0f058f1415bc55f3cf3cf37e1e0b9e382f78abe79e79eec00000000000000000000000444412e6d912066659210674f0f05cf1c17bc55f3cf3cf77ff99ffbb6ffedffb6dff5ffccc03684003210cc410d40c48181c1010440091020820800
  | 3, 10 => 0x1111000000c8d00000245002aaabd1fc0fb7fe9fa1fdff4d7d7faff8ff7ffebf0ff3fe38282d00703401d0060061840ccee25efff372ccefbcaacedf9e0fbebaeff9bbe79f79fffc3c173c705ef157cf3cf3dd806600449001100451005000
  | 3, 11 => 0xaaaa37cdfa240cfcbf430cf9b9b8dbfb6effdb1f45f1df9ccccf68c923234ccd34d54c4e67f92f7ff9bde677de57e762222da3248000222490002006667b4649191a6669a6aa6240001b5524df5000000002b3ffffd9d7bf435d5575d67844
  | 3, 12 => 0xff00ab6802b00aeb00f000141406007008014006000013fc03fd525ff53fd453fc3fff8782e78e0bde2af9e79e7bbf0a05cf1c179455f3cf30f76bebfd7fc7fbfff5f87f9ff1f33309736dcdca2228a22a33444412e6d912066659210674
  | 3, 13 => 0xdddd25cdb7fff888a2acf8cf5555fffff4481ffffea61ff00001b5524df5000000002b38787d1871f421d5061861844ffffb7efffb7bffffffffdfc4401b4200000066208220623fffe4aadb20affffffffd4c7fffc955b6415ffffffffa98
  | 3, 14 => 0xffeeb7efffb72fffffffadfd5555fffff6fa9ffffea61ffc0001b5524890000000002b276761af6fb9b96efdf6dd6fef0f05cf1c17bc55f3cf3cf7799984b9b6e6e5999659559dbffc37bc717ef3ffcf3ff3ddd5007faa49bea7fa8a2987ff
  | 3, 15 => 0xaaaafffffa240fffff530ff95555fffff4481ffffea61ff1dddf68c9376fc88926b3c81ffffffffffffffffffffffffccff25efff37bddfffdbfdfdffffb576d995ffffffffee67c3c173c705ef157cf3cf3ddfff87ffaebffe55514566567
  | 4, 0 => 0x481000484111041103120000daa926fa8aaa28a61ffffffe4aadb76fffffffffd4de66612e6db9b944451445466f0f05cf1c17bc55f3cf3cf76000000000000022208220223fffffffffffffbbbefbbfbbe67f92f7ff9bdc4575c47c66
  | 4, 1 => 0xffcc928924822ffdb6ffa5300a0a00000900600000186003fffe4aadb20affffffffd4c7fc45be6db5207fedb7f86fccccc25cdb7372dddb6dbadfdffe1ffebafff9ffe79ff9ffeaaabffffe8903ffffd4c3fe787fae7df4bdfaaffff9ffbb
  | 4, 2 => 0xaaaafffffa240fffff530ff9fe01fea92ffa9fea29fe1ffe22209736c8903332c90833a11116d1924000199a6888188000000000000000000000001ffff6fdfff6f7ffffffffbfbfffedfbffedeffbfeffbf7b55555bf7fd1207777da10674
  | 4, 3 => 0x5555000005dbf00000acf00798884b992e6e5999219559da23309736c898b332c90ab3a7afaae78e2fdfaaf9e7fffbb444425cc97372c0c80c8accc1e1f461c7d087febaebe6b73d7d7e3fd1f6ffd7ff3fffedf8782e78e0bde2af9e79e7bb
  | 4, 4 => 0xf0ff5cfbe97bf55ffff3ff7799984b9b6e6e5999659559da23fc97bfe89af33bed0bf3a078551871f42055061860044cccc25cdb7372dddb6dbadfdff556fdfff6a1ffffffe1bfb77fc97bffffff33befbbf3b800002804812000000000024
  | 4, 5 => 0x1feabfea92fffffea29fffffffffedfbffedefffffffff7f55557ffffd1207ffffa987fccccc25cdb7372dddb6dbadfdea01f8a90ff29eaa29fe1fefc001714205e5155453cc3ddd5557ffffd1207ffffa987fc
  | 4, 6 => 0xffccb7cdb7b72eecb2eeacede0a0b8a102f78aaa29e79eeffff2dfb7dedebffefbffb7f78602e68c0bda2ae9a79c7bbfaf0fff5d37fcfff3cf3cffffe01fea92ffa9fea29fe1ffea803fd5248902a8000002b2666612e6db9b964651645666
  | 4, 7 => 0x3333da3248c8d3334d355313dddc6f9bfe6e59f97f9759fbf3f042a5900ab77efbef94c57d7ffffff521fffffaf9ffc0a0aa30e3a040aa0c3000089ffff2556d9057fffffffea615557a3f81f6ff83b03b3fa1eeeef6ffdbffff6779777f77
  | 4, 8 => 0x5555e9fe17dfff0fc0fcff8ffe07fead3ffabfeaabfe3fff7777b7fedfffea2b8ab3eb3d5557ffffd1207ffffa987fc5555e8fe07dbff5fd4ffffb7ffff6fdfff6f7ffffffffbfbc3c173c705ef157cf3cf3ddc44412e6d91206eedb2986fc
  | 4, 9 => 0xaaaafffffa240fffff530ff9fe1ffebd7ffaffebaffe7fffc3c173c705ef157cf3cf3ddff807faa4bfea772087707775500000005d9400000ac0007e000b8a102f28aaa29e61eefffffffffffffeaabaeb3eb3d0502e78e0bca2af9e2987bb
  | 4, 10 => 0xff00ff5497fd4ff514ff0ffe0000000000000000000000000000000000001554514c14c7fffdbf7ffdbdffffffffefeffaafffffffd4fffffff0fff9f9f4f9f7f6e7dd9e79d79db33309736dcdca2228a22a337afac855a2415faffe7ffa98
  | 4, 11 => 0xeeeeb7efff372fffffdbadfd99ba4b9b6e6f79996595f9daaaa85c07e09003c0fc0c01e007f8055b4015805758078005555000005dbf00000acf00799984b9b6e6e5999659559dbc3d573c705efd57cf3cffddfffffd7fb7edffd7f5fe7fc3
  | 4, 12 => 0xaafffffffa26bfffff53fff9ffff2556d9057fffffffea6155540000176fd55453ffd4d9999ed1924404999a69aa988ffffffffffffffffffffffffe1eab9f782f7eabff9e7feec000000000000000000000007d7d7ffffdbfe7fffff9e7ff
  | 4, 13 => 0xff00ff5497fd4ff514ff0ffeaaabd1fc0fb7fe1f81f9ff0ffc03fd525ff53fd453fc3ffffaafd7f03edffffea7fffdbffddb7efb7b7bffff6fffdfc060794241190a44082082407ffffffffffffeaabaeb3eb38787d1871f421d5061861844
  | 4, 14 => 0xfffffffffffffffffffffffffc01fea92efa9fea29f61ffffd43ffd25fff3ffc53ff3ffc64612e6db12166659251674ffccb7cdb7b72aa8a2aca8cdffff675efd0d7fffffffeb703c3e0828b200ea830c30c000787d1871f421d5061861844
  | 4, 15 => 0xffffb7effffffffffffffdffffff2556d9057555d759e003c14173c205ef157c53cf3ddfff87ffaebffe7ff9e7fe7fff0f05cf1c17bc55f3cf3cf77e0a0b1e002b78abe29e79e6d5557a3f81f6ffd7f53fffedff807faa4bfea7fa8a7f87ff
  | 5, 0 => 0x55ffe8ff6fdbff0febfcff87e1e0b9e382f78abe79e79eec03c00285000a0028a0030007fffdbf7ffdbdffffffffefe3333da3248c8d7775d775733e140b9e382f28abe79e61eeeaaabffffe8903ffffd4c3fe2aaa800002c9d80000567802
  | 5, 1 => 0xccee25cdff372cccbbcaacecaaabd1fc0fb7fe1f81f9ff0fc101734205ed157453ce3ddfe7e1af6fb9bd6675d757676aaaa1601e82000f03f030071fffffffffd4d7ffffffffff15557a3f81f6fe82b02b3ea1878651861b42155041061044
  | 5, 2 => 0xaaaa1701f82400f03f03007998184a996e6a5989259459d97d7e8c38ff7fea830eb3c23f87d2e7df4bde2affff9e7bb7700da1005d9433104bd0317ffffffffffffff5fd7f9ff9d5557a3f81f6ffc3f03f3fe1d5557ffffd1207ffffa987fc
  | 5, 3 => 0x50090240000000000495555fffff4481ffffea61ff3ebebffffedff3fffffcf3fff8502e78e0bca2af9e7987bbcccc25cdb7372dcdb2daadedfeabfea92fffffea29fffffffc03fd525ff53fd453fc3ffd5557ffffd1207ffffa987fc
  | 5, 4 => 0xffc0ffd597ff4ffd34ff8ffff401fea926fa9fea29e61ffd5557a3f81f6ffc7f13f7fe5ff806d08026427fa8a7f83995555000005dbf00000acf0075555fffff4481ffffea61ff3fffedfbffedefffffffff7f55557ffffd1207ffffa987fc
  | 5, 5 => 0xffffffffffffffffffffffff11544bdff448199df68419d00001b5524df5000000002b3eeee92e6dbfffe6659777e77cccc6dddb77f6cccb2caaeee1e1f461c7d08754186186113ffffffffffffeaabaeb3eb3ec6c36fed9bfe6e7d97967f7
  | 5, 6 => 0xfdfdb5eff7b7bfdffefffdfd55542e03f04801e07e0600f3fffe4aadb20affffffffd4c78702e78e0bda2af9e79c7bb0000254493350000000008cd99984b9b6e6e5999659559d8003c0028a000c0030c00c007f807faa4bfea7fa8a7f87ff
  | 5, 7 => 0xf0f05cf1c17bc55f3cf3cf77fdfd6fdffe6f5ffffff7dbfbc3c177c745ff157cf3cf3df800024080024200000000101ffaafffffffd4fffffff0fffffffb5f6dbb7fffffffffe6f77749736dffff332cbbbf3bfd7d5bf7fd9bc7fffff9e6fe
  | 5, 8 => 0x3333da3248c8d3234934530200009020000000000000040001540000000ac0000003c007ffffffffffffd5575d67d6700006d54937d400000000acfbbba4b9b6f6f799965ddf9d80001314205e51554514c3ddffffdbf7ffdbdffffffffefe
  | 5, 9 => 0xf0a05cf1c179455f3cf30f77ebebf1fe8fb7febff9ffff6ffffe4aadb20affffffffd4c7f807faa4bfea7fa8a7f87fff0505cf0817bc55f14f3cf77ffff6fdfff6f7ffffffffbfbffff6aedb20affffffffdcc19986d1820646199861aa189
  | 5, 10 => 0xffff92ab6c82bffffffff531fe01fea92ffa9fea29fe1fffffffffffffffeaabaeb3eb3fc7c1af6f91346efdf79e6fc44440000051320000088a005ffe1ffebafff9ffe79ff9fffffffffffffffeaabaeb3eb3f7007faa4b9a87fa8a6d87fe
  | 5, 11 => 0xdcdc6dfdb77fe88aa2a8eaceaaabd1fc0fb7f4158159f50d555523c0176fd43c03f3fc1800036aa49bea00000000567ffff92ab6c82bffffffff5300000000000000aaa28a60a63fc03fd525ff53fd453fc3ffd5445be6d91207fedb2986fc
  | 5, 12 => 0x1e1e0b9e382f78abe79e79eefc301734605ed1574d3ce3ddff807faa4bfea7fa8a7f87ffc0c025c59337044c30c28cedfffffffffffffffffffffffffffe4aadb20affffffffd4c7e7e1af6fb9bd6efdf7df6fe
  | 5, 13 => 0xeeeeb7efff372eeefbcaacedffe1ffebafff9ffe79ff9ffc44452040032340000091480ff82ffaa4bfebffa8a7f9ffffc007d54977d4dd514fb0fff99984b9b6e6e5999659559d80001b5524df5000000002b380550000b400000015800000
  | 5, 14 => 0x888825cdb3350cccb2420cede1f8b9f3c2f7cabf7de7deefc3c1f7d74dff157cf3cf3ff8000262840bca00000000523000048100048400000000203ffff2556d9057fffffffea6333309736ddfdb332cb2ab3bffffc955b6415ffffffffa98
  | 5, 15 => 0x23239202488012304d051011ffff2556d9057fffffffea60cccf68c923234ccd34d54c4fffffffffffffd5575d67d67003348324848d002490052020000000000000aaa28a60a63fffedfbffedefffffffff7f7fffc955b6415ffffffffa98
  | 6, 0 => 0xcccc25cdb7372cccb2caacedff41ffebaffa9ffe79fe1fff7403b5525ff53f1443f83fbe66792e7df9b9e6679e55e760000254492240000000008c95555fffff4481ffffea61ff03c3e9c3afa90ea830c30c322aaaf47f03edff87e07e7fc3
  | 6, 1 => 0xffffb7efffb7bffffffffdfcaaabd1fc0fb7f4158159f50d5557a1501f6ffc1403f3fe1f879ae79e4bdeaafbef9efbbfffffffffffffaaaebacfacfdd996f9b6e6e5ffb6db75bf803fc02ada00ac02bac03c006eee92e6dbfffeeedb7ffeff
  | 6, 2 => 0x50140300304445b46490000eeebaa60e63fffffffffffffbbbefbbfbb8787d1871f421d5061861844ffffdabb6ccafffffffff733ff55fffffffa9ffffffe1ffc03fc02ada00ac02bac03c007c7c3efef9bfe6efdf79e7ff
  | 6, 3 => 0xcccc25cdb7372cccb2caacec6667b4649191a6669a6aa6255557a3f81f6ffc3f03f3fe1fffffffffffffd5575d67d67fafafffffb7fcffffff3cfffe1e0b9e382f78abe79e79eec3c3e8c38fa10ea830c30c227f807faa4bfea7fa8a7f87ff
  | 6, 4 => 0xfa00ab6802800aeb00c000000042082408000000000113fc03fd525ff53fd453fc3fff8782e78e0bde2af9e79e7bb000000000000055514530530aaabdbfd2ffffe1f81f9ff9c0001a1500d65000000002a1ffffffffff535ffffffffffc
  | 6, 5 => 0x199984b9b6e6e59b96d9759fbfeabfffffff53ffffffc3ffd5557ffffd1207d7f5a807e4ffccffddb7ff6ffdb6ffaffe01f80152c00540155401c00155540000176fc00002b3c01c44476ffd91207e7f92907f4
  | 6, 6 => 0xff00ab6802b00aeb00f001e1e0b9e382f78abe79e79eed5557a3f81f6fe82b02b3ea1800010820902000000000044ff55fffe97ffffffd4fffffe1ebf461c7d0d75418619e113bbbbfffffcdcaaabae22ab37fffef7df6fdffffffffffbb
  | 6, 7 => 0xffff92ab6c82bffffffff53198004a892e6a1988219419dbffffffffffffeaabaeb3eb3ffffffffffdbdffffffffffeff00ff5497fd4fa500fc0fce0000000000000aaa28a60a6155540000176fc00002b3c01ffaaffff4bffffffea7fffff
  | 6, 8 => 0x3300224800900249005001fe01fea92ffa9fea29fe1fff33309736dcdca2228a22a33007f8055b4015805758078000fafa30f7e843aa0eb0c3088aaaa00000bb7e0000159e00c17fc02adb20ac02bac33c000782d1870b421d5060061844
  | 6, 9 => 0xfffffffffffffaaaebacface1e1f461c7d08754186186113fffe4aadb20affffffffd4c0787f7af5ffebd5061861d67aaaadabb68000fffff530731f5f5bdf7d2f79fffffe79eeffeabfffffff53ffffffc3fff87d2e78f4bde2af9ff9e7bb
  | 6, 10 => 0xccdd25efb737bccef2cafced99984b9b6e6e5999659559d83c3e8838ba00ea830c30c207f807faa4bfea7fa8a7f87ff888825cdb2240cccb2420ce911114bdf64481f9fe4a41bd3777697bededefe3f8bf3f7300000000000002aa8a298298
  | 6, 11 => 0x5551453053151506bdbe4481bbf7ca61bf337349736dedcf332cb3af3b0000000000aca00000000003aaaadefbe8200fffff530f706667b4649191a6669a6aa624cc8b68c923210ccd34d40c4800036aa49bea00000000567
  | 6, 12 => 0xa0a010a14000055f3c53053001fe0156d0056015d601e003ffffebfdbf6feaabaeb3ea1fffffffffffffd5575d67d67f0505cf0817bc55f14f3cf76aaaa00000bb7e0000159e00f7557b7fa5fffff3f43fbffbffffc955b6415ffffffffa98
  | 6, 13 => 0xdddde8ff27dbffcff2feffa7fff5ffffffff9fffffff9fffd7d7f3ff1feffc3fa3f3ff1fffaffffebfffffffe7fffffddddedffb7fffecef2eefeefebe1f9eb8ff79ebe79ff9fefd7d7f3ff1feffd7ff3ffffdf7667feedb9b97fedb6dd7fe
  | 6, 14 => 0xfffffffffffffffffffffffff5f5bdf7d2f79fffffe79eee8283f3ff08803d7ff14c3fc7fffffffffffffd7f5fe7fe7aaaa1201680000f03f030031bb99dbbb6ffedf9b65fd5fdf5757b3fe1feffd3fc3fbff9ffe67feedbffb55451565567
  | 6, 15 => 0xffaafffffea40fffffff0ff9fff9fffbefffdfff7dffdffffd57ebf81f6fffff53fffedd5447feed91207fedb2987fcecec7dfdf7372ddfbedbaffc6060b0608091822618628627ffbbfffffffdbffffffebffffffffffffffffffffffffff
  | 7, 0 => 0xa0a01401c02000503c030071f9f8fbfbeeffd99d75d5dddfffffffffffffffbfeffbffbfffffd7fb7edffd7f5fe7fc3a8a87dfdf2240ddfbe530ff9fffffffffffffffffffffffffd57fffa5fffffff53fffffd5000b80481200780a01803c
  | 7, 1 => 0xffff92ab6c82bfafebfcf501ffffffffffffffffffffffffd7d773ef17effd7ff3fffddfffffd7fb7edffffffffffdbfffffffffffffffffffffffffffffffffffffffffffffffea802480000003fd4514c14c7efefefffbffffefff7fffff
  | 7, 2 => 0xffffffffffffffffffffffffc1c0b9e382660abe79a71eeaaaa85c07e09003c0fc0c01e7faac95502415fffea7ffa98fcfc7dfdf77fe88aaaa8eacfe1e1f9ff86f79ebff9e79feffffffffffffffffffffffffffc47feedbfea7fedb7f87ff
  | 7, 3 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbbbefbbfbbfd7d4955b40147fffff9e298ffff96ebedb3bffffffffd75fffffffffffffffffffffffffffffffffffffebfaff3ff3fff84950a24147ff9e7fe298
  | 7, 4 => 0xffffffffffffffffffffffffffffffffffffffffffffffffff33ff76dffdbff6dbfebfff8782e78e01142af9e79e7b8eeeeffffff372fffffdbaffdfffff5fedfb7ffffffffff6fbbbbfffff898bfffff6ebfe55007fff491207ffea2987fc
  | 7, 5 => 0xfafafffffa268ffffff3cff955552556d0001555d6000003bbbbfffffcdcbfffff6ebff7fffffffffffff777df77f77fffffffffffffffffffffffffeabfffd2ffff5558159f59fc3c173c705ef143ca3c33d1fffffd7fb7415fffffffffd8
  | 7, 6 => 0xddddedffb7ffff8fe2fcffcffffffffffffffffffffffffcccce488922024ccd34d544455557ffffd1207777da10774fcfc5cf9e57beddfbefbef77feabfffd2fffff5f81f9ff9fababffffecdc3fffff4e3ff7fffffffffffff777df77f77
  | 7, 7 => 0xffccffddb7ff6eecb2eeaeefe1e0b9e382f7889c71c59ccffffffffffffffffffffffffffffffffffffffd7f5fe7fe7ffaa92ab6c800fffffff0531fffffffffffffffffffffffffbfbfffffdffbfffffefbfffa7a3e7ee3bdf6afde7df7fb
  | 7, 8 => 0xfff0def1c5fbcfff3cffcf77ffffffffffffff5fd7f9ff9fc3c04285000a0028a2830007fffef7df6515fffffffffb888880501b02400c032020069fffffdffdff7ffffffffffec444720c803234c0d00d14c0fafafe7fe3fdfd0574567d63
  | 7, 9 => 0xccccedffb7372fcff2daafedfe01fffd2ffa9fffa9fe1ffffd13ff725ffdbff653febffffeeffffdbfffffffb7fffffffffb2ef6f93bffffffffdb5f9f8fbfbeeffdbbf7df7dffffffffffffffffabbafb3fb3ff8049000240055000560000
  | 7, 10 => 0x50502e78e010000514000520eeeeffffff372eeefbcaaeedfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 981 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 981 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 981 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 981 then wireAt i else 0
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
  | 6 => 28
  | 7 => 361
  | 8 => 185
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe445f51fcae589de8b6f02ed3960f1fd2cc6d5db0165148a4750577a1e5f1caa1d039e39d3164fe9aef8e7b97bcf9fc779c3eb175a14cd671c0fdb46aebe5e559dc7d0d4992edfb47571cdb3d83a5a93a68245238e63b7b2493e8a91d1aefd010c158f0100087bc0c7a1ccd059781af
  | 7, 0 => 0x2592bbe823f4142323bd7fd62398168023622185228d49a22272cfa321811b9d21758c3321462e59213bcf5820e552502095c482208cecac202c095d1ef776ca1e9c7e4d1dd37b561d9eec041ad303bf19a37236195e111b1931313f18780cfb1677a1761634d81614cb53df130cb9c812f79db512ba189012344f22122445001137c776101383e80f3ad1d20eb4685e0e602a860d69f8b30d16d6460cd142340c51f0e90b20270b0adc3d6a0aacf1fd0a8dbed60a27a3d709c3bd870975d7d2091783d607c4f17b07c3f6b6074f5184060a6a3f0575471604f27c6e04bc78390469870f045d2b9c04597f0c01dfd2d500fe0bba00ddacaa00ab292d002bd691
  | 7, 1 => 0x5b2b97465a42c99259cbb91359b50b98592b844c58abd5f6562a450e562127cf548979ee543f07e953f4d42853ba1c82510572814fee32ef4ddd2f934dcababa4d51dbb64a4638e349d14abc46f7d7e646a5bd27452fd3f8449cab7f447f0811421dfd19420439e541c9edef3f341a963f30f0a73d79f0be3d6446dd3d53b7463d0d0d823c5a87423b54e5a03abf5c353a13611739b588833926d0fb391876fc37235dc336fff84636e9b4de35ab76f53575812333ad0e69330fd5ca32f7a626327e91ab3202a6772eecde952e44bd4a2e06bcc32dc2b55f2db8c1c32ca043cc2bb7946e2aa9d01f29689b0728370b722795f4ba27531fb926cf67d32699e792
  | 7, 2 => 0x890870db882df26787b34bc386b263aa85d32e13846045eb84288f378422344c83d55b4e83b1fbbd81f6aa92817ed133800163fe7fefb15a7ef40c837ed72b9e7e36f1407e1a41d17d6d98b07d3698b97cea26557bfd909a7b3c6fc47b35cfc17ae5581c787d4dbb78273e6272ba791d728c1df77261ed79722f1a60717cb6c070c409cc70c3ad05705096566dc9ac696da735336cd6c8606c85ab036c236a166c15e9156bdbbe3f6bc734426ba53ddb6a9dabb869ff3b9a6889e073679e9220679d2e7c65a0717364b2fce3640b0b2163e0daa3638280e962ccf2c4617e618d60fd27c85f7f5aa35e7a48b85e542e935d81b6995d2738d75c19f3645b72c709
  | 7, 3 => 0xb794ab69b7599c14b73af671b6b87180b53d267fb3a760c3b1bad7c1b12b8a76affadb47af44bdc4af12edf9af03fbbaad3c9579aaab4b85aa66fef0a920185fa8a488f4a890d603a7732e94a750c4cfa728727da6a5973ba637c91aa5d11986a4bc5e18a48c7509a454e127a431885aa2d6c9e2a20951b7a1aa2898a13f0550a11d15f3a11191f4a0b572ea9ee8402f9edeaffc9ec525f09e937c8b9e57715f9e2165459db7aeba9d693aad9b69b2ca9a8f70539a3a2cdd9a1f0441985979a397acbdb197457b0a97033c9d95c5ea9c928f374991a252bb905fae468eec82708eac1c1c8d6196138b7973b78b4205528afb01f28a6c67b389a8159289602e07
  | 7, 4 => 0xe270f368e13c4d92e102f5a9e0c3e70de0943642dfcc4edcdf9f142bdf752a01dedfcd84dede42f7debad3e1deaecad4de6f68a2de4dcd44dc7deda3dc3ecb7bdc1e7956db89aee9db640746db57d808db4e918ddb2c0f0edb126aabdaeafa2fd8bcdf0bd7d56081d7494f29d70629ebd4faffb6d4f9c91cd4d75b0cd4c3fe82d40fa247d3a96ad8d2f411f7cffe75a4cf1008b0ced66d1aceb9b6ddcdf784aecd88a925cd221a8cccf611f9cbc0b069c9544dabc952a32ec8f6e72fc8894cafc8844109c412c2bac3569fdbc25b691bc1816788c16ce0f6c03691f8bfc0ef26bf9eb5febe31eb63be28080dbdde9a4abdb64b1ebd0f724ab9042b79b7a087e6
  | 7, 5 => 0xffa51c9eff27f417fef5b678fd9364acfd0dbf9cfcef2995fbb3eaeffb7b65c8fb48ea22fb3647f0f9fde3c6f9b23920f905cab7f882ce78f6934b7bf6819ca5f5fe56ccf4119e02f3cf99bdf371a3e4f2426102f1558e16f128040beefdf988ec3446d8ebf8ab0bebc13645ebbf6fd7eb5b6847ea43a18ae8d49d57e835be74e804970ae6d02b6de5ba54d6e53c10bfe444d4e2e43165f4e2e37376e2e25028e2989782
  | 8, 0 => 0x455186bb4518904744fac76444bce07c43007ac441063c8740fbaa5140c7e7073ff68f7c3ef803273eeef4383e95daab3dd234a33d5b38783b7a38d33ad1ad2e3a93fdb63a5d6d8d375cae6736a4a3bc3674907335758c3a353ad8eb31cd2cc22eaf12402eada9342dbc729b2d4e2c012b44983c298a64c92946da27281f543524ebbc02237eb47f22a83ace227957f721bca9591dedaf2f1b5837d81b23c1681aea0a4d1a017ca4166637bb165c071915d593211583786213753dcd1203cd3d0fccaf800e0eabe20e0815b50dd52f760d82bce40a318f1509d68ccf07db97c8060e483705dedabf053879fc0449746d03b7b6530373a72900e490f200e34df1
  | 8, 1 => 0xac905a35ab2c30bba873edcca787170ba4219285a31aba409f665d639e6b37349db428559be8037b9b53d30199a889eb988a940b96d0746a95cf9faa9422854892e93b1e9222e7708e6174548cbc55858c564a1f8a5c003187eccaff86ca8c498552cf1785096e75847d64f584515c627df89e587b9511f57a73dcc5762e800a75835276757c98e9748f851c73ce2ab671ed8a39701cc08b6ffad12e6fe334a96fdeeb236dbc6b376992b6f7687be4eb686b79bd67fd978d6673a3f364fe0ced62c0d36d61acaf406123ef4760e2837260b4fdac60800df65d931383586cdc5d56f6dacc563eb45255eec6f453064a725169f3c250a5f51e4999d4f8475dbbe8
  | 8, 2 => 0xff1600c5fbb07c3ffb7dff07f7965a78f4d53b27f4062968f3b5d1abf110d2ecf0cb414af08bbb4af023cf4befced22eecdca221ea6b2033ea52f08fe2a438f4e04b7191def13f23ddcd5c28d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d5785759d33ae6d7d3360f72d20732cdd12c9509d0a04b2ccf539ec1ccf7257bccaea0ebcaea6e3dcad798a1c6961c3bc5d12534c57106b6c3c94e1ec28895cfc2838668bffa6377bf203be4bf043721beaa9bedbc493651b8d96746b8c5c946b873dd03b5f3d32ab2f317fab1c03c6daec60e88ae13f666ad8c860fad2b887facd12ef0
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10000080100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x6a6945255654959
  | 7, 1 => 0xa55559a556a95556
  | 7, 2 => 0x565596a556545956
  | 7, 3 => 0x5925565558256519
  | 7, 4 => 0x5a55aa56a6655596
  | 7, 5 => 0x9551aa6595a699a5
  | 7, 6 => 0x1516565965855556
  | 7, 7 => 0x569666655445a964
  | 7, 8 => 0x558595a59a665455
  | 7, 9 => 0x5955948555656555
  | 7, 10 => 0x5a895699556569a9
  | 7, 11 => 0x19569
  | 8, 0 => 0x5aaa565699aa6695
  | 8, 1 => 0x99999aa9a5559699
  | 8, 2 => 0x659659a55955a596
  | 8, 3 => 0x9a9a669655596559
  | 8, 4 => 0x6696966999a69596
  | 8, 5 => 0x299565955556a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 51 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 51 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_656 : ∀ i, 656 ≤ i → i < 666 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 656 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 666 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 z6_96) (range_split z6_112 (range_split z6_128 z6_144)))) (range_split (range_split (range_split z6_160 z6_176) (range_split z6_192 (range_split z6_208 z6_224))) (range_split (range_split z6_240 (range_split z6_256 z6_272)) (range_split z6_288 (range_split z6_304 z6_320))))) (range_split (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 (range_split z6_384 z6_400))) (range_split (range_split z6_416 z6_432) (range_split z6_448 (range_split z6_464 z6_480)))) (range_split (range_split (range_split z6_496 z6_512) (range_split z6_528 (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))))))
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
private theorem z7_2464 : ∀ i, 2464 ≤ i → i < 2480 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2464 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2480 : ∀ i, 2480 ≤ i → i < 2496 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2480 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2496 : ∀ i, 2496 ≤ i → i < 2512 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2496 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2512 : ∀ i, 2512 ≤ i → i < 2528 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2528 : ∀ i, 2528 ≤ i → i < 2544 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2528 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2544 : ∀ i, 2544 ≤ i → i < 2560 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2544 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2560 : ∀ i, 2560 ≤ i → i < 2576 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2560 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2576 : ∀ i, 2576 ≤ i → i < 2592 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2592 : ∀ i, 2592 ≤ i → i < 2608 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2592 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2620 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 2608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2620 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640)))))) (range_split (range_split (range_split (range_split (range_split z7_656 z7_672) (range_split z7_688 (range_split z7_704 z7_720))) (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800)))) (range_split (range_split (range_split z7_816 z7_832) (range_split z7_848 (range_split z7_864 z7_880))) (range_split (range_split z7_896 z7_912) (range_split z7_928 (range_split z7_944 z7_960))))) (range_split (range_split (range_split (range_split z7_976 z7_992) (range_split z7_1008 (range_split z7_1024 z7_1040))) (range_split (range_split z7_1056 z7_1072) (range_split z7_1088 (range_split z7_1104 z7_1120)))) (range_split (range_split (range_split z7_1136 z7_1152) (range_split z7_1168 (range_split z7_1184 z7_1200))) (range_split (range_split z7_1216 (range_split z7_1232 z7_1248)) (range_split z7_1264 (range_split z7_1280 z7_1296))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1312 z7_1328) (range_split z7_1344 (range_split z7_1360 z7_1376))) (range_split (range_split z7_1392 z7_1408) (range_split z7_1424 (range_split z7_1440 z7_1456)))) (range_split (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 (range_split z7_1520 z7_1536))) (range_split (range_split z7_1552 z7_1568) (range_split z7_1584 (range_split z7_1600 z7_1616))))) (range_split (range_split (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 (range_split z7_1680 z7_1696))) (range_split (range_split z7_1712 z7_1728) (range_split z7_1744 (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 (range_split z7_1840 z7_1856))) (range_split (range_split z7_1872 (range_split z7_1888 z7_1904)) (range_split z7_1920 (range_split z7_1936 z7_1952)))))) (range_split (range_split (range_split (range_split (range_split z7_1968 z7_1984) (range_split z7_2000 (range_split z7_2016 z7_2032))) (range_split (range_split z7_2048 z7_2064) (range_split z7_2080 (range_split z7_2096 z7_2112)))) (range_split (range_split (range_split z7_2128 z7_2144) (range_split z7_2160 (range_split z7_2176 z7_2192))) (range_split (range_split z7_2208 z7_2224) (range_split z7_2240 (range_split z7_2256 z7_2272))))) (range_split (range_split (range_split (range_split z7_2288 z7_2304) (range_split z7_2320 (range_split z7_2336 z7_2352))) (range_split (range_split z7_2368 z7_2384) (range_split z7_2400 (range_split z7_2416 z7_2432)))) (range_split (range_split (range_split z7_2448 z7_2464) (range_split z7_2480 (range_split z7_2496 z7_2512))) (range_split (range_split z7_2528 (range_split z7_2544 z7_2560)) (range_split z7_2576 (range_split z7_2592 z7_2608))))))))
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
private theorem z8_960 : ∀ i, 960 ≤ i → i < 976 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_976 : ∀ i, 976 ≤ i → i < 992 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_992 : ∀ i, 992 ≤ i → i < 1008 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_1360 : ∀ i, 1360 ≤ i → i < 1372 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 1360 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1372 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496)))) (range_split (range_split (range_split z8_512 z8_528) (range_split z8_544 (range_split z8_560 z8_576))) (range_split (range_split z8_592 (range_split z8_608 z8_624)) (range_split z8_640 (range_split z8_656 z8_672)))))) (range_split (range_split (range_split (range_split (range_split z8_688 z8_704) (range_split z8_720 (range_split z8_736 z8_752))) (range_split (range_split z8_768 z8_784) (range_split z8_800 (range_split z8_816 z8_832)))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 (range_split z8_896 z8_912))) (range_split (range_split z8_928 (range_split z8_944 z8_960)) (range_split z8_976 (range_split z8_992 z8_1008))))) (range_split (range_split (range_split (range_split z8_1024 z8_1040) (range_split z8_1056 (range_split z8_1072 z8_1088))) (range_split (range_split z8_1104 (range_split z8_1120 z8_1136)) (range_split z8_1152 (range_split z8_1168 z8_1184)))) (range_split (range_split (range_split z8_1200 z8_1216) (range_split z8_1232 (range_split z8_1248 z8_1264))) (range_split (range_split z8_1280 (range_split z8_1296 z8_1312)) (range_split z8_1328 (range_split z8_1344 z8_1360)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 63 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 63 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282061489564207467348052963512811520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [13, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102250__k11_aux

theorem PEqualNP.Outside.V_meta_102250__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061489564207467348052963512811520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282061489564207467348052963512811520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102250__k11_aux.upper, PEqualNP.Outside.V_meta_102250__k11_aux.lower⟩
