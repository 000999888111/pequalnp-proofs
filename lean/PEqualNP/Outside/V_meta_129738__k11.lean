import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129738__k11_aux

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

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0x555555aa555555aa555555aa555555aa555555aa555555aa555555aa555555aa
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x1122112255aa55aa1122112255aa55aa1122112255aa55aa1122112255aa55aa
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0x550a550a55aa55aa550a550a55aa55aa550a550a55aa55aa550a550a55aa55aa
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x111122225555aaaa111122225555aaaa111122225555aaaa111122225555aaaa
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x5050a0a5555aaaa05050a0a5555aaaa05050a0a5555aaaa05050a0a5555aaaa
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x5102510255aa55aa5102510255aa55aa5102510255aa55aa5102510255aa55aa
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x10102025555aaaa010102025555aaaa010102025555aaaa010102025555aaaa
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x11111122555555aa11111122555555aa11111122555555aa11111122555555aa
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0x5505550a555555aa5505550a555555aa5505550a555555aa5505550a555555aa
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xf303f300ffffff00f303f300ffffff00f303f300ffffff00f303f300ffffff00
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x51015102555555aa51015102555555aa51015102555555aa51015102555555aa
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_25
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (9, 1), (17, 1), (9, 8), (17, 16), (25, 24)]
def r1sG : List Nat := [0, 0, 0, 9, 17, 9, 17, 25]
def r2sG : List Nat := [1, 8, 16, 1, 1, 8, 16, 24]
def mpG : Nat := 0xff
def pool6G : List Nat := [27595584372993]
def xsM : List Nat := roots_25.map (· &&& dom_25)
def goalM : Nat := goal_25 &&& dom_25
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x8e20a9927ec46b9e6d8c2b0c
  | 3, 0 => 0xe0be1cc3c0299e3da14886458e20a99253974dfc
  | 4, 0 => 0xe0be1cc3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0f0003008080808000003c0c0c01010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0x1a33d01c74c164633
  | 4, 0, 0 => 0x1a33
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 26 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xd02fa8f807f807
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc43ba21919e6e6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 8 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 8 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_25 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_25 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_25 == dom_25) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_25 goalM u ys) : RunD dom_25 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_25 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 3 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 5 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 5 0 = true)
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
  scr dom_25 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_25 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_25 roots_25 goal_25 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_25 goal_25 := by
    have h0 : isConstB dom_25 goal_25 = false := by decide +kernel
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

end S_25

theorem low_25 : Lower dom_25 roots_25 goal_25 5 := S_25.noCircuit

namespace S_43
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (2, 3), (2, 10), (11, 3), (35, 3), (9, 8), (11, 10), (42, 10), (32, 33), (32, 40), (35, 33), (41, 33), (41, 40), (42, 40)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 35, 9, 11, 42, 32, 32, 35, 41, 41, 42]
def r2sG : List Nat := [1, 8, 1, 3, 10, 3, 3, 8, 10, 10, 33, 40, 33, 33, 40, 40]
def mpG : Nat := 0xffff
def pool6G : List Nat := [12142057160961]
def xsM : List Nat := roots_43.map (· &&& dom_43)
def goalM : Nat := goal_43 &&& dom_43
def NN : Nat → Nat
  | 2 => 1
  | 3 => 4
  | 4 => 5
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x6d2f00a9
  | 3, 0 => 0xfad0a7b0647909fb27c2dae925dca539
  | 4, 0 => 0xbc0e117b3869959f36835fef27c2dae91f1843b4
  | 5, 0 => 0x3869959f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c30300000f0ff0000000f00c0c00000000a0a00000a0a00f0000000ff0c00000f00e0e00000a0a
  | 0, 1 => 0xf0ff0f00000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x5363504354334323
  | 4, 0, 0 => 0x5739485734873240543357434
  | 5, 0, 0 => 0x85734
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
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
  | 0, 0 => 0x93786dbfe3a4924071e41c5bf3e4f3e4
  | 0, 1 => 0x1bffe40
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x378ffffcb920000346d346dcb92346d
  | 0, 1 => 0x3fffc00
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_43 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_43 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_43 == dom_43) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_43 goalM u ys) : RunD dom_43 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_43 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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

namespace S_45
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (4, 5), (4, 12), (13, 5), (37, 5), (9, 8), (13, 12), (32, 33), (32, 40), (37, 33), (41, 33), (36, 44), (41, 40), (45, 44)]
def r1sG : List Nat := [0, 0, 9, 4, 4, 13, 37, 9, 13, 32, 32, 37, 41, 36, 41, 45]
def r2sG : List Nat := [1, 8, 1, 5, 12, 5, 5, 8, 12, 33, 40, 33, 33, 44, 40, 44]
def mpG : Nat := 0xffff
def pool6G : List Nat := [49672051818753]
def xsM : List Nat := roots_45.map (· &&& dom_45)
def goalM : Nat := goal_45 &&& dom_45
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xa346280f
  | 3, 0 => 0xdbc04406a111dd0c9ad1e48f8b512b7f7b31cf6c4a7d59661f3a0dda
  | 4, 0 => 0xa69388dd9cb7ad5d90d2d7508b512b7f80b37b3d6d6501a257d932202b4b1183
  | 5, 0 => 0x90d2d750
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x8080000000030300000000000cc000000cf33000000000cc000000cc0030300003333cc800000cc0222200002222
  | 0, 1 => 0x333300003300cccc000000003030000030388880000000303000003030ccc00000cc0111100001111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x9303368330733603605343033023
  | 4, 0, 0 => 0xd3a84e3a04d3a0403603da054d30c43a0b43a604
  | 5, 0, 0 => 0xd3a04
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 46 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x8840a8402e5bf840d1a457bfd9e4d9e4
  | 0, 1 => 0xffe4fe405687d840a978f9e4261b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa0001a6de400e5925fffe5921a6d
  | 0, 1 => 0xff92fe005e871a00a178e592e592
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_45 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_45 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 7 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 7 0 = true)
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
  scr dom_45 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_45 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_45 roots_45 goal_45 6 := by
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

theorem low_45 : Lower dom_45 roots_45 goal_45 6 := S_45.noCircuit

def isoMv_51 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_53 : Lower dom_53 roots_53 goal_53 6 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

namespace S_47
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (9, 1), (2, 3), (2, 10), (11, 3), (35, 3), (4, 5), (4, 12), (13, 5), (37, 5), (6, 7), (6, 14), (15, 7), (39, 7), (9, 8), (11, 10), (42, 10), (13, 12), (15, 14), (32, 33), (32, 40), (35, 33), (37, 33), (41, 33), (36, 44), (38, 46), (41, 40), (42, 40), (42, 46), (45, 44), (47, 46)]
def r1sG : List Nat := [0, 0, 9, 2, 2, 11, 35, 4, 4, 13, 37, 6, 6, 15, 39, 9, 11, 42, 13, 15, 32, 32, 35, 37, 41, 36, 38, 41, 42, 42, 45, 47]
def r2sG : List Nat := [1, 8, 1, 3, 10, 3, 3, 5, 12, 5, 5, 7, 14, 7, 7, 8, 10, 10, 12, 14, 33, 40, 33, 33, 33, 44, 46, 40, 40, 46, 44, 46]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [51879698563329]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 52
  | 5 => 391
  | 6 => 287
  | 7 => 25
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbd16717f0d2f00de88fd8f4decade02d8cda1f1d2b07c6ed22b45c1d17f2b7fc93ec97bc3df5023c0fd576eacebd891a336aa00a0633ece9bfbabdf96dbe71f919e7ebf9000db948b13affe8aea20a4891920eb879ce92383a20f23820992227f5f0ee671c325196da36f2c6d4530b26b85212b6258e5f35bdaf1535aca380a56337bc85323cb9e4687bdea462c0dde3e4638303c4c62803ab410582c915bdf269a7a211e998c5817f64892158e1e5414807ae313d8188c104963920be4abfc0b7f6c9f08c4963e074b2fe304feda59
  | 5, 0 => 0x2f42ba392f1977502deb890a2cde324f2c7ddd602bd85e3c2a70e4d02a1166e82a05c55e29fb7ad329e387c629c0660628bc15492800360327a6843226d2191a25de69f025bcf4cd21cebffc21b641102156b4952008ff501fa3a18b1eda4da71ead1b7f1e5763081d67f77f1b8af34b1b4085a11aa6f51a199592e5198af83218dd5d5318cf6efa183d1b92172f4eda171b592b157bb9f21510fed214ef6d5d149a1db614301c2413f7efef13ee7a0412a342c4114cd54310b14c030f8615460e2ecf0c0cfd36fe0cefb4670c678d7c0c16e1300a0561d809e9bf3609d1063809c361cc081b8f11058fe465057dac7d056b8507051d966a02aaf12c023cffdf
  | 5, 1 => 0x606c85b35fc496ca5f40a30b5e495eb15c59b22a5c16f0fa5b3f2d405b3ce16f5ab8edb05a1d4a6f58deb35257f7ddac57a14468578f3b9f57708a5756fbf2055309da0c5211296251a5e67b5119d11f50db0a0c504383644fd3ed3d4fb1a4e84ea806234e7e3d654e69fea14dbc82424d70eb764c921bc44af207c84a880bbb49ff73a348bdf19b48b7199d483f416b47aa8dd8472985db470f545d4666209f465417d646273e5d459891d34557fea744b15d9044a13d1e44363c4044003fab429c5b8742879f0241de6b44419f89023fb0a4863ba04c27394ce7f238821eb737720eb8372a9f95371896cc36e4258f3197e35e3157e15f314c31cc2ffcba19
  | 5, 2 => 0x8757185086d32491867ce0f085b90cd783c878868338758a833344db821294d17fa6dc4d7f9836f87d3d64517cf540ed7ccbb1937c7dcf637c1ba1ea7bf397f27b32c72f7b0f546c7ad765577998e81578fd1a2078b5aef678ac52a5786d8b9277388b8e770e328a76ef9e7f76a4439775d782a174d1507e74b2041f7344437f728d54bd721c8b4e7050732170499b236f130c416ea1d5e36e72b8436e059f626e01e3476df8a2256db9bfe36d7b1e896b9134b16b665bae6b0d96d669f6105167d2b180669de33066802bd0662a7e0464f23adc64b0ba19644396d66351d3b363426b3f6258e5f362162dd561dde3ce611226aa61092e8e60e1678560df6978
  | 5, 3 => 0xaea0cd70ae73dcb9ae56e995ade30876ad97e301ad675019ac96a6adac1f1ac9abae90adab8006afa933cd05a927a646a835d8cba7622e39a72ed2e6a70030baa6b92cbca5849371a4cfe5d7a3c02c39a3b3bd6aa3ae2370a25a1b03a14cab3fa103b5d79fbc9ef99f5ecd239e9b53f69e5c61f79d7d970e9cb1171b9b67e9f39b236b859a1fd64398ac17c6982961c09725645b96a6f38c9627034095988afb9528a8f29420a01693fbddea929daf0091de0a8691b61dee9110d5a08f2e7f598ecee64b8e78881a8e3064b68daf46b28d7e08278cee3e768c433b9f8c322c8f8b65bc408aac01c58a9c25a989bf725588bd780e88ab3e398873e90b88495653
  | 5, 4 => 0xdbd590bdd98186fad975ad84d9248029d848e27cd78d664ed760cc7cd72e22c5d62f346ed5904dc3d548dea0d52a6487d488eee9d4683e24d44c9f33d3addf92d265aa47d262f0cdd0917d70cdddf4eccd2b8a7ccc6a28b0cc253580ca4986c1c8df2cc5c84e71eec7110009c6a14aaac5c4c33dc5c1d166c54be91ac5132244c4c7f55bc44398a1c41a0c26c3fca8fbc3c9388ac3bfa4c3c2c07ae9c2894aaec1d63109c155fc66c0db3a12bed306cabeb7e5e1be3b731fbe108a12bd7bdb4ebd2b0c81bca2d123bca066bcbaea11b7b9844959b7453f1eb717f80fb70a2e66b6a3f7c6b606f8e5b3af2ee9b371c3aab2c03c32b2b85cc1b1ef0574b0ddff9f
  | 5, 5 => 0xfac9e0cefa8700bdf9f82bcdf9a1e66bf95958b3f92a73c5f8fcbf9af823fef6f7d7714ff7bf9541f6f39cd5f6a5d941f6161cb7f60afbecf5bf8373f49badb6f42a1bd8f3147394f2e6fb38f2586c80f1dc0847f0fe24e9f0a565fff0a277ebf07a312aef9ccd54ef9107a7eefb0bf2eea3818fee8cbe39edf22c48ec198860eba1334aeb8f2a81eb1517f9ea0b7785e9932b91e8bd0804e86dbb98e7b08ef1e6f05935e69f2c6ee69c4d86e56ab578e547c4e6e48a8095e4845faae4685784e44287ece43552a9e3f455c6e3bda8dce330404de27c933de1cca139e1bb71e2e186cacce14790c3e12349bce0e3001ddf7fd912df1319caddfd62dfdc82ad9b
  | 5, 6 => 0xffbce903ff581883fda5d19dfcc33ed5fbe11ec6fbd7d172fb1fdd4b
  | 6, 0 => 0x388ee98c3865a6a33654b14c3645a9003602a4dc35ad773a35330ced3468e68433bd142333196ed1315a125c30e710b830d6ffe22fbfb5e12f3d66202deb890a2d532f8b2ac1145c2a8e380129ce8d8627ff330127a3925b26e19bf923f7e92423941d5b22bc7a4a21de4b082156b4951facb8561fab471f1f7033c91e8492181e3545ac1db20a241b02b49f19fcdcbd19e066be18441d5114f99a1c14bc681a14abc54612a2c9fe117b9b0a115886ef0ffda3820f49110e0e7023560d8eb3d30d8a78630af1ee9b09e86dfb09c790d60909185608a447d606a6168f06619de20641460f058fe46505427a1e053fdb7b0514ee4f0352024a030151790248eeed
  | 6, 1 => 0x73f775a673774c1c735d5bff7337818971f6c4627167d63b6f76ad576eef96c16dfce96c6d13ab906cf5da636ce020e06bf371d96bca2ef06975341167cd6ed1675f6d7267243b1367219c70662cdfd165194fb7643bcb12626ee82d60e5074d5f8491825f507eba5e850c2e5b9f66a55ac8c95f59b5b701573077e956bc4dd35580c9555551b95154ddcc1a53f7bec4532edde4520a4c4050ec74e04f45f8dd4f36a8fa4ded6c714d81105f4bd3ce554b8a6aaa4a9c29114970cc8e4617139e45e89c5645dc8d8145812a0a443e8d7143f6592043aa6ef042be05b741de6b4440f974af408997123d84d0243c699caa3be104923b28c1d23adc66a73940efa2
  | 6, 2 => 0xae3515a6ac6dc0fdac515e29ab087c5aaa98da92a892be35a8640d78a835d8cba8076183a7be4e76a7a8cba9a6112537a590bfd8a58c2fe5a4695ff7a3c02c39a3ae2370a38149f7a37fac28a2db35a49fa9b1759d6ccf699d28767c98fa57c196ac916196a6f38c9669057396166340958f6af291de7b0e9169f2768f6d2d8d8f21860d8eb098a68ea63d668d56c5b38bed52b38a2872cb89bd03a787659d58870a39e186e3004086a4ad49855cdd6b84db3f7784b26fe5847ef6828338758a819f81f980538a1c7fa40e6c7f3856a27df175d97dd7502b7cb1d1a97c7db6987c1ba1ea7b0c15be7a2ae74278fd1a20779a9dc6759fbe6d752a9aed7459c629
  | 6, 3 => 0xe2354b11e19511cfe14790c3df321008df139509deaec489de5a4849ddfd62dfdcbcbfbbdc5b3683dbed0874da8bdfaeda4f4c87da270f2eda20d53fd975ad84d8bda17ad7c2ee4fd6bab829d6b34f7ad4683e24d3ae3228d22b5c18d1e22b2cd0d157b6d08351f3cfed79fdcfd813ffcf99e309cf73437fcef53eedcd6708c2caa52767c8dab24bc7195db3c70e3ce8c3f7eecac20ac5b3c066cd23bfeb6912bfbf85dbbe9f478ebe3b731fbe06c66fbdcaf761bd1ea264b98a0a69b970fc94b83c4765b7e37ecfb79f8e82b751b9acb6f4b333b5e2d600b56b9880b4931f91b37fd439b317d927b2bccb01b0b497b9b0ae5d8cb0165ac6aed0c2c4ae73dcb9
  | 6, 4 => 0xff34a24cfea6b6d9fd811e5cfd31b98dfb6b3818fb2154dffb1f86a4fae6c8c2fa8c0fccf9eea73ef93e1e1ff71d06d6f47f6ff5f2f29695f1ebed43f04eb8d2efe9e852efb05c7bee03d179ec224d2aeba23452eb07a135ea4fba2ae9b9023ee9475e4de8457dafe7a11462e7827e65e4de95fbe412e5d9e36264dd
  | 7, 0 => 0xef3886a8e9475e4de2354b11ddfd62dfd975ad84d0d157b6cec1e1d5cb56f506bcaa8a54a7be4e76a2db35a4983672418151f4be7f3856a27bde9db26bca2ef067219c703c6da0a33c08d0233b576e7914f99a1c1016d69b07f2e62c058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55aa000055aaff000000ff00fefe0000aaaaa8a800000000f0f00000f0f0aaaa0000aaaa03030000ffff00ff000000ff
  | 0, 1 => 0xcccc00008800f0ff0000f0fffcfc00000000f8f80000f0f0faf00000aa00cccc00000000ffff00000000cccc0000cccc
  | 0, 2 => 0x50500000505555500005555f0f000005050f0f00000f000fca800000000fa000000fa00fefc00000000f0f000000000
  | 0, 3 => 0xecec00000000fcfc0000a800fefc0000aa0055550000aaaaf0f00000ffffaa550000aa55ffaa0000ffaaaa000000aa00
  | 0, 4 => 0xf0f00000a000f8f80000f8f8eecc0000aa0000ff0000ff00fafa00000000fafa0000fafafafa0000f0f0faf00000faf0
  | 0, 5 => 0xfffc0000ff00fc0000000000f0a00000f000ffa80000ff00aaaa00005555ff00000000ffeeec00000000eecc00000000
  | 0, 6 => 0xffcc0000ffccee000000ee00a8a80000a8a8f0a000000000cc8800000000f8f800000000faf000000000fcfc0000f0f0
  | 0, 7 => 0xcccc0000fffffff00000fff0ffff0000aa0033330000000000000000fffff0f00000f3f3fcfc0000fcfcffaa00000000
  | 0, 8 => 0x50f0000050f00000000fcfcfecc0000feccaaaa00000000cccc00008888ffff0000aaaaaaaa0000aa000f0f00000f0f
  | 0, 9 => 0x550000ffffcc880000cc88ff000000ffff0e0e00000e0e333300003333f0f00000fff0030300000303cccc0000cfcf
  | 0, 10 => 0xfffefe0000fefeff550000ff55550000005500e0e00000e0e0eecc0000eeccaaaa0000ffff00000000aaaa
  | 0, 11 => 0xf1f10000f1f1fefc0000fefc00ff0000fffffefe00000000cccc0000ffccffff0000ff00ff0000000000eeee00000000
  | 0, 12 => 0xeeee0000eeeef0a00000f0a0ffaa0000ff00ffff00001111fcfc0000ffffccdd0000ccddfc000000fc00f0f00000a0a0
  | 0, 13 => 0xff00000000332200003322e0e00000000000000000ffaaffff000000550f0f00000f00ff000000aa00f0f00000fafa
  | 0, 14 => 0x550000005500000000eeeef0f50000f0f5ffee000000000f0f00000000cccc0000c0c0ccff00000000aaa00000aaa0
  | 0, 15 => 0x333300003300aaff0000aaff00aa000000aa55ff000055ffaa000000ffff030300000000f0f0000000f0cccc0000cc00
  | 1, 0 => 0xeeec0000eeecfcfc0000fc0000000000555555550000ffffcccc0000eeee0f0f00000c0c333300002222ffff00000303
  | 1, 1 => 0xffff000055555555000000000c0c00000000333300003030fca80000fca8f0f00000c0c01133000011330000000055ff
  | 1, 2 => 0xf0a00000f0af0f00000f5f5aa880000aa88fffc00000000ffff0000fa00f3f30000f0f0faf80000faf855ff00000000
  | 1, 3 => 0xfff000000000fffc0000fffcfcfc0000a8a8ffff000000ffff000000f000cccc0000ccfffffa0000000011110000ffff
  | 1, 4 => 0x30300000f0fffff0000fcfcffcc00000000cccc0000ddddeecc0000cccc0f0f00000a0ac0f00000c0f0cccc000000cc
  | 1, 5 => 0xffff0000f0f0ffff0000eeeeffff0000cccccccc0000444400000000ff00ffaa0000aaaaf0f00000f0fffaf00000f0f0
  | 1, 6 => 0xf0000000f111100001111f5f50000f5f5aa0000000000003300000033aaaa00008888ccff0000ccff000000003333
  | 1, 7 => 0xaaaa0000a0a0ffff0000ffaadddd0000ddddfffa0000fffa000000000f0feeee0000ccccfff00000f0f0ffcc0000cccc
  | 1, 8 => 0xffff0000ffccff000000cc00ffff0000fff0ffff0000fafaffee0000ffee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x903081a4190d03184060d0217406031601406150a024140a02004061303024060d1202406110302406100f0240d0e02004060d0c024060b0a024090308074060503044030201004
  | 4, 0, 1 => 0x30802244061120024060d23024062202014060d21024060d20024060d0e02406031f0240d031600406030201419100a184061e03024061d030240603081c4060d1b02406140a164
  | 4, 0, 2 => 0x60d3202406310a0240630230242f2e03024062d0a0242c0d030240d22020040603082b42a030802406032902406270a02406102802406270f024060d26024100a16004061025024
  | 4, 0, 3 => 0x60d2235406150a164060d22164063433024
  | 5, 0, 0 => 0x6030a4416509060343165420603084150919081840506033f163b50903023c00538063408025093e12080253d06200802509060302015090603081650603023c3b509063a08025090639223553806030a02509370336025
  | 5, 0, 1 => 0x6030851505060308024f50919034e18509061408165190308183b54d061b08025090608024c5420603444b509064a08025090622024950906034802509060802475090630220250639030246509064503025080240003b5
  | 5, 0, 2 => 0x91b0802005060308020155a5903024b50906140a025061b08023b506585308025060d2e030250906391202506030a0257500060d220240906560335509550308545090610023c50906530816509390e020053d060352025
  | 5, 0, 3 => 0x60d610302542060d0302538060308025091910081850623030a0250906604302519060d030253d06080240509065f08025060d03020455a06140a02509065e200255a0308025d5065c03080250906035b02506300302445
  | 5, 0, 4 => 0x65590308025060d03023b506033f023b5060a02403b564060308025090816400053d030802005090622083550906631b02509063f02405060816403b509060362025090603163c509062052025390d0302005100802003b5
  | 5, 0, 5 => 0x1906100a02509660802005390302003b537060358025061b080250509066808025090d030200509033f02005030816003b5090a0240005091939031850906664e02506030802465060d0367025066608023b509063902175
  | 5, 0, 6 => 0x90603026e506586d080250906520240509200802005030a02003b5060308026c50906391b0256b0603080254206100a025090608026a55a6903080250919030a18509061b08165062008023b55a0603430253d061008025
  | 5, 0, 7 => 0x6030802765090802730050903720200509067508025060352023b50910081600574060308025060802733b5060372023b50603710802506390d0316509061b0a0250906103f025061008163b50906220870506030a026f5
  | 5, 0, 8 => 0x4206084440509100a02005090603027a506590d03025090660024b50d03080200509790802005090678024053d0639030250006030201406100a023b5061b024b3b5090308187753d06030f025090352020053d060308165
  | 5, 0, 9 => 0x90378020050906105202509066608165063903163b50903087e7d509060d03165380603024b5060378023b509064e024050906033f16509060a16405091903087c5193803081853d06030a025060d0302005060308027b5
  | 5, 0, 10 => 0x60d0302495090639200250906660a0256506030a0250919030818506034e023b50906200816506030a163b580060302495420308440050906390e025060343024455a590378025093903160055a590802405090603027f5
  | 5, 0, 11 => 0x906081673509060372165420603088450659100a0250906107802509061b080250906200a025060383023b5090608028250906030281509034e0200509030a160050906032502506030a02415030802003b50006140a024
  | 5, 0, 12 => 0x60d03020150906104e0250906100a165066303023b5090614024b509063923025060d0308165060308448555a061b080258006390302506100a02005061b3f023b509060328025090639210250906035216542061008445
  | 5, 0, 13 => 0x380603330250906037816538066608025068a08023b5090302490053d06030802509060302895093003020055a591008025060d030216506030802885060302493b509060a0273509060387025063003023b509068603025
  | 5, 0, 14 => 0x2f060d03025060d03021850906034e1650906033f02509063108025060308163b54d06030a025000d0302004420639034458f0603088e5090602738d5090603028c50658080240509068b03025098a080200509060367355
  | 5, 0, 15 => 0x8f06030a1650906200802506390d220255a5939030250358080200506024b403b55a060d03025930603080255a060a024055a590308165090692030254206030a44509030816005060d03023550906910802506030802905
  | 5, 1, 0 => 0x906300316503024b003b5990603080255a030a02005091903184b506030802985061b08024450906080297509065e030255a59030a02506100a021650906960802509060367955064a08023b509024b4000594063903025
  | 5, 1, 1 => 0x5a06037202509068a0816509060d220251b0802003b55a9b030802509061b024b50906039a025066008023b5090615081653806080240500100a020040610580802509060316495090603520258006030802542066008445
  | 5, 1, 2 => 0x910024b00509069d03025380308020050610024b3b53806034e0259c0308026f55a06100a0250939220200500060d031643d0627080250960080200506560d0302506035b023b5063922023b55a06080273506100a02185
  | 5, 1, 3 => 0x420603434450906164b405060308023b5099e6103025060d030244506390358025060a02444053d0603024b50906430240506631b023b5063f02403b50603580816506030a02505420603084453d19030818506050d03025
  | 5, 1, 4 => 0x940603080250603164b3b509060383025091966081850908a1020055a06030a16538061008025060d2208025090614780255a5903080250903a002005060343023b5093761030259f06030a0250903080200509060b08025
  | 5, 1, 5 => 0x9061b3f025061b08163b5061408023b5a5061008025090603a40250903164b0050006100a16459030802575090603a3025090666024b5030a024400509034302005066808023b509060802a25033f02003b58f06030a025
  | 5, 1, 6 => 0x906a808025095308020055a59140802506390302015090639221650608024473509060302a75a6060d03025060372024450914080200509066303025090620024b509066008165065308023b506391b023b509192008185
  | 5, 1, 7 => 0x906023c40538063903025090610164b5030a02006f54d030802ab50906600a0259e060d030253806030816506100a02445aa0603084450906a90802509061043025061b0a023b506030a0284506103f023b5065c3903025
  | 5, 1, 8 => 0xad060d0302537060d030250906024b7350371080200509190352185090603ac1655a063003025
  | 6, 0, 0 => 0x955060308026000603580802542060308023b60919030802006ad090639030260937063903026ad09060308166091906034e0260937060308166000906030816506033f08023b619060308023b6ae0906030802609065603080260906030802706099e063903026
  | 6, 0, 1 => 0x6100a0240903b108020060919061008026000603024b3b50906030802b06005a06030a02509060308024460906670802406090603087e02609060802403b64d060308023b609060302164b60906690308026000906024b40542090308020065aaf060308026
  | 6, 0, 2 => 0xa60906030802609060308027d60906030802b365a090603024b609060308026f600090639220250906030802b260903670802006090603080285609060302184b609030802003b600061b08023b50906030851026420906100802606036708023b6000903024b005
  | 6, 0, 3 => 0x906396103026420906390302606220308023b609065908024064209060308166099e06030802609061067080260906390d03026091906390302609061008023b609190603081660906b503080260906030802ab600090610024b50906030802b460038060308025
  | 6, 0, 4 => 0xaf090603024b606030802003b6095903080200609190308021860006030a02445060308023b50609190603081860006033f023b506590308023b6420906030a0263d060308021863d09060308026091906030a02609060802400060922030802006af06030802446
  | 6, 0, 5 => 0x9060302444b6090620080218642090660080260906030a023b60906030802b6606390d030802606036758080269c0906030802609060308027760906390367026090603080241609063903023b60906036708166096506030802609060308163b600090603164b5
  | 6, 0, 6 => 0x90603023c50906033f08026091906030802609b906030802609060352021860906080216406090622030816609060308168e609b8060308026093e030802006061b0308023b609061008020063e060308023b619380603080260906030802b760906591008026
  | 6, 0, 7 => 0x5a420603080260903080216006094d060308026420906034302609060308160060009080240005090659390302606030802163b609390308020060906590308166090622030a02600060802403b50906610308026420906030802606390308023b609060d0308026
  | 6, 0, 8 => 0x90603520802606030802183b68f0906030816609060308023b60906030802bb65a090603780265a090608024060906030a0200600030802003b5090603b10802642090603084460009190308185090659030a0260906080218406090603ba080260906390302006
  | 6, 0, 9 => 0x9aa06030802609060336080260006390d0302500061008023b55a09030802006090e03080200609bc0603080265a060308023b65a09590308026093e060308166af0906037202609069b03080260903080218006090610080216609063903024960009061b08025
  | 6, 0, 10 => 0x60308163b50009060a02405af060308023b60906590308026420603080244609063903021665a09061008026000906081640509060308028e6003d0603080250906675308026090610080218609063903081660009100802005093e06030a0260906120308026
  | 6, 0, 11 => 0x6030a023b5090603081816642090603024b65a065903080260009390302005090603081654609060802444060009030816005af09030802006090603080200609190603024b600063903023b50906030a0216609060308025060009060d03025000906033f025
  | 6, 0, 12 => 0x90603bd08166090603080249609030802440060903087e020060906030a021865a090639030268f0906030802609060308021765a0906030816606030802443b60009030a0200509060358080260906390302356099f06030802609063903021860009062008025
  | 6, 0, 13 => 0x9030802006f6090610080244609061b08023b60906030802846000906100a02500060d030802509061b03080260906030802bf6090603024b3b6093706036702600090603520255a0906030a02606030851023b60009060802735be090603080260009061008165
  | 6, 0, 14 => 0x9062203024b60955060308166065903080244609060308027c60042060308445093806030802600090639031650919066608026090603080216609c00603080260906563903026ad09060802406af090603081660937060802406060308023bab609030802007d6
  | 6, 0, 15 => 0x9060308021860906390302446005a5903080250906030844166ad09030802006093703080200609060308025460009030802005c109060308026093e06220802609a5060308026ad060308023b6000906030a16537060308023b6af0906030a02600060308023b5
  | 6, 1, 0 => 0xad0906100802609370610080260906030802576090603bd080260906c303080260906200308026090639220802609060308025d60906030a024465a09060308026090603024b0060906033f023b609060e0308026c209060308026090603080235609065903024b6
  | 6, 1, 1 => 0x42090608024060000060d030240906230308026093e0603024b60906030802956ad09068a080260906b503081665a090614080260919060802406a6090639030260906210308026c409060308026000906030249500090630030259c09030802006
  | 7, 0, 0 => 0x90603080200609065903080260906220308026090603670802609060308023b600090603024b542090603080260919060308026ad09060308026093706030802600090603080250906030802446000906030a02500090639030250009060308165af09060308026
  | 7, 0, 1 => 0x90610080255a090603080260906030802186000903080200500060308023b5090603080216600090608024050906390308026093e060308026
  | 8, 0, 0 => 0x9060308025
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30c24440f90fa224ffcfe664c0c04440c68c7f80c9cde664093dbbbf06f05ddb
  | 0, 1 => 0xb44b6060c6fc7fdbf6c24440c6cc7fc0cf8de624b4424040fff24440b44b7878
  | 0, 2 => 0x3032001b3632199bc6805d80c68c6600f0c24440c90da224ffc24440c6804400
  | 0, 3 => 0xf4c24440f6cf6660ffcfe664363fa224c68dffbfcf3dbbbff9cfe664c90da224
  | 0, 4 => 0xc68c6600c6cd7fe0fd4fe26406fde664cfc04440cfcdffe4cfcc7fc0cf8dffa4
  | 0, 5 => 0xffcfe664f0020000c08c6600f9cfe664c9c05ddbf902199bfdc24440fd424040
  | 0, 6 => 0xfd4ffa7cf90fa224c0cd6660c0804400b0424040c6c04440cf804400f6ce7fc0
  | 0, 7 => 0xb44ffbffff8fffa4ffffe6644bb00400000dbbbfc68cff87f6cf7ff8f9c24440
  | 0, 8 => 0x3072005b000d3bb8fd4ffa7cc9c04440b44b6060ffffe664c9cde6643973807f
  | 0, 9 => 0x63dbbbfb04b6060f90fbbbf3943807c4bb48787c68dffa409308007b44bf87f
  | 0, 10 => 0x199bffcffffcff3fbbbf30020000c48c7e00fd4ffa7cc9cdffff000da224
  | 0, 11 => 0xc6bc7f83ffcffffc06fdffffffc24440b44ffa7cffffe664f9020000fdc24440
  | 0, 12 => 0xfdcffe7cc08c6600f9cfe664fff245c3f6cfffffb67b79fbf00f2220c68c6600
  | 0, 13 => 0x6f0444049848604c4804400000da224fff25ddb39738064f90fa224c68dffa4
  | 0, 14 => 0x630199b000dba3cc6bc7f9bfdc2444039720040b44a7840b6f24440c98de624
  | 0, 15 => 0x4bb48604cffdffff00c0444036f25ddbc90dbbbf09300000c6805d80b44b6060
  | 1, 0 => 0xfdcffe7cf6cf66600000199b363fbbbfb44ffa7c397300784bb48604fff2c447
  | 1, 1 => 0xfff25ddb36320000304200404bb40780f0cf6660c6887c0002b005830000199b
  | 1, 2 => 0x39438064c68c7f9bc94de264ffc24440ffffe664cfbc7f80cfcdffe436f24440
  | 1, 3 => 0xff824400ffcffffcf6cf6660fff25ddbf90e2200b44b79fbffc24440023dbbbf
  | 1, 4 => 0x931803fffff7ff8fd424040b44b79fbfd4b78783973806486887d80b4425858
  | 1, 5 => 0xfffe7fc0fffffe7cfffb7c78b4425858000da224f9cfe664c68c7f9bcf8c7f80
  | 1, 6 => 0x70005b02300183f6be7f9bc900000002b00583c9c96460b6fb7dfb00048387
  | 1, 7 => 0xc9cc6640ffffe664b67b79fbffcfffe40001803ffdcb7c78ff8e7f80fd4b7878
  | 1, 8 => 0xfffffe7cf90b2020ffffffe4ffffffe4fdcffe7c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffe2f9112e7d06eed00000000e60c7f8001d06eed19ffffff01d06eed
  | 0, 1 => 0xa4000000e7dc7fede6000000e60c7f80e6000000a4000000fff00000a40b7878
  | 0, 2 => 0x18238012fe2f9112e60c1100e60c1100e6000000e60c1100e6000000e6000000
  | 0, 3 => 0xa4000000e6000000e6000000fe206eede60fffff00000000ffffffff00000000
  | 0, 4 => 0xe6000000e60c7fe8a400000001df9112e7d00000e7dc7fede7dc7f80e60c7f80
  | 0, 5 => 0xfe2f9112e6000000e60c1100fe2f911201df9112fe206eeda4000000a4000000
  | 0, 6 => 0xfe2ff97aa40b101000006ee8e6000000a4000000e6000000e6000000e60c7f80
  | 0, 7 => 0xa40ffffffe2fff92fff000005bf00000000fffffe60cff87e60f7ff8fff00000
  | 0, 8 => 0x19f3807f000f7ff8e60f797801d00000a4006868fff06eed01d0000019f3807f
  | 0, 9 => 0xfffffa40b7878fe2fffff01d3007d5bf48787e60fff9219f08007a40bf87f
  | 0, 10 => 0x6eede7df7ffdfe2f9112fe2f9112a4087e80a40b787801dfffff00006eed
  | 0, 11 => 0xfe2cff82e60f7ff801dfffffe7d00000a40ff97affff9112fe200000a5d00000
  | 0, 12 => 0xa5db7efde60c7f80ffff9112fff48102e60fffffa40b7878e60f1110e6006e80
  | 0, 13 => 0x1d000005bf48787a4000000000ffffffff0000019f38012fe200000e60c7fed
  | 0, 14 => 0xb7efde60c7f80fff0000019f00000a4087800a5d0000000006e80
  | 0, 15 => 0x5bf4810201d06eed01d06eedffffffff000fffff19f00000e6006e80a40b1010
  | 1, 0 => 0xa40b7ef8e60f1110000f9112fe2fffffa40b7efd19f300785bf00685fff08007
  | 1, 1 => 0xffff9112fe200000000000005bf40780e60f7ff8e60878005bf48787000fffff
  | 1, 2 => 0x19f3807fe60fff9200006868fe200000fffc1100fffc7f80e60c7fe8fff00000
  | 1, 3 => 0xfe200000fe2ffffae6006ee8fff06eedfe2c1100a40b7efdfff000005a2fffff
  | 1, 4 => 0x19f3807fffff7ff8fe200000a40ff97aa40b787819f0006da4087e80a4006868
  | 1, 5 => 0xfffc7f80fffb7efdfffb7878a40b1010000f9112fff06eede60c7fede60c7f80
  | 1, 6 => 0x1d0006d5a248102fe2fff920000000001d0068501d06868a5db7efd00048787
  | 1, 7 => 0x1d06e80fffffffffe2ff97affffffff0003807fa5db7878fe2c7f80fe2b7878
  | 1, 8 => 0xfffff97afe2b1010ffffff92fffc7fedffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 197 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 197 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 197 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 197 then wireAt i else 0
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
  | 4 => 55
  | 5 => 239
  | 6 => 192
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfec3d510fea6b6d9f5c3594ff34057a5ef5b67adeee15b11e7ba5403da04109ad5eccc7dd4163964cbadd61fcb497b92c8df2cc5c276ceefbd5a6b15b919d0fdb6adc005b1736844b147c088a99efb47a3b6fa0ca14cab3f9d3a7e7094f193a291874f778ba93893848e62357cc044f47bf397f279707f7271a0ba2c6d5f121c69fac2df696745956772f45c5ecf57ec5c49a02155e1ae7f552dc36e4ec6d8214c9fad57465263a945eccc2d3fe072d63c73134f34b71e9b2e4f2cf928776ffc276698611e5763081e3545ac1639fe2214e091c913bdc78e1046214e
  | 5, 0 => 0x3e7d55563e3f5d3f3e034dee3c07bbfd3b576e79397b98933876355837d3d353379b5c4c36dcd79e35a2d593359eac3d34024d1d3313a6f1319f5b86316be1b130b2c7b42a1e13e329a459d528cce7d72619c5da259c1331246b0ba3230353b72210b0c222065d022114de4c1f4b77d61ee6a7561e8492181e2cc11c1e0a5f821d3f517d1d09f6e11ba8bf201ada32851a720e0c19fcdcbd19a50bc1199250a1198e650018874a9718441d5117fd4681176a4d491755a4a515d6ddb414a26e8512598feb11fb318c118dabdf10e3b3d21016d69b0e10540d0cf639770c5bfe770af1ee9b07f2e62c05b9a97b045edd9f032650b70291f4ec023a23f0011105a6
  | 5, 1 => 0x8014894d7ff9d2b47ff5184f7ef8698d7ee12b0b7ea3bc387bffd7cb7bde9db27b1449747aece97f79a5edcf781cbe1675ebdde2742d5f5c740e052372b374e8723a9d637167d63b713e2e747026a4b66ed965846ed4925d6e3dbf6c6d8d93916cfeecdb6ce020e06a51b0296a11d464693590696813567f675f6d72665f90e96595cf74642fcbf1638bcb0a60df8e6f5f9de47a5f2dddd25e81c4ba5e79f2c15b85baa159f23d66584a78265813077455de5afd5575390f54ab889954070b674f0d476d4cf6d8ee4bfc22cd4b791dd44aab46044a24966348dd25c24617139e45bf42a243f6592042fd278e42c4c112428755954213ce15420af5e6408a4be7
  | 5, 2 => 0xb921ef8bb625d094b45caaf1b2bccb01b287cf08b21bdb38b1020c94af68f4fcaec4eea5ae3515a6add169b0acf24c17acce6adeabd1ca72aafb61ecaa98da92a88f50f4a8608824a81a0eaca6d3aec4a617fd35a6112537a559302ca4695ff7a42759f1a0d17ad1a0a3e1659f8861879e7f84ff9e105a449d3a7e709cc5f8c49bcdf1409a420a77994d0ae798fa57c196ca2dd59620fa17954fc74a94f567e694c31c5a94a4042f9464901492112a3591de7b0e8ea63d668e49ee388dda91888d56c5b38c0fe4ea8ba938938a8959b287e9e3518704d20d865d09f1860c74478601a457843f48ec8368e06682bcaec58276a9408255320d8181f1af80878d26
  | 5, 3 => 0xfed4d303fea6b6d9fe0991abfc8a108ef79dbb1df6a1ebc0f2f29695f1068356efb626a1ef3886a8eee15b11eb8d48c3e8f032b6e83f4450e3503fede14a81d3e0c2ec00dfb156bddde198c0ddb8521ada976febda4f4c87d82db564d6413f02d24569e3d22b5c18cfe76057cf3f81cecec1e1d5ce853c34ce5da098cdbdb488cd1d3097ccebb1b2ccb19334c8d7902cc8b0b57dc6a69a68c19da270c0734fb0bd1ea264bc5c9e7bbbd3fe5bbab5a457b9ac7b62b99cb93cb970fc94
  | 6, 0 => 0x6199633c60b6234c5f4d2f345ec168625b639d455929e4ca585976c0578aea2556115ce053e31fd350ae33c7506e7f2e5014fdb04cf6d8ee4c7768a74c178a7049ad0c0e460f770542c4c1123fd7d3593f84ea353f42ac8c3eeadb903e90d48d3c6da0a33c08d0233b576e793752c90a37397a4e33ec86d533214405303e70de2f9f757d2ece6e812de94cec2c66de412ba0e59d26cd203e246b0ba3242661d821c360111bd883b61bb76bd81720d1bf14de6d04137fdc2e12550207112d08c510c838451016d69b0bf0396e0bde243f0b6ff5ef0b6c025409bd6021097b2278094bde3807f2e62c075a67fa0628cfec058847cc05616d1d02b33bc601264663
  | 6, 1 => 0xae962dd4ab477426aa0e7879a848e060a82e3c32a7cbb452a617fd35a568b28ba3a686d7a0165d289f60e1949dfb7ec59db35b619d0893a99bc5e5059b5d598898cbe07998c5d9dc983672419774e46f94f567e694d83cf5934b6f31915af28d8f977ff88ebfa1028e7b60388db76d598d9cd6c78b160d918aafbc5e8a37eba78a25308789460207875bfda48151f4be7ffebd7f7fec20777f380d357df55b907dd631057cf4cfdc7c8fff5c7c3a39737bde9db27b86ccb67b34c34d794e7baa78e662fc7855a1387620d9db7436c2fc71a7226171992480708ba28370854d276e3dbf6c6cee0d7a6ccdcd166b6a5fa76b4aab856a6fe81766e558d164d1e9f4
  | 6, 2 => 0xfe6d716efae0e8cefaa79ad1fa629f43fa30de8bfa0b22b5f90255f4f69f542df5a92930f3adac55f34f8eabf323c4bbef3886a8ec8120f5ec19ac9ceb7fc965eaf55d81e7e3654ce35cd0e7e34654cee1e8a0f2e1ccd6d3e1995486e179e4b7e0c2ec00e0afa190df16e2f0dde198c0dd60eb97dba82c2bdb303c9fda976febda47afeed88bb121d628af5ad42991b3d37ae575d2ad1fe8d223bf7fd1fce4d0cfe76057cfc0bdb8cf0cd2a7cec1e1d5cc33711ecb56f506cb17515eca851d4cc8bf8533c8a5e75ac6174aa0c1d923f7c13068fdbd1a7810bcaa8a54bc9aaea5bbd3fe5bb9c6c625b942854cb8b5244fb784616ab6522288b2fcac0fafefa4c1
  | 7, 0 => 0xec19ac9cdb303c9fd37ae575578aea253f42ac8c2c66de4114de6d040bf0396e058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1c2020032440400050800000a10100000000000384000060080800000016201c403013108010a62100000c41014098840250300805880710031084200209884029031080192621003100220082192402813108002462100b100220162014400c43248018803100800c410009188400c40288048262100244c4200
  | 1 => 0x1004058860100000061000000420000008404004288080006101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x30240c30b3ce1c028c34c30730b2891c81c71851020c2040
  | 4, 1 => 0x31c32035d654934230c35421348d2471d1
  | 5, 0 => 0x81b11475f7db51879451b6d91186dd61c6da658604114504
  | 5, 1 => 0x60475461a8c475f8946da60461445b78c6d812165451c71a
  | 5, 2 => 0x8d489b82381d11a12364412411b8d95237e289911811851b
  | 5, 3 => 0x5041147d47d811b11852065b51d6e47146c46da7db7e0618
  | 5, 4 => 0x65b62351f89b1146c474411b69a11d9141236827186d791c
  | 5, 5 => 0x35d6dc12381491f61c6c889d6248846da74465a10412211a
  | 5, 6 => 0x9986588d889461d8d811b6846948d81046db91b75b125723
  | 5, 7 => 0x201076db6d86c46d48de11b
  | 6, 0 => 0x6d861b6d86d889891b61b7d86186d86148a261b6586db6c4
  | 6, 1 => 0x6d86db1186d861b6db6db91b6e461461861b61861b6d86e1
  | 6, 2 => 0x6db51861b6d875861b61861a6187186df6d86e46d861b81b
  | 6, 3 => 0x75b6a075b6e36986d889c61b6da6d86d861861c61b6d86df
  | 6, 4 => 0x11b8db6206db62375b61861a52381861b6d86dd6d87227c4
  | 6, 5 => 0x6db6d871b6e37db6146db61b81b6db7185186048987de6d8
  | 7, 0 => 0x186d86186d86db
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 1 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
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
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 52 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 52 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_384 : ∀ i, 384 ≤ i → i < 391 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 384 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 391 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176)))) (range_split (range_split (range_split z5_192 (range_split z5_208 z5_224)) (range_split z5_240 (range_split z5_256 z5_272))) (range_split (range_split z5_288 (range_split z5_304 z5_320)) (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)))))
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
private theorem z6_272 : ∀ i, 272 ≤ i → i < 287 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 272 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 287 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 25 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 25 → Z 7 i = true := (range_split z7_0 z7_16)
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

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcc00cc00cc00cc, 33, 35)] (by decide +kernel) (by decide +kernel) low_53

theorem low_59 : Lower dom_59 roots_59 goal_59 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xc0c0c0c0c0c0c0c, 33, 35), (0xf0f0f0f00000000, 3, 35)] (by decide +kernel) (by decide +kernel) low_25

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (9, 1), (17, 1), (4, 5), (4, 12), (4, 20), (13, 5), (21, 5), (37, 5), (9, 8), (13, 12), (17, 16), (21, 20), (52, 20), (25, 24), (29, 28), (32, 33), (32, 40), (32, 48), (37, 33), (41, 33), (49, 33), (36, 44), (41, 40), (45, 44), (49, 48), (52, 48), (52, 60), (57, 56), (61, 60)]
def r1sG : List Nat := [0, 0, 0, 9, 17, 4, 4, 4, 13, 21, 37, 9, 13, 17, 21, 52, 25, 29, 32, 32, 32, 37, 41, 49, 36, 41, 45, 49, 52, 52, 57, 61]
def r2sG : List Nat := [1, 8, 16, 1, 1, 5, 12, 20, 5, 5, 5, 8, 12, 16, 20, 20, 24, 28, 33, 40, 48, 33, 33, 33, 44, 40, 44, 48, 48, 60, 56, 60]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 4
  | 4 => 73
  | 5 => 172
  | 6 => 104
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xb44013c1b3ab53c778e8b59439089277
  | 4, 0 => 0xdb932cd9d7971c4ad63c94aad18cad03d022dae7c8eb90b7c6df5636c597a2a7c3da6590c12e304bbe72f14ab8ca6219b85af67ab2d261f0b0a38f6face271baac27682aa131571a9fc8b45d9de5a3d19a552fde94ae6cd89042b7ca8f331a9b8d2d5f0c8c4955068bf961838853d118876658647abe15f87138def7710638db705e582c7033d6306fc4f8706cdf979a6c62479d692d966865551e3b619cebfa5ecdd89c420a186634f072893167326a2fa1174d2e86fb752d5fc81b2a4125b329ca837929a7c5f722f19fbd1f3945681ea0965918b0a623161492ec104fccc50b7a391409168a72089928a20864e05607ba40840780d65006d30d85048e2fe1
  | 4, 1 => 0xfbcfbbb0f95e184ef6589ed4f5ceb791f1a81650f00f58e6e7c77054dcd46d44dc58fcbe
  | 5, 0 => 0x45e1359242a2c0f13e676c4a3d6246363cbadfe03b4961f73af4c4c33a30566539cf872038ee14b93756cc6834ff09cd33376457332349f43061f6792fc9476a2f5693992d90787c2d75a4bc2814908f26c975ef2459b3dd232fc9c822404483212a70981f1c4f881d4f08361bc9c084199b7a7917bbe0f916ea8b0616d150a613de73d9137d629612cf4390129d336e1268c0be10c8f0140eee23ac0ec247640e9d63980e6b72860db01a610d5c232d0d06bf160c5e63ea0c3e6a9d0be2aabb0bc19a610bb2573e0a105bd40977acc5093cfdc108b0ea6208469acf08290f7805dabe7f04e62d6304d0caa403be1bb9028c40660180eac001625b2a00ee2cec
  | 5, 1 => 0x9d7924d99bb309bc9b96cb269a2536c999b3aab89842dd1697576bb997573ec594a121dd90a9ca658ff29ea88e0dc83f8e0619a88dd4b4b88ab9da2f86455b4a846bc04584546dd47dacd7cb7dabd18c7be6bcae77af806476e72beb76d077ef7695c8eb7629245c6f8b9f756e6b9f0d6dd2effe6cbbb0a86c37b165693c00fa69199e3b67677b4b660bcb1664665671643a68bd63fa52db6342677d62c60e2e614b2c48612fd11a60b1cc8c5f5e0a175ec55b085e48fdea5d07bd7f5cdb1f7d5c0a1c075b70bc4b5b15046059d0a460595974a1590bacf059029daf57affcbb57395e095500b1ec512557e8500822904fc90dfa4edda1504a60215d49828455
  | 5, 2 => 0xfc896c6efc3740e6fc32a69efbad86e8fad6f669f93aee55f2c64b38f0394401f00af468ece555f1eaa2270ee94676d9e8bfcd5be6640ba4e3117ca0e263fd54dba92861db36ca74d64c85aad56c3b23d3a62006d0383336cc8000f5cb44a55fc2cce36ebcb4a1aab5e23bc2b5bb4a25b4259603af09a469ae70f55aad2d7320ac97db4fabb5b659ab9c7bf9ab1c569dab03cceaa9df8752a535bd5ca5045bcda2fd5e87a0add60ea01526ff9f0598c0
  | 6, 0 => 0x7b4631cd7aaf7efb7234b29771add4a770235e056ed843656dca071d6c6881536b3e973e69393e0e672b1cfe66f0210863d88dfa621a1eac61c1332d5feb1bbe5ee01e1c5c25fade5b150460567a3ffc546d3160505750c14e34f64f4df4919b4c076f6a4c06e7864bcce92f48b3815a449839e444460e5c4441741443e2c35c43bf601d43bc545e42e5c3df428713274149bbcb3e500dd238ddee9538481177362be9a834d03973307e350f2fe586002e6acffc2c9b71eb2c02c2dc2678ec7325c081702561d0b823b7f5d721232dd1207b33cc207a29661eedb57f1d279a621d0b5bcc16b0a30e15d43e8b144895ee0f8258e50b696a0e04c36f20018aaa50
  | 6, 1 => 0xfdf10938fdca179bf71871dff67fc2d0f4a6a8c5f100301bed448ad2eb0c2bfde8dc0bf1e7805bbce7146636e3c1d732d614e71ecc7a8dbbc6785629c5ba9f02b79a6cebb67a6c83b5e1bd74af7648c1ae1a988cac092051ab5134f3a323d1d69bb309bc985f1bac9845e14c9443d43690f5561d8d573b618b84ec7a8aec3d6b8ab18e67857113ac8400d10c7f6599de7dce12c67d3563b77d0dd7437b80e0d1
  | 7, 0 => 0xe3c1d732c2be4c71b9bca21da323d1d6788d0285782e51cd77f453766a7778196888f6dc653667d8390efd9130ead9672f8f29321d279a621944d73e1269e6c3
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc03232303022220000ccc0ccc0cc00cc03300330333003333000c000c00cc00cf303330033333300c0c0c0c000000002222222222222222
  | 0, 1 => 0xcccccc00cccccc00011001100110011cc88cc88cc88cc8a220222022002200cccc0000cccc00032323232222222228888808088880003333303033330000
  | 0, 2 => 0xc0c0c0ccccccccd11111111111111100cc00cc00cc00cc000030300003333cc88cc00cc88cc000030000003300008888880088888803333222033332200
  | 0, 3 => 0xc000000cf332333233223322c0c0808000000003322332033223300000000cc000000cf030313100001111ccccccc0cccccc00000333300003333
  | 0, 4 => 0xc0c0c0cc000000cf3303330000000000c0c0808cccc888b333222233332222c8c8c8c088888803030303020202000c0c0c08000000003330222033002200
  | 0, 5 => 0xc0c0c0c0c4c4c4c7333333300030003000c000c000c000f333222200000000c0c0c0c0c0c0c0c0101010111111111ccccc8c8cccc888b333332233333322
  | 0, 6 => 0xc0c0c0c0c0c0c0f330333022202220c0c0c0c0c0ccc0cf3333333330033000c0c0c0c0c000c03131313111111111ccc0ccc0ccc0ccc3333333300000000
  | 0, 7 => 0xc0c0c080c0c0c080000000033332222ccc8ccc8ccc8ccca220222022202220c0c08080c0c08080000000000330033c0c0c0c0c000c000000000033333333
  | 0, 8 => 0xcccc4444cccc4444000111100001111cccccccc88888803333323233333232c4c4c4c4c4c4c4c4000000011111111cccccccc44444447232323232323232
  | 0, 9 => 0x8888888888880003030303030303333cc44cc44cc44cc47333333333223322ccc0ccc0ccc00003333333033333330cccccccccccc0003333222233002200
  | 0, 10 => 0xccccc0c0ccccc0c3333333333303330000000000000cccf333333333333300888888888800880303031313030313100000c0c00000c0f333333322222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa0801850800c100066080803
  | 4, 0, 0 => 0x161cd00416146964321c00340e58b9841e1cb174101439640200a9441e4c08040a1c01241e340914101c5094201438041e0400e4161468c4161c5094101c3004
  | 4, 0, 1 => 0xe001984161400e4163400340a1c01f4005ca9841004b15432783804321c0964101c0034161ce9641028015410700804167008041a0401b4321c50040a1cb184
  | 4, 0, 2 => 0x161c025410783804481c0894161d18040e04b1b40e2801440e04012416740154201c0804163408c40e00b9b41e1d10041e1d08040258a9841680380432146804
  | 4, 0, 3 => 0x161cb0341658b9541e1ce804501c09140e0019240e04b144481c09140a1c0144161c50c41e3409640a3401840e9c08044c1cb1841e3401741e1d180410146804
  | 4, 0, 4 => 0x167838c4101c02a416340914323408040e0401f4081c0804101c516432143964521c0894
  | 5, 0, 0 => 0x482c3b900ad03806e6143ab2c61c28f0eacb385603c6ab2cac078d00dd580b6c1c02b0161da80516983805aad058700cd45876404b28f481c080516c53072cac05875e01570b0e016a8f581d5805
  | 5, 0, 1 => 0x321438100a2c2878001580b0e596a8b0e040035603c3bf00a2c3ab00f958240eac8ab016f43bc532143ab00aa07870201580b7600aa8b0eac00350eac01874a2c381006d5a075658c280161cb174
  | 5, 0, 2 => 0x522038100aa45870201580b2cdcaac4161c080516040162aa2c3c3020145870202128f101c0805822c3812ca3c381006d5a0b0ed402800e0401b460a03ab22a2d5812c55400b0a1cb20b0f000965
  | 5, 0, 3 => 0x8a3c3ab00a0078d0201180b1aac8ac916040155101c08028b20587560145870200a2b0161e03c500983803082c3810031638b0e04028b0e0404651e2c68100b145875601438a0200c28f0e280805
  | 5, 0, 4 => 0xa1d58030a2c28d560145870200b288161c5005942d30700a005802e55180b961c028b1a1c01755600a9870a2cf070201580f1aac8aca161c0805603d5801ca645850e0140070200a2300200a985
  | 5, 0, 5 => 0x601c08036a005812c55058d0e04b28b4c1c0165602c2872ca2e0010055660b0e0402ca1e1c08050a1c08030a90587005d45851a0402875604b1851e1d5812ca00c850e01000b0e001a080e040165
  | 5, 0, 6 => 0x923c38100ac05879c01440702004a8b9a1c0805161c08012a2c3806ee95a0b0e59ba875600db85603558036a2dea60e01520b0e04b2870200b1851e1c0802cab05875659520b0a1c0280101c5004
  | 5, 0, 7 => 0x203812c800587025905871404b28010143804161c080a2a2c287140158a60e00c2a4161ce805a02c3ab9ea3c587005d580f1a040288161c0965621c08030a2c287000d440b0a1c028b0ec80805
  | 5, 0, 8 => 0x161438018a003812c61000f0e04b20b0e0402a5161c0801ca00287006103c00200c280161468041e1e00100ac0587a401458702027a8016983964161c08022a003802e61000f0e00ba0f161c0965
  | 5, 0, 9 => 0x16280802aa64787020140190e0402300eacb1b5161c080a6a20581005545850e00b299101c0805322c38100a2cf050e0145850e04b28b0e00b17560acb1530a905810055638b0e04b28f0e040115
  | 5, 0, 10 => 0x161c0805aa2e687025940010054c228161c08051a1c08030a2d887025944240e0402c9161c0965169838078b245850e0140080200aa081a1c0805
  | 6, 0, 0 => 0xc18870061400b621c0385602c3ab014d980b0e00b37693405875601800f161c0805000040702010000161c0804002c38a02016a34161d580660905877601aa301e1d58060020587020145875604016660905ab0055aa30161d5806
  | 6, 0, 1 => 0x602c3ab01559828161d580660343ab0061858d0eac0386602d88756599824161c0806682c3ab014da4b0161d596600c05810055580b1a1c08060000381006100001e1c080469405875601a8300eac0186a0c07875601800016983804
  | 6, 0, 2 => 0x602c3c056599a0b0eac03a6002c381005958281e1d5806602c3ab006d980b621c016668905875601800b0a1c0805002c3ab0259520b0eac0386603d2075601800b0a1d5805602c3ab00b5980b9a1d596600c15802a61400b5600ab85
  | 6, 0, 3 => 0x603c58d5601800b621c0805615c5b10e018049161c080561105875601980b5600b156603c5870201980b0f0d5806602c3ab0109a0b0161d5966603c3ab006da4b016c4380600c03ab006d580b7ac4380600c05872cdd6b3016c43806
  | 6, 0, 4 => 0x5870259000016143804002c3c002014030161c02d500c05b10e594000161c0174001d58030e1400f0eac038500c078d560164b016ac0156002d8a60e015847161d580600c0381006140301e1c0805602c3ab0119878b0eac0386
  | 6, 0, 5 => 0x5810055000b1a1c0805603c58756598030161d596560c43ab0061a4b01e1d5806a0c05b10e01980b9a1d58066090587565998075600b186603c3ab0059803016acb155602c6875659980b80ac015698c05875601980b0eac0166
  | 6, 0, 6 => 0x611c5875659980f0eac011600c03ab2c6140301e1d5965602c3ab00398024161c0805602c3ab013d980b0eac0116
  | 7, 0, 0 => 0xc05875659580b621d580692c05875601980b0eac016600c03ab0061400b0eac038500c078756014030161c0805603c58756018030161d580560905875601803016ac0155602c68756018000161c0804a0c05875601803016c43805
  | 8, 0, 0 => 0x30161d5805
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 25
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
  | 0, 0 => 0xc6431908fda3e610f7639d08c65f19ef089c62f7cec37b18b5208400cee37f18
  | 0, 1 => 0xfec3fb18311c80e7cee37f18c6631d08f883e210ffe3ff18cca36610fda3e610
  | 0, 2 => 0x4adf7bff311c80e739bce6f7025c19efcec37b1808806210cec37b18fee3ff18
  | 0, 3 => 0x1c00e7ffe3ff18b4208400cee37f18013c04e7b53c84e7ffe3ff18077c1def
  | 0, 4 => 0xb53c84e7f76084004ac37b18fee3ff18ffe3ff18b522d700b4208400f6639d08
  | 0, 5 => 0xb522d7e7fffca417089c2017fee08400b522d7e0001c00e7ffe3ff18fee3ff18
  | 0, 6 => 0x4add281ff763df08b522f7f7ffff9d084add0808b53c84e7f763dfe8fffc8400
  | 0, 7 => 0xb422d70000037b18ffe3fff8c6635f08b422d700000062f7b522950000037bff
  | 0, 8 => 0xf99fe2f7011c00e7ffffff18ffe3fff8b53ed7e7000000e7fffc84e7ffe3fff8
  | 0, 9 => 0xcee36610b522dfeff75f99efffffff18f763c600ffe3fff8ffffe610fee39d08
  | 0, 10 => 0xfda3f7f0ffffdfe8000019efffffff18cee31d08b53ed7e7025c080fffffff18
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe70b1842a5000000e70b1842e7ef1f7b18f4e7bdff1bf8c6a500000000e40739
  | 0, 1 => 0xff1bf8c61810e084e7ef1f7b00000000f813e084a5e4073900000000fd13e084
  | 0, 2 => 0x5affffffff1bf8c618f4e7bd02ec1f7be70b18421810e08400000000f813e084
  | 0, 3 => 0xe40739e7ef1f7ba0000000e70b184200e40739a7081842ff1bf8c607ec1f7b
  | 0, 4 => 0xa5e40739e708000058f7e7bdf8f7e7bda5000000a5000000a5000000e0030000
  | 0, 5 => 0xa503ffe6fffc201d18f4201df8f40000a502d7e05a1bf8c6fdf7e7bdffffffff
  | 0, 6 => 0x5afd281fe7080720a502f7fdffff18425afd0802ff1bf8c6e70bdfe2fffc0000
  | 0, 7 => 0xa502d7e00003e7bde7efdffb00000720a002c7a00000e7bda50210400003ffff
  | 0, 8 => 0xff1bf8c607081842fffc0000fdf7f7fdff1bffe60003f8c6fffff8c6a5e6d7f9
  | 0, 9 => 0xe40000a502dffbff1bf8c6ffff1f7be70bc080ff1bffe6ffffe084f8f70000
  | 0, 10 => 0xfd13f7e4ffffdfe200001f7bfffff8c600e40000a70adfe202ec081bfffc0739
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 88 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 88 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 88 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 88 then wireAt i else 0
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
  | 3 => 3
  | 4 => 163
  | 5 => 387
  | 6 => 217
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xb5450fda7c8ccbf647ec44b0
  | 4, 0 => 0x6670948c65d9a8586088599c5fcad3bf5e9fd9565e48fdea5bdf23685bbc41d55ad1c80d53411d9f4f2e262c4a9cd7b4491b88eb48cfe1d4478d5ea24618e4fa4587102a435da5f9413b48b43b95ecd239cf872038d702bf366e634334ab465f3354968832df7a59329ec59f31c5a063307e350f2fe586002fe3869e2e71b2532b3d49732ac917b529fd6f7929a876a429a3661428bc2f0e2678ec73253dde0123eda2822369d208215622cf205ea8831eedb57f1e9ea6231dd38e241d279a621acb552718deba491855b0d417dd735f16ea8b061042d7c80ec09ed50e4937720da8c5d80be2aabb097e969308a8aa7c069f46e30583f8af02c814c400934c9b
  | 4, 1 => 0xbd5649e8bc8b831abb902ecbba8fc25cb9f578bcb7c2476bb7627219b684e967b5392cdeb33a3109b2463874afc6c0f3af09a469aec5ee2fae70f55aae00a5d6ac1882c4abb5b659a9c8b8cda674cabda5cfa1c6a5045bcda41604c0a3c72e6d9ff790c99e609c0f9e25b1379d7924d99d73d5cf9c8da4199bb309bc9b185b4b9976eac2985f1bac970141ce9374fde59342ad618fd202798d573b618bf7714d8be3563f8aa147e086c5f40c852836a484ade32681950ace80fc5bbf807d98bd7f0f04b47a2566e9776a27e87595e57a74a86cc671f6740370ec91a070b8cd5c6fc5a91d6e3e70216bc9988e6802920767bd1b6767677b4b673f4ce5667bdafc
  | 4, 2 => 0xfef139a4fd91e127fd729ec7f8b306caf6f1bb02f3093eaef2551fdaef25ec44eeecaa84ee227153ecc9df7bec62ceb1ead57428e8dc0bf1e77e3213e76fe0f1e3117ca0e29efc95e276ce2fe1358dc4e0ccade6e0c4a04adf13c8f6dd2b48b0dcecd6fcd799fb46cc500c44cbb75d35c960d556c901ef48c544c429c458b914c407631ec2c51726be1593d5
  | 5, 0 => 0x1ed176e91db690c51d86a1561d294d6f1d279a621d0b5bcc1cb6c65f1c8cebf11c2114cf1baf13a419a9032a17346d81172fcd9a16a88b4916a34940160a9a3114dd5357147a7c801467f2e9141d3cc01269e6c3112a1e24110c0ce510ce86c310c94eb010a73359107f9fde106ef73d10542b000fffb7110f8258e50f38562c0ea122df0e40e8740dede0b90d64d7280c6e10070ba5bb8e0b19a82f0a2eb43a098448750960129e08eb996608b46d510875824b0713faa406dac62a06c3a2cc06212df705c16e6505939f650565f4670456cac803c451b9039d76370359aec102acece40241c60201904c38016333fc00f79d2900bcbe33008a0ec0005e0546
  | 5, 1 => 0x40abb7b73fb2b1113f5f4fbb3b51799f3b180c243ae67a2e3a71a0d03a63ed503a053c983959a37d3936d8113926b18c3915a45437fb6dba37f204c536fb77fa36e2929335133482347a8573341b489633d0c4133382998732e4419e32a160513294f2ed30ead967307e350f3064315630615a5730070b4c2fe586002fd45aaa2fd33bdd2f8cff892f7217c02f2887862e9f170f2e0d20c02ded78422d4848ec2c66aa872c4e62e42bfef5df2b3d49732a642a8629ee46e329cb7b772996e8bf28f2f6632722966c2678ec732657b8b62594ed48255aeae324bbec7224a59c9622d8f3922167fe622112d875207a29662068b3e41fea42e21f0301b41eedb57f
  | 5, 2 => 0x60b27d395ff845c55ed1f6b85e9fd9565e6167a25e3947a95da6ad715d9b48db5cc2ada25cc08eb45ca9c7ac5b716cf85ab70c2d596ebf9259676cd25941d7c85932887258f0f110585e9a3b581d053057aebd325745e3ac5721a19056a0aefa56434bfd55aa9cee5507004654f392c7546e513752d2167b52c5376052279ed7518d640951023bbc50698cad50679c774fbaacb84fb5429b4ef60b084e4223a54df4919b4dcd8a874c076f6a4bbd48bd4b31355e4aad3c914a7c39b048e9d5464700071a46b6ecb14663f08a4649fba445a0ae9d45816c3d44f0d19444b2cc6d446fd07743034c0242f70c7242ecb150426b12b74163bb6d413a3cf640cb0c5e
  | 5, 3 => 0x8d3afccb8ba344e08b6956188a7c6c018a1d3b22894a162a871f64d78643b84785046f548486da57841f0ebf83f163c181d81ded7fc1ab187fb1f9e47f28fc097d978ed07c759a187bb2bf037b674cfd7b00a1797aff26b87aeaaa7d79d46dd979bb647579141efb78d5bfb9788d272a788d0285785b6c3b782e51cd77f453767667766575f62abf75bc627c74b91d2273fa216e73c8ca2a7373efc472d594b571e4eea7701729616f801dd86f7e7a526e8ee7866e3e70216d4cab776cc520e56c478bbd6baedcae6b31cceb6a77781969ddd22e697132d566c8d9b066ad73996621603a653667d864138d3b635594df62b7dd0661c1332d61496fe261463ef5
  | 5, 4 => 0xb3447cc0b33a3109b3357df8b334cd4bb3074b92af7648c1ae5c315eac98901aab1d074aaa41410aaa08687ba9c8e46ba944a20aa8972712a877974fa84fb904a7f69835a6e3a354a6307d18a61b4edba55dca94a4a7f9aba4353d8fa3edf0dea23dad77a1f1cc25a1ae83eca197335da077925aa048092fa01336c99f9e47cf9f501d439ef9df8d9ef4233e9ee31f779e61307e9e607fd19c4a59bf9bb1aab09a2d28e69a0bfc69988f7d0c985f1bac982046f497e6d9799757e88396bebcaa969a0b969591cd6695646c7b94f496f19403870f915814099142797490f5561d90a7da2f908fbf908f1d567e8e27b2708d9b9f118d6d6a998d695ffd8d573b61
  | 5, 5 => 0xfb99f78ffb48fe7ffa3e475af9c1924ff71871dff67fc2d0f5e70045f2612246f1440d38f100301bedde6f3cecc74a04eca65d91ec791f78ec2e9af5ec2ac612ec24d236eadf1ffaea64aaf5e8dc0bf1e7805bbce3c1d732e2f5c5ace28d6eb0e1dd75a6e185b838e0887410defe852dd77c606ad428725ad4063ec3d2b01556d22261e0d150a6bacfa6b280ced4c182cd37041acc250ba6caf58248ca06cb65c6e466aac6b2dd55c4102e20c37ea90cc37c40eec2afd95ac234345fc1e21f57c17820aac02852debe24329abc27bdefbbe94c3bba627d15b973c515b8f97197b8ee68b6b7256f1cb5207293b4ee932cb4e9ced8b4c9272eb4135645b3ce2d07
  | 5, 6 => 0xffd30cb5fe6c3286fbd2e5df
  | 6, 0 => 0x3a331df5399ca66b390efd913903f75c37bbfe1836487f0134d6177a345536ba343d686b33054d3b327939dc32624a7831a0703c30ead9672ff1d6852f8f29322e2278742e0d20c02d89c9652d46cbe42c3cc1332b03e4a928f2ca8b278fdf81270d52a326460bbe25a9ce352527d261241d2fd822023a5521bc99d52112d87520c4ade91eb93dff1e85e77f1acbddc71a81b71a195f74301944d73e1886e88916d8fd21165524d6163e719b15bc75c7145db8a313fb8a601269e6c3121598db120450360f9c43160f85a7b30ef334200b8b0e640afefb050abea6d0094556be08f8b39005cb228a03b5e5e9034cae9301fcf0900182928b0112603d0030e67c
  | 6, 1 => 0x76ade48574dfbd38747577fd744bcd4e73c8ca2a72b1ae6f704f405f6e66862c6e62b62c6cb46a0c6c6b106b6c3d93366b5f37666a7778196a5b39836921a5eb6888f6dc6877815a6711cf2a6685bbcb653667d85f542ded5f3e9b105cd2369c5cc08eb45c2c0a365b9ff6d758f0f1105684e2c655fcae2f523d81b051b16e5150cbf8084e2ffb6d4d74c1dd4c65983e4b7b5c0b4b6e77bf4b29f2c94ab340cb499f19ae49066a9f48cb8ba9487fd2d24610d22545e6331445ab9a4844f0d19444b521f043a8c505437d8b7f433ec29143008fa742ecb150424d14d041fba8d241b06599412fc6e540bda86c40a3b3863daba10f3bf7aa8e3b801f053b6c047c
  | 6, 2 => 0xd8b6a7a5d7ca5049d57c380fd3b21256cd31d963cd133ccacc9e836fcc003137cabf3fc5c99fd69fc2be4c71c1ca31ebc0e48d2fbfbe005bb9bca21db750cc4db2b79cd3a9550c6ba7305970a6e0c42ea648151fa6307d18a5e25b97a077925a9fbd8aa89e8e17399b446f529ad404d699574d219852f4fe9744333995b9debb9591cd66938a298192bc0a07928b07269240af4b91ef9728903c8f078e8ba3f68e72be008cff9f0a8ba344e08ad419c78538e25f818a6f76817645f381357f02812471ca80e591417dffc10e7d1812c87c198fe07bee04337bdf91897b5cfe777aa3c0637a958a1579d2025a79bff56a788d0285782e51cd77f4537677e32820
  | 6, 3 => 0xff343c92fbdcfa7dfb534a36fb48fe7ffb444b6efb439ac1f908b37af66afed4f62dadc8f21735f1f05e867ae8865fd0e822043fe7ad1545e708ad03e702f0b4e6804f56e66ffdf4e66f4d47dff5a6efdff51e1cdf95c963df5c6f0ddea8d90cdda09adc
  | 7, 0 => 0xe8865fd0dda09adcd3b21256cc9e836f938a29818cff9f0a6921a5eb433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x3108020100400c420100124c4201003100a202000000a1000034004202003244c20100104c420100000061000013002201001300a20100008852000031002202002144120000244c420200048c4202001408d202003044c20191404c430100048c420100000851000000000000000000210000204c4202003100220100404c4201003100a20100400c420200244c4201000388520000214062000021402200
  | 1 => 0x1300a202003244c202000000c1020013002202002444c2020000000002000000210200000061020034085202000000a102003044c202000008d1020000000001000000a101000000e102000000e10100000021010000006101000008510200000c410100000c4102000004c101000004c102003108020200204c4201002444c20100404c42020043085202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 40 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x2040
  | 4, 0 => 0x4120c740c1452904472874073ce34b1cc2ca249207185103
  | 4, 1 => 0x6431da2836585cb30a24a1d60d51ca54a51124c1d3145145
  | 4, 2 => 0x7c515029e4050d375c5db31728714a29b4c730c3100c70cc
  | 4, 3 => 0xc50db2c72516054434c31c35c54d14961c21431891514c7
  | 4, 4 => 0xdc8c52c744989c1452831c33090c724985b2cb1ca64a81c
  | 4, 5 => 0x1c913
  | 5, 0 => 0x5ed957b2ba876d72ca2a9a25a102879c998b2a66e62d994b
  | 5, 1 => 0x2ac2919cac685e8a0a5f06cb9ada13bcbb8a44cbee5e69cb
  | 5, 2 => 0x2ae267a0a28aa262a7ce8a0b2ab98acae4e79d19e84e51ca
  | 5, 3 => 0xc28a2fbeea2eb28a282cc5eb29b2db9cbc899ef9ca2e6a05
  | 5, 4 => 0xd9b2e82a82a8a0926ba8a9e6d83a17db5a0aa0628ad1bbcb
  | 5, 5 => 0xa2a6ca28bcc91eaae80e8b8a268d8aa262ac6cb6ca2ca2a8
  | 5, 6 => 0xdcaa092a62b671b2ea28ab89168265bca26baafa2fa09b1c
  | 5, 7 => 0x2a8879a2b6ca9572472552a628a2b628a2b5e0a9e5d8ab6f
  | 5, 8 => 0x2454f3a28468e8a6e86239e8a272682ac42ba2b2abaa80ca
  | 5, 9 => 0xa27a282ab209a0a9e82af2e79ec9eb428d6f0d1c0aa09a13
  | 5, 10 => 0xa092afc86289ecaa8a1e8ad726828a2a79ca9e730f28aa05
  | 5, 11 => 0xa2ea17d6ba27da749c297a03aca0e8a359d72afba81e8bb5
  | 5, 12 => 0xa28c
  | 6, 0 => 0x2a728abc92b62a9daf2a9bc9befdb2aeabe82afb0a5f62af
  | 6, 1 => 0xbeedaf28ac8abebab62af2af6ca2ca28a2afbefdaf28a2a7
  | 6, 2 => 0xa2fbf628a24a6cbbe5be72a8bef2b628abca28928a2a82af
  | 6, 3 => 0xbefbca28ad0a97698a28a2b6bf6aeabef5ca2b5d289f6aea
  | 6, 4 => 0x9ca2b698a2a8befa2928a2af2ef28ab70d8ad8a2add8abee
  | 6, 5 => 0xbcabefbf62ab2afbf5d8ad8a2b2d9b2e72a8bca28a2572af
  | 6, 6 => 0x36bafdafbcad8adb6befd6ed57befbdba4bbf6
  | 7, 0 => 0x2fdaf28abf6d8abca
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 1 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_61 == dom_61) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_64 : ∀ i, 64 ≤ i → i < 73 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 64 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 73 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 172 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 172 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 104 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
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
def pairsG : List (Nat × Nat) := [(0, 8), (0, 16), (2, 10), (2, 18), (4, 12), (4, 20), (6, 14), (6, 22), (42, 10), (50, 18), (52, 20), (54, 22), (58, 26), (32, 40), (32, 48), (36, 44), (38, 46), (42, 40), (42, 46), (50, 48), (52, 48), (52, 60), (54, 62), (58, 56), (58, 62)]
def r1sG : List Nat := [0, 0, 2, 2, 4, 4, 6, 6, 42, 50, 52, 54, 58, 32, 32, 36, 38, 42, 42, 50, 52, 52, 54, 58, 58]
def r2sG : List Nat := [8, 16, 10, 18, 12, 20, 14, 22, 10, 18, 20, 22, 26, 40, 48, 44, 46, 40, 46, 48, 48, 60, 62, 56, 62]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [6847086727176]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 2
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x32f00ac30149e99e
  | 5, 0 => 0xe8572463b88e7d9fb4e38dcda92b75249e7b792b92d509b385d3f3cd43894f771a3d9d910c99170a
  | 6, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa0000000111111111111111128282828000000004444444400000000aaaa0000aaaa00015401540154015402a2a2a2a000000005050505050505050
  | 0, 1 => 0x155555556aaaaa802aaaaa800505050505050505222222222222222351515151515151500002aaa80002aaa8055005500550055
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x3254432104
  | 5, 0, 0 => 0x7325653206e57d20657326c57320b5732a05720695732045730685732065
  | 6, 0, 0 => 0x732065
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffff8073c6f30e31801cf1b00fc0f006184403ff3e00718cf0
  | 0, 1 => 0x3fffc3e018e730f187219ffe7ff00fc3fe79eeff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff0005146f32cb0001450000fc2f5579ec556cb0001658cf0
  | 0, 1 => 0x7ffffffffe9a730f5d7219d967ff00f42aa184eaa
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 7 := by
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(0, 1), (0, 8), (0, 16), (9, 1), (17, 1), (2, 3), (2, 10), (2, 18), (11, 3), (19, 3), (35, 3), (4, 5), (4, 12), (4, 20), (13, 5), (21, 5), (37, 5), (6, 7), (6, 14), (6, 22), (15, 7), (23, 7), (39, 7), (9, 8), (11, 10), (42, 10), (13, 12), (15, 14), (17, 16), (19, 18), (50, 18), (21, 20), (52, 20), (23, 22), (54, 22), (25, 24), (27, 26), (58, 26), (29, 28), (31, 30), (32, 33), (32, 40), (32, 48), (35, 33), (37, 33), (41, 33), (49, 33), (36, 44), (38, 46), (41, 40), (42, 40), (42, 46), (45, 44), (47, 46), (49, 48), (50, 48), (52, 48), (52, 60), (54, 62), (57, 56), (58, 56), (58, 62), (61, 60), (63, 62)]
def r1sG : List Nat := [0, 0, 0, 9, 17, 2, 2, 2, 11, 19, 35, 4, 4, 4, 13, 21, 37, 6, 6, 6, 15, 23, 39, 9, 11, 42, 13, 15, 17, 19, 50, 21, 52, 23, 54, 25, 27, 58, 29, 31, 32, 32, 32, 35, 37, 41, 49, 36, 38, 41, 42, 42, 45, 47, 49, 50, 52, 52, 54, 57, 58, 58, 61, 63]
def r2sG : List Nat := [1, 8, 16, 1, 1, 3, 10, 18, 3, 3, 3, 5, 12, 20, 5, 5, 5, 7, 14, 22, 7, 7, 7, 8, 10, 10, 12, 14, 16, 18, 18, 20, 20, 22, 22, 24, 26, 26, 28, 30, 33, 40, 48, 33, 33, 33, 33, 44, 46, 40, 40, 46, 44, 46, 48, 48, 48, 60, 62, 56, 56, 62, 60, 62]
def mpG : Nat := 0xffffffffffffffff
def pool6G : List Nat := [69540872519937]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 13
  | 5 => 102
  | 6 => 506
  | 7 => 551
  | 8 => 180
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xaf46d0d5a6173168a4a9cb50a33e0fb298d3a7f18609c76f5435ded9455a357a3e4fbd3e1d98b6e31849bfea0c5909f90af1a8ba
  | 5, 0 => 0x9661657d9639dc5a9532af4a947461928f80c3348ef611028d0a3ced8ba7accf8736199386b5609b869918c7821a23b281a8175280f763b17ecd67da7ecd06a87db247477c416f8879ff821d79a8ca2f77ec645f73f737aa72d5e2ba6e0c62d36c3b53736c1246ad6bd8d1c86bbf73bf6bb3196e6b9e69216a99783064ad10b3630bb40661ef8e62619e4dee5d54860255c82a8f55a1367b5465991b542b14ea50bd2c92502713244ded0b3e47450eda42fe4a0d3d94158e3b33dde83a4a03ae3928cdbd3779e25a29a32777264306422633887623f0896b239f7f13229c322719f58ec81281206b120ec8a2112a61770fee97b70a7b134507c4cf83056565ad
  | 5, 1 => 0xfeb9384cfa641002f718dbc6f2f8298ef1491541f0c84991ec4fc81eec178745eaff8ae6e99c300ee7f68fc6e6d3bdc1e2f9ded1e1d9cae6da852163d8d83399d53e4288d3f99030d3d746a3d2075129d1900212cfe81bdecb9c29d2ca456c11c94d8c97c7e62b58c708bb02c5212f98c2b9a2b6be51617fbb132b05b55fedacaf4f7f35adcf65b6abe9b9bfaa2b42bca9b8eaf39788f64b
  | 6, 0 => 0x206cba95201bd9422009ce721ff1e3f51f3760bb1f178ab91ee411001dd494871c04c8e51a070a5119b19efe19504bf518ddf42c18319dc4176ea86516e08c6c16b99ca3164d846f156753ba155c635b1557aae51502b3ad1295b91911bacb91111f97881047d286102b74940fbbb5120fb91ccb0e6838b70e54c2180db1af300d98e4a20d857c160d181b740ce4d60d0ce2d5bf0b98fff00b40bf250b0a9a260b07a6f50ae18ddc0a0cf71909ff1b5209db6a65094415fe0942eb9d090a7902078607f5077f482b073c0d49072dbf8a066fa55d056cc400055f220d05123b6e04fcde1204ab5bb504a932ad0455205303a808a802d24d5a01ce043e0070b0dc
  | 6, 1 => 0x3dbf70f93ceb0de63c6d08103bd2c6a83bc1ea783ade61983aa3445039eb8b29397740cb388368c437b03817379a7acf374316fc36e6240436e29dfc3643f4b23638913a36366a0835437ea334e016c3339927ba335461e73209c3cc319b69263147540c3129115d311454c130ebba4830b4535e306af8523057cdc83030855a3007566a2fca65582fc29a1e2f94fea12f41ef262f3f92682e30256e2c2bec8329273cb028cd546628b3f65d282d00c627f5688927e3ae3a2770fc48273ae54f269b471d25fa3fed24f1ce87247bad5923d9b6cc23a9c780237c48d92357fef1232b0690230ea27622c9841d229ef8fb22572c5421ca4b9b20765c63206f0b2d
  | 6, 2 => 0x5bf1798b5bee14135b900e365b46dfe35b45a6f85a332ea459f67feb59df37c559cd50ed59c8ee3f59842822593e39cf58c05d835872a893584db3b15783329557802a5257620dcc572d8f355691ddff55abfcee55970e1f558ba5645553cfce54e17805548e238c532e5ef852a624f3511c4bed506ea7f45065f0374e4cf3044e4bc2024e3901ee4dfc9eb94ddec60e4ddc9afc4dccf00f4cf33f934c7539bd4ae8c0bc49febf8b492fcc214727d1dd4677a69c4544d1e7451e4d4944d3b6ff448e9c83448b2b1b442a9c3143ddf63542919bae42193add41dddfc440b36f17403de9483f8ee6023f38d40a3f25fd303ec1f4673e3759923e23a2943dd71917
  | 6, 3 => 0x7fda4eaa7fd0874f7fae25547fa017a47f35bd0c7f1673287edc84bf7e7445947e01edcb7daa063f7bfb7d207b9375787b9016417b62844b7b1dbe787a2884ff7941a1ca78f8fed27886a709786c39b477f9e1eb7793cdfa76e5387a73b4b0d872eefb3f72c4455570ae441b70618225703c561a70311ce36fbec51a6cde323a6c4e18946c4401d36b963da06b8e6a156ac3e8546a57515a6a2b52936a0d4c99680af149671fc55a66d48c7e66ad6d9166722e7665bc40d06507161a64aeeaf2648285916468804964407d3f63f6288063ce257662d35844626b1f815fc518a85f68f6235f53d4875ee126f35ee03d625e16e1005d2ca1d75cc42f7e5ca8a931
  | 6, 4 => 0x9ff2c2c09eba4bd89ea1adb49e1433489dda28589db8a1379d50226c9c4651189bbdaff39b6f6d719acffaf399bd0b2a999dbf57987eced0978244ed9779a40196fdc44d95bd899595b96fdc95964ca09590741a95342556941d2f2392b21d4d925e15e88fc335a98efbd3c78de619578dc68c828db2dc388d73df258d1fd5728d00180d8cdc9e7c8bc55c028b974a658af21be18adc96ea89e5c23389912bea89571b2b88621f92882dee2f87d1b6a2877eac998754c3de8706aa2e86ef59c185d122cd8562c2bc84a18da58429f53683ac7e6782c531d48204c15f81d0e5b981bfb168815738d881409d5c80f3259e806a38158058cdb98026bc2980072652
  | 6, 5 => 0xc5efdecec541ea65c4f47506c4dc0fe5c4b95221c35cd209c3508f53c33b8e97c2643959c258aac9c1f1e190c19fb60bc1782ce8c1397415c0c25b63bfb5eb9abd727642bcb07f80bc9f2a7fbc4c1ab8bbadbaeabad722e3babf13c2ba346190ba04a7adb9e6119bb84a2a37b7b2d3ffb597b49bb40d5e64b3d8a9f5b2be3612b26706edb233544cb20296b9b1f4af24b162b54ab0132da5af1f7650adf56dd1adbccc2fac31dcdaac30b279abb0a0f8ab84333cab5d93daab583b78ab409cb1ab184612aacfda84aac296dba9bd02f1a8a37bdea7febf5da7cf13d7a77fc016a71c55f0a690b2aca683fe8fa5a12189a49476e2a3aa8a42a37835daa2570b0b
  | 6, 6 => 0xe2bed833e2995784e212b77de1baa4ece0708a97dfc81d7cdfb5fbb3df90b4c5deb4dd58de52d680de3fee15dcf66c7cdcd02a35dc05a919dc02a0d6db42a224db145483da8dcfc3da5738f4da56722ad9d064d8d98e9741d8752833d874bd6fd7a63e97d76f0307d6f62185d6ea1166d589a8ead57a701ad569934ad5526b91d4c20f44d41167c0d2bb7872d190bbb4d114979bd0601488d0466b56d03987f6cfe38fe3cf19b35fcdb94a71cd39571ccd1f1f5dcce31a55cc88d2cdcba49ca0ca31e80fc9a0c3cdc992ed32c9890df9c9209569c9111307c8f7b4fec8bcd6f6c82b613cc7efc03ac78d5872c76f95e3c7697435c6edefd8c6031f15c5fd5e6b
  | 6, 7 => 0xff7d737eff2a07e3fea1eba1fe8f8ac9fd7b7556fd091d8dfceeb038fcdc1811fc7a80c6fb9e6516fb64aa2ffab70f77fa55e754f9b95644f94bee58f93b506ef74f56bcf73e864cf7317530f71cf3c4f61d505bf4dbffacf4b39367f46e64f8f38b60aaf2b1707cf2a885c4f2826097f2470b90f2222e98f160a8bef12f6847f0ca61d8f018b424efc45671ef2c32a8eec19debee41ced1ee23d926edfe663fed4930e5ecba3d91ec75bf5be95fb4cce8eaf6cde8789f04e7f80ed3e7cba210e79ac26be78a6a23e6b929bce6ab6229e62d5c53e5ac43d1e5735e44e4f292e9e47f20c0e4092dad
  | 7, 0 => 0x267759e525bdd62c23aa133922c2531722b0f35f22696ae8225b445221cd4f7720b07d811fa9b9161f90ec081f8c66fe1d607f261d1a31a91c933acc1c6ef0421c59b8491c08b26619f18409196939d218b26e2216ed244d16bd70dd16b5a5a3154ef378151b48d31506cbab14f0be451429475b138eec7e12ffce6911e9b2b7116bace110cb32b1109959ad0eb3ce750e49ffdb0db9ad4e0d4b6ee40cdf040e0cd9171b0c58223c0b7ea4530b4044a00b1e92010a9cd3050a4b0a760a01adfb09bad1910953c41209193e1a090a79020895d51907fe25ca078f44980740f16405b8ad5a04de96e8046f3483043d33b9037e5b250335143e026929af01dd076b
  | 7, 1 => 0x41c7939f4183cd8d417ae7e7413fd14c40c01d5940b35c043faa646c3eda5b853e209aba3d903e6d3d051bed3c9f08733bf742e43bb2c4ae3b8623143b69c5223b253a643a8e316439efa32738efffbe389c6cc9377c243936f03f6536c90eb0368a3982362a82743617e1b935823129353ffe89353d6be03519baf333bc2613328aacd0324f8518324bda9431fa50833123b9552fd90f922ef501342ec8fcf32e1add622e160d0c2d7eac952d494c552d30d8b82d0c54cc2cbfb75d2b1a13992ad101ba2aca669f2a876afa2a71ab6e2a71985b2a36f87f29e0e4432972f74d290c466228b9c5e42807443f27e8f33927e89eff2794709c2730f4cd26be9d04
  | 7, 2 => 0x5bc7cc085b45a6f85b212d615b08b5e659b8afe259b750da58d575535862b63e5783329556882d2e5668364256590b955573516e545cd2795454445d544049e05421f8da53f246eb5378f211533a925e52751fef51bee0f3517228ba5134061f4f5a6fd74ee8180e4ec9bbbf4e964f7f4e1774d94e07d4ab4e022cb64ddd49894d089c294cfc97b04cd1cab54cacc4fc4c7caa1e4c0ca2c24bfea4484ae934054ae809a449f49aab49760cca494860864910e1cf488bcd03482d66fb478a6e5d473a6d9246ee88df4697f60b464a487a4646e00c46385932461efa1845a23f73448e9c8344753e7a433fa33f432629ee42e4851042cb687441ef8d5a41eec1fc
  | 7, 3 => 0x7a3e798079966c99797b7933790b409d790ad05678fd735d78ebe05e781e311077b45ddb76dd9dd87627114a7537454074fb6bb7748913ee7440dbf172eb043272d87a34723af4ec70f57a3e7084376f708322757026e8ed6fa9bfe86f5dcd2d6e47cf636dcfec3c6d6197ab6d163e776d07b0436c873f416c55ce416b7c39d66a161b42693e0e7b68c3f13e68521678676ea3176628a8c8659c33806597fe7c6529dbb764e38e3a64ba9d1364b59159641fc32a63cb509c62ee88a562d8cb5d62d0549d62b0a60761f0d00c61d10b266188f980610a6b9f608f01095f79b28e5f1d34eb5ed778485e86d97f5d1850095cd9b9b45c64fbb55c5b53905bf2a3ec
  | 7, 4 => 0x9979ee289940d3cb99292f5e9897bb25978252619752bd699723cc6896d72ef996d013219664d73095aea5ed94e879569476218d9400e2b0936eab479323bdfe92b16635925e15e89246ee2f91ea244691abc49390861ac18feea2178fa6d0d78f7ecdcd8f709c418f0596a88f03ca238ef1cae28ed3aa658e853e528e6302838e61529c8e26e5f78d3aedf48ca1dd548b16173c8adc96ea8a2dd9ba88086e3786ce5ec486853071865f7def8577d8858534d07985073ecd84e442d8841371a882c9e5be82578df5822a55268224d84581975c23816d22cc80ea4d7c8092205c7f4d2d677f0835e17e9f37be7e6caf867da6eaa77d4b8dba7b103aa87aac5ec0
  | 7, 5 => 0xb2f9adb5b2a00218b244fabcb10f735bb0a1134aaf4ebf52af16b136af0656dfae08364cad5c62cbad4fc582ad4fb26facfe01f6acf145b3ac7eedeaac64da7babcff13eabb62089ab840341ab185bc4aabd1be4aa439ad8a9b29622a983079ea9534a23a862e3a3a82101fba7b90852a7aeaa32a79c234da73369e3a7132ca2a6d1c606a6ce66cfa6a0d4d9a654376aa5ef34eaa5cf2e4da5bca11da46581c7a4374f60a3aa8a42a3731f65a31a5d96a2a0c66fa168d47aa15c9565a115b150a093d74a9f2842009f2750fc9ea8900c9e8c2bf29e2d4bcd9debb0569cebfdea9c5e1d7b9c0635639bec94a99b722fdb9b6f9ad19b6f6d719ab4ea379a4a5fb1
  | 7, 6 => 0xd23889ebd2282778d1f7364bd113bc1ad10ff778d10deb0cd050ded4cfe7880ecfd2c770cf6baa89cef74cf6ce8dcdf0ce423197cd1ff732ccad9f69ccaa6110cb64923eca8d6740ca24a2e4c9dffe42c994fe55c937b06cc8b9aa96c82649cac78a2c3ec7477b25c6456ce1c50fba8ac47ed87dc47a8a93c146f4f7c11827d8c0d49d2ec0c3705dc050f8ddbf5b7fb1bf195232bea6fa69be994a1cbe62c5a4be620e8cbe1ca4c3bdf06ddbbca2e28ebc5ae0bebbb51ac9bb840d67bb047345bb018637baa1d6c5ba2a892db97b98a3b8592ccdb72f4b60b6d59af3b6a525bcb5a62fd9b57ac8adb556e661b501fe01b4d77993b45973bdb3c5e788b38787d5
  | 7, 7 => 0xee2ae944ee1d93fbedb8917beda289e7ed0f2146ec7303baec65e546ec5fcf85ec160347ec00abf1ebaed3bfeb3c7bf6ea9b142dea04d650e9c558dfe8cf8ba4e85d33dbe7f62c92e715a04de678ec1be61bbf4ee550134be542f83be4d830d8e4b55a7be3fc2912e3ade435e3156161e3154e4ee27b5cc0e26d9beee1d5d790e16485f3e06117b6e01f1c9bdfbe06bbdf99d6a4df4baef2df0bc77bdef54073dea08b8ade996fb2dda5577bdd71a4dadd105be0dcb0e478dc080ac1db517e33da5dc6deda413bedd933be5fd926fbd0d8df48fdd7e28531d7bd6d5dd7702d68d76f0307d72ad921d6fb8cefd69eb6ddd67f8c10d62c5f14d534da56d33cbd10
  | 7, 8 => 0xfef8a7f1fe6c20c9fe559d87fdaefc54fda7f1b5fc8368a0fc019be2fbfa800afbc33c2ffb8f4419fb84bbe4fb2bdc30f8dbc959f710fef4f6e00dc7f58ada42f539b650f4d13dc0f4c75e87f4a4bab5f467878cf436058cf3dfa310f38d6f6cf3733036f32aeca6f31a1c8cf28c0b75f2389474f1d49961f100029ef0ec13fff0d31038efea5e8cef0d7a60ee9b2297ee8febc4ee6efb64ee4e8528
  | 8, 0 => 0x60c081b7604bbc7e5b8a9b545b17602058bcfd2354b147db4f1c75a54c8d80f4492e513d45a22c6043cb072841fbc16b408d44063ce83b323889bf72381d549c379672ca35db239335895b0434f9221f333c765830452eee301ce7762d2b64b72aa9504827a4a978273fec7027018cbd248349f2241a19e72290b61e22805bc7224f4f82221e5e55207806de1fe30b431eb180c41e586d1a1c1160c61b9b06e31b28af1a1a4bcaee19ce3c52196939d218ed5c08184d71d417b1544816ed244d140ddc3212a155e411c9fc59106602d20ff3ab090eec34c30b5d6d290afc57490a5133e10a4a180909dedc1807a3890607852a5a0320d5bf02fbbdeb01dd076b
  | 8, 1 => 0xb800f691b0b62913ae6ff2a8ae08364cadcd0e94aa46866fa8fc3611a889de48a64e8b36a5ef21d7a44920e4a1f4e361a039bc459e2954c09deb9d439c33cacc9bca85189b4c7f4298548f05984600d195f9626495cb9afe95546bd09166f95690da840e90943691907613238ea1b5b78cc74a0e8c48bc2d88c8f8608856a09787a34c43861b4d85861a5c81857f377784135e9581127705801c3ae380067e947db3707d7d57e2b57a98c0657a080c4d7a076bf278101b4376e1ad9c7663a7c6764d3db573ca1d917278be2071cfa26f6fb38f086a8b03dc6a18ac1367dd5901652df3b5644d152063e033f763e020e463dabd5761c88a10619f6a4561318505
  | 8, 2 => 0xfda7dea2fd76da79fc4e4806fa359d84f87f3071f85e47c0f6b22f67f46969daf183bd6fedb87e68ece124ddec854585ea57a2c0e9a11632e7f44a52e6527f1ce5856fa9e0404e8fe015ca21dfcb65f5df97c44bdab6ff36da5501c4da025fd3d82f9641d7a32b09d7455584d6494dafd35f5289d358ca24d271ba71d2517d30d205b6aacddc3d11cad7f953ca65a18ac82a4e78c2d474bfc2621cf6c2157f87c11b76cfc026c9e4bebd2cbbbe620e8cbd015709bbc46b4fbab4727aba421ab1ba11faf3b9653685b8793e82b806c79f
  | 9, 0 => 0xfe971ab2f61649e1ee12c54de5f2c308d43a869fc708d5a6c68acfd0b40748eeb158ad0f95c9546a9437159c8f8b65ae8302b3d677cbd1824e31041e4dcf06ac46d957713e51fe3b3ddfa6723d084ce73ba45360358f846f196926bf
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfaaafa00faaafa00faaafaaafaaafaaaaaaaaaaaaaaaaaaa000000ff000000ffffffffaaffffffaafcfcfcfc00000000f000f000f000f000aaaaaa00aaaaaa00
  | 0, 1 => 0x3030000fffff000f0fff000f0fffefefefc00000000fa00fa00fa00fa00fefefefcaaaaaa00fffffcfcffff0000f000f300f000ff00ffffff00ffffff00
  | 0, 2 => 0xfcfcfcfcfcfcfcfcfafafa00fafafa00ffff0000ffff0000fafafafafa00fa00ff00ff00ff00ff00f0f0f0f0f0f0f0f005550555055505555555555555555555
  | 0, 3 => 0xff00ff00ff00ffffffffffaaaaaa00fefefefeaaaaaaaaf0f0f0fff0f0f0fff1f1f1f1f1f1f1f1fafafafafafafafa03030303ffffffffffffffff00000000
  | 0, 4 => 0xf0f0f0f000000000eeeeeecc00000000aa55aa55aa55aa5500000000fffffffffafafaf0fafafaf0ffaaffaaffaaffaaccccccccccccccccaaaaaaaa55555555
  | 0, 5 => 0xf0f0f0f0f0fff0fffffffefeffffaaaaaaaaa8a8aaaa0000fefefefcfefefefcfffffffcffffff000505050505050505f0f0f3f3f0f0fffffafafafafaf0faf0
  | 0, 6 => 0xfafaf8f8fafaf0f0ff00ff0000ff00fff1f1f1f1f5f5f5f5ffffff00000000fffaf8faf8fa00fa00ff00ff03ff00fffff0f5f0f5f0f5f0f5aaa8aaa8aa00aa00
  | 0, 7 => 0xfaf8faf8faf0faf0ccccccccdddddddd0101010155555555f0f0f0f0f5f5f5f500000003000000fffaf8faf8faf8faf8ccccccccccffccfffcfcfcfca8a8a800
  | 0, 8 => 0x55005500550055fcfcfcff000000fffafaf8f8fafa0000fcfcfca800000000ffaaffa8ffaaff00aaa8aaa8aaa8aaa8aaaaaa55aaaaaa55ffffaaa8ffffaa00
  | 0, 9 => 0xff00ffaaff00ffaa00000000555555ffffffffffff00ff00ffffaa00ffffaa00fefefefefefefefeccccccccffffffff0f0f0f0f0f0f0f0ff0f0f0f0f0a0f0a0
  | 0, 10 => 0xff00ff00ff55ff55fffff0f0ffff0000f0f0f0f0ffffffffffffffffaaaaaaaaaaaaaaaaaa00aa00a5a5a5a5a5a5a5a5f0f0f0f0fafafafaeeeeeecceeeeeecc
  | 0, 11 => 0xf0f0f0f5f0f0f0f5ccccccccffffffcc50505050505050500f0f0f0f0f0a0f0affaaffaaaaaaaaaafcfcfcfcfdfdfdfdffff0000ffffff00fffcfffcff00ff00
  | 0, 12 => 0xccccccddccccccddaaaaaaaa00000000ffffffff00030003cccccccceeeeeeeef0f0f0a0f0f0f0a00f0f0f0f050505050f0f0f0f0a0a0a0accccccccffccffcc
  | 0, 13 => 0xff00ff00ffaaffaa000055ff000055ff5500550055005500ffffffaa00000000aaaaaaffaaaaaaff000000aa000000aaffffffffffffff00ffffff00aaaaaa00
  | 0, 14 => 0xf0f0f0f0f0f0f00000000000555555550101010101010101ffffffffffaaffaaff00ff00aa00aa00f0f0f0f0f000f000f0f0f0f0a0a0a0a000ff00ff00000000
  | 0, 15 => 0xf0f0f0f0f0f5f0f50f0f0f0a0f0f0f0aff00ffffff00ff00ff00ff000000000003030303030303030055005500ff00ff0f0f0f0f000000000000000000ff00ff
  | 1, 0 => 0x55ff55ffccccccccffeeffee00ff00ff00ff0000ffffff0000000000aaffaaffaaaaaaaaffaaffaa00000000fffafffafffafffa5555550055555500
  | 1, 1 => 0xf0f0f0f0fff0fff0fcfcfcfcfefefefeeecceecceecceecc005500550000000000000000000000ffaaaaaa00ffffffffff00ffff000000ffccccccccddffddff
  | 1, 2 => 0xf0f0f0f0fffffff0ff05ff05ff05ff05f0f0f0f0f0f0f0ffffaaff00aaaaaa00faf0faf0faf0faf0fafafafaaaaaaaaafffefffeffaaffaaaa00aa00aa00aa00
  | 1, 3 => 0x55005555555555fcfcfcfcccccccccffffff00ffff0000eeeeeecceeeecccc0003000300030003fcfcfca8fcfcfca8aaaaaaaaaaaaaa00eeeeeeeceeeeeeec
  | 1, 4 => 0xf0f0f0a000000000000000ff0000fffffefefeccfefefeccf0f0f0f0fffafffa0003000300ff00ffffffffff010101010505050f0505050ff0f0f0f0f5fff5ff
  | 1, 5 => 0xffff000000ffffff5500ffff5500aaaaaaa0aaaaaaa0fafafaf000000000ffffff00ffffaa00fffcfffcfffcfffcffaaffaaff00ff00f0f0f0f0000000f0
  | 1, 6 => 0xcccccccccccfcccf00000055ffffffffcccccccccdcdcdcdffffffffaa00aa000505050555555555fcfcfcfcfcfffcfffafafaf0fafaf0f0ffffffff00000055
  | 1, 7 => 0xccccccccccddccddffaaffaaffaaff000f0f0f0f0f000f000000aaff0000aaff1111113311111133f0f0f0f0a0a0a000f0f0f0f055555555fffffffcfffffffc
  | 1, 8 => 0xff00aa00ff00aaccccccccccccccff000000550000005500ff00ff00aa00aaff00ff55ff00ff5500000000ffffffaaf0f0f0f000ff00ff3333333311111111
  | 1, 9 => 0xaaaaaa00aaaa0000fafafaf0aaaaaa000f0f0f0f0f0f0f00fffffffffafafafafffefffefffefffeff00ff00ff00ffffffffffffffffaa00ffffaa0000000000
  | 1, 10 => 0x5555555555005500fff0fff0fff0fff0fffffffffffffff0fffffff0fffffff0ffffffff000000ff000000ff00000000fffffffa00000000ffffffaaffffaaaa
  | 1, 11 => 0xffffffff00aa00aa0000000005050505a0a0a0a0a0a0a0a000000000ff00ff0000000000aaaaaaaaffffffff050505055555555500000000ffffffff55005500
  | 1, 12 => 0xf0000000f00000000ffaaffaa00000000ffffff00fffff000fffff00000000000000f000f0f0f0f0ffffffffffffffffffffafffafffffffff0f0f0f0
  | 1, 13 => 0xfcccfcccfcccfcccfffffffafffffffaffffffff00550055aaaaaaaaaaffaaff00aa00aa00aa00aaff55ff55ff00ff00fffffffffff0fff0aaaaaaaaffaaffaa
  | 1, 14 => 0xa0a0a0a0a0a0a0affffffffffffffaaffffffaaffffff000005000500050005ffffffaaaaaaaaaafffffffff000f0000000000000550055dcdcdcdcdcdcdcdc
  | 1, 15 => 0xecececececececec
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x802061040802051140201100440209050f4080206004020e0504408020e054080d0c054080b010540a0209054080207054020605044030201004
  | 5, 0, 0 => 0x822021a0550802010500508131210195151221201f51e08170105508130d120550a131d1a05513021c050451513021b05515131a1019508131a051951808170e05508130216055080201050451513021405508130b12055
  | 5, 0, 1 => 0x180817051151502052a1f5181701100450a13022905518081706005151302280550813272605513021a050450822021210515122125245080201051050212051f0f518170e0504508130d230550a131d1210508220212005
  | 5, 0, 2 => 0xa131d122d52b130212105321302120550a1302052a513021a050f515130231055000802011040813122120518081706105152202123051513022f05513021210045082212051952e1302122d518082c0c0552b13021a055
  | 5, 0, 3 => 0xa0212101f51513020610515362f210550a130237055130212100f5153612211051513020511515130235055030802010551312051904515131d1230518082c010553413122105515130233055081302230550a021a051f5
  | 5, 0, 4 => 0x15133c21205151a05191f518170605045180317010050a13021a1051513052a1951513023c0552b220212055130212053b51513023a05515021a101f52202120504515361239055151302102a5081302052a508133812055
  | 5, 0, 5 => 0x8134412055131d12050f50a4302120551513021a4251813122141540130212055130229050f5151210191f5000802060542b131d12055180817070551513023f0551513123e205031302120050a1312053d500020105044
  | 5, 0, 6 => 0x8021205475134602120550813021a1050a1d12051f50a1302450550813021c055
  | 6, 0, 0 => 0x1513021205426540813122153618151321522a60a2213021205618155121051f60822272105246180813500549618084f122105608131221054e64d153612210564c13124a052461815134b124261808272105476180822124a05608132110492461815134821106
  | 6, 0, 1 => 0x151302105d518151321055c600151205191f518085b12210061815135a1205608221702120561859131221106155813021a0562212210504246180817010510618085712210561856131a21106000a130212105181355210504618122105470461e08131221056
  | 6, 0, 2 => 0x651513171205618151264051f61803132100496181363210504615132105622460813021205106181513172805618152105611f61813171a05046151312601024615134b02121061808135f2105608134b02120560813125e052461815133e054961808221712106
  | 6, 0, 3 => 0x541513123e666152213021a056181312216b6a615133c210524608131250052466968131221056181517052a1f61813124a0504615171a051f246541513021a05618081312670561815132f211061808132f210565415133c216665415131712536151317052a246
  | 6, 0, 4 => 0x13170212050467415731221666181513723905618137121050465408122105706081221101f24618086f122105618085b1221106131221056e246081221106d246001513021a1051558130212106000813021a0556c0813122110618151221254761327210504246
  | 6, 0, 5 => 0x1815131239106001808170110518081221057a618081312390561513210579786031312210024618151302052a618137721050461513021205766181513172f05618131712100461513123e0524618153c21051f615130212057560a130212052d618081250051f6
  | 6, 0, 6 => 0x18151a057b1f669081302120561e081327210561513020105106151712101f2461815021a051f6151312212076654151302121066c081317120565408130212056181513052a7b618151317310560813552110246151312051019615130212053061815123e051f6
  | 6, 0, 7 => 0x15131a0519518087c125005618081201500561815137f2105618081317230561e1312210504618081321057e6000813021210518152110791f618087d12210561522130212106157c12211078618031221001f6184f12210504618731221050461815132f39056
  | 6, 0, 8 => 0x1815132f2105618081221058561803081701056082221054924669841312211061808210549476180812218305615130212057861808821221106158113021a0561808222721006151221661f7661815135a3c05615130212052a61808221221806157c2f2105786
  | 6, 0, 9 => 0x3081302120561808135121056180889122105674157c12215361806122105046181512107b1f618037c1221006180312012100618150212101f618151317051161808132c1205654081221661f615131288058760813124a1024618151312860561822122100046
  | 6, 0, 10 => 0x1815138f2110615138e51052467408821221056181513558d0561808222721106152f21051f24618081221058c600151312101950008131205195157c1239057861815131706106152213120519684131221058b608131221058a61803136321006081221056d246
  | 6, 0, 11 => 0x812210547246181513934a056181513179210618221221100461815131239056151355210578618151321106160018151321525180807122105600151302011051808132105616159113021205615130212053d6181513713e05618152255219061808132321056
  | 6, 0, 12 => 0x2b5813021205618155521101f61513171a1024618085521051f60813171a052461808132c2305618081312980560813972105246541513272153618089612210562e0a130212056132105490424618081312640564d0882122105618081395210561808941221056
  | 6, 0, 13 => 0x151239051f2461815171a101f6184c1355210561808139a120561822171205046187d1221050461517021a051f61536122105786081363210524618151317102a6180822122199618081317052a6000a131d12055541513122120615131702052a61558220212056
  | 6, 0, 14 => 0x6c081327210561815124a101f61808124a051f6181513123e106180813123e05618081221059f64d151321056161e081321054961815139e9210608225521052461813272110046189d13129c05615130212059b61815133c211061808133c21056181522124a906
  | 6, 0, 15 => 0x1815131a215261889122105046181513173c05618157121101f61558131d120561513a021058766c131221050461815131a107b61808131a057b618082221004960008220212055152721101f246181513021a1060813171210246180813021a056151d0212051f6
  | 6, 1, 0 => 0x185613922110618081221107066984221221056180813a5120561513a421052461513021205a3618082212216b6540873122166615170212101f64d155521051f618081321107961808131226056185b122105046a215131712056184c13124a0561808132105a16
  | 6, 1, 1 => 0x15aa13021a056001817010504518151312601061513021a12106155121051f2461808a91221056180813125e056087312210524618132321050461813a821050466c0813a721056157312210578618151327390560822124a052461813122110a660813122166766
  | 6, 1, 2 => 0x1302120504518081221004761808120e2105618081312107b61e081221051f6ab131221052461808222110496180813021210618151317052a6591312211024618031317120061808131a21ad61355210504246180813ac2105654ab1312216664d15133c21056
  | 6, 1, 3 => 0x181513b22f056189d13b1210564d151321107960000080201054541513215349618152212212561882122105046b00813122105613122105af2461815133c21056151264051f2460015131221205ae131221102464d1513021a05608221221002460018081706055
  | 6, 1, 4 => 0x180822122153615131d021a0561e081201210561815139e052a6b808130212056086f12210524618151312b7056002b1302120550813122105b66181513171a42618151312b5056b41513128805615aa130212106181513123e0561815131705b3613124a0504246
  | 6, 1, 5 => 0x151317021a1061815132110bd62b0a130212056081317021a0561813122110bc64d1513021210618132110490460822122110246180813171c056180813552110618081221104761808131205bb61e0813ba210561513020510496181513b9210561e087c1221056
  | 6, 1, 6 => 0x82217120524618a912210504618561321052a618151312bf05618081712054761815139e05b3600130212050f50015361221055152110491f246036c13122100618081363211066c081321054961808be1221056180813171a106182212216b0461822272105046
  | 6, 1, 7 => 0x18151339054960a130212050f6181513b212056ae13122105246181513171405608132721102461808222105796540813122199615131d0212106151302120553608131d0212056000a0212051f500151302060557415821221906180813124a10654151221531f6
  | 6, 1, 8 => 0x813122105c2615131286052464d1513552110608131702121064d0813552105615132f21052461312211004246181513c12105615131205c0246154b0212051f618120e210504618081701050461808137121106180813275005618151312880561512219047246
  | 6, 1, 9 => 0x18082202120561808122105c460813512105246081302120504618152f21051f6181221106d04600151302104951e08731221056181513273e05618081377211061856132105b3615021205101f61808c31221056180813171605618131250050460018151221255
  | 6, 1, 10 => 0x1513558d052460015021a051f5180806122100618081312c605618087312211066c081221051f64d157c2f21056131712050424618082212057b618081221054761803132721006181513171b0561815133c3e0561813122100c5600151302052a57415130212056
  | 6, 1, 11 => 0xb41513552105608131264052462b081302120561808230c210561513934a052461513123905246c9c81312210561813171c0504654088212210561813210579046b41513a0210561808122105c761522552190246081323210524615138f21102461808139721056
  | 6, 1, 12 => 0x541312216604654150212051f6155521101f246085521051f246541513712153618151239051f618081221051161808221221ad6155521051f786187c1221100461812012110046151302120547618ab1312211060a1302120510615133c216676618082321051f6
  | 6, 1, 13 => 0x181312057b0461808132105cd6000a13021a05500150212101f51522124a90246182221054904618080612211064c1355210524618130212050464d157c1239056cc1513021a056180822552105615cb1302120561808ca12210561e081317120561513123e66766
  | 6, 1, 14 => 0x1513021a052a6d313122105d2669841221051f618087c2321056d1081312210561808230121056b41513124a05618082217120064d157312211061815139e1a106180822171a05618d0131221cf615133c21102461808170105006180813ce210566c08136321056
  | 6, 1, 15 => 0x1513122153766181513a421056181513a021056081302120500615124a101f24608124a051f2461513123e10246541513722153618d4131621056181221056d046
  | 7, 0, 0 => 0x1815d6131a21107184cc8131221057181312210500047001e08131221056151321051049247001815137221106d518081312210570015138f21052461815132105534971808841312211077418151312215371815133c1221057180813272105007741815221221907180813122105807181513122105767
  | 7, 0, 1 => 0x1812012105046d408131221052471815210510491f7d81815131221107001513126405246181513122105d774d151312211024700189d1312211064d08131221052471815139227211074d541513171205718030813171205718151312390578715131221101f24718155b13122110715131221106d247
  | 7, 0, 2 => 0x4d1513122110d970018080612210561808132721051071815131221057877418151321054971815131221052a70018151317011061815131221057a74d18151221101f70018ae1312211061815139e120510718081321054904700155521051f24618152212219047700180822122100600187c122105046
  | 7, 0, 3 => 0xb415131221052476918082212210571815131a21dd2a76918d4131221057181513122110dc7b41513122105877001815139e1a0564d088413122105754180822122105718151221101f4771513122105532471813122105100470000150212051f5151221051f24db7181513552105907da1815131221057
  | 7, 0, 4 => 0x152213210549247745415131221667180813122105d27151221051f2478715122105101f247180813122105d971815131727051070018082212211061815132105494770015124a051f246181513122105b371856131221051074d1815132105bd71815122105531f7181582131221107180882131221057
  | 7, 0, 5 => 0x7415131221052470015139321052461808131c1221057180822122105247181513124a059071815811312211074d157c1221055370813122105042475415131221661f71815132721057670015132110492461808131221056a71815131712059b70008132105492465418152105491f7180813122105997
  | 7, 0, 6 => 0x6918081327210577418151221051f7001815139e121060018082217120561808131a1221107151355210510247df18151221051f7181513122105de7541815132721107036c081312210575418081327210570018152110491f615131221056d247001856131a2105600000a1302120551815133c2105767
  | 7, 0, 7 => 0x182213122105047001513128d052460018151221904761815139e2705107691813122105047001513021205106e11815131221057001808132721106741582131221057180822821221057e01513122105787181522132721107181513123e057675418131221050470015131260052460015134b0212056
  | 7, 0, 8 => 0xe018151221101f718088422122105754151221051f24718081312216b0571815961312210571808812212210571808a9131221057181513272105787001815132f210560018131221100460015221221902461815132721052a7151312210547247181513122105877180813210500497744d157c1221057
  | 7, 0, 9 => 0x6c0813122105618131221050424700185613122110615221221051f24718087c1221050471513124a05102471808120121050471815135521051f718151221051f4771815aa13171a05718d408131a21057181513141221057181513122105e37181513171a12107181513210510e2718151221051fc47
  | 7, 0, 10 => 0x1856132721051070018131712050464d54151327210571803081327210574d1815137221107180813122105c5718081316122105754181513210561700151221101f24600081221051f2460018151317271060018085b1221056081312210524e5700001513021a05518e413122105107001558130212056
  | 7, 0, 11 => 0x81312210500247001815131239056151312211024767000018081701055180813122105e77152213552105247180313122105047180813210510497001808132321056004c13122105246189d13122105cf71815132110492a74d181513171a057181513122105e67181312210566047181513272105b37
  | 7, 0, 12 => 0x74181513712105715131221e8052471884131221050471e18081312210571815aa13171210718d4081312211071815d6012105107181513124a051f71813122105046a700151712051f2461815131221059f74d1808131221107005415130212056001513552110246181312210504d27000813552105246
  | 7, 0, 13 => 0xe91815131221107e01513272105107541513731221667181513170510497541815133c21057001815139e2710600001513021210518b808131712057000008130212055081312210524db71815137221055370018152105791f618131c1221050471808122105001f700152213021205600157c122105786
  | 7, 0, 14 => 0x54151221661f6081312210510247001513124a10246151373122105247000813124a0524674181513482105754181513123e057180813122105537152213124a05247006984131221056184c131221056e7001815132110e264d1815131712107181513210549767181513122110707001808821221056
  | 7, 0, 15 => 0x1808122105101f769180813210549718087c12210500700181512057b1f6001856132721106180812012105007151221051feb247181312216b050477418151372210575418157121051f70018150212051f67418157312210575418151321104975418081321054971815ea1312211070018e4131221106
  | 7, 1, 0 => 0x7418151312211077418081312210571513171205102476954081312210571815132105492a71815131221ec0570018082227210560000151312051951815131712055371808131221100475415131221667670018151317060564d54151312215370018081321104961815221321104971808221a1221057
  | 7, 1, 1 => 0x54081312210524700e015132721106001815131710496541513122105787181513932105247001808a912210561815171205101f7181513210510797001815131792056001822122105046151312210524767001815d6012110600181513210561600001513020105518154b1712051f7181513210549787
  | 7, 1, 2 => 0x1808131221054770018151317052a67418151317120574d54151321054971803081321054971815131a272110718087c1221051070018155521051f6001513171a052461808120121051074d1815132f21057e01808131221107156f1312210524754151312211024718081317120504718151221051f767
  | 7, 1, 3 => 0x18151302120510718ee0813122105774180822122105718151221051fdb7001815171a051f654151221051f7070008131221102465418151221101f7cc18151221051f75418081221051f718131a122105047152213122110247082213122105247ed1815131221057690813122105247181513122110477
  | 7, 1, 4 => 0x151a1221051f2474d18082212210570018081221101f60018131221056e60018081221106d6001815139e920561513122105247871815221221101f71815131205107b71815221221902470018132721050466918081221051f715131221052a247001815133c21056001808131250056181513128d05247
  | 7, 1, 5 => 0x152721051f24600181513021a0560008131712052465418151712051f718151221051f787186c081312210574d1815131239057152213171205247001815124a051f600181513123e05618151221052a1f718d408221221057181513171205477d31808131221057181513ef1205107151355210590247
  | 7, 1, 6 => 0x180813122105ad7cc181513171a0570308131221052471815cb131712057001803131221006181522132105797001815131a057b61808221221054770018151312f010669088413122105718151221101f2471815aa134b1205718081221051f247181522821221907151312211024dc7001513171210246
  | 7, 1, 7 => 0x181513552105107001513122166766001813122105a66001856139221056001808122105706184c131221052470018151712101f61808122105661f77418151312210571815132f12210574d157c1221057874d157c1221051070015170212051f60018151321107960018081321057964de015131221107
  | 7, 1, 8 => 0x59131221052460054081312216664d181312210504715d6131a2105247181513171a052a71815122110d91f7001513021a120561815137121057671513124a05902471815133112210571815122183051f74d18151327211070018087c12211060018081201211064d54151221051f71803081221051f7
  | 7, 1, 9 => 0x18081312057b61815137312211071808132312210570018082221054965418151371211075418081371210571815221312057b700181513021210618151312210547718d4131221050470018081302120561808841221051f71815d61321052a7181522130212057180813171205007181513122105c47
  | 7, 1, 10 => 0x6918081377210570018151317105d6151327210510247004d15132105796180813122105e571803087c1221057180308120121057f21513122105107181513124a0510718151327210553700181513ef121064d151221051f247181513122105f171815131712054270018151312107b6180822122105047
  | 7, 1, 11 => 0x4d157c12211061815272105101f7180813171205107e0180822122105715d613122110247541808731221057151317021205107c9184c1312210570015aa13021205615135521051f2471815131a21104971815131221051171808221312210071815134b17121071808134b1712057180308136321057
  | 7, 1, 12 => 0x181321054904674181513272105700082212210524618f308131221057151312210524e6700181513552110618151306122110700180813552105600180812210547618081312211080754181513171a057181513122110767180813272105047180813122105767181522135521057d31813122105047
  | 7, 1, 13 => 0x180868131221057180813122105db718151392122110700181513171a10615811312210524700180813171a056cc18151312211071815821221051f7541808131221107cc180813122105700151317021a056001815132105bd618152213171a0575418ab1312210574d5415137121057004d15130212056
  | 7, 1, 14 => 0x8131a122105247189d13122105107189d13122105a6718d09d13122105718151317120576718030813122100700152105491f2461815131712057571808221312211071513124a051f247691808131221107181513722105787181513722105107181513122110d771815122105d91f7181513122105f47
  | 7, 1, 15 => 0x1815131221107875418081317120571808131221057870015131d021205600f21513122110600181513124a1061513122105eb247152213272105247e0181312210504700180813124a0561815131221102a71808131221052a718151327210547700151312210587618152213124a05715131a122110247
  | 7, 2, 0 => 0x4d15131221057674d18151321104976918081317120570018151371211061522131702120571808131221058b71815131701051071815571312210574d541513722105718151a1221101f71808131221102470015132721102460008132721052465418151317121074d54157312210575418152721051f7
  | 7, 2, 1 => 0x4dcc151312210571803081312211074d54081312210570000151302054951815131712052a718151221101f7070018152721101f6001808131712106f61808131221057001513170212106004d151355210560008131702120561815221317121071815132f210578700131221050424618f508131221057
  | 7, 2, 2 => 0x180813122110d970015135121052461815a91221051f70018151321dd2a618151317120578718158113171a0574d5415131221107
  | 8, 0, 0 => 0x15131a1221052470000180813122110600181513122110497001815221312211070018082213122105700691808131221057001815139212210570000181513171a0560054181513122110700cc1815131221057005418081312210575418152213122105800151312210590247000018151355210560018151306122105700181513122105767
  | 8, 0, 1 => 0x18152721051f6000018081317120560000151317021205600181522131712057004d1815132105497000018151371210560018151a1221051f70018151312211024700180813122105247000015132721052460054181513171205700181513122105787181522131221052480000f2151312210560000181513124a056001815131221052a7
  | 8, 0, 2 => 0x1815139227210570015131221051f2470018155b131221057001815d6131a2105700001815137221056cc1815131a1221058001808841312210571815812213122105800181513122110d971815d613122105108004d541513122105700180308131221057181522821312210580018151221051f7070000181513171210600180813122105667
  | 8, 0, 3 => 0x18152105491f618151312210590248541815131a1221058001815811312210570000151321054924600001808221221056001815131221105d7001815d61312211070000b41513122105600181513272105107541815d613122105800001815131701056004d18151221051f71815131a1221052a8004d15131221052470000189d131221056
  | 8, 0, 4 => 0x1815131a21dd600181513171a1205700e018151221051f7001815a91312210570000181312210504600001815132721106000018081327210560018152213272105700001815139e12056001815131a12211074d1815131221057884d181513122105108001808131a122105700541815132721057181522131a1221058181513122105101f8
  | 8, 0, 5 => 0x15135521052464d181522131221058001815131221101f7001815131221106d700181513210510497181581131a1221058741815221312210584d541815131221058004d1815137221057541815131221051f80000151221051f2460000181513172705674541815131221058000018561312210561815137c12210510818151312012105108
  | 8, 0, 6 => 0x1815137c12211070018151312012110700001815132105e26004d1815131712057181513122105661f8e018151312210510800e9181513122105700001815139e270560000001513021205500151312210524db7181522131221054781815131221051f248001815aa1317120570018d408131221057004d1815131221107004d1808131221057
  | 8, 0, 7 => 0x5418151373122105800001815d6012105618151312272105108007418151312210570000181513932105600180813122105047000018151321104960000180813210549600181522132105497001815122105101f70000185613272105600b4181513122105700541815132105497000018e41312210560015131221051024700001513124a05246
  | 8, 0, 8 => 0x1815221221051f70000151312211024600000813122105246005418151221051f700181513210549f770015221312210524700001815221221906001815131221054770000181513128d056001815131a272105700e0181513122110700e01808131221057005415131221052470000e01513272105600001815131705496e0181522131221058
  | 8, 0, 9 => 0x1808120121056001815122105661f7000018151712051f64d1815131a122105800001815132105796004de01513122105700180813122105007cc5418151312210580018151221051f2470018151312272110700151312210524dc7000015131712052460000184c13122105654181513122105768000018151221101f6000018081221051f6
  | 8, 0, 10 => 0x744d1815131221058001815134b1712057181513122105102480018151221051feb70000181513ef120560018081312210510718151312210510498000018151312057b60054181513712105700001815130212056000018151312f8056000054151312216664d181513122105538004d1815132721057000018087c1221056e94d1815131221058
  | 8, 0, 11 => 0x18151317120510700004d157c12210560015d613122105247001815131a2105497
  | 9, 0, 0 => 0x4d18151312210571815131221051f7001815132721056181513122105dd71815131a12210571815131221059071815d6131221057181513122105667001815131712056181513122105247001815131221106001808131221056181513122105497181522131221057541815131221057181513122105107
  | 9, 0, 1 => 0x1815131227210570018151221051f6001513122105246e018151312210570018151321054961815137c1221057181513120121057
  | 10, 0, 0 => 0x1815131221056
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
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
  | 0, 0 => 0xc87260dabdb0c318c87278dabdf1c718c87278dabdf1c71800019f00004f3ce7fffe78fffff1c718f7bd982542410400c03000c00c104000c87260dabdb0c318
  | 0, 1 => 0x227000d9e79efc0319fc00c5f7ce7fffff82542410400c83220d80d904108fffff8fffff1c718fffdd8fff2618610c03220c00d904108fffe60ffffb0c318
  | 0, 2 => 0xf7bd98f7ef7fffe0cf7260dfbdb0c318ffc040fff0208210cf73f8dd0dd14508f83e20f80f904108c73190c78c7ff800378d8725420e38e7378d8725420e38e7
  | 0, 3 => 0x7c1df07f06fbef7fffffffffff1c718fffff8fffff1c718c7319fc78c7ffce7c73197c78c7ff807cf73f8dfbdffff18084267dabdbefbffffffff2542410400
  | 0, 4 => 0xc731900500410000fcff682442400400cfb3a7dd4d9e79ef000000dabdbefbffcf73f0dfbdfffb18f87e78fabff1c718b4ad08b66b7e07e0c8727800004f3ce7
  | 0, 5 => 0xc73190c7bc7ffaf7fffff8fffff1c718c87058dab0618610fffff8fffffffff8fffff8fffff1c718308c0720420000e7c733b7c78dfff9efcf73f8df8dfffd08
  | 0, 6 => 0xcf71d8dfbc7ffe10f83e2022b22ebaf7c73197c78c7ff8e7fffe6025420e38e7cf33b8dd0dd14508f83e27f80f9e79efc7b197c7cc7ff8e7c83238d80dd14508
  | 0, 7 => 0xcf33b8df8dfffd08b4ad08b66b7e3fe700000700000e38e7c73190c78c7ff8e700000700000e38e7cf33b8dfadffff08b4ad08b6fb7ebff7f7bd98f7ef71c700
  | 0, 8 => 0x7818705400e38e7f7bd9f25424f3ce7cf71d8dfb0618610f7bc182542410400f87e78fabff1c718c83238daadf1c708c873e7dabdbefbfffff278fffdf1c718
  | 0, 9 => 0xf83e38f80fd1450800000000000e38e7fffffffd4fd14508fff260fffdb0c318fffff8fffffffff8b4ad08fefffeffff38ce6f38738007ffc73190c78c71c000
  | 0, 10 => 0xf83e20f80f9e79effff1d0fff0618210c73190dfbdfffbfffffffffffff1c718c87278d80dd14508f0bc17e2ce71c0e7c73190dfbdfffb18fcff68fefffec7f8
  | 0, 11 => 0xc73197c78c7ff8e7b4ad08fefffec7f807018005000e380038ce6f3873800718f87e78fabff1c718f7bd98f7ef7fffe7ffc040fffdb0c318ffbfb8fd4fd14508
  | 0, 12 => 0xb4ad8fb66b7e3fe7c872780000410400ffffff2552410417b4ad08fefffec7f8c73010c78c71c00038ce6f20420004e738ce6f3873800718b4ad08fe6ffe47e8
  | 0, 13 => 0xf83e20fabfb0c318000d9f00024f3ce7300c002002000000fffe782542410400c873ffdabdffffff0000180000410400fffffffffff1c718fffe60ffffb0c318
  | 0, 14 => 0xc73190c78c71c00000000000000e38e70000070000000007fffffffffff1c718f83e20f80f904108c73190c50c514000c73190c78c71c00007c1df0540410400
  | 0, 15 => 0xc73190c78c7ff8e738ce683873800718f83fbff80fd14508f83e202002000000084267081080001f07818707f02ebaf738ce6f204200040000000002b02ebaf7
  | 1, 0 => 0x2b02ebaf7b4ad08fefffec7f807c1df07f0618610fffe602542000000cff3ffdffdf1c718f87e782002410400ff7ff8ffbfffff18378c002542000000
  | 1, 1 => 0xc73190df8dfff908f7bd98fffffffff8fcbf28fe6ffe47e8078187054000000000000000000e38e7c87260dabdbefbfff83fbf20024f3ce7b4ad08b6fb7ebff7
  | 1, 2 => 0xc73190dfbdfffb18f8be27f84f9041efc73190c78c7ff8e7f87e60fabfb0c318cf33b0df8dfff908cf73f8dfbdf1c718fffff8fffff1c718c83220d80d904108
  | 1, 3 => 0x7818705400e38e7f7bd98b76b7f07e0fffe60fff2208210fcff68fefb7e87f00040470010000017f7bc18f7ef71c700c87278dabdf1c718fcff78feffffc7f8
  | 1, 4 => 0xc73010050041000000019f000ddf7defffff68fffffec7f8c73190dfbdfffb1800404702b02ebaf7ffffff2542410407308c0f20420004e7c73190c7bc7ffaf7
  | 1, 5 => 0x3fbf00024f3ce7ffcc40fff2208210c87270dabdf1c318cf73f00500410000fffe60ffffb0c318ffbfb8ffefffffe8f87e78f80fd14508c7319005004f3800
  | 1, 6 => 0xb4ad08b67b7e07f7000187dabdbefbffb4ad08b66b7e07e7fffffffd4fd14508308c0720420e38e7f7bd98f7ff7ffff7cf73f0dfbc7ffa10ffffff25424f3ce7
  | 1, 7 => 0xb4ad08b66b7e3fe7f87e78fabff1c71838ce6f38438005080033bf000ddf7def0300970100013807c73190c78c71c000c7319005004f38e7fffff8fffffffff8
  | 1, 8 => 0x7c05807f0618610b4ad08b66b7e3fe700018700000e38e707c1df07f0618610f83fa7f80f9e79ef000000dabdb0c318c7319007b06fbaf74b52f70100013807
  | 1, 9 => 0xc87260dab0208210cf73f0dfbdf1c31838ce6f3873800718ffffffffffffff18fffff8fffffffff8f83e20f80f9e79effffffffffff1c718fff2602540000000
  | 1, 10 => 0x378d872542000000ff3fb0ff8ffff908ffffffffffffff18fffff0fffffffb18ffffff25424f3ce700019f0000410400fffff82542410400fffe78fffff1c718
  | 1, 11 => 0xffffff27f261861000000000000000e7c03010c28c71c000000000d80d904108000000dabdb0c318ffffff25424104e7378d872542000000ffffff2542410400
  | 1, 12 => 0xf00000004e7000000dabdb0c318000000dabdb0c318fff040fffc30c21000000000300002f738ce6ffaffbeffffffffffffffffff18ffffffe7ce7ffc00
  | 1, 13 => 0xf4bd08f66f7e47e0fffff8ffffffff18ffffff25424f3ce7c87278dabdffffff00405802b0618610ffbfa7fd4f904108ffffffffcffffd08c87278dabdf1c718
  | 1, 14 => 0x842681831800718fffffffffff1c718fffe78fffff1c71800800700400000e7fffe78fffff1c718ffffffe54e51440000000000000e38e7b7ad88b76b7e3fe0
  | 1, 15 => 0xf4bd18f6ef7fc7e0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe63980c00c041000e639f9c00c77df39000079000073cf39000079000073cf39ffffffffffffffffe639800000000000e63980c00c0410000000000000000000
  | 0, 1 => 0x67b000ff7df7be639f9c00c77df39e639800000000000e63980c00c041000e639800000000000fff984fff0082084e63f82c00f841042ffff86ffff8c30c6
  | 0, 2 => 0xe63980f7ef7fffe0e63980c78c0c3000ffc004fff0082084e639f9c00c041000fe3f82f80f841042e63980c78c7ff80019c6063ff38820c6ffff86ffff8c30c6
  | 0, 3 => 0x1c07d07f07befbdffffff0000000000e639f9000073cf39e639f9c78c7fff39ffff86cf9cfff806e639f9c78c7fff3919c67fffffffffffffffff0000000000
  | 0, 4 => 0xe639800000000000a42900000000000001c00407f0082084000000ffffffffffe63980c78c7ff800fe3ffbf80ff7df7ba42900b66b7e07e0000079ffff8c30c6
  | 0, 5 => 0xe63980c7fc7fffbdfff9fdfff07befbd0000000000000000e63980f7ef7fffe0ffff86ffff8c30c619c60638738000c6e63ffbc78fffff7be639f9c78c7ff800
  | 0, 6 => 0xe63980c78c7ff800fe3f8207f07befbdffff86fffffff8c6ffff86000073cf39e63980c00c041000fe3ffbf80ff7df7be7f984c7fc7ff8840000000000000000
  | 0, 7 => 0xe63980c78c7ff800a42900fffffe37e619c606ffff8c30c6e63980fffffff8c6000079000073cf39e63980c78c7fff20a42900b7fb7feffde639800000000000
  | 0, 8 => 0x1c00407f0082084e639f9000073cf39e63980c780082000e639800000000000fe3f82f80f841042000000000073cf200000000000000000ffc004fff0082084
  | 0, 9 => 0xfe3ffbf80ff7df7b000000fffffffffffffffff80f841042ffc004fff0082084e639f9f7ef7ffff9a42900ffffffffff19c67f38738007ffe63980c00c77d800
  | 0, 10 => 0xfe3f82ffff8c30c6fff984fff0082084e63980ffffffffffffffff000073cf39000079000000000019c6063873f3c8c6e63980c78c7fff39a42900b66b7e07e0
  | 0, 11 => 0xe63980c78c7ff800a42900fffffe37e6e63980c78c0c300019c67f380380077bfe3ffb000073cf39e63980ffffffffe6ffc004ffff8c30c6fe3f82f80f841042
  | 0, 12 => 0xa42900b66b7e07e00000790000000000ffffff001000001da42900b66b7fcff9e63980c78c7ff80019c67f38738000c619c67f0000000739a42900fe6ffe17e2
  | 0, 13 => 0xfe3f82f80ff7df7b003ffb000ff7df7bfe3f82f80f841042ffffff0000000000000079000073cf39000079000073cf39ffffffffff8c30c6ffff860000000000
  | 0, 14 => 0xe63980c78c0c3000000000ffff8c30c619c6060810800006fffffff80ff7df7bfe3f820000000000e63980c00c041000e63980000073c80001c07d0000000000
  | 0, 15 => 0xe63980c7fc7ff88419c67f38738007fffe3ffbf80f841042fe3f82000000000019c67f081080001f01c00407f07befbd19c67f000000000000000007f07befbd
  | 1, 0 => 0xffffffffffa42900fe6fffdffb01c07d07f0082084ffff86000000000001c07d000073cf39fe3ffb0000000000fe3ffbff8fffff7bffff86ffff8c30c6
  | 1, 1 => 0xe63980ff8ffff842e63980f7ef7ffff9a42900b66b7e07e001c0040000000000000000000073cf39000000fffffffffffe3ffb000073cf39a42900ffffffffff
  | 1, 2 => 0xe63980fffffff8c6ffff86f87f8410c6e63980c78c7fff39fe3f820000000000e63980c78c7ff800e639f9000073cf39fe3ffbf80ff7df7b0000000000000000
  | 1, 3 => 0x1c004ffff8c30c6e63980b66b7e07e0ffff86fff0082084a42900b66b7e07e001c07d001000001de63980f7ef7fffe00000790000000000a42900b66b7fcfe0
  | 1, 4 => 0xe639800000000000000079000ff7df7be63980f7ef7e37e0e63980ff8fffff7b01c07d07f07befbdffffff081080000619c67f38738007ffe63980ffffffffff
  | 1, 5 => 0x3ffb000073cf39ffff86ffff8c30c6000000000073c800e639800000000000ffff86fff0082084fe3f82ffefffffe2fe3ffbf80f841042e63980000073c800
  | 1, 6 => 0xa42900b67b7e07fd000000ffffffffffa42900be7bfe07e6ffffff000000000019c606ffff8c30c6e63980f7ff7ffffde63980c78c7ff800ffffff0000000000
  | 1, 7 => 0xa42900b7fb7e27e4fe3ffbf80f84104219c67f3803800042000079000073cf395bd6ff499481f81fe639800000000000e63980ffff8c30c6ffff86ffffffffe6
  | 1, 8 => 0x1c07d07f07befbda42900b66b7fcff9000000000000000001c07d000073cf39fe3f82f80f841042000000ffffffffffe6398007f07befbd5bd6ff4994803006
  | 1, 9 => 0xe63980000000000019c67f38738000c6ffffffc78c7fff39fe3ffbffeffffffbfe3f82f80ff7df7bfffffffff0082084ffc0040000000000
  | 1, 10 => 0xffff86f80f841042fe3f82ff8ffff842fffffffffffff8c6ffff86fffffff8c6ffffff000073cf390000790000000000ffffff0000000000fffffffff07befbd
  | 1, 11 => 0xffffff000073cf3900000038738000c6000000000073c800000000f80f841042000000000073cf39ffffff38738000c6ffff860000000000fffffff80f841042
  | 1, 12 => 0x790000000739000000f80ff7df7b000000ffff8c30c6fff984fffc0c308400000000700007bd19c67fffffffffffffffffff8fffff7bffffffc78c7ff800
  | 1, 13 => 0xe63980f66f7e17e0ffffffffffffffffffffff07f008208400007907f07befbd000079000073cf39ffff86f80f841042ffffffff8ffff842000079f80ff7df7b
  | 1, 14 => 0x790000000739ffffffffffffffffffffffffff8c30c601c0040070000084ffffff000073cf39ffffffc00c04100000000007f0082084e63980f7ef7e37e0
  | 1, 15 => 0xa42900b66b7fcfe0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 64 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 64 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 249 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 249 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 249 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 249 then wireAt i else 0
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
  | 4 => 34
  | 5 => 347
  | 6 => 1887
  | 7 => 3729
  | 8 => 1014
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf3fd8296e62c26f7dfa9900fda852163d2dff27fd0734ddccfe81bdecf279446ca3cbdb1c8e96c25bf9fb82cb867705cb52bc7199e1433488d0b47fe8b8b5b938919edd3869387c6769d6879764b241472155b2268497932628d7f085cdae0fc5b553738472dbdbc3357b714334e67932ff22ba3253a1faf1cdb05c21bef6d2e11c28b2a0b37400e
  | 5, 0 => 0x2b25b4b7299a3467298dd56328eb25e228aeae02288ed17e2885ee1a279f6a7926b73c6525694b98253dfbd024f9319924de99662388e6fd2383bf6522c9841d21a2393221389d591e5b34391d607f261c1460e01bfc1a851b3a4cc71afd0f0e1aa3b8ee1a6451d11a077bf219f1fa08195e22e11849b9d616f138ec16310a9615503152124f6a361229f7ec11c5ca301164ab78115f15001152bf6810d9e4850f40f6b20f1792e20e1fe3f20dc41bc10d98e4a20d268cd90ad2b00a0a8ca8240a21fd400a13e8ec09971b170822fa7e07ede7d106f786ca062171f805983c62046743000422405a03e3022402e278b30273658a01a7fc2300e5262c00df2f26
  | 5, 1 => 0x5f1285385d3e2f995ccc666e5b89508c5b08b5e65a9ee935590866a757970a7f55f0633f5443b23853c2e90a5396090952f936af51578e5c502638d34e85297b4e07d4ab4dfe28004d0dcfff4ba9d39449808a8d4937ddef490e32c448a3745c460e707144b0776c43880a64424842bd41e7240541d5eaf44174cc3c40c8c121407f84b73ffe6c213ff3cc883f1cdeb73b99c1873933e7fc38d7353038ccfc2e38cb691138b5e226381e9b9537ac43cc377fa26a36d3e4633675909c364ed476362fe2da361470063519baf33405bb2e3391eb17334bb387323381592f485b0f2f09ddc02e2e8f6e2e20c9412e1845e82cf12e802c58eaab2c49ede12b92dd55
  | 5, 2 => 0x937011a392c66f1b9274fefb90da840e8ecf4fb98e61f4368dcbcf968cdc9e7c8c1c16e48b2a7f0c8a4698e588d7d8a986c6af54869387c68607198285073ecd846a3e8f845834b483e0891f83bb2391833ba93b8263114d81e0f62581d9033b8092205c7dfbc30d7bdf94d37ad55dec7a6f35b379fcddea77c2534a76bb585a755bf2fa7485a23b73fe5383727e67187264afc5712be7a5700cf9586f67b0476f46f5986f20c1996d86934b6bd7bac36ba74a666b7f048d6b3bf0976a9e7a856a50d97e6a31ab9d6a22a4336a1368ee697451b368c51d2c66685213662490ca65b763cd659c33806529dbb763f81d916340ff1760f53b485fb5d8995f859eae
  | 5, 3 => 0xbffe07a4bf8bafdbbd917fcabbaf8965ba881285b9d2fe04b93b61ecb912f4c8b8fcfe88b88e9e77b820149db601ccc5b5fbc82ab5cb13aeb5a82bdcb4a8c4f8b4583e61b44cdbdcb40e43a6b1d81b87b1575259b12fc936afe35483aeebce81aedd276cad66a80eace54c63ac8e9eabac6c7b49aaeaa59caa76b010a83482c1a798be06a537a6ada4cd6affa495c2ffa478c1a6a3eef003a3da1fd6a3cb4174a334b29da320a995a0a5bd90a08a055ba073bbd5a065970a9e9b8b989e7de8169e7319739d6cdd229d53abb09d029c8f9c9f7aaf9bfe9d649bac7ad59a1edfba99af3fcf97fa44789779a40197375c6496bd551b95cb4ac895c7849195813f58
  | 5, 4 => 0xe886623ae776916be6f81963e6b9ee64e6a5b4f6e683b33ce66532dde64ee957e5ea11cde5d1a5a4e4ab80afe490bc33e3683fb2e23e493de1fea7dee1e83c4be18dd36fe167731de06a17a7e067d8c0e04de25fdf5a19eadef6fe42decaa4d2de878863de61ae49ddbcf3b2dd166c15dc21aed8dba3a902dab0b355da3e5b8cd9198278d8e3efccd8a4f89cd8876ca6d5befe4ed569934ad3e41106d3b8c5b7d2289d77d11c664cce80a431cb9c74deca41a70cc9d9dc26c8f53025c82bc2acc80a80e8c7b0b3a9c7054258c6718641c62894ddc5d66137c55d3048c4b5e8dcc48d5003c3a8f164c3388f35c336c9eec1cdbe86c1782ce8c0deb7f3c024a00f
  | 5, 5 => 0xffd36971ffa171c1ff86a90ffe1e430dfe082524fd5080f0fb84bbe4fadc3921f9ab6fabf99306b3f8fe6d27f7dda241f69995def61a3dd4f275140bf22a4b93f192186ef16b081cf114b1c5f0cfde28efe2e73bedd8bbacec4ea34fec4027a9eaecee4ae9752400e956f1fb
  | 6, 0 => 0xa13a96b0a07002909fa4f0909d188d209c5d8f109bb237c09b746fd09ab67cb0979662c0955d1b00952c7e20948cec0093dfb99093663c808fb444008bb0c7808a1fac20891b911085b5d06081f4d6d0804782a07f1c28d079ec73d07925fa9078a83d4075fff6607408bed0711348a06e1f99006ae7da106a582fc069edcc1066539420607928705ef03e305ce526605a32eb60597f6fa0590cb6e05540333050eb566050d933a04fd3e3504f2e8b6046cf7630457d306039a1ab8034befb90320d5bf02ef260a02eb9f130290ffd40212f9fe0201347b01f700cc01be6ff10183e707015847b80150b2ad0118f0990059885900476a490046523a00173d24
  | 6, 1 => 0x135459dc134bf630130eb44e12e4e5dd12da78cc12a155e4128aa0d412779e501268cef81263f20b123b404e11e9b2b711e2a6b611bd647811a1d805118d630e118d39e5116bace1116b0f5e116a4664114b0caf113834d61129a55611273e5810ab254910a571c8108acbd81080e0e8105eebf210567b9710060feb0fedb94d0fd57abd0fcf0cc10fbe960e0f880a150f5f0d6e0ee3b1b50ee187360ec91c460e98ea110e9275fe0e3efad00e2e22410ddfe7900dc35fd40d6d17a80d6b472b0d2aa4d70d1505f20d10c9540cf03a770cdcbb5b0c98a3590c574e380b6f56da0b69355b0b50d5480afc57490af2aa9e0ae3e4550a93b0b90a8601340a733a7d
  | 6, 2 => 0x1e547b2e1e051be21df000af1dedb08c1de9bde61dc6efe81db7f4151daa75e21d7da8e61d689c211d65022d1d4a39ee1d22ee5f1cf5f2e21cef32921c89d32f1c08b2661bb39f1f1b993eb61b8aa3251b4b4b201b19175a1aace10f1a66482f1a4bcaee1a3ebf0c19f04e3019db8f8819c0e90c18e3578118ac095b185a002b184d71d41839b1921826513717b3f96e17b1544817ace86d17a839cc17998483178efae81789711816cffa7c16cf04c916abea88167d950616457cff16413d1c16412a09163ddbf1163069621602b08315fce94515d3253615ca3f901562ecc814f720f11429475b1422bef613fd81f913e43a0513b06a5713b0672d13810b82
  | 6, 3 => 0x282023d428174d1f27e355c927df028827afb7fa27a0988527936347277e5b222761db502707eb8c2700387326ed44a0269f0bf12668d45125b99fca25b0202125abbe0d259c0b7225849d9d254c0e9b25315e8e2529b3a92528894824e6fa2024d15741245345ca24502511241c72702319136823163a4722b7adef22afc25122a06e4a2290b61e224f4f82224f4a54222ca132221e5e5521fc4bc9218a39df217fd2c9217a60e32172bbf12156c4ff2118ea5b2100642820e46d3620a75a51208a8efc207806de2045d89d20365997203581b5200ccc651ff2102c1fe3e4821fdc1a6b1fbe74961f81b1691f03ab931e8d52c71e72adef1e5d6f6a1e586d1a
  | 6, 4 => 0x30d092dd30afa3e6309ac58b308ea8342f967fe12f84f55a2f60deb62f2152b22eee73662ea657332e9707072e8904c32e350ca62e1c5de62dd5c0a72db1b6182d808db02d6d09202d5c74332d017bf62cea7eb42cd582432ca35a8c2c8f033b2c84f2ec2c5c32e52c44e2072c1544372c07a5142c04586a2bfdc6702bf12ccd2bedc5d12bea1ac82baf016a2b9a07e52b7ed5042b50dd532b49dca02b41ecbc2b3e79d42b2e8b242b2b2b1b2b2161702b19bedb2ab346e52a9afdeb2a7e99d12a7b15e92a7583512a6906d52a4849b72a46c97a2a3cdaaf29d485b3294675b2290cfd7a28f0b42628b9c5e428b49dc4289aa5b128728fc12844f4ad28307335
  | 6, 5 => 0x38d4177138d1a8fa38a1d9d53887adca38715bc93851be8e383b6969381d549c37f9432f37c9e08a37be5c91379b103e3763b851373de04e37282306371d42e636f1608836c7714036af89c336aa36e0367f0fb33617b34b35e8da0335d9453b35b847f635b1314a3591e9df3563b1af3557ba18354a253a3547c36e352389ce34d657263474b456344d577d3434fb903423e7b83400db8433b9eedc33afdaf8337402f13371cfdc333c76583326cff1331dd150331b75a432ff781332fc7e7c32d5076232ad762f32a88a00324f85183235d60e31f5ac2131ad60fd31944d4e3184ad053173bc373165d1303147bb07313203ec311082983101646e30efa4b7
  | 6, 6 => 0x4165962041544e744152ee58414cb75240d3a2cd40c9e77240b35c0440afa62f40ac005840a3b39840599961404be19c40315bcf3fb9c1a73fa96b3b3fa164e43f83fdf73f2774f63ecdf4243ecaf5d43e37689b3e22b8583e177c993dbbcc8a3da71f863da4b2823d956e733d94e5d73d650d783d3228363d01e13a3ce2c1c13cd532d63ccbb39c3cc700a13c9381293c54a8d83c4ce2633c46c9e63be483e63bd534063b7c0b563b2c46733b2a01853ac8a7873ac6e5113a9af2043a8ad68f3a89148e3a7f47403a7cff463a78007139f2cf3b39d04da039c4ea2239ac3c33395fb6973959f017391809af3914319e3904e90238e3b39238dbea4138d73530
  | 6, 7 => 0x49ed3e9149ca910c49b0b045499984c7499781f9494acf2c492e513d48facd0148e46cb2487ef9fc487acf334858f2b24841b80748230709481f01aa480745f947bb965447ba00f547b5a0f64787814f4765fd0547464a53471783404708b25046d7bee74655c1c8464349f84628546f45fbb60945c96b7b45a2a25f455713b24516ee5f44e29ce444ca8535447a91cf44710aff4459c9ea4456966a4444e7f4443f849b441460eb43c99b534398b73f43880a64435b960b43553dac434d1a2a430297d142e53c2842d86eee428ac4014272e45f422f897a420a044841fd65aa41fbc16b41ef8bcd41dfaa3041da02f241b223774196627c418b0de1417ae7e7
  | 6, 8 => 0x52bc072f52aeeed7529a55eb523c970e52375702520ea41f51f3858d51b439c4519d96a05191860a517fe6835154f65a514605e3513d38db511f2e415115afb851067473506494415040e997500ddd084fbaf1b94f9acbfd4f6981994f2ff8c64f0fddc44ef72ff94eb511994ea8f3604ea8cb5f4e964f7f4e8c20004e51cb674e07d4ab4debbefa4dbba39f4d8e97e94d65df644d5a98464d45f6ea4d1d5fc44d089c294cf3d64c4cbad1114c998f4d4c95158d4c9156024c25a70a4bef6f674bcefb024bc3d2574bb440cf4ba0e51f4b87a4134b6882954b644f2c4b5676d44b4ded904b0d9db44b0175b04ac7e3654ab9e4674a7668f34a3ce8d54a17c22a
  | 6, 9 => 0x5d72fe315d683e735d4988395c9e9e835c64fbb55c63cea45c59f49e5c58c2885c4357645bf2a3ec5b9565805b4787245b1db66d5b14d1d85b147aba5afc652f5ad414f15abe502f5a988a4f5a86ab9d5a482e4e5a2cc3f459de2feb5993fd4d59775ef65956967658bcfd23588aab4e584cc1bd581fdc5057d77a0357b9591c579576fe57671cbb57337d5a5729bc15571d3b90571b4364571732175713625856c3ff4356aae3c756a079cc568e36fc5665f95a565abbcc56302d80562c5968561b9bea55b7ac0b55a944215512d64154fa77a554f4cd7154f2cb8554eb0e4454b147db54af0e2654920d2d540d544c540a1e7a538b28a752cb67f952c35a89
  | 6, 10 => 0x6529055f65262c3e64e40eb964c5878964b5915964977a8b64532fc06452822c640b4cbc63da3d9263d4f31063c6577f63a705d663629b47636170e6635cec236359b3376353ffb6631696c8630ac0dd6303c28c62d8cb5d62d4cf1462bcab6062a208df62a1fc89628cbb07628c6b1562763da0622c294b6221dfa461f41b5e61e7125f61e2cd9c61923fa3618a459d616e36c76152c0946141e8c761272a91611a0b6660e372a160c6ea0d60c081b760bfc41260b954aa60b755c46029353b6026918a5fe3ee265fc081c65fa88bb45fa338f85f9e465c5f74f4245f71965d5f2533225ef836175ec386c75ea667d15e6c1dbc5df9c5f35dec9f995db0a18d
  | 6, 11 => 0x6c4a54b56bf88e0d6bd1aa0a6bc9dc136bbdd5456b9850b56b8c73876b7de0e76b7c39d66b79ce386b5825316abee8b26ab4802b6a8b03dc6a7f67546a5b2aac6a39af3e6a2eb4c06a18ac1369f79ff269f23f4369c238a769bc5cf769b6153d69a95f9d6995c43769904ec969832149696412b96960fde76943bd746943a619692f034f69228bb6690611e868cc0ec068c039f068b3e36368959ee5685b4e1a68333a5667f61d7967df283a67d7794b67d1c75e67bb5db467a2cac3679087c2678acce367851a74677a39b86768206966e3c1f6665f76c6665034bd6628a8c865f0242d65e62a3c65dead98659c33806597cacb6573d2736553f23b652df3b5
  | 6, 12 => 0x7411fe5573f8a23b73d7b63973b0e9e27396ad06737a2e2e736c3eab736a3f7e73655e707325d3bb730a54797307d665727ca3767254704a7252af04723ff3427206374071a6cc4a716e236c7158308a714cc0ff70f57a3e70e22e2f70d64bff70984bd47083227570635d63701f0a23700e75dd6fed448d6fd5122e6fcae42e6fb8ed3c6fb38f086f9da7666f78a8e06f7699a96f69f5166f64937a6f3ee3fe6f2d74946f1b4ecd6f05ae706e9f9c326e54d3fe6e51161f6df72d036df6278f6debd47b6dcfec3c6dc27aa56dbcd32e6db3ed886d86934b6d797cb26d59ce976d58bb746d50b4c56d2574936d1c22e66d0c4fc36d046f7d6cfa36f86cec61a5
  | 6, 13 => 0x7c93ea8d7c87f2687c743c417c707df47c5b96547c37f3257c2cfebf7c15e4b77c12f7dd7b960af17b8cafd87b74d5317b5942b67b3832d67b211daf7acf55207ac5db0d7a98c0657a8602687a773b517a631d287a4e2e527a164f2a7a147d207a080c4d7a00f5e879fc6a5979e9aa4579b97aa079af631a79a6511779951c5e790ad0567904f87878fa52ae78f437b178f3d6b278ce1b2e78ae9b7e789cd309786d53287835e7a578101b43780bf0c277a49c03779c931077893be4772c7d8e772a3b47771233fa76cfc5bf768ad1687666aaea765205a9764d3db575f7442f75e7ee7475a4e4d0756756de74bedb1b74a875427470f0d8745c0caa74297a2b
  | 6, 14 => 0x844e8ed68446b73583c63a148393586c8392863483758817836aa79d836608df8353cf198345af54833bb76a83036cd382f6f22182e747ef82cae3d582c1f60882c132cf82be7ae082b89d72828ebe06826195658251b2e6823172d88230f0aa821492b88208b7c081e48e6081db3ffa8181d2a1814d599f80dbdf5c80c3622480bc00a4809d7402809b2fef809a70bd80510a5b802b4c8c8028736b80090b597ff7f4307fc580a97fc42e487f90b5187f45ecce7f2dbfdb7f0e988d7f0c8a6b7ef71c8b7eda7a717ec7e6f87e9c40c47e6caf867e5dc07f7e350ecb7de525fd7da2a1cc7d5bca797d42ca007d31d61b7ce219397cd453517cb3c5567c95deea
  | 6, 15 => 0x8d3c4a758d19fd948cffefae8ce31d768caa636d8c93e1c68c809c4e8c0e44858c0ca97f8c054fad8bdcbb0d8bd405138b5047138b396a198b24f29c8af54e778a34f76c8a0594d489ea70d589e9f67d89c7895789c48ae389a16a338999c00d898f4223895c778f8912bf5588fb03d288bfefb488b14ebf889acc12882e9b238825b57d880ab6fc88019c0087be879c87b6524487a34c43877c630a876c259b87632950875e299a8755af51874dd495873734f78725dfbd86f0d18786e6bed786ddff0586d275a686ce5ec486c7a11a86b2ea3c86aa78bf8678483c8669746886666e1985be9e7485b7a7b285a0fbaa8540989e8534d07984ba70e48485fe98
  | 6, 16 => 0x94dfcb2d94b2a2419488171f948420e29481f6a793fe8a7e93f093a993eff52993e1101793c6ec7c93bee1fe93be20159381aa30937d9d609363fdba933d2a0a93208b78930c84649302532d92cad24192c42ceb924822c49246a79092457447922ec4bb92143bfa91e1c0cc91d5392191adf2de919dc754918f31059166f9569162e15891617a92912ffd969120210c90f9298090da840e90b2209290adc9439068e6bd9057eb959055427e90442bc49042fa538fe5001f8fd0a28a8fbe0b398fa6d0d78f9a1a038f8a15708f346e288f2bb9f28f278e468f1d20158f11d0fe8ee556648ecf33c48ecda3158e36cfa08e3247668de6c6338db8c9ca8d52f958
  | 6, 17 => 0x9beb80e09be4b17a9be2edab9bbbe39e9b88dbb69b6965ad9b663e379b4b49e69b3fe7619acd8f989ac3ed139ac2226a9a94c48a9a8b50f69a76ee969a2682a99a08f1dd9a04856999c96cba99c2f3659978ed359964ff26995f1b8799222b5d9916317698e76d2a98d171ed98a4b99c98982ba098548f0598075cab97fc8d0897e678ce97e32e0697b53f7797a535f3978a39959732de2a972d679b96e860ad96deb9fb96bc317596b0ab7f969885189686031d9683b29f967f7c60967a4125966c293b960e051696053d6d95ee236595dccb1395d032f195ca4c4395c9546a95bdb7e295997b3a958c86b3957489559557f47a94fce6e194ebf02794e7b02b
  | 6, 18 => 0xa2cbad1ca2c5c1c0a26f6af2a26aa838a26016eba20e164da1f0748ea1dd8bf6a1a4fb78a1a143eba1853ed1a149c52ea123eb67a10db6b2a0c58fbea0949a12a08b28eaa064839ca0421a32a02f2ae7a02e6d719fc3f2c99f81a9fc9f714de69f6f31b49f6c8f919f403e1a9f2409d39f117fd59ef23c489ee2e2f99ee08ea89edcbee99e8c2bf29e82560d9e79a3da9e77cf449e2f55eb9e2954c09e0f6fec9df124179ddc20969dccd3d09db3a5489d9772fa9d5e1ac09d3667729d2e7fdf9d2c0dc79d13f6189d07c35b9ceed3af9cdc76af9cd8c83b9cbc28169cb59e449ca6b2719ca19e4f9c94e87e9c73a58f9c4fd5c09c33cacc9c33c90c9c048d50
  | 6, 19 => 0xab605eefab38e72fab0255b2aaf85fbaaae03996aacddcc3aabd1be4aa953ffbaa8607f1aa4ba25eaa1e81f6aa1d68d9a9f04fc8a9d2f02aa9cd0a35a9ac2a2da999563ba998f2bba98398f3a95d00a1a94325eda8fc3611a8f1b313a8ec3750a8c692a9a8b34647a889de48a8732938a87131bda7fb2045a7da86d1a7b6d89ea6fb3c89a6f17c66a6ddbad6a6ce66cfa68d3741a687e194a64b7499a6305aeaa613fcf8a613ae7aa5e75ea4a5ad8641a58245dea544463ea53cb8d6a4fda5c2a49ff7c0a499dafda4862f97a451e1dfa44920e4a441b36fa4374f60a431d19ba4221f19a3cc9e87a39a3794a384874aa34d0d88a3436bf5a31650a4a30fc94b
  | 6, 20 => 0xb39338a4b392f172b37772beb355d018b2fbe44eb2fa9d0cb2a00218b28f8063b2898c85b2884543b26f179ab2674b0fb21d289ab1d17891b1c0fc83b1868ba0b17c8181b16cf538b120c14cb0b65fe5b0b62913b092519eb0390cb5b03177eeb02be299afc0f058afa0d5dcaf1ece31aefd8c6daee13f6aae79f9c9ae7068a7ae56fc37ae2bd887ae1a61f2ae0ed99bae093463adf7ea0aade9db15adcf96d3adcd0e94adb980beada80a29ad6491c6ad199088acf239fdacf145b3acedf154acd3765eacc96cbcac9ab39cac8d2648ac7eedeaac60afafac470116ac36ac11ac2e0563ac251fbdac1cf6baac01b2b2abcc453babb6ab2eabb50b20ab805b88
  | 6, 21 => 0xbe542df9be41f2f7be35607dbdd404a8bdaa61a2bd015709bcd1dee0bcc7ec0fbc9ea115bc95f45fbc68e8fdbc345695bbd97d6abb975e1fbb89727dbb2517c3bacfc4b8baa1f00eba99002cba10de7cb9d6d3b7b9bfe264b9a044c4b9924fe4b98347cab9653685b9408755b935c017b8e9544fb8e5361fb8b84a3cb887815fb882bdd6b8793e82b834fc82b828f8e7b820f97cb7a047d4b77c028bb73f4d63b7159c8bb703ac90b6bb48d5b67741ceb632a4ccb61ee1fbb57a3175b573afb6b565cb16b565652cb561f6e3b5519280b548041db51d3c0fb50157edb4d77993b4d5ac54b46d8f99b4162937b3d88913b3d29298b3c827e1b3c10c0db398ec25
  | 6, 22 => 0xc67dbb3ac6759e3fc64d256fc624bc8fc6199367c5fed3c6c5ec06b7c5ea09c7c5bdb057c57a93e8c579cd23c5299b4dc5177d1cc5150b75c4eaeda3c4e06cfac4d7efbac48b2227c460a807c3ff822fc3b1f67cc3a5fa49c35471e5c3217e94c31a87c4c315f496c314ba5dc2d474bfc2a26294c296b487c2621cf6c24a4cdac2317263c2245cbec1c366f8c18ebd4dc1749f08c15e78efc14e2a20c1326504c12fd9bfc11e8a84c0d784c2c0c75893c0a48a73c0920075c047a51cc028cfecbfd6fb51bfb60e33bf9f5600bf9a3634bf958d1abf8eb4d8bf8a63bebf8876c4bed58030bec685c2bebed582bebd2cbbbeb0ee8cbe9c7ec1be7219abbe62c5a4
  | 6, 23 => 0xcf7e38f2cf796dbfcf4bcb17cf32111ecf1f0be2cf187064cea3d3bdce474206ce438e33ce09c8a5cd98c07bcd830333cd792c5acd6d55c6cd5cf3c9cd27386ecccf9d13ccb5ce34cc2ab26bcc22a61bcc01ee6ecbe70a9ccbdf9e0fcbb20c63cbace19fcba89d26cb60569dcb146690cb091a81cb0513fbcafdaa62cae195adcad7f953caccc964cac53193ca9d7ed6ca8d6740ca8b5299ca70c23fca65a18aca53b60eca4eec7aca446c1aca2086dcca1b0f77c9dffe42c9d9dc26c9d21451c9ca7c80c9c980e2c981b01ec93154c2c92f74a5c874b800c85a7ea2c84b79c3c81718c9c80c1e2cc7c732a8c783f18ac7516ce8c73cedf2c7086b8ac6c45697
  | 6, 24 => 0xd82f9641d80d9f2bd807bd4ad7faa53dd7e28531d7983b8cd771a37ad7702d68d758d46fd737e40fd72a4371d711ae94d6e67ca6d6545993d6519e6dd6299b63d62671acd6060fd6d5f33adbd5daac61d5d20fc8d5b44c55d59ba59cd58c4fc4d516aa0ad4d1b38dd4b650e4d4919ab1d4542435d43eb6b2d43cf565d3e5bb8ad34c3243d341aed4d333332ed3315ec6d32dd03bd318c603d2ee56bad2c504cad2541dbbd2517d30d244b3f0d234b606d2301433d22f524ad205b6aad1fe53fdd1c63222d189c527d173782ed1544139d14dd929d1246a3fd0fb3992d08c8930d0810a62d0705501d067ac59cfea9cddcfe9559bcfd4138dcfa8f7fccfa54707
  | 6, 25 => 0xe07d699be0784203e05960ace0431105e023cd52e015ca21dff178acdfd0b93cdfb2b069dfa8fc07df97c44bdf8b2c6adf43e0fbded907b9ded73cb3de96bbd0de7e005dde61e1a9de2d1ff7de2aa0f9ddcc2874dd953c08dd8ca163dd82b20add71a4dadd605718dd5a2635dd0d4959dcda18ebdc9794e2dc888856dc4d7d73dbe22f99dbe06c38db9fb214db90490ddb4fb6d7db4cddb6db3e0787db3d91f8db2d5a4bdb293045dada85eddacbafbeda88bd5eda6344a1da5501c4d9e9a738d9813fa3d9774f6fd96ed04bd96a2915d957c5cdd9370797d91b10a5d908e37ed8fb0a08d8c43894d8a4f89cd8a2e254d8961d2bd894b1b9d87a2412d85e13a1
  | 6, 26 => 0xeaab1f4ceaa367d2ea9bcb45ea63b5e0ea5557d8ea38c783ea29737ce9a61aeae9a11632e98c9989e966710fe94d6d49e948f8abe93807dde928f3b2e8f41946e8e8b230e8cfd058e8b00d26e865ac14e82dd9bce78aa79ce73324a9e6dadc66e68eb705e688cc72e67b3c6fe6527f1ce6076200e51e28ade51701ade5114e92e4f1529ee4f14fdde4dd52a9e4d81963e493ed17e47efad5e43b4f16e3ccef05e3b57873e375a074e30ea094e30e2846e30baf4de27a9b0de274fbe0e23f1cdee21a3b07e2052114e1fea7bfe1edb437e1ec5449e1cf44a6e192c94be18c4ff6e17f23abe15ddfb7e12d8313e11d910ae1107f34e0eb87eee0d14920e092795e
  | 6, 27 => 0xf40bd775f3a8cf8cf39c1349f36a133af35d75f8f31a1c8cf313dc64f2af5ffef2aea3e0f28fbd76f27e7282f21c806ef1afd6cff198b4fbf183bd6ff1265d32f11dbbf1f0d87d44f0b56743f0a7ff38f09033fff05d63b8effeb05aeffe17b9ef956762ef7483bdef6aafe4ef5999bbef3ebfd8ef2803f7eec0ba02eebc25c2edbdfa38ed7ffa98ed7c939ced793465ed6b46b5ed68c0aded5664e8ed32a061ed260e88ed147d7ded0f2146ed0da2cfece0d73dec854585ec7303baec62164dec45b233ec3cddadec38bed6ec2d5ad0ec1bed4dec0852e1ec0790f8ec00abf1ebbcba13eb95fb18eb3c5832eb361b82eb154bdfeb0cc886eae21cf6ead60da9
  | 6, 28 => 0xfcc2f763fc8dad4cfc816ad8fc6d7bb9fc3cab1efc1c0b82fc18b96bfc0bcd11fbe1474afbcad9befb8ba988fb6c680dfb5d02e5faf641fffae61a8afac540dffac10bb0faaacbf4faa987cefaa2ff69fa9dc80cfa7356e0fa38742bfa30a7a0f9f34039f9eb015ff9c1b150f9bef4bff99c398ff95a00b6f94acfaef908ac56f8d599cdf89715bff876a225f867ff3ef845caedf82cc016f7fca4b2f78a4ce9f76ea7b5f76d7ab6f6e687e3f6dac56cf6bf1d67f6aa9bfbf68c7318f6286a9af6252578f61688daf6038221f5cbb7cef5c17eccf5aa64c4f5a32a9bf586cec0f582bca8f57efcfaf5044484f4d13dc0f4ce7bd7f48b4c47f4742508f464102d
  | 6, 29 => 0xfffe80fdfffe5913fff239c3ff72ca60ff70ff4aff3cc55bfedd7211feda409efeca6d92fec8f99cfe93793efe741865fe718f8cfe6e5926fe5a998bfe153a6cfdfc015dfdf66f8efdee2be0fde0aca1fdce8df3fdbd43bffdaefc54fd8db721fd8d46dafd806889fd7c6ab1fd76da79fd24161bfcef5556fce84f26
  | 7, 0 => 0x4b7811a0496165b04937c35048a1fd1047e8d15044904a904214273041c8a42041767240402892203e863b503d29a2e03c8775403afd08103ad58cf03ac249f03a7a7ad034befb90342ee7a0320d5bf031cd70d03137b3f02fbbdeb02f9ec8602f9226f02f038a702d7e51b02d3625402d338cd02a4c08f029724fd02828f6e027dd2a4026f38e50265ec62024fff2202470215023fab940235e70102347cdb0229321f02239c6a021d0a6001fd268701d838ff01c1a7c101b6da5601aab2970188bf72016d7b820166af5f015f4010014b1908012d94cb00d9f62a00d7092b00be1df100bcc88900a53ed90059d3fb005018a900419cc8001528ba0010041b
  | 7, 1 => 0x89ef0bf087d456408788030086df8bb0858d1ca081030a607fba0f207cf1f6707cb813407c6446507ad9e1307a1618d07983db6078bce010778512e074e33b20749dc2007316b73071ebcc606f5b25c06f004d706e0c14b06de02a206d1977a06d133fa06bf13aa06b7bd3b06af35db06a471e5068e0765068b2e440684a5df067c58150674bcee066780d306623baf063f8309063f51ca062a658e0612866c0612365d0610e1060602652505f7aa9205f6b71805c4941a05b329cf05ab6a7705aa94bf0592db30056af0ba0567fa5105507aef0544cdf60527f7c6050eb566050cdc22050abc0604fbc89704e6013d04cfcbb004c9b54f04c844d604ba5af1
  | 7, 2 => 0xd3cf84d0d2e3b8e0d16e72c0ce474970cbb9b490cb2e1170c9f1b370c9c30450c98ae110c76b2fc0c684c340c5be1980c4ecfc20c4d96010c4a18d00c45f5a50c1de1fe0c1b94cd0c11c00d0be5ca730bd0c9ec0bb9a7120bb355150ba8a9e60b9552ba0b8161930b66943c0b619aaf0b5d6d290b4595710b236e970b0603e90af6227c0accc2510abc90f40a8231890a61674a0a5db90d0a51d1c70a4a18090a43775b0a3e8b1e0a396b950a3643350a3159330a2a7b3c0a2632930a1c88f40a128a0009dbbd9309d8b2ad09a5de5c097f4255097df19009742cb10956ef76095537f9094879c8093426e0090422d808d38c9608c73dae08c04d1d08a8c36d
  | 7, 3 => 0x121c6109120cca601205328f11c9fc5911c99da211c71d0011b98cfd11abb530119a12d1118773b51182c6e91171a5561165c3021158bc8d1157a4901149f2221149c09211461e9411151bec10faeb3210c7913810ac283a108dfb0010873aff10857f00107e292e1056c74b1055396f102fa32c102fa06b101ba337100a325f1005cc740feeb0ce0fe3bfab0fcf05c80fa7a9490f9f8c4e0f9c2d170f8e1c700f80cf0d0f63d76b0f5e8c8c0eec34c30ee8082b0ed51c0e0ed4fd100ecd8bd50e92193e0e5d667f0e4719060e377fd10dfaf7110def61370de4b7ee0de43af00de050250dcbac3b0db8a9780daeef0b0d8f47a80d4c96070d4371a20d4180e8
  | 7, 4 => 0x16145e3715f1c55f15e96fda15e3d4b915e1b86015da1bd315c0800a15bf0bfb15b4f3c5159e41e515665d4415613a26155737d015554fd015527e7c152d86e3151be2a1151745691515e26114f4acfd14e6f9fa14dc9baf14bb663f14a4c19d146907d9145dc970145b9f5914490e761447dd05142d4ff31410a821140fc6021405c61e13ac2e7a139e8f9613997a1e13946f95138bc72e137cb4c9136c2a4a136a1ce5136868e913641c1c1357233a134f3e6a1345c7c513422a8c1324b01e13196f6513185e1512f741b012ee61b212e9fdde12e4a74a12c28da8129b1125128b84bd12805c6a12724f811255565b12483542123727b5122e34fb1229b727
  | 7, 5 => 0x1a28899f1a19db761a0a201f1a0397ba19fbd81019ed676819d6e25419cf2ef519ce14f019c812e719bab7be19b45c2419a909b8197b0f9f19788070196c97d4196926bf1968ee0f194d45261947f11a1937da02191c880718fc4ac618f4e10a18f4153718ceb74518be4b2618b14b6418a99743189f3ab318917f94184d71d4183b2a0c183ac68c181f27cb17ecd99c17ebe64817e17fa417dd2bad17b1544817acc8a5177ed454177b2e3b177971301770be481769b970176844eb176702ed175313191746a36f173ca74e172c0c581718532a170c6714170706f516fb0aa116f761a716e8fd1716960bb91674e95d1656f99b164b1914163c613016211972
  | 7, 6 => 0x1fbf3ceb1f904b671f5c9dfd1f4d462b1f4a28031f44ca131f17eaae1edef9701edb94fd1eda63d71ed593121e90cba41e586d1a1e56cbc31e4df89f1e1b2e8b1df5c4f81df000af1decf46e1de210981dd645d51dbcc3101d7fe65b1d7da8e61d64beba1cd705891cc877551cbe09f11caa182c1ca711891ca64f5b1c9385c61c92106b1c7cb0cf1c5c0c7f1c54452b1c34b9c01c2a84421c1695531c166f5f1c02e4e51bf4b44a1be1ed621bd52aad1bb5a1481b9b06e31b9aea6f1b8f4bc21b67bfdb1b67a0b01b5aa7ce1b4255d41b2c75891b28af1a1b23c71b1b1cf3f91b1b19511af7262a1a9d137b1a939d131a8bc8ff1a79dde61a7337fe1a51bd24
  | 7, 7 => 0x241a19e724097eca23f4b53323e1233a23dff6a623d4e82323c83e5b23bebf212380f5722371f15e236bcd4e2363757d2357c92323450ca4233fede8233bab09233af54022bd091922abcb4422a69066228741b9226fc5be223e9b9622034eb621f0ebfc21da66e821c06e8b218bfd2921883b57217de21421701c682161cccc214e16c2214d3e85214704ca2146d9af214525f5213b82992118d8ca211250652102b3f420ffcf5a20e5768320dcd89d20dc7ec920d6bd8420c1fd9a20a37ff720a26f7b209b8874208cb324207a8f45204cfb9c202b40b22014b8841ff874121ff7f4871fe9942c1fe518381fdaa3d31fcef5c61fc882a41fc819cc1fc35d53
  | 7, 8 => 0x27bcf2f727ab8edf27872db92773e4862749ceb7273eed212739c3052732949c2726dd4727183cec27018cbd26f679a126eb1c2526e6c1e126c8b5c626b4857e26ada6e026aab89b269c76c02688f48d2675e93626385dd626246b182619a1e426144d362613f6fd2603916d25f197ff25ecd70125e91c8225e14ff725b4bc8e25b3bde225a22a7f25a1f56d259f1f6f259918d025836aef2579079a256d124f25613c15255eaa50255cb14a252529f3250a881e24fedbc524eee44c24ec528724da8a1d24cbfbe924c649fc24c4815c24bc32c924974d61248db16a246f838b246ebc562461748c2446fce424340d99242cd3082429741124295ab62425c477
  | 7, 9 => 0x2b8e85242b86ba172b7d88e72b4473df2b32ee6b2b3290202b180f542aff1c0f2afe093c2afbe5a92afadd812ada82fe2acb48102abc5ba82aaf4fd82aa950482a8cc4462a898de02a7b15e92a77a1e52a5f79ad2a5a95a02a335b0a2a24bd872a20277c2a1bc29f2a10a5842a0ebe7029f45a9a29de0b2229cec59529cb7a7329c9501129afe01a29adcfb329aca9b4297400f8296764912959a0af294c0a52293af780292cb8d4292c7c6e291ea95328f8ffda28e9a04528e6e8b028cb976828b7dffc28acf73c28995994289037b82871e97b28708577285eafc82853d83728508030283dfef1282da5e4282945f9281da14c281c4324281987ad27d27a5a
  | 7, 10 => 0x30cc38d730c97941309c69a1307d486e3059e10e304f16ba304be3c8303b8ec33010a8082ff0c8502fbca8982fac51542f7e3d872f66b7c92f4bfe372f4888ea2f34c38c2f244e602f10eabc2f0037b12ef590472ef0ffff2eee210f2eed69452ed106232ebebfd22eb389972ea2512b2e9f17e82e7edfdc2e7ade792e79a6882e43c3c12e28a2bd2e1f778a2e1d68462e00da062df9d4d02de751402dcf50622dcf06922dc6d7902d6d09202d5b5aee2d514a8c2d4ca52a2d48cd4d2d0b08af2cfd4cb22cfceecc2ce1c72b2cca49c02cb8b7652ca5acfa2c93efd32c7093882c54c7862c2c2a242c16b4d62c13df762c13baf12bb14cc92baf016a2bab0c2c
  | 7, 11 => 0x35389f973532e67c350fd9603500736034eea3f034e22c1634d9b7d434c730bd34aeaf2434a232643491b997348ee9a3347c4c27347b3631344da3cb343c575b341a994934181057340c055d33f8b6f933e6e1d133e033d933c4485d33be2ffb33b8069c33b0f4e333addc96338c9ad23382681d33767656335b2d883342c8b8333fecef333417b6333020a93330131b332ff08232e95e9632dfb21b32db07dd32d4864e32c20687326b4477325bdee93247800a3240f915322d29b131e18fb631c5019c31bfd6e131bdaf9d31b52cbf317dd397316974783165737631558eeb313d76fc3135a5ca312d295b3102705630ed24d930da716d30cf1bfc30cd1c90
  | 7, 12 => 0x39efb40439ea6beb39bf7c73397d4b5e3963cb483951fd30395018f2394ce6cf394c1bb538f267cf38c12eb938b7381e38ab9cc138a997b938a5f1d3389b16443899b8e1386957cf382e8b05382d8f773811290137ffa65537f131a537d6f3e737cd0a9337cad22737b130ac379672ca37808de037579fc63741f84c371fff3136fc3faa36f1a5a336f0ecf736d40a5d36cc818736adfd3e36a3e5b836948cac36831daa36817d76367e8cd63679213036727dff366be99f3638f44e3622fc1e362234e33620a03035e011cf35db239335db1d2535ccf2f835c451c235b7831a35a81d1e35a31e1c359155a7358f846f35895b04355a85df354c0f9d354550b7
  | 7, 13 => 0x3dccbcab3dc8f1623dbce0d53db3cd263db318ab3db2a2c53dac6b2d3d92073c3d71fd593d6b71c53d5a64e23d4d12c53d481cb73d43831d3d1bf2473d084ce73cfbb5063ceaa2313ce6d2723ce213743ccbb39c3cafee803ca896f23ca51e343c9f81c53c8fccec3c7eb0e93c7bdb083c6977bf3c2ddb993c2cb0aa3c05e1c63c031b2b3bfab7943bea78c83bdd30063bdb27683bc085b53bbb8b303ba453603b9ff1063b9f35823b90c3623b7204a93b1fa0fa3b1437703b02a7df3aeff1ee3add98ba3aca73853ac02b873a9050163a8927f03a810fb93a7c24803a720e8b3a6bda603a6372fa3a581bbc3a5309ac3a2658b93a21ad653a1dbd8f39faa42b
  | 7, 14 => 0x4253ddd4424d62df424c735b4246a26b423d725a4224a1e64222f01b421e5fa141d45c47417c5d4241588a444156fa74413b39d3412db29e412502c4411fff9b40e06b1a40babcb240ba3bb340b04b7940a13d564099a799408708d2407b21bb4058957e40557936405330b84046e1d3403df3b0403939473fed7e433fe1dd833fbcee743f9fabee3f7b302d3f775e1d3f610f843f5618033f36e8fe3f25e83c3f12e7d53f120aec3f0915563ef869953eeebae53ecfc2983ec491353ebf5c103eb68e013eb53c103e8c6d673e5566aa3e51fe3b3e4888b93e297faf3e2548743e2424c43e1a70753e19f81b3e098a5f3e0301fa3de6cc3b3ddfa6723dd32e26
  | 7, 15 => 0x46a6e059469b9739469151e146731dc346691c0b4668c5dc4667ffa9465bc5704658d7554634889046163f444613b524460741f345f085d245ef867045eb319d45ea640945e12de845d5b36a45ab88c445a22c60459ded53458f4eb045860d55456cd12f4566e4914561370c4542fc5945206810451cb28d4513b58c450bc69044ff399a44f51e4f44eecb5944e281d044b0b53e446609b6445383ff4452ac38444c87ce442bb7954421a80f441fad5c441082d6440f50e943ff470e43f8662a43ea59e943860e614364a1c5434d0023432b8d26431d689a42f9159c42f8136942f438a742e11d4e429fbbee429d17f4429d04e14276fc5d4266f78e42581b1b
  | 7, 16 => 0x4a84bee04a5567234a547c6b4a4cd7ba4a4cbebc4a4801a34a477bf64a41fc214a241fda4a2198354a1749a94a09a24d4a07ce4749fdcc6249f28eb049ec750b49cea90a49cba35549b8a9b249a68b81498c16ba49875221497fc68c497f769a494f1930494566c6492e513d492a2f2d492238204915aa8448ff33ed48f9d24b48a352bb4887d5014861424c484a66674843e7c548227863481be084481b484d4819753a4811c57e4811a743480d16eb47ef23c547ea9e3847e55ee647d40c8447b6d92e47b5fc0247a969a6479808d74761b4bb4730b7214730886947199d0f471022a146f78d6b46e1230b46d9577146cfadf846c815c946ba482546ac3d9f
  | 7, 17 => 0x4e8393474e8225634e7e3e764e682ae94e5aaf8b4e5763f64e548ad54e4ee7924e31041e4e2ff7f04e2e2ce84e1ca4aa4e10be834e07ed664e0048744defa2b84def43ed4dcf06ac4dc999094da171e74d97cfe44d8df0ab4d49c51c4d3bb9954d377cf14d2037214d10dd8a4d0e53624d0de4ae4cc525284cb10c7f4caedb654ca9aba14c95158d4c56410d4c36b62c4c2f2f0b4c1c10e44c1937c34c0cd55d4c011f6d4bfbeabe4bd9d9024bc1ea254bafb81c4b9779ef4b92cec84b8819614b7cf24e4b74aa254b4590bd4b3060ba4b1ecdb14b12ef354b0f0b5f4b0e98b34ad796b84ac954934ac8aedb4ac75fab4ac001f74aaf9a9a4aae98814a9c955e
  | 7, 18 => 0x52e0693b52dfc42352d7114752d6506b52d24c9252c4b58f529e822852996d67528b5c3a5271f78f5270ec6c526f455b526290aa5250435052444baf5226ff28521771ed52084b2c52083abf520822f25202c82651ff9fc651dd5c7f51db4f1a51d54e5151a724df518fb9a9513f899f50fcb6f250fc017750f73d0950f4e59f50f30d1c50e477c750dd7dcc50da5c0050d592b550b5442c50a46e6050762cce5073ca9250721ffe50531f884ffb3acc4fbcef414fb750c94fb0d1a94f9c61274f968dac4f961a4d4f39f6e54f2bb9314f1c75a54f1338b14f09552f4f028d144efc444c4efc310b4ee201a54ecbc8874ec6e29e4eba6ac44eb961684eaa1ddc
  | 7, 19 => 0x5745f5a2572f7d5b5713d2f35713889f5710d06857106ce856e255e956d8587356cdf0e356ca673256bec10956bdef5856b7760356abf8c156803d4a56713ef956580f695618d88a5618d38c560e5a5255f8209255f262bd55eaa36555e7a0d655d9162255ad9b2655a9a5e65593c9de557b2b3d555923eb553eb09b5512d64155073dee550243ad54f92bae54dec25554d7b0a454b2151054909c70547d82545477e0bf544b4e085431b23f541cbc57540efd8e53f8e5f453d8282e53c3f8a453a281e95396465d538b28a75383453b537cb1a6536f7b70536ec3c3535d66b7535b431e53561912533d603a533c8eaa5329a8155315d082530b24bc52eeb51c
  | 7, 20 => 0x5c2df5455c2749f15c1281dd5bfa388a5be7e2d45be1456b5b8ebd535b758b0b5b6e26785b60eb4b5b3254e55b2fc81f5b1760205b10def85b0afe455af6329a5aed0b785ae5a6b55abb7be85ab8a9c85a9cf1fb5a8bf5985a757c235a69bac65a69b42a5a656b815a525da15a39c8685a2cc3f45a1effc55a18df405a03245a59d8d2e559ce8f2059a0884e599470e7595aae74595387ac59378d3d5922191e5916f36a58eb648158e5547658e3a88858c8e82958c2ef5958acce97589f243d5874c9ef58612ef1583fcc8458224c15580cf400580aba2258039e4a57db40a857986259578b5759576b71345769d3f65768e8df57520b7f575114f5574a3c07
  | 7, 21 => 0x5f704a405f6c6d735f6bdcae5f51c0685f4dc09b5f4b38035f3975ba5f1e84675f13a1b05f105a035f084a655f0298eb5f00935f5ef8a6be5ef83f6a5ef7b5895ed1d7c75ec362915eb0206a5ea8c1a25ea7c8325e997e165e8bb1c25e88f3ec5e7b8a525e68a6715e5c21de5e3e47cc5e1f89135e186b815e053f7f5e0044cb5dfc34645df824895debc6bd5dcc475b5dad314a5da5e68a5da496675d9f04085d995c535d97f1e35d93c7dc5d89dc9b5d891cb05d763cfa5d73bb595d662efc5d23ad855d1815015d068fe35d05c6aa5d05a0265cff8ca15cc2fd935cb20cc55cb0d0985ca5bb045c783e605c70547a5c55ed175c4ed3265c48820f5c3e1725
  | 7, 22 => 0x640ff98863fe5a4f63aef8ce63a3550a639d7a8163965c286395382d637afded636bc266636a2e8a6358a8536337c3636330fd41632afeaa6325ca356324bf9063087f966308311862ecca9462d05fb862c46bf962c41b6f62bc2e5c62a208df62a0b64a629e55bc625259e26245d479623b83c762284e6d6214293462125aeb61f2286061c88a1061c7627361c260a561bfce0461bd9d9461a3397a61947a5e61272a916116a1b7610788a560f6988460e6e5d1609ef8cc60995c9c607ce25b607909e86061a65e605adc256015d01a601407685fefbc7d5fe6e2375fdec53c5fcd3a315fbb6dbe5fb986bf5fa624535f98d44e5f83829a5f748a6e5f734c1e
  | 7, 23 => 0x67f6d85067f48ee967e36ec267d44f0c67d0bec567bd3c87679b211f678b32f16785dc5d67851a7467796d5c6776708767729a9d6772202d675c996667598af767539f086742a7d36739e7116722d4746722c01367138494670c829366fc2b5266f87fdc66e1473f66d5e2bb66ae513366a96d15668dd8d9668d7559668c7880668b46c3667cc29c666852136653a3d96620cb606606f81566038a7165f1537665dd7ad365b650ff65b5e2c865a7c8e5659ce0e76567abd6655c4e5a6555e603650c780065033ab0650131ff64d8318264c2c51364a6aa8e649840a56493563e645d37e66456be9164565a3d6453c4ab6452822c6429262164220420641a3acf
  | 7, 24 => 0x6c11f35b6c0838006c0241676be204266bc7b2ce6bab9a0f6bab0fb76ba0ff156b97dde56b8a322a6b814bcb6b6b65bc6b64eb456b5216e16b504f2a6b373abd6b158de06b031d5d6aef01036ad963c86ac4e77d6ac24e856abb4c916a8daf246a68939c6a5db3226a5bfd796a5914646a578aeb6a3e19af6a288a666a0e132669efc45d69e6bc9b69e273f269dafde769cae70769c1222869be6e3d69bdef5a69ba488d69b7dbab69a3c37969904ec9698f8f7769548d24693b83b4691179586904c44368fa1d1868e7b9c468e2355b68cf673f68cbe03668a27d606895d6326874de26686734ab68406524683ff7ca683300726821124f6805512f67f9203e
  | 7, 25 => 0x7019dcc1700eb7ac7008d5c370075b826ffa923b6fef05cc6fd024f66fc2e2136fc19cc56fb34cf16fb2fb396fabc8ea6fa45a446f9bd6eb6f976d6a6f7d4c3f6f6e8d686f66647d6f658ee36f63eaa86f5bcdad6f35471b6f2968226f0fbf896ee594e96edfe1eb6edf7c9c6eda19446ed707cd6eb001fe6eab821e6ea95dc96ea3fb3f6e9f61156e9f0d0f6e83e6036e6dbd796e5da7876e49775d6e23ace86e238cb66e09f0ed6deaba066de631ae6dd6706a6dcf6dbf6db7096c6daf0a4c6da5f5c16d6b53c16d3bb6386d10cd446cfd717f6cefd97f6cda2eff6cca26066cc810516cc649a76ca3e6ae6c95587a6c76c0d66c7197d26c6b07056c32bc6e
  | 7, 26 => 0x74f44fdf74dc14e974d2ee7474bb12fe74abd54f749e90347499a925747a456a744d33b17445dba874391d8f74381a62741e67b873ff5c9c73f2fb3373e4978d73d5181073cb9b5a73b91fc173b7125c73b11193739d6ef2736c3eab7369766e73615797734f987e7322a3cc7313649973125d127306a1f172f8e37072b04c0372a7aeda72a4a009729b2e07728607ef725cc5e4722f623071d3a02871cfa26f71afb55271a437ce71a152de719412567164bd9771621237715adeae71541dde71286c717107bc0970f6156570e8ab9670e5328170cbec127096dd277087741070813c8d7079b34b706c373970599449704f83147048568a703d59577039e208
  | 7, 27 => 0x79cc424479aaec4779a35476799ec211799323b37988b4ed7937c4ba7928d93379245e397903deb67903336d78f9f42d78ec302a78db4aa878ce081b78c6869578c5301a7887bc037881ab047862d6897860e63977f9219f77cbd18277c666a777af50a9779b7d207791cd22778b3aad77496a09772dbff5771029f376e3013076df35ad76c5f4a176bd979876b692d37694c762765d257b764a109f76443b0a7631c5f17625fb8f761a4ad8761777c4760c4d2f7607aeab7607a4ff760633f375f1af5375f001ec75ec322d759d97ad75885984757b396375715fc3756756de7547f2db7529db257526b521751d7b85751c960a751601bb74f972b174f73c8a
  | 7, 28 => 0x7ec979357ebb02347eb814087eb5102b7ea84afc7ea7e21b7ea0af847ea058c27e5eb0787e4140607e1ef2e07e130d227e09b8877def11c17ded3f657dd66db77db3707d7daf3cfa7d87c3987d87996f7d75a7907d7287e57d6e9ad67d4a419d7d400cb77d3c27ba7d1c992e7cfb163b7cfac11e7cf70da37cf5445a7ce0be447cdd74017cd892447ccfd6987cb55eb97cac53e97c9346e87c8eb8d27c85f1297c34289a7c2e85b57c2e4e137c22c8557bd6da417bd0f3f77bbe961b7ba3efb57b725d687b5ee8917b557b467b3657e27b23787a7b04d49e7acabd817ac3e1087aac77f87a9eb29b7a9de2df7a5ac6337a18590079e743ee79d5350479cc443a
  | 7, 29 => 0x8366508483597bf78342e145833dca22832f88fb8302b3d682f7a9aa82f798d582de8c6582d3c78c82ca0a1582b2a86082944ec1828ebe068276723e82680ca3826565368263a167825b8c1e8251d92d824c5224823546b78220a677821c663d81de8ea0819c32b281957b358192298c818c116e818890e5818058088159ec7881594699812cbdc38121403f80f5fc9980f404cd80c5100980bb9d718092bff0807f8a09806943d18065b407805bd7b98048f48380458e7c803b48608016013280093cfb7ff6ec087fe5b2e27fe1132b7f96e5327f8b37257f580eae7f4a638f7f442a5d7f3fea847f34c9357f348d087f2ae24b7f18df5c7eeb3ab57ec9c7b3
  | 7, 30 => 0x87a34c43877e346f876544dd875ecb88875065c187436f188738119c87263362870c485c86ddc1cc86ca105686c2d7b186bb989c86b551a7868a89588687ba56865fd91e865a6026864b9dfc86453eb98643cd18864345b386339b4486280b638623f743861a5c818618a37a860c2be685ed815585d6dadd85d4446885d2e6f085c93bbf85b1d8b385a804b88599d41d857f377785721f6a854ff90b851e0395850cdfae8501edca84d829de84c8f40284a52c19847874288467946f8461b807845b963e8444c72a8432d450841cbaf984135e9583fd68e983facee083f73f8a83f3c8c783e19bc583cbd3c083c148a483bf71ac8394a9d4838b11208384e7c1
  | 7, 31 => 0x8d6030328d3bd3218d2a939d8d145d498d0895508ceba3478cc8962b8cc365cc8cbb13f68c9fdcc18c9ed3b58c89107e8c72bb908c680ad68c4cf9f68c3afb688c0280a78bfbe3e68bf682a68bdf29f48bc8a39f8bc5bf8d8bb1328c8b970fe28b793b1c8b6cd22b8b69ff958b290a9a8b223eb48b1eee678b1cd1a88b19ef738af30aa38abc62618aaa79df8aaa1a038aa2abe88a9d0fa98a8d43198a5569018a30541f8a1bbb0c89c7447a89c41fb189aa6e4a8998ffc98944bb888925f41589008caf88f6710c88e9d63988d4a70b88d4431e88d0977b88c8180d88c3bb4f88a68f01889d1fc48887d8c7886e940c885da74087f64f8987cdfc7f87b698fb
  | 7, 32 => 0x9241c9b4923924e792352ad9920b519791f26bdb91f2424191cac90e91c3067b919a854891828050916ce0339166f9569150aeb29148a6d391327d4191247aca90f6af8390f4200990eb9e8f90da840e90b4fd35909d860b90943691907955279036f75f90363172902116719013c2f89003d8178ff3586c8fe64c428fe4be988fdfe3ad8fd91ed38fd4ba888fb6970b8f8b65ae8f81b9038f3647458f215ec08f155ba08f13439e8f0f37268f088a868f04a80d8eee2bca8ecc8e8d8ec7b0ec8ec451bd8ead3fb68e7489688e54e7568e46ca478e2a20bb8dff31bb8de9d42e8de7e7f48de04d178dcf754a8db72a9c8db48e2e8d9ceb668d7aed198d76345a
  | 7, 33 => 0x964c72dd9643a1c0963c85e8962c21479608812995decefc95dd264195da1b1495d149f795c9546a95c7433b95c2472a95bdb7e295b8ff4995997b3a959764f29595db7995893457956d054e956ace78955beb7b9556de689553881e954a07bc9531caaf9517d5a394fc3fe894f465cb94ef27db94e7b02b94e2b7a694d7aff394afe6139493f2d8948886d2947cc7b294726a869466b5f394603ffe94305746941fa722941f45fe9413c887940b257293f233f193d426c093c5474f93a54b6293999ea8937a715a93779839935bb2a1934ff48a9348dc319340ec7093384e8a931d7407930c846492f9ae4292e5ce6792c9bc5892771213926dc3e992442c9f
  | 7, 34 => 0x9b0e75849b0934bc9adea2a29ac71f4c9aa9e49c9a9d4eb79a997c5c9a8bf7aa9a5a55db9a4f11f79a4707359a443a799a43ff869a1fb4599a1dcd2a9a1c8ce89a199fe199ffef8899e5a3ac99b7a33f99b00cd099a4ff3f9996391b998e521e997c980a9973b2d99971633f9967cf7a9954210899357d91992a250998ed5ada98e4747098cfe07398a20661985506689836ef269827a1a89811ba8397e4155897e3684197d1cea797cd224897bb039a97ba516c97b54d0997941ecf9785ee349773f442975f76de9754dd7a974fdb089741a5ee973444a3972d529c971486999712bbba970c0fb2970bfc9f97082ca196e7d77e969c8921968f83869663bef3
  | 7, 35 => 0x9ed42a8b9eb87ebc9eb1c3c19e93c3c39e92180a9e874be99e80f06c9e80d2949e722ac39e5b2f2f9e50b2d69e4ff7719e3bb3879e39f6b59e33d4ec9e0b32289e08a8109e0665df9e04ec509df4f9a79deb9d439ddd9fa89dcf7e389dccd3d09dc17d239dbc6a389db6df979daa7bcd9d90ff929d6172129d5d266f9d57fc609d4487ce9d3e8f329d3df8079d19f3d79cf7f58a9cf729b79ce51cd89ce0f4729cd5fbe69ccfe2c89ccba03e9ca733079c79a6219c73ed129c6d66999c5870b19c4bfecd9c33cacc9c2b33e99c1ee6b29bfb0ed09be618e89bbb16a49bba10939bb5ae349b810b9e9b6fbc599b5d5ab19b5c32659b582d4f9b1d4b609b1a9d6d
  | 7, 36 => 0xa34c8b58a333f748a32d150fa2fbe49ea2fae475a2df922ca2dae39ea2d27824a2c78c72a2b6e216a2a0d34ba28e7069a2702814a26ace1ca26ac316a23ed8b4a23d3a6aa235e5eea22151bea21c5613a21811dba214873fa2066a62a1f4e361a1dc3ca8a1c22db6a1b636a0a1a22f76a1a20c5ea18ed7a9a18a9acca18a3923a169e4dfa14f5298a14a76b7a13e3f1ca13530fba101dc92a0ed920da0c9df3ca0a58af5a0855b69a04743e6a03a73baa03392daa027b6b4a010042ba00323329fe6c5d09fc674529fc0eb1c9fb5b7039f9a5d389f97f4469f7c5e859f7448489f67cab99f607b5b9f56ae149f339f7c9f1606c79f0dd7639ef9a3b29ef32a5d
  | 7, 37 => 0xa76b4f4da758387ea721479da71f6b9ca71b1cf9a7171d2ca7070867a704c7d4a702d24ba6fce6a9a6e74e9fa6e55fc2a6d45b7fa6c7661ca6c1121aa6b5c86ba6a6d81aa6a3dbada693cbd4a6768364a63d7b49a638958aa6375980a628d244a612076ea5f87e3ba5ef21d7a5d302cca5cc6a95a5c97b4ea5c501b7a5c452f6a5b1e107a5a85f83a5a48fc4a57e47e7a57db4c8a5779ea3a571e416a5695ebba5689a4aa560ab03a55ba7b1a55a2eb2a54714f0a54213c6a53f8738a5219aefa51dfb43a4f18a74a4d4300ea4d36ceca4c7102da4c4901aa44920e4a43b3c49a4322740a42ecbe7a427599ba419bb41a3d9c2d9a39c9fa5a39a85eca375a935
  | 7, 38 => 0xac4e1c59ac2cf0efac203c81ac1de386ac14ffc7ac0ed65cac0704f6ac01b2b2abf282b2abd8c14babca3a84ab96f9f1ab91e6f0ab7e2dacab665f9eab377bdcab3644beab027ed6aaf7e2b6aade6832aad95e63aab912e5aaa3eea3aa6f4d85aa6547cdaa4ce91baa4ba25eaa4adaf9aa46866faa396a82aa382340aa10c396aa09001baa0163e3a9ce7a41a9c34916a9925c3da9744f92a946f7e0a930a090a917ebcda8d0e661a8cd2faea8c61426a89c906ba89a1b07a88bf54ea87357a6a8697a5ca862c0e2a8617c59a85bcdf6a84315e6a84135a5a8126a7ca803cea5a7eaf4a4a7df1306a7ca9047a7ba6418a7a821cda78d74c2a78974f5a7752a14
  | 7, 39 => 0xb0cb711fb0cb299ab0bd8805b0a4529cb0772feeb06bd9f1b044ba39b0443e12b0242f0cb00f4313b00c87c6b00c731faff8c172afe9653dafd5efccafa53cf7afa4eddaaf9a1b56af957413af821051af7e5c2daf78aea8af61540faf470c66af3e8548af37dfacaf2bc6ccaf2022c0af0c0464af0a244eaedd696eaed5d7dfaec114e0aeb8f7e5aea4596dae97b0e4ae8c1e47ae882697ae7a07f8ae72c9a6ae55d511ae44786dae41bd61ae1d65c2add89541add5809cadcd0e94adccffe2ad9e7681ad9e6328ad9210a8ad880433ad663d78ad6516d7ad00c023acf651fbacd64ebbaccd493bacbf819aacb82031ac8d1448ac69065bac64d779ac6240b7
  | 7, 40 => 0xb3f37ff8b3d88913b38dc83fb36a5ba6b3686ebfb35f3903b353406fb34d471eb33dffa7b3325a4fb32a9fbab319a816b3156a73b3129c5ab3124904b30fc269b2f700ebb2f3fa9cb2e78f07b2bb1f6eb2b9f9edb2a179deb29fed24b28f99edb28cc84eb284a922b27d94c4b27d87b3b2701879b2536222b23ccd8fb22e5d43b229ceb8b214482ab20860e4b2069b61b1fcd682b1e9f931b1e370ccb1e10a59b1ddd172b1dcc1b0b1db2302b1d6667ab1c6f412b1b83d18b1abc8e2b1a7c4f6b1944398b1908a5bb18a7eb9b1838f47b177d426b158ad0fb146c193b135d172b1350c96b1225872b11cca9ab0eb414ab0e9a2f8b0e0351cb0df4c38b0de31ba
  | 7, 41 => 0xb93a9098b9238bb6b9108e20b9004fafb8ddbb05b8bf43d0b8847b2bb881c1ceb87a7005b86683b3b8448a1db839de42b834e987b8110090b7eac49db7d57de9b7d23254b7beecdcb7bab91cb7a8f6efb7a54ad1b79e0a6cb79bb9cdb7978207b77bed4eb762103bb75ab982b743a03bb73f38ddb737b8cab73008afb72c1044b7252a3eb709617db6e7c2d7b6d95c73b6b07254b6a66bffb69bbe27b66d152eb645a547b6446e8db6187b80b5df9bc7b5d34d7eb5a04bd8b596df42b595f587b58b985db57ed2c7b5789ee9b53a4d8bb52bb7ccb52b8dd9b502db71b4d9ef3db4d28f2cb4b93610b49f5dfab49b03b4b48fa638b47fc8dbb46067c3b40748ee
  | 7, 42 => 0xbccbccecbcb5f9c4bca06b93bc9fcb20bc885194bc821cd9bc7ca571bc6f13e9bc6e4e24bc5e719abc43a1fbbc29ef1dbc18e94ebc0f5555bc08914dbbf70aa7bbf4d41bbbf2c6b6bbf07120bbecc5edbbe8a43bbbe1e2ecbbdea910bbdbb2cabbc7133abbc616cabbb4f983bb9f5d81bb827c52bb814ae1bb806eedbb7a6e24bb752a4ebb6c4870bb6bf353bb49c479bb42564bbb10d39abb02fa31baf72478bae435a9bad52f3fbacffe82bac31091ba92cdc4ba74eb27ba5b097fba4dfb32ba2fc850ba2cb096ba1dc18dba0bd188ba084ee9b9e15606b9cec865b9ca7d3ab9c6ad7bb9c48415b9bb368db9a8cac8b96455b7b95c709cb9472940b9414607
  | 7, 43 => 0xc0ad9bb0c091d8acc090a6a1c06ae177c05b3a2bc0511894c0324461c0258b7abffd43a3bfedc349bfebd318bfd96551bfd87989bfc27170bfa61ebbbf8928b0bf851e63bf52f044bf309476bf2ee437bf2e45b7bf1f539ebf1f1ad9bf1361a9bf12c69abf12365abefd328cbef5b719becaf537beac5dc1be8e52e7be8849f2be7b7a98be7869a5be64aeffbe54e56bbe4fa5eabe4929dbbe45354bbe42b3c3be36b069be302c54be29d51fbe159bfbbdd6d212bdbb85f1bdbafbd6bdb3ec25bd926250bd8cffe8bd82f315bd6d1549bd5ed2c9bd5c6ceabd197d31bd191450bd17c943bd1389afbcf80b4bbce0ccf3bcd68bacbcd077d4bcd04b96bccd3c32
  | 7, 44 => 0xc4c8c1fac4c06a34c4b73dc3c4b67f76c4a34fb4c49fc19cc47f0672c45e3e13c4548204c44c184fc44253a6c43879a0c4246ba5c41c6de2c40fc27bc406c3f6c3fc8378c3f04a81c3e51636c3e3ccf9c3e22da4c3d67c2ec397c206c38aa067c388e0a9c37df2b8c35a0575c359bbe0c3248b03c3016f00c2e38681c2daf057c2a67a92c2a56e5cc29ce6f9c2871568c26e9b1ec23643aac22ee1b1c22874bcc21c3bcac20f561cc1fc4355c1d06a93c1cd9172c1c0d374c1b1df49c1a3f685c18d7171c18ac36bc17f1d37c17bc8e3c14c55a4c1483ac7c1438dfbc1319ebcc12326f1c11b76cfc1089cd1c0eb8ffec0e7a473c0df4715c0c437dac0b2d9e3
  | 7, 45 => 0xc87c4895c86cd06dc86001c5c85246a6c8434241c837a5b9c8357a45c81718c9c8038ab9c7f32799c7f1097ac7e502ffc7bad76cc79e44c6c79d99f1c79132f0c78584e3c77de6b2c7780d90c73f73a1c73a3842c7359b94c72a8082c7230208c722d832c7213e39c708d5a6c7052d8fc6fa342cc6ea1edac6da919fc6d9a3e1c6cc81b1c6a7b63bc6967e60c68acfd0c67e37efc661a8abc6552034c631af6ac624a087c60d5ae0c5f87b2fc5dbc5b7c5d31518c5ca4838c5c9a184c5c58b1fc5c197f6c5a7e8ddc59d46fcc5967d60c590c57cc576e732c53eb494c53d52fac53bdf28c53b428bc5367578c532c1fdc51c6308c5108671c4fbbb8dc4f17c22
  | 7, 46 => 0xccc52a17ccc38f5fccae100fcc94ffa7cc94d1b4cc89850acc7fb1e5cc6ca3f1cc67d89bcc5b0663cc2a050dcc1d501fcc0b7f34cc03e04ccbf9f0bdcbaaf856cba0c6c9cb9fc35fcb9f0c58cb86f89ccb806ac0cb6fcf27cb6d7b75cb6cf6becb5012d4cb46da6ecb3cd9c2cb3a78bdcb349801cb1e07d8cb127958cb0747f2cabe2c2bcaad8242caa8f2f0ca9ce0aaca9136ffca625a61ca546425ca5242a8ca4c27f1ca4437c9ca04774ec9ce4e2dc9ca7c80c9bc0c62c98e47ffc976101fc96fe6b4c94bd0d6c94bbf5bc949b499c940735ac92b194cc9270b81c900de10c8e2cba9c8da031cc8d01b93c8c76db2c8bad4eec8b8c183c88cbe2fc88bdcde
  | 7, 47 => 0xd1cce4d6d1c63222d1b1b30ed1967357d1966206d1949a3fd1625c5ad147e76fd130e37ad125fadad1241b8ed0eed897d0b92cb0d0b2fbe9d0a4ecf5d09d9fafd07fa50ed04078cecfffa44ecfed907acfe5b97acfe58539cfd82b8bcfb6afd6cfa5c7d1cf8c86c5cf8adf10cf7f2372cf73c5f6cf65523ecf3dbcd6cf290deccf267fdecf200b65cf0226d4cef66f10ced7dda7ceccc617cea83e58ce99c02dce965aa3ce9359fece8c3db5ce84f52dce8368cace81bc83ce766a17ce6b659dce4e19d9ce41cb87ce314510ce2de902ce1f2662cdfbffc3cdef1bebcdebb28ecdc3a06dcdba0f3fcd667432cd66305ecd366db4cd2c15e5cd2585cccd242085
  | 7, 48 => 0xd5ea96c9d5e6dcbdd5e404bfd5d53946d5d51448d5b44c55d5a576d8d588a220d57a8d8cd571a87cd55cd284d55bb967d5443201d5220327d520bf1cd50a9c4ad4f3a2a6d4f26931d4eb7512d4e5f105d4b37de9d4afca6ed48b475bd46403b9d45e380ed43a869fd425abe6d41890d1d40806fed3ff0dd7d3ebfa71d3d3e2c2d3c82579d3c5c492d3a2fce4d39eec29d38c70d1d386faa9d37d0310d37217a4d35f5289d35e21b9d338bdb8d31f0cebd308f4d3d2e797ebd2e7866cd2d954e0d2d79b92d2c027f3d27b8dbbd271ba71d257e8b9d2576f66d2530b25d24b7a5fd24558f5d23c8d64d21a4668d21608cad2098388d1eba38fd1d5054fd1d4b423
  | 7, 49 => 0xdab95c9dda8de37fda753f05da6a175ada5d1ebfda02426ed9e0ee8ed9954cc5d994259fd984ba31d982c8fbd96a2915d958b280d92f579cd92ea3f0d92e1b4fd9137c0cd8f3c676d8f349e5d8f29331d8d63aa6d8cbd40dd8c624d8d8c619e9d8bc4c27d8b01579d8a821bdd8a2e254d89c90c3d8835026d87feed3d871e3f2d85a9eb2d841a5abd82f9641d811c6ecd8114742d80abb2ad809fbf4d808765ed7ba2734d799948dd793416cd78551a4d780932ad774fc9fd76bdd72d75e8d0fd74b1594d74112a8d73f0427d73c146ed734ab98d6f1bbdfd6e4d0ced6e43372d6c6c233d6a4b02cd6827ea1d681672fd673bc16d636b048d62472c4d61026d8
  | 7, 50 => 0xe00cf004dffb863ddfdb1714dfc6ffc2dfacc4d2df7be3cbdf6ad04adf4e7014df43e0fbdf38302cdf138139df06786fdeff5c9bdef0ce67deeb28edded73cb3ded18932debc3eecde91cd35de745567de4dbcd2de3a34dcde38ed9ade351d26de1bdf38de0f6c1bddea6151ddcdd0f1ddc3b88eddb228ecdd91b2b0dd838215dd7acc59dd4c907edd2adc35dd2587bbdd22f5f6dd1606e5dd0fc91fdd09945fdcf68da6dce97599dcd86720dc963620dc8942f4dc7a461adc79da45dc5d34addc46d9ccdc0b8b92dbff3966dbddf37bdbd48203dba270bddb9a59b0db67308ddb592861db4ac3addb4329efdb122cf5db0ee384dae6d098dae3d806dad3c4a1
  | 7, 51 => 0xe51e4760e50cd6afe50845f1e504fe09e4f24348e4b843a0e4a9c7bfe4966ad9e46f7636e44ecaabe44a5e60e4247b2ee41dd603e40862a6e3f69acae3f3bebde3e8d0d8e3b089eee38f2d78e3887ac5e3866ba8e36a7336e3674975e32a3eb6e30df211e3032fa0e2fc6deee2de9862e2cb892ae2c0314fe2ba5319e2785dd5e27552aee24ebddfe206060ce1f99963e1f74cd8e1f35799e1e4d452e1d8969ee1b5925ce19bce63e19067f4e180ffd0e1645e21e150ad2fe1231cafe0d36f7fe0d17bb7e0b20044e0a41ba4e0a3b5bae08cffe9e08654abe06dc73be069de67e04d6edde0413963e0404e8fe034b207e02ae3ace01dd565e01ced4be015ca21
  | 7, 52 => 0xe9b06a39e9a4ea40e9a11632e985868ae9840b59e983a883e98385d9e973b10be93d90ece93a5caae90be174e9060583e8e2d4bfe8e13f4fe8de9d66e8d75813e8a04ee5e89fb0f7e881f5cbe86ee786e86005fbe8455ff1e824c3cfe80761dfe7c18b14e7bd6f55e7a81ddce79d5b38e772a723e73a75cee7311744e72ded3ae71b797ae71705cde709cdffe6ed781be6e4ee01e6e489dbe6d5aeade6d3c175e6cd002be6b4c439e6aac4f1e694d16fe6936f92e68f460fe67b2052e669c3c7e64b0094e6436dd8e6334511e6195402e60e1546e5f2c308e5f1b306e5e1b3ece5728106e56e18dee54f2f0ae54ed277e54e6e14e529b284e529538ce52648e8
  | 7, 53 => 0xee00b611edf34286edf00c4cedd69c6fedd50515edc1daccedbaf7efedb87e68edafec3beda2ad41ed9c5f5ded8d83bded89498ded7dc820ed7b3b92ed2d3eceed105b43ed0b7057ed08e3c9ecf958ccece2987aecd341aaecc15debecb2ef96ec9cc97dec99ef6dec8b027fec773c84ec6e369fec608063ec5093feec2c7454ec1d97a3ec15d550ec126af2ec117f2aec01c0ebebe2db01ebc56ff2ebc3e23debb44423ebaef547eba52384eb9fe688eb85f5aaeb781bb7eb3c9d7eeb295266eaf6325ceae1546ceadc87a5ead36173eabefb5eea9c4ec2ea8b3a97ea61766bea57a2c0ea51b237ea290b9aea00f266e9eb0ceee9eaae4fe9d791d3e9b813c4
  | 7, 54 => 0xf198f40df15ce2fff147d1a3f1411580f136cbbdf12036a8f1195156f0e8e1a7f0e1485ef0d81ed1f0d78073f0c49457f0b8e476f0ae2f01f0a4ef4bf09b91cef0857a5ff07b02c5f0799319f06c71b1f060b86ff0523c8ef04f03a7f04df3e5f03f82fff0296f4df00ff842efe6400aefe07090efd46819efcd2b36efae6c75efae69a2efae4555efa703a7ef9d0c9eef9c250cef7db586ef6d81aeef2c4c96ef0cfe70eef0470aeeea3911eeea2ebfeee0a72feedf8033eecb7885eec36cb2eec01b09ee985603ee91d2c2ee88cfecee852be6ee792fa3ee58d852ee530aebee459ecdee36c9a5ee343295ee339772ee16f6edee12c54dee122faeee04b134
  | 7, 55 => 0xf5cd15e2f5cbb7cef5965c73f5956cdaf592069cf582bca8f57ec026f563e839f546d467f5424769f50c685df5007353f4fa5cf0f4d6409cf4d2a7daf4cb7685f4c5c3d0f4c177d5f4b303e2f4b1393ef48e01d5f48a3216f477dc2af4728f82f46969daf4635419f4541892f43262ecf423ecd5f4211c37f4081177f3f82decf3f004fcf3ee0630f3e12f91f3cfc6e0f3bae781f3acd201f3a8a818f3487b4df346e419f322257ff311152cf30c35e9f300d86df30000a1f2d2b8d4f2cbede1f2c6f385f2a7c4c3f28fbd76f2751edcf26e249ff26e0304f2543717f24fb088f21f4530f202c713f202a725f1ce1097f1c27ab3f1bc0bc8f1b3eecdf1a1fb4e
  | 7, 56 => 0xf9b355c2f98630cef9537693f94130b7f93a5051f9340caef92e4bd3f927c9f6f9158fc7f9091736f9072933f8f50a85f8ba995df8806e93f874971ff86c0bf7f8697190f85feedbf85e47c0f84c9415f84408b9f800cd8ff8000cb0f7f3e07af7dc98ebf7d3daa6f7b1c9e9f7ae3710f7944e70f782419cf7813a1af77181e4f7712f20f76321b9f760f6a9f7428814f7420b39f7403efcf721c153f6fb34a4f6f4ac3ff6f2f403f6e28123f6df3c68f6d5e64bf6b5bc52f69ea72bf6920647f68f2ba7f6825476f67d71bbf670f9e1f65791b6f65218f3f6436489f63bfaf0f62fcd0bf61cbe91f61649e1f60f6f16f60e6587f60b19f2f608b43cf5dbcf64
  | 7, 57 => 0xff00cb24fee21028fedd3cb7feaac012fe971ab2fe8a82d1fe846103fe82066dfe759305fe748a9dfe6faf54fe6b2bfffe3ebc4bfe2aad26fe035558fdc30601fdc2104efda7dea2fda51dacfd6e64c1fd676c26fd4a58fbfd3c276cfd201151fcf84403fcead73cfcbd4b15fcac7d7dfc95e782fc9291c7fc8c29b7fc611810fc52099dfc398a20fc3926edfc18b96bfbc1bc8dfbbcb1d0fba5fce7fba33aaefba1db9dfba175c2fb88fb78fb8694d5fb62138dfb3e6e67fb31eed1fb2bed74fb23d5c7fb1fc498fae88c98facfb439fac0c83efa6fbb97fa660027fa5d4e62fa599016fa5803edfa4ffc84fa34bf9efa2e3a37fa2886acfa25ad8bf9b38880
  | 7, 58 => 0xfffea3a6fff71a6fffd9bec6ffbf4028ffb86463ffa2d0f1ff9ff7b5ff98582aff945926ff6766fdff5111d8ff46578cff41e676ff3babfeff240c18ff1f3eceff1510cd
  | 8, 0 => 0x1157a4901106cdc71101c9f510eee49c10af5719109989db108cbea2108a8de80f88aeee0f1c517e0ef521b50ed133ec0ecd7e060eb2ba8a0e532e160db6ae630db3a33c0d359d660d31a8270d2c2e290d16e72c0cf6d6570cda57470cd29d6b0c9500f20c5bdf350c11c00d0c041eab0bedd9ed0b8bbf6b0b203b970af1fed60a9f6c030a8cc0a20a82318909703723092808eb0907828d08cb2a3508719fb808692cc307f0d0240790ca2a076d9aca07695452069778ef06940e5505c078cc0544cdf604be9b5d046cf47e0451cc9a0426a54103e5727603be3f610346c6ec0327c545020fff7e01c0cf2f019bcd0d01737d880132a60a0122554d011dc737
  | 8, 1 => 0x1e21c84f1db36f6a1da3c2791da0f8bb1d43fbd41d3ebfa81d291e511d22f2e51d0c61251c91f0b51c8d2d2f1c7f660e1c3bd1d81c02e4e51b7dd38d1ae554351a6beff41a51558f1a3039c41a28899f19b7803119b15e6819959b0d1983ef5b19728323196926bf194eea6e194d07b4193f069f1917953718daafeb18bc18ae18b98c20186b8f5c1867ad1418097fbf1803566017c028151773f9151742223f1703b38d16ff67ae16ed45d5169f5cd9169ad4dc161ad833159b56a6155b070715303b8814c25be7147be17a14755aa714445611141f8fdd13b478a212d88d1712c7ac7e12a036a6129b1125128177ed126ac74e122bc8a911b6e00f117fcfcb
  | 8, 2 => 0x2f55b7b22f1583e82ee5f83b2ea7d59d2dbb214e2d6782ad2d5b5aee2cc710002c9d909e2c8995d12b7a0cc62b5379482b384c952b180f542ad2a9b42a9cb8fe2a53615b2a339e2929e93d172990644b293de185292c0d972900b4f728a5bcb4280d857f27d93e0027928aca26c74c0625e00859258e4d122566d73a2563fe19250036df24f1d90e24c639ab24c4815c24ba3ed624923197244d7067240356ad23fc0e4423d4986c23bebf2123937e8522f2b39022b3913a2238b79e2232fccd21f40ce021d460ea21bbc24921b4474221a9023c214b2741214704ca2136416c20bd10b42085ba6f204508b52029837b1feb40ca1f505e561f28e87e1eaec2be
  | 8, 3 => 0x3ff1a89f3fd242ec3f643da43f521ef63f1911403eca17bc3eb72f933e22f7d83d9f9c853d9cd9ed3d4b1aee3d0bb5b13d084ce73cc5c4433cc117773c8ae61d3c79d3023c5cd0913c05e1c63bcc4b8e3b9517d93b76d13c3a9cdd1a3a4a87f93a1aa6c23a0bdc6339c95bf039559c2f392a1219387f886f3849566837a8b67b376a4f69375c328c36fa74a836f7f7a036aa1577368f6cac3661bf2536209e1535e8537e35a83339352b3a5934bd92e334bca48e33dbc03533ac494933833edf32db8bcc32c96d1e327c9e7a326fbc013265f79931c32ec331c2f66d31b30d7c3150d6fa313507a63116eaad30a9414830797d6f3069bd2d300d39e92ff1212a
  | 8, 4 => 0x4f4e6d214f01e97c4ed13bb34e7e3e764def43ed4d2f3c8a4d2e4be94cfebf194cae6cf64c50a0f34c1b292b4b8b4c2a4b43cfa04b36c4a04b0d46544a258bc549dfd6194937a4af490e14d748be36e948a30f48482cc71147e5621747c0936847aec13b479295b94749554c46f3f1d646d9577146cd9c50465f78f8465969df45db640945d1eda145900db24541e848452bb7f644ea489044aae862449d41de44333198440fed9243fdcee443dd8b4143cfd02243cc419643a4cbbe438a0115436b49e54307780a42ed440f42b7c1be42a809fe424b4c7341e4c45341a234a6417604ab412582f0411da5b740fd5c8940f62fdf409f8ab4409e34a43ff9b6cd
  | 8, 5 => 0x60364b42602cf47e6013f4555ff63ef25fecffb25f6ce3e65eec2d245e6214035e471a635dfdbd4f5c6c86d75c0fa18f5c0a89655bf8a09c5b919bb95ab5abb15a910ab55a4482815a0f56b1595bb8d459428c4e58871ddb58652e3d57c4634857520b7f56cdce4e56a65876567ab1f456713ef9567057c4564fc878563d6c9d563a3637562852a055e7a0d655b00d5b555e780a552f3dc75516b86d5514da2a53fc1e26538ed0be532b31af532569085310cae852fb438552c6dafb52b23514527d3daf526f455b52652dd551bbbb7551b439c451a2f1b55164663951529dc45123e01950c1bb7d50ba5f8b509f8ca3509cfade50637a8150429db54f85907a
  | 8, 6 => 0x700149d46f9675c96f653f376f36b6b86f321f156ea16f056d42739e6ce0bd3b6cd46e566cb455396c96dad26c8cdfa26bf88c416bf5ec266bf2d3266bee9c076b3d020a6b2bced16afb3f026aeac5db6a866f276a75398c6a20792e6999900369904ec96952e2d969415288690b0d3968f8c50e68866d45686021f6684ad96a67e36ec267ce1d7a67af13ba67a3692b679b211f67416bb96722ad006716b473664b1a336640f86d6608c41364ede01564bb1a686430b85d63ff7f4763d8096f63ce023663716914630363cc62a0b64a621b7fc562125aeb620d6f8d61d2dd3a61b0ce8d61677585611f665760f5b64260bf4dc960965ffb6091d258608a602b
  | 8, 7 => 0x8130b34b8128f3f38124f5e780d29a397fbb0c1d7f2d59fd7ec979357e2a903d7dd7bdf57db0481d7d55c27b7c3a52057c22c8557c1b05047b84bff87af98ef17ae964887ac3e1087a6a09bf7a5ac6337a05332c79ff8fe9795af538793e99027937382478e4f5a278d7caf17875cd7f779b444e773a3b4c770282c076cf8eee7673e45e7651891876374ac775b7bbb075a33707759045d87547f2db7530df3e751d0c7d749f06a7749a204b745985b37453fb12743822d9742c1b037414985b73f742fa73be14ec73793d24735a86ea734ff7d173125d1272f58c2c72675a3b71e530e771801e447128b497711403f870e422b070c45de37082196870227bd6
  | 8, 8 => 0x8f0252678ee1a5988ed4acb68e96f8e18e5c135a8e349d828e3118c78dbf9f568d8425078d4f66ca8cb80d3c8ca877188c5ba5cf8c53b6888c27a7848c0b847c8b992cb38b2532c58b1d15ca8ae474e18ac1d3288a8988918a3f96dd89941c668969c355895dd9a1893a84f288c3fb8588a3b6dc8899f1fd8861fe13881c49d687abe57287a84624877f470c8726336286bb277686ac8c488646d6de85db428985cf5b4385b3ccb185a804b885a3bc0f85823cea855c72848513d73f84fccbd184d2c17584d0ab2d84013fe783b31a7d836cb1a683490ab08319913682fc9636824f20f6824ebd768208b7c081d2870381a2fbbd816c4ed881477311813745fe
  | 8, 9 => 0x9df24a1a9dd97e959dc6e8679d717a869cf9c3bc9cee05e09ce2885c9ca6bdbc9c6b500d9c31e4e49c26fc249c0a3ca09bed4a379bea8a5f9bb803d99b582d4f9b0e75849b0132a19ada27799a8d182a9a80d3c49a02cdee99d4553f99661cd8991cda3d98fd6fd798a7fe43989ed46797de4ccf97b3be8397941ecf9790a9e0964fc4fc9629213695b97c50959764f29595db79956af0e494f8991b94ea215094dbd1b49492ddb2948431fc9479d44294213f909406f9df93a06ffc9353153f93080b4c9301e1e192e1305c92c42ceb92bd46099291ef96928a0576923c767591505196913e368f911bcb6190dec3a2903af60b8f95124e8f66a91b8f0950aa
  | 8, 10 => 0xaf3bb977af359018af1d0a4eaf0a244eae9fb3e9ae5dd3faada97aa9ad1f9a1cacab5189aba98afbaba7945fab858806ab75d046ab478d89ab2b8525aac987b3aa7319c3aa70fe3daa6baa8ba99d0106a96bd003a92e1f67a906a98fa8fdcabba8dc75baa8aceb64a888922ba87a7848a7787976a5dd0329a5c5513da5938a8ba55b949ea549f6c7a52b97c7a4c9dd97a4c92733a46729c1a451de4ea42a80b8a404d723a3dc3944a3d3d878a38fee89a304b735a2729855a26835d3a203df1fa1ea2ffda1a94993a185d949a184c90da0c6aa12a0bdc985a08ce91fa0643912a05bcc13a05927dda04f7c219fd7f9b39f574e1a9ee8568d9e60f45a9e34edaf
  | 8, 11 => 0xc33bcbb0c3101f35c242cba7c18ac36bc181f24ec169a7a0c1522335c0edcc81c09a3c09c08ae272c088584ac0701b3dc02126d4bfeb7902bfb0bb14bfa320febf942fc8bf75efa6bf0397ddbe769f18be2c3e52bdf9dc12bdb79b24bd95ab3dbd4e9e51bcc844cbbc64b401bc327097bbe6ae2bbb67486ebb5f66ffbb553d6fbb32f41dbaf4e799baa031c9ba7a062eba53eca2ba322c81b9fc0058b96ac126b93140c9b8db3bf4b8b93da7b7f96484b7794bf6b71d7a82b6c414e4b6b375dab65b2236b5f481dbb5e0fc76b51da5ecb434c19ab25ec8e9b1f1f8aeb19e29acb1838f47b158ad0fb14a7c74b0bd8805b0b06ff8afe37ca7afabcd08af99e6cc
  | 8, 12 => 0xd175aa0ed111535ad0bc3a17d0ab1f49d09be3c2d05c4bd1cf54f589cee4c42bcedaf033ceca0d03ce63f497ce16f6e3ce0e84ffcdef810bcd7d2942cd79adfbcd52d7cdcd1a8d36cccd458fcca5cfb7cb884e68cb78c448cb694c08cb41d630cacb121cca965058ca94fea2ca93785dca5896e9ca446c1aca37f440ca317aebca1e5d15c9d21451c9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8fabac6c8f91191c8f53025c8bac5fac88323f1c87c4895c8357a45c7fd48dcc7abb727c796c13fc77d5d96c73f73a1c6dc9e7ac6579413c634e73dc5ca4838c58557c3c5825014c5742e9cc5547d17c52d073fc4cca2acc3e57ed0c3753fb4
  | 8, 13 => 0xe010dfbadffd34dddf5c7d15df1b03fddf0b1436deae0fc1de7c5035de53bb01de355179ddf5fcc6ddce86eeddae2572dd91b2b0dd44ebefdd3b2710dd21c15adccedae9dc851221dc742200dc5b1b28dc1c8248dbff73e2dbe0235adb4ac3addb27b5cbdae1e332dabcacbbda8a437ada76303ada70651bda5e734eda2371fdda1ba67fda067d68d9f67adfd99ad6ebd992242bd982c8fbd963f390d916e5cfd7fdd228d7c1c93cd753c3f4d6d37c15d69e5019d676da41d673bc16d6363344d5be2d13d58f793dd544585fd519e096d5053b33d4c65289d4034cd6d3f99519d3ba0645d308e0d5d2e6725bd2cbc550d2c7c583d2b37aa2d277431ed20f18d0
  | 8, 14 => 0xef2e9b0feee28738eecba126ee9a4055ee18b783edacebaceda087bded71f1d3ed5a8c58ed03ec8becf3ebfdece24713eccf062fec85e6b5ec663512ec61777fec58a0dbec01c0ebebeba476eb8687baeb7d2b56eb781bb7eb6b0ca8eb5881baeb500845eb406b8feb1c83beeacf38b1eac36ef1ea5d6b67ea5d0618ea36d74ae9f6ba3be9b88a37e9877a69e95ac8b5e8a9e5dbe892c0b4e85619d1e7baf5ffe73324a9e7311744e72b167be6c3db03e6a45857e68136c5e680a6d9e62388c3e5685c65e5563db7e50d18f3e4ee680be3a3bb46e382daabe337d007e2d5d295e27df1c3e2760958e2182b15e1f09bdde183f5d5e07b3ab3e069de67e042b81d
  | 8, 15 => 0xff652815ff123350fee14d72febb539efe96364ffe5a0e72fe09dc14fdf7bd66fddc089cfd95bff4fd1304b1fcd4c3e5fc453af5fbe33d83fbd97b37fbcfa734fb23d5c7fb1f7172fabd7400fab21684faa3a2ccfa34bf9ef9dd0963f9d0f0ddf8efc2edf8ec2452f8037aa5f7af6be0f7a272fef75ba0adf6a010b9f63e7977f5b49804f542c7dcf4fa5cf0f4ed8e48f4c886ecf4643038f42e45c1f3f2f90df3c7c4c5f341db47f2dc4118f2c3d571f2894adcf2437e1df2084b3af1af9c79f13196a3f074c606f071128bf05ab396f029aa86efb5a3de
  | 9, 0 => 0xf9554771f92dd199f582bca8eab44034c43bc065c0a94172c02871debc1d1430ba47a138b749d50ab03b1c5fa4234630a0e187958ff96af669904ec962a89ff75d017f5144efaef6448b58423ef2c930242a74e01957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x826aa0860200000c9410808008c10a0718200000204c4200000008a08240b4141140325004008202c20980d0518214c8404eca100b21280200000000000140064902821810001a45085304000000000420600000c90088080000208011013541a50504401eca180b21a8080000000310400000012262100000003100a200821080b1928031c214d42050100000024621000000021402203000006010a40600000c40088000000000000018000003885203002080b19260400000c121480c000000042881800c941002302
  | 1 => 0x348a10a60c00214d4204c100040a2842983000413250430180a28648148020041054008c063842804072020000205904301001920b208602c941016205004006ca08011808001a35504301000000000c2060046085008c1800001826210000118214c03040000020988401d94114032500400000000508180000058c9202000000001c2000010504008c05028c10a07202001040080a30100034820146031c21416205010000020262100764800588140100000000042011c21402029010000018803103f64c0058c1404
  | 2 => 0x820040b192803d920016205012384299001202001814100230100082a0a086020206914215010006ca28429830000000000007002304281c60c8132504009004002082c821808010421002301408348a10a809d94001640500400000000508020504500c940140a30428048080051016424c040064a080118080104058c9301e2232a0192803c446141325004004202c64980c7085250024040f2304281c808000008510480c008200403180c71813250440100082820146020000114214818000000000003000d925504302
  | 3 => 0x230429906080000000038418000001c09102000550281230100000000000000032508008c040064908011808001a2140e304001028a10a6080040016404c04000000064881000c905904302000004280c4060036504028c06328228064a008001a5050430140a080b1928020000000018403b28002c80a0200000400c4200001b24aa086021e36514215010008202c84980c7059500c9401000000918840f8136504009005928a00405200800d550504302003008a10a6080032481410c07b22002c20a0080091404c4300
  | 4 => 0x2820b1926020046006028c04006ca2842982000000000210200000000000040032481018c040080a8884980801853200230400000820044020000041048804000000042883000c94140230100212a42026020040504028c040082a08011808018132504301001920100c6020036494048c0400001aa821010010132500301000040b10a60800000003244140000212821008000000012105003288480c6020000000048418000000082081001182140a3040000020a084020046481410c040000298809020011821402304
  | 5 => 0x12a010246080061101008c04002aa120918080104058813010000082014402000180a048c0400820140918080000505042010021a860046080046484008c040080a1201180800c94250130100000050244020042514018c04004a99280180800d54508530400308848046020046540324c04000021007102000c900812301001020b192602000000000000400002180710200000000021060010a420046020021494008c1000ca2020318080006058c93010021a8a014608002540e048c10000021a861020000000000008
  | 6 => 0x100c402000280e048c100000192031008000000002108001920101460200068d5200c04006492801180800003241220200212828046020016416424c04002c82c80980800c920412301002120100c6020020485008c10000000c051008005500812301000000a81c40800154c9048c04006482c4098080055038123040032886814608000009541080400000040910080000324122010021a8a10a6080000816424c04000019282100800c905909301000000b21240200000000284140042902071820010942002301
  | 7 => 0xa0a084040035541410c040064a0240980801040081230100228648146020032504048c04000000407102000c9424023010012a868246080062101008c10000122803180800c945006301000346aa106020021402038c10000d22a40180801415010930100282a01926020041140324c040084004091820000035504201002326480c6020060514214c100000180071020011932002304000aa010246080042501410c040000000030828001a454c030400210070246080046481200c04000021060102000024500a301
  | 8 => 0x2081440200464c9048c0400c421a011820000041041201001326a0246080032505204c0400ca01409180800590501230100000000000080000085038810000101c091820004005841301000006a0244080040406028c04008480405180800002140e206000008201440400604c9018c040000000070838009905012304001000b1026080046085204c10008c90203180801414508530400282649086020000084008804000d192091808011925002301000008a8824020036494008c04008c88205180801080080e304
  | 9 => 0x4030246020000016410804006480c091808010102812301000006480c40400604c9048c04008202c80980800002148120600102a01926020000000104414008402c64980800c145085304002324082460200214c8008c100080a80849808019532500301003026aa106020040500028c04006ca100118080101058c930100232648146020062501400c04002c928091808005905012304000000b2084040040504008c040064a02821808000042002204000000501c40800000850488180000208031008011905841301
  | 10 => 0x308a099260200164d4048c1000c2a100118200059200123010030264a1060200604c9210c040064a1240980801192140230100230a09926020065109104c04000019240901000020280e30400132600246080046480048c040040992011808000202812304000000001c20a00000164048040040a080118080000304c0204002028001c60800464c9410c0400c0a1284180800003000a20400000a0a104080000806028c04000002c42903001813240a3010028a40a106080041416324c0400c4a020518080000450c1204
  | 11 => 0x3088a9026020042416324c0400a228084980800001040220100000648824020021508008c100084a0801180801844040a301002326a9006020040514214c10000102c64980801010080630100102400246020032501018c04004002c40980800002050420100292a22026020042016424c04004c82c8698200119058c93010018260024608000001404880400ca992209808000040504201000b2600246080030016304c1000c0a0a0118080184454c93010022a6488260200000c0048810000028264901000d510504301
  | 12 => 0x860044080000816420c100080a2805180801010080a301001928081460200604c9008c04008c82805180800005010c20400302848046020042501018c04008a99240980801180280e30400202010246020032501048c04008602c86982001010590930100232a2992602002140e048c10002ca80649808011542441301001b240024602004240a048c0400a0a8884980800590590d304000004280440c0045002028c04008c992011808000035002204001b242004602000080a048c040064814091808014132508301
  | 13 => 0xb20b202608000008530081000a2a8284182000004500e204001320b2026080020515324c040064a88809808000a059093010010a0b10260800000c1008810004290209182000001040620100212840046080000054008804004280405182000000000210700212808146020021541420c10006499001182001944040a304000006a1024080060514324c040042a8264182000c945481301000004aa084040041402028c0400001000910080115450c930100228649026020041416424c04000302c849808000025012201
  | 14 => 0x8a0144020000101400810000008220100800000080a201000004082440800000c90288040000210011008000021484201000008480440800000852048100000212829008000040412204000004a9804080000109420810008a82c6498080000215042010020264804602000008142081000c0212821808010005901304001b2a42026020042544404c04000122805182000000010410500232a09926020020416214c10002c92801182000850081230400192a42026020000081410808008480409180800c942412301
  | 15 => 0x102440800000d5200804000000009081000004040e20400000828044020000114324804000019282900800005110920100000808244020000014028810000020a821008000041012201000006082440800001444048040000192421008000051508204000006480440200000000284180000014091020000050508201000000b182408000000002840800000aa4010080000058812040000064902402000014843481000002020110200000454c0204000002a98040800000020288100000192641020000015412201
  | 16 => 0x42a0240800000d5420804000028a849008000005885204000008480440200001140288100000000200808000032509201000004a0044020000115210804000022842902000004040a201000008a00c4020000109404804000021a01102000000010d104000006081c408000001401880400000aa4010200000214c820400000408244020000000200404000021220900800002141220400000001802080000081200804000002c64900800000588120100000428044020000085028810000000003080800002040e204
  | 17 => 0x2a82440800001414248040000202409008000020480204000008001c4080000114008804000022a609020000052101204000006aa0040800000d5210804000021205100800002150d204000008a900402000010d424810000022a4290080000214c1204000004a00440800000c80088100000202801008000050109201000000001c2080000145324804000028a64102000005050c204000008a90240200000000484040000192841008000042412201000000000c20400000810288040000000820808000032412204
  | 18 => 0x408144080000115320810000002c209008000042406201000000a01c4080000000320410000028242902000002550020100000408044080000095048810000020a409008000000108104000008a9924080000081018804000000c091008000021412201000008080c4020000000430410000028242100800004000a20100000001822080000085420810000021a841020000042508201000008080440200000164208100000192809008000021402204000006081440800000810088040000280649008000045002204
  | 19 => 0x6a9024080000101028810000029280900800000000a101000008681c408000010d048810000028a80900800004044120100000649024080000141324804000019280100800004350120400000648044080000085104804000021a0510200000424812010000060a10408000001643481000002024290080000050122040000080a1040800000d5214810000022a649008000042012204000008481c4080000115204810000000042080800000010810600000a09904080000016404810000020a05100800000500a201
  | 20 => 0x40082000000010110400000001922080000000414404000000040882000000000210400000001922020000000420404000000040880800000000a104000000021220800000004044040000000800820000000085104000000010a20200000004244040000000090820000000100101000000000420200001484048040000000208808000025441201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x340e0000700c0c0040d0100c0200b024010000a00c090180302007018000140400c020040000400
  | 4, 1 => 0x1003
  | 5, 0 => 0x84200340d07c040780504c190740d06c060701b068190041805c160541404c12018110200c0400f
  | 5, 1 => 0x34300780e010050342f0b82d0b0110ac110742a034290a02709801014010301305825090230880e
  | 5, 2 => 0x183b074250b00c0e839004030e0370783607823004350d00d0b0010cc0608c23044320383103404
  | 5, 3 => 0x128090181312405018240184811c46094451101310c420044104c400fc01048050f8060a83d0f018
  | 5, 4 => 0x14413024051400d0440e03801108050381301808050020040113c061384d014281300d0a40c12c04
  | 5, 5 => 0x784610c05074110042c14457034561540e0385414c0e0ac110180d1482509c130cc3904c0102413
  | 5, 6 => 0x18405180060083d17c0e06c2c0245e174131705b0ac01038051185a164060040d160010144710847
  | 5, 7 => 0x4c090183301411004671986501464004630580107808164130cc0508c2d038110340e0141105062
  | 5, 8 => 0x1741204409024191b06b09405020081a85b1a4120ac040340614c0601801038010144c0cc0e1a02d
  | 5, 9 => 0x4520d0010387008c321bc610503205c6e01406004090046d0300e0782b0481316805018000a83c
  | 5, 10 => 0x420383f0781304c450044304c6e08c740381b0440d1cc06034271c80e004011c411
  | 6, 0 => 0x2148420c012080108c28204800d4460387f1f87d1f0051ec7a1e433014781dc0506c051d8750040e
  | 6, 1 => 0x49104c231d4010144c1ec331449023c230508e1dc8d2304208c8b2288a2240e038880785821c86
  | 6, 2 => 0x21842280010049f0cc9c2282f08c7b2789d2089c26c9a26498188970740101005258952509304c92
  | 6, 3 => 0x1ec312b4581ecac200ab06caa004a90ac13014a81082c014a70aca61eca5144a428c8506ca22849b
  | 6, 4 => 0x2d8012d4b42cc86038b22180e1ecb1014b02204e2bc2b0ccae08c862a0800383304c9c038800aca8
  | 6, 5 => 0x1ecbd05805144bc0acbb104851341301405144b31040e1f0ba1ec0508c332e4051dcb808cb704ca2
  | 6, 6 => 0x2e0c92e488038c831c462149225cc6308c5310c3308bb014803049b3007f2280508c122fc851ecbe
  | 6, 7 => 0x14a40744c0b0333582b35401108d434cd208cd10acd00140133cce334cc014011dccb08cac32805
  | 6, 8 => 0x3788326c2337405220dc0cc7e21c0536c7b368d92549c014010ac280200504c462ccd8038ad35c23
  | 6, 9 => 0x14e4014a0014e30cc0e2a014388e10149c04c01050581ec9c330132281b0ac7b2280138077094df
  | 6, 10 => 0x147b3a89c3a4053a0130acdf2bc2b39c7f374ba1ec1306c2b3987f39405200132187b2bc9c0049c
  | 6, 11 => 0xcc97078333d001124f3014f23c4f004c0e218010042d3bcee2388408c233b41d014ec3ac7b01473
  | 6, 12 => 0x3f4413f0fb3e8123e4803e0f7050af2d82b2200101405038231ecc33d80d1440808c111ecf502005
  | 6, 13 => 0x8c230ac582f87a25c9b40c1340879004880047f171010387e3cc510390006c2c1ec0531cff3f823
  | 6, 14 => 0x430ad0a06e0ad0b4282b00509074801600e0340e4201341cbd0048410813419054107b1b80e004c2
  | 6, 15 => 0x3bc01014bb44c0e3c4134482b444d81d4dc4410f2290e14486258050ac05014f9434770381301401
  | 6, 16 => 0x20d1b048334106e0044d0051a0482b464054609745d160cc38455140389c268052ec1321c0e06c73
  | 6, 17 => 0x25526039254900104caa0781348c9c488330040501475015211192047d1e04c011ed1d1ec410351c
  | 6, 18 => 0xd4014ac9c04c420cc232b8010347b1ec0e2112a3d4af3d0734a5280cc513502b004aa49cf92a001
  | 6, 19 => 0x2a1322708304d310040e038014c12f1ec0521d2e288054b40e1ec410ac462e0422e877014014b09c
  | 6, 20 => 0x31c7c4e823228ec4e47b005381ecba1ed3701536038132341e4d48a1880e124051ed3404c014cc01
  | 6, 21 => 0x1ecd40ccc91ec4232121075403413f06cce3353e0ad3d0486e1fc864093c014134ec7508c0508c05
  | 6, 22 => 0x140150c252009c1081308d422700e0042320c7b1b91706c1348c1329097504970cc97274c50ac97
  | 6, 23 => 0x2a1471ed46038750cca8005451f433144fc08c9c014063e87b215071092604d442a87b21c0549413
  | 6, 24 => 0x1ed053982b22801330145300152c7e2294a08cde37ca13582b08c0e374882954920c840cc0552097
  | 6, 25 => 0x141d018833c4130594f038012c8011ec5804d4e134b61047b1d4c91f8b80acc8014801ec1d2294d
  | 6, 26 => 0xd47b54c050486906c42038010d41d5481308d510048606c8604419450f12280e1ec052710a37150
  | 6, 27 => 0x1447b55851015555502c3949c1ed080e13f0ac7b4f4ba08c4c214053282b25c054d11801485004a8
  | 6, 28 => 0x1f4010ad5d004514155c04c234000556c7b06cbe014015684226c880155908d5849c050342355d21
  | 6, 29 => 0x1ec0e074d50147b1ec2348c05518285805108cb30ad2957c160387b04d5e420b3014801ec0e1ec13
  | 6, 30 => 0x5980e005360047c22070594800ac352156458c041ed6226c051d47b004912407b308af5840508ce5
  | 6, 31 => 0x2287b554051ec4d04c2b5b88055ca226d6d0387b08d6c5ac015a89c450425a4015a10a1ec121dd67
  | 6, 32 => 0x3141304d745ccbb271720140543cf806c7b0782b1f0fe1fd713ed701ec2b06c41024015bc7b00442
  | 6, 33 => 0x1ec7727423014802bc13074865e4ad038010cc9720d4c5e0c52a8d65dd765d48d014970cc0511897
  | 6, 34 => 0x5f4131197c1457b0391704c4122033014510780e01132454040040e04c9b26c9b20d7a004ae3089b
  | 6, 35 => 0x1d42308c9c5fcdf0148504d221d9572a0352c07b004090cc0e04ca80b03308d7e4b42b048382cc46
  | 6, 36 => 0x8d84004421447b60c0106d35058052144904c131f5821180528823004332718128058600b306c7b
  | 6, 37 => 0x1448c0ac052ec1b62001044a861c42015022a077004cc0e080014056191c614420ac9c0cd371ec01
  | 6, 38 => 0x518f01483014a82702b0141d2a8056386e6340e4289c1ed8c0d58b2cc7b0398a1ed7623587624bf
  | 6, 39 => 0x65127215936242c530056481634023308050b0ce4d0846442b1ed3f0042b640774f4840150701405
  | 6, 40 => 0x219704d96160410ac0157195004062004204d7657406308051eca0200350ac232153e434132200e
  | 6, 41 => 0x23c0e67401670132201366c01278bb1099a1ec8a2e0cc6659829d6e00405224330389c0ac7b038ff
  | 6, 42 => 0x14df1ec800b0e7271a1005a008c232e48453c13245510142b04c055159f004771887b1ec1b67823
  | 6, 43 => 0x2195c55001271a5074950387b038805b0f9690140e0ea0149c1ec052142b52c911eda3025a204c0e
  | 6, 44 => 0x3581e1ed4c518a82182b5801b08c4160d2e2002c270781607f1ec860145121888039730045104c97
  | 6, 45 => 0x27023039aa3a88620c850ac9c1ec7b6a5170147e0ada8228420a83369c0569955019821081141433
  | 6, 46 => 0x6084d08c124d8c806d8108c1d324ec1ec7b2e0c8364050ac6e06c05024016ac861ec052a0142a835
  | 6, 47 => 0x108050ad730ac4c188750ac860382b6b9710141d108ea4f9ad2002b6b07f1040508d160148f32451
  | 6, 48 => 0x4c0e014a722001295b0564b31600134d2362c232849b22813270053e49c358335d5af0140e26401
  | 6, 49 => 0x279150181d34051004ce04c7b051b61ec0e289b51182c470056d0410a09c015b3051b22c0ab1edb1
  | 6, 50 => 0x2209104c8608d822f81400479605b96000e2cc1321001434aa08cbb6e1b755c35214bb2c44200405
  | 6, 51 => 0x26d161ecc9295351b8c81fc051240137c131d47b144013048a2289c49c331ec7c0140e1ec011ec23
  | 6, 52 => 0x4c132b1bd160013f8fb3458d470862218b6f1346ec1b04c9c270050040e6e8132b81308c0103812
  | 6, 53 => 0x4c2325c426fc2b3144c2ec4104c58074333544226c0e06c855e58e30c016f8af6c0760389130885
  | 6, 54 => 0x7101338c773e5945f9c345dc208c6e36cd1324da3642355c7b1edc11f4c8271c0014d126d8733006
  | 6, 55 => 0x4441d7247545dc82c81308c4127005038134182b08d0f71c9e1edc6119c569c0e1ec050083300805
  | 6, 56 => 0x72c833bc33215ca04c0168c13528011047b04c512107d1edb23c82c268012a88a20c05270b91d48a
  | 6, 57 => 0x20d987448601477161d02809b52cc007477679cf738f50cc97691cd3d0c51fc510cc0108c2373038
  | 6, 58 => 0xf31ecc2014a808d83075383f82b014233f0fb228fa1ec3806c776a4e50cc13428d85b80e08d16
  | 7, 0 => 0x1edce77917005dd014057707b2705876c7b76875765d8059d77587b2edd5459d4015d31ec7b37dd2
  | 7, 1 => 0x7a07b79c8a395e66d005794ec015c8790c9221e37887d785e07580e26c167207b058411eddf26c16
  | 7, 2 => 0x7c8237c4057207b7c1ef7747b7b86e270332cded7b0753e54c1ec16014417ac9b7a9e96104101451
  | 7, 3 => 0x7e00574dfb1edfa7e5f87ddf63b0e57b47b105f5309367d5f40cc7b015f37b401014c530c7b2cc97
  | 7, 4 => 0x104051ee016f0b37fc05280751ecb310486751f501600105f87fc83225fe7f47b104e526de07f033
  | 7, 5 => 0x16093b208778161ec0581e061ec051ec168147b6da045a87b1d5ef770051ecaa04de126c4180e02
  | 7, 6 => 0x37c7b016147f42b015e384e128461004e0f838f91d60d059f8014161ee0c82c9b829231ec7b01441
  | 7, 7 => 0x7c1dc2a0df7c9f8161fb26c973e617859ea3754c014ad3160d04c8a32523015f5490010140532215
  | 7, 8 => 0x147b059e387cc987889014017d1ed1ec057c2023221e8761c7c61b86a1901405860f901488059fc
  | 7, 9 => 0x387b01622106212ec1301620015ff7494c7c816014ec37df00144186c05014a0006182149b74895
  | 7, 10 => 0x8a87b76a298a2270162678c9b26d247c8237822551e241ee231edf00149b7b9f125c4110495798b8
  | 7, 11 => 0x26c2b1f524104c9014051047b2807b1ecc84f9ff3262d1ec051ed13821ff0587b0162c8ad247709b
  | 7, 12 => 0x308411ecc97689b01416345ee3209b37cc98c1dc1ecbb48c16280c88bdda67c7b8b9e226c4101524
  | 7, 13 => 0x7fa3721a368d4058d6028d21a2e23326c888c8868c4161ee277ac9b7fc413e40501405015dc1ecc2
  | 7, 14 => 0x63a8063144e392cc971051677823775e3885171ed360ac7504da0058df1ec7b2188604c9b7c238
  | 7, 15 => 0x1063f26e3e2848a8f4417607b08dee0147b2723c015fe0140583441105e37707b04c9504c053e63b
  | 7, 16 => 0x229e110643218f9774ec908137552403a4179c7b1ec7b00441014058ce404da3c4fa1525d3e8cdf8
  | 7, 17 => 0x7647b1f5b616106104162721c92e4a9249b014757e2480149b91c7b918582a23c916170161388644
  | 7, 18 => 0x8f07b375f41f47b105681ee4c4f9fe26e0884c050cc7d0147b8224c588052a03326c7b1ee4a4f8a8
  | 7, 19 => 0x87a33014dd058058981374cc98549c8e21a10416104c8161fe1f64e7d40537e3680841780c992a4d
  | 7, 20 => 0x59d2945d71d4898ce2505a361ed3e7c4333e65077a084589b84c1626c7b7e24f8a4e5228aa26e3e
  | 7, 21 => 0x8c050cdb41edf1854ec79c7b1ede71047b7f61326c0572041221e93260a08e05038f98347b1064d
  | 7, 22 => 0x94c9b26e1c059d43961a1ed171ec01286522e1dc1ec4145c7b7200e758580161e016384589b1ee25
  | 7, 23 => 0x147d1ed1637c05914862724a958883748a1b875228058b5e8954134d82b944052702b9509b27041
  | 7, 24 => 0x15dc8c0168ac0526dfb014169586e95c05814d17e6511ecb37f886016561ed362554e1064091df5
  | 7, 25 => 0x2ec0e7a47b1ec8a01405105e237e088649b26e5a37e598a47b7ca3f05a21015c8960b81ec9b1ec05
  | 7, 26 => 0x4d84122a5626de73460b0ac05255ef1ee5b04c05258a826c7b7d60d1ede08e251104410149b1d627
  | 7, 27 => 0x8e15976561edeb015e99722d105de228410acdf015de8be1e1047b760168cd240162030a151ec05
  | 7, 28 => 0x794417c1f30147b04c410161c965f2856440044197805835f03249b1d60a3463f30833270053224b
  | 7, 29 => 0x9247b05a33959479821a25c413e44126df01ec0597d162a0138562a015d820c7b5a0050061525cb3
  | 7, 30 => 0x1ec8326e063949c26e448549b284058a405984c9014c8848051461c8801626d1f834c386c0534405
  | 7, 31 => 0x7ec8505805016465c09b105f926e410164a7587b25c7b04d7025c05758971ee510ce46374c831458
  | 7, 32 => 0x316620587b859e78a6461ec7b37c056d2249701320c7b058050061c0140e791e4854b30147b04c05
  | 7, 33 => 0x1405810aa0ae3f254751ec9b7809c9406e7bd68016561ee632e04188c9b219ce059f58fc9772244
  | 7, 34 => 0x1ecc31ec7d8a47b82e4a7c1dc4d888774aa7849b146153b248216058fcb80047b7f09b1ee068147b
  | 7, 35 => 0x1ee069947b8187b3204193162920230ae1404cc2680aa79c7b014017a87b4d9da8ec338387588664
  | 7, 36 => 0x9101383de045a4d2807b848011ecb30152337c41538b387dc80588a53a261061339405324050047b
  | 7, 37 => 0x97a2f014756f07b26cc926cc92a0057c47b8fc7b95e6751c7b1ecc897005945d61047b015e526e66
  | 7, 38 => 0x37c339726804db226e3c1040534622284aa7807b014053e5d57bcec161ed40c7b2a22b7fa563b246
  | 7, 39 => 0x77e019a49c6d9e204c9b8fddc1ec331ec7b2820e7680526c052cddc78a3a05a567c8b32ec0569401
  | 7, 40 => 0x344a82ec9c26e1326c752e238015177c1e2016217884126ca105a4740c139142b9a8410ae0701624
  | 7, 41 => 0x26c511f47504dd39ac7b2552326c051edb28548826d3674ddb7709b770052a1e5919e010405015da
  | 7, 42 => 0x25dfe0165679c1678405221e874cc57580501405910aa7d5e01041685405016691edf80049b2a1f8
  | 7, 43 => 0x147b1ecb38d4970cc051ec0596d361ecc8978869b212804050149b104882861c8fc959087b218aa
  | 7, 44 => 0x1ec052587b05a247f9d61ec7b0ae68015fd015e187df57bc419ba6d270232225422823014df1d49b
  | 7, 45 => 0x884058d8977f5e29bc7b7c23b7be413149b1ee05015161ee251047b800058cde07c5ff3b0050ac16
  | 7, 46 => 0x8a49c7e1d21ee16014169cc7b9c9d630a029c48826e3889a700165d0047d8649b1ec052147b84c01
  | 7, 47 => 0x26e139807b30a4f0587586d1774a2d8f1e481d1786cb30161530e181edda0ae189264893230808c2
  | 7, 48 => 0x78c9587c7b47e35774237be5e1ecaa1f4c99109b858ad014c81ee057a9c81edd303a020147b7d264
  | 7, 49 => 0x7ca25014050594c3b1ea015f13b20726c057840578df40149b6f0b8985f81ec9b224232a23f01644
  | 7, 50 => 0x160677d4c8f1478fc8a014b39d09b015e64f92426c050141610433059a078c7b1ec7b0164e97089
  | 7, 51 => 0x2a02b2ec01220e5059ff26e2526c0526ca87908a87a167749b7a9f1059f297a50324058540501405
  | 7, 52 => 0x9947b7fc018fc2b77c167fd0626d177d1d605a403b0059d5ff8e02345c7b004139a07b0140510675
  | 7, 53 => 0x14ad016760147537c7b7821a015a52edd226c41059f48d4332cc9b0589b2813e67e027d0bb97a4e
  | 7, 54 => 0x4f87d9941626c7b7c8417207b26e2d9a40526c051ee2d6c80504c057c87b858059de441ec0184a68
  | 7, 55 => 0x895ef22a1c1ee36016448da381d4753e41625c2326c4126e3a34475940f99e1e3866690ae21855dc
  | 7, 56 => 0x28170014058949b8307d8a2407c6012187b7227701584270418566487816058f91edb2835e68b416
  | 7, 57 => 0x8adef01416016219e47b37d478cd36104515a1fa7e041059d8950857fe030164496c9b2b43301405
  | 7, 58 => 0x8aa08995f825671780058cc138226026cdf6f00508c7b104162549c228163b20805a7a058759bdb4
  | 7, 59 => 0x6d0417b02b7a5a526c9b26cec01672104161ec9b990950149b98c050144105a0e7dc0588c580ce13
  | 7, 60 => 0x7981376841058f92e21a105f0884aa0580597a0237de022a5237dc8014df7e03308de4058b3990dd
  | 7, 61 => 0x14054d8051ed169ec9b016154909b1ec0526c4137c7b26c1386a241edb44d9dc760a83761e22801
  | 7, 62 => 0x14165ee4e37e5a1edf83751622095016141047e05a440161e0ac057a4aa8300526e7693e1a1625f
  | 7, 63 => 0x1ee4800648106081ed689ce070154c25646491fb79c7b058237e53e761f01ec7b7489b0148a5f1f4
  | 7, 64 => 0x15e426db62584187816059e09a0c29464d015f51ee043b0758d633015ce79805538881ece52a14c
  | 7, 65 => 0x990b31ec1677801308168d87b4fa211066a016211052408e21992212207b26c7b7707b8980526c05
  | 7, 66 => 0x26ddf8309b7fdde7d405819170148626dc87bc4126c7b694977b45877a732ec411ede0868050587b
  | 7, 67 => 0x4e4740e7d834053942b915f48bc0526c8a26e7c878950387b7bc0504c1372041161684589b83401
  | 7, 68 => 0x14ad25a5f32405344ec1ecc905a0d3b21577c41104c82a8b88da6b920052b4c386cd18cc9b8547b
  | 7, 69 => 0x59709a4012aa7a870231448380c4175e01326061ee7e8ce610149b08ca88521c85a158b4412a924
  | 7, 70 => 0x3149604c0525416858056c9470060c105f837e428722684805375e77926981dce7d21526e4e0ac05
  | 7, 71 => 0x308051edef014012a87b8a41601423396083249b015fd05a0b3247b32416320df25e66014ec3207b
  | 7, 72 => 0x3147b8a5e91ec7d2207b47c2b8cddc1ec887749b26de47c265282297c8957b48667e30038164d813
  | 7, 73 => 0x894050587b1065d0149b1ec9b9ee0d229e77d9ef1edf7770f945cdf90c1625e7f8ecdd059db01605
  | 7, 74 => 0x39364da361ee217827d79dda30c9b9c51f0ac164907d44c41016003b2151d40576016791e21ed17
  | 7, 75 => 0x48c952221c3221839605005c87e1e926c16218581040526e5145a647704126e22771dc819fd7687b
  | 7, 76 => 0x26ca17600580251219d293280970160ccaa8fe6b104058300545c868591f8594c08c4108cc986c88
  | 7, 77 => 0x140178a2900441228051edf079c011062725c7b014ad95c7b1edfa970052840e059f281614015f4
  | 7, 78 => 0x26dea1ee168ce6f34675228a82edf205a74059ea7740584c7b229fe7f87b015bc08c051ec7b26c05
  | 7, 79 => 0x2207b85c01058751047b1ee5677c1626de29447b1ec8a05968324c23b25d015ef04c97320417b42b
  | 7, 80 => 0x104bb4917c86cb325e647f66b7c8a01ec23105f55ec9c86251344b308d24958014187b1ee3c7e1c8
  | 7, 81 => 0x587b1ec757b49b015238ba1284e02491841ec757ee769589b014aa104d1961f926df526c2394606
  | 7, 82 => 0x1d6298307b0ac168e8583247b05841320055c08aa06210149b1f41326e283e4010064a1ec7b7e0c3
  | 7, 83 => 0x106677587b1ee090147b8dc1625c9b1eca175a06314057c005104331049c8ac9b95a150582305805
  | 7, 84 => 0x8949b48e5225e25281f194136315d67c5d637de93940527005059ea3e4052708a8296a0162b9c21e
  | 7, 85 => 0x58816058050163f271f60164f1ec7b015fa1040186c1326cc90587b7cdfc1edf08b43386085004c8
  | 7, 86 => 0x2a9d60166026ddc4d9fc9820e9c87b7687b9580545e06016050064301485492218f0018847b01405
  | 7, 87 => 0x920051620526c419849b8049b74df01ec7b26e5804ce51edf80167a80c160ac0522433225ef1f61d
  | 7, 88 => 0x1ee248fc7b396560149b418417b87b2cc588b4971ee511edec831f41f4c5490e5016721ec881ee4a
  | 7, 89 => 0x1401014011063f1ede61ec7b8b00126c7b879dd26ddc9d87b83c75104052e1da3089b26df82a805
  | 7, 90 => 0x814aa005060165e0067626dc87fc411049b3b23f1ec0526dd61edfe26c05979e24901308c0526e7f
  | 7, 91 => 0x14059a0b326c9b0584108c7b0149b8788685664272018fde99a2650ac7b9ec7b764f926c0501680
  | 7, 92 => 0x78a698d6540149b7b6330589b270051041334405105162ec019ecc29a23a30a3c26cec014412a833
  | 7, 93 => 0x3e4951f8169287b8d6382ce5f61016968417c00184c410cc584f805855f82ce381040593dfe01405
  | 7, 94 => 0x964057f49c01405951e0016568547b284958b416958057207b8e0f91ee6c01483855dd7207e1f47b
  | 7, 95 => 0x37c412cc2301497916131f4051047b1f5ee9102b10458058167549c26c9b4f87d10644845e22b4ec
  | 7, 96 => 0x587b394137e22505a6a2ce0585e197c65e91a481ee337c88648e4493a3f3947b014ad9207b00647
  | 7, 97 => 0x1ec88271e7218419f87b8d8417807b1f60b8cc9b1d4162aa68928054fa4b8c651a08b3221ea8addc
  | 7, 98 => 0x781e1015f0219170add926c1621a151ecec79de2105239b23e7cc0575a3b8fc9786e4f829f701618
  | 7, 99 => 0x26c051040526e2a9440122833104aa0147b8ba2508c058ce38922333947b969f11ec0e40de080e48
  | 7, 100 => 0x162d912221ec059d87d1ecad832520147b0147b220c294c7b218233b09b25c161ee156c8c545c16
  | 7, 101 => 0x1ee21375e61ec058b52437e0f7fc0591a347a87b375e00ac9b5aa140147b780a030805958412ee64
  | 7, 102 => 0x67e567689b8b9fb26c9c1ec9726df98e1e678016058057d5e70ac05929e037c411ec7b799f21ee4e
  | 7, 103 => 0x7a5f70589b990167b9ff7f5e73087b8e1d8015f0014057887b85de3854058c5e605a3f1ecb326ddc
  | 7, 104 => 0x1d4f9a00136827e45d03804050148898c051ec7b0165476c234fa6110667104e526c7b25d361ed4c
  | 7, 105 => 0x140588517766264d9237fc7b4f9067217ca0416105e49457b74c05281d8015de0587b8549b0166f
  | 7, 106 => 0x2207b7c07b1063626c2b7a49732486855fe314051ee46845f096c9b218417c8160154e885ef37c7b
  | 7, 107 => 0x7be4f015e6215e75a1ef859c87bc2b0157c221ff8517b0ae43694c5014d1104f901405272159a09b
  | 7, 108 => 0x8cdf47893626dd44f96a1ec832720c8d87b92a121ecc205805106449840e272009080e228b31ec05
  | 7, 109 => 0x26ca079cf97fe371f48a9d4168142326c0522005344867887b1edee7f67e5f02383117105175edd8
  | 7, 110 => 0x21405015707ca1677216104aa876021ee461063f1ec7b10647816798fc7526e453b2578309b1ec7b
  | 7, 111 => 0x1ec9b1d4411ecaa308237d2361ecec899e698a212e25a8e4160142374c9b3087b2b47b854c2949d2
  | 7, 112 => 0x7760e785e422a15058332707b83e3f950df1ede09207525c05014053762626de42cc16818c527075
  | 7, 113 => 0x320a87c8dd3e4ec015477754c059e4820a80cc7b104aaa040510416814c30387b2ec0578c167f07b
  | 7, 114 => 0x162b7807b89cb38166210405789e93b005016678d805160051b87b0166e8d07b25e2126c97324df
  | 7, 115 => 0x225d50142b25c057a4867aa15762611ec051607b962830165c7fcbb972417f6052a0168300526c7b
  | 7, 116 => 0x7b9641326c9b374160cde2006052207b0160278423
  | 8, 0 => 0x842548064b82805a267ca222ba1c9ba1e218401605a869687b82a2ba1caa9f27ca1a4ea168426e5a
  | 8, 1 => 0x1ee8d1068aa049b8868a1047b82841a32101067c93a5a2a80526c7ba0c9b1068b05a2b01601a1a8a
  | 8, 2 => 0x15178047b8068e05a65a36198868d1ed172aa19a268ea149b99681a0c0582a0a05a838040501441
  | 8, 3 => 0xa3a8a9964ea4a860165aa44aaa422b8987ba068c804050589ba22839389b2aa8301683a3e5aa3caa
  | 8, 4 => 0x9520192c41a4c9b10441866191068405a8d8989b806268864e0144126e5a1ee8b05a1926e81a0601
  | 8, 5 => 0xa528da328a1ee7c26e8ea2e8a0160101405a30161ec1626e8426e84a2a8593a2ba4e8ca4e2188626
  | 8, 6 => 0xa0d17a528fa48412aa0188690a1a85a3692a4a2605a079f005a4e838847ba3c9b81e2b8040505a07
  | 8, 7 => 0x89a9005a9101626a04aaa46079f292806218ae8ba44160162645e5a84226a062b26e659528b81e8c
  | 8, 8 => 0x96a8c952548989ba1687a1416a56549f286a18051ee9126e541ee95a2e84a42959f0059f285a2e86
  | 8, 9 => 0x88416a549b1067ca1c058ae211ec0526caa016911ec051ee858ae8e9f29599626a120189a7c1ee4e
  | 8, 10 => 0x2aa65016218065405805a4041a1c051068ea1e4b9940526e072aa94058419522ba0e8d0165401416
  | 8, 11 => 0x5a01a409b26e2b26e0a8ae0a0147b1ee9426d17a42831ed1795117828161068ea387b0581699405
  | 8, 12 => 0x5a5426c160587ba0e920589b10681a4117806018428c26c168401692caa45e5a8ae10a38168428a
  | 8, 13 => 0xa42198862686610a168a016908ac41106908ac05a1e21a5281a0405a0e192a87b26c7b0587b8287b
  | 8, 14 => 0x82a5a92e92a0e9226e8f93a5aa26018868805a909380596a5480405a3695a480588405a1e21a0e94
  | 8, 15 => 0x2aa8c96816886838ae2689a26a46940160a0589b058160149b898411ec051ee900589ba327c1ee4e
  | 8, 16 => 0xa46191ec9b9f005a2a7c45e7c10517a12958429026c7ba328c1068a0168192e8c9f20a93a85a1041
  | 8, 17 => 0xa1a21a328f8862192e01a16199f28aa367ca5283a3c9b1ec7b80621a3a92a1a8d88689a0686a2294
  | 8, 18 => 0x92c9ba2c7b10683a3e90a262605a888068ba321901441a2caaa36860164b0144145e90a528ca1a83
  | 8, 19 => 0x89a851ee85a168599684a3805a149b996840144105a85106831ec9b05a8510690014411ee8c01626
  | 8, 20 => 0xa0e84a267ca26880162b1ed170147b8ac9ba3a8e994169968501689a2c9ba22268acaaa4e8493a93
  | 8, 21 => 0x1ee01a1c41a325405a86950050165426c7b0149b05a7ca0e0181e83a0c16a2685a1e88a1a2b01621
  | 8, 22 => 0x26e4ba568e828169949b9500510693a487ba1e8aa069180416a2293016010167c104418ac1610601
  | 8, 23 => 0x16261ec05a2816a4a92a3d170149ba3816a166510683a3e938061905a0781e8d1065426c169f292
  | 8, 24 => 0xa468f81c7b89a90a2a268067c8849ba1c0505a268068da4016a0690a4c9ba1e8ba0e8aa284105a26
  | 8, 25 => 0x9f27c8287b95254a1287a3295a4e8326e83a3c4180621806018667ca368d1040545c05a4e8301405
  | 8, 26 => 0x828168860788441a48161062b1ec4189a2605a91a2e07104161ec9ba42218287b1ee26a1805a4c9b
  | 8, 27 => 0x8ac411049ba487b45e54a4a84a12071ee81a1a2126c9b950aa26c7b01416a329589816a3e102aa84
  | 8, 28 => 0xa324b9f0059f24b9509ba180589a95a047b8869105a948ae19a52210149ba507ba46198984101681
  | 8, 29 => 0x9f295a0e10a407b26e4e9947b96a21a309ba42542a8418ae8d0581692e8686690a329501687a0e91
  | 8, 30 => 0x99689a1e908ae21a3016a164ba149b01685a0e831ec9ba147b0589b059178847b26e540147ba50aa
  | 8, 31 => 0x1ee7c26c161ee8e05a89996882a841a26889384126e89a2210a309b
  | 9, 0 => 0x2a8aa2a8aa45caa45d172a8aa45d172a9172a8aa2a8aa2a8aa45d1745d17
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 2 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 3 => checkCutEntry dom_25 roots_25 5 s ws hint
  | 4 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 5 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 6 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 6 s ws hint
  | 8 => checkCutEntry dom_43 roots_43 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 102 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 96 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 102 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96)))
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
private theorem z6_496 : ∀ i, 496 ≤ i → i < 506 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 496 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 506 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
private theorem z7_544 : ∀ i, 544 ≤ i → i < 551 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 544 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 551 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 (range_split z7_240 z7_256))))) (range_split (range_split (range_split (range_split z7_272 z7_288) (range_split z7_304 z7_320)) (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400)))) (range_split (range_split (range_split z7_416 z7_432) (range_split z7_448 z7_464)) (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 180 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 180 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 23 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 23 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (5837035662512313770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [10]⟩, ⟨.not, [9]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129738__k11_aux

theorem PEqualNP.Outside.V_meta_129738__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5837035662512313770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5837035662512313770 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129738__k11_aux.upper, PEqualNP.Outside.V_meta_129738__k11_aux.lower⟩
