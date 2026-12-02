import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130541__k11_aux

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

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xc0c0c0ca8a8a8a80c0c0c0ca8a8a8a80c0c0c0ca8a8a8a80c0c0c0ca8a8a8a8
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xf0f00000a0a0a0a0f0f00000a0a0a0a0f0f00000a0a0a0a0f0f00000a0a0a0a0
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33cc00cc0000000033cc00cc0000000033cc00cc0000000033cc00cc00000000
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0xcc00ccaa88aa8800cc00ccaa88aa8800cc00ccaa88aa8800cc00ccaa88aa88
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0xfcfc0c0c00000000fcfc0c0c00000000fcfc0c0c00000000fcfc0c0c00000000
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff000000aa00aa00ff000000aa00aa00ff000000aa00aa00ff000000aa00aa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xc000caaa8aaa8000c000caaa8aaa8000c000caaa8aaa8000c000caaa8aaa8
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xfcfc0c0ca8a8a8a8fcfc0c0ca8a8a8a8fcfc0c0ca8a8a8a8fcfc0c0ca8a8a8a8
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x33cc00ccaa88aa8833cc00ccaa88aa8833cc00ccaa88aa8833cc00ccaa88aa88
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xfff00000aaa0aaa0fff00000aaa0aaa0fff00000aaa0aaa0fff00000aaa0aaa0
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33fc000c0000000033fc000c0000000033fc000c0000000033fc000c00000000
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x33fc000caaa8aaa833fc000caaa8aaa833fc000caaa8aaa833fc000caaa8aaa8
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_39
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (2, 3), (2, 34), (4, 5), (37, 5), (6, 7), (39, 7), (32, 34), (33, 35), (38, 34), (39, 35)]
def r1sG : List Nat := [1, 1, 2, 2, 4, 37, 6, 39, 32, 33, 38, 39]
def r2sG : List Nat := [3, 5, 3, 34, 5, 5, 7, 7, 34, 35, 34, 35]
def mpG : Nat := 0xfff
def pool6G : List Nat := [43049111716611]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x9b5b931976e5fe7b3e9727f53bfc7fd1
  | 5, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5500000055aa000000aa00000000ffff000000aaff00000000f0000000f0cc000000cc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4464445422c46884
  | 5, 0, 0 => 0x4454
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x55caa305ffa3fa0cf0ccc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x508af70f7ffff080f2fcd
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_39 == dom_39) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_53
def pairsG : List (Nat × Nat) := [(1, 5), (4, 5), (37, 5), (17, 21), (20, 21), (20, 52), (36, 52), (37, 53), (48, 52), (49, 53)]
def r1sG : List Nat := [1, 4, 37, 17, 20, 20, 36, 37, 48, 49]
def r2sG : List Nat := [5, 5, 5, 21, 21, 52, 52, 53, 52, 53]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [40841465103621]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc000000033000000330000c000c000c000c22002200220022
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf13383da8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf83f8ffe9f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 5 := by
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

theorem low_53 : Lower dom_53 roots_53 goal_53 5 := S_53.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 34), (18, 50), (24, 56), (32, 34), (42, 34), (40, 56), (48, 50), (48, 56), (58, 50), (58, 56)]
def r1sG : List Nat := [2, 18, 24, 32, 42, 40, 48, 48, 58, 58]
def r2sG : List Nat := [34, 50, 56, 34, 34, 56, 50, 56, 50, 56]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [64021757829666]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 4
  | 4 => 10
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6e6cb1a760dc70ba2a892bcd259cb3f5
  | 4, 0 => 0xedc8c534d800ff35d2fd553fa4f8c7828a9a258e87ff544520264dad1d5f388d1bd657a30d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000014141010000000028282828000000050004000500040080808080808080941400000000000280028002800280404040400000000
  | 0, 1 => 0x141410101414101080808080808080d0000000500000000a000a000a000a00000001414141400028280000282d05000005050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x8703613354332103
  | 4, 0, 0 => 0x587345810458134521345e134581d451c34583b4813a451394
  | 5, 0, 0 => 0x58134
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcc3d0fe314c4fc0cd310
  | 0, 1 => 0x3d73b30432c070e7c6
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa93ffffea456fe6a915b
  | 0, 1 => 0x3ffa92a456c00067e6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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

def isoMv_43 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_43 : Lower dom_43 roots_43 goal_43 6 :=
  lower_iso isoMv_43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

def isoMv_54 : List (Nat × Nat) := [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53

def isoMv_57 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53

theorem low_47 : Lower dom_47 roots_47 goal_47 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f00000f0f0, 1, 5)] (by decide +kernel) (by decide +kernel) low_43

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xff000000ff0000, 36, 52)] (by decide +kernel) (by decide +kernel) low_39

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 3), (1, 9), (2, 3), (2, 34), (8, 9), (41, 9), (10, 11), (43, 11), (17, 19), (17, 25), (18, 19), (18, 50), (24, 25), (24, 56), (26, 27), (59, 27), (32, 34), (33, 35), (42, 34), (43, 35), (40, 56), (41, 57), (48, 50), (48, 56), (49, 51), (49, 57), (58, 50), (59, 51), (58, 56), (59, 57)]
def r1sG : List Nat := [1, 1, 2, 2, 8, 41, 10, 43, 17, 17, 18, 18, 24, 24, 26, 59, 32, 33, 42, 43, 40, 41, 48, 48, 49, 49, 58, 59, 58, 59]
def r2sG : List Nat := [3, 9, 3, 34, 9, 9, 11, 11, 19, 25, 19, 50, 25, 56, 27, 27, 34, 35, 34, 35, 56, 57, 50, 56, 51, 57, 50, 51, 56, 57]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [65125579162371]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 40
  | 5 => 451
  | 6 => 288
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf74ebd03f7323446eeead837ea5bcb2ae5b5475fe336cc89d682ead1d08fb875cca2a137bfaa6f65b9f83007b91d0b0fac9532efa8b7bb04a377353d9a1c3c4c9768e6bd902d14188c4f050882ae4d6c76b99d486e6b5eb36d61481e6cd953ae6cd00113684a46a167c27946606c44d24f5081dc41e02f2b3ea963e6372dd1782df98ac22d5539021dac548b17c63ae207f92bbd06b7468904d92294046aab76
  | 5, 0 => 0x26ec128726d3797725f3827e2599136c238cf83b22396a892197d05920311ab72004ce7c1ef2ae061ecd4bc31e03d84a1d52c14f1bdb2eb519f65ff219c5d80d19876b13190ccd4f178a201d164e919915b6d4d515400632148403491462e3f21401826013b48cd7135d18e512ff8c051222b4531171396810e615e71073af3f0ec25d240ec24c770e9098fe0c5070560b8080060b6e0f860b139b950a21b20109a2140a0970e87a0898065c075479680702de37065d060b0658de2f0634c15905d66a1c053ff4f804daa35f047cdf8b0432b8190387678202fcea3502eec35702cf87b102913a400202ff9d020147a00146e23b0144c13b00a8ba1a00821998
  | 5, 1 => 0x4b985e964b316cec4af7c9794ae5f8be4ab779ef4aa67acb491dd7964918c58e487524fb4658a33d447836e843e1289843a8503143a7a7e94281d5cb41edbaaa40c59fa440a9541e40677a1a404bd3e23ffa54b53fb801293e943c673e6dafed3dfae2383d8a7e9e3d3654dd3c092f6f3c077c433aa58c253a896a3d3a35d4b5390ccb7a38c7c42b38ab464836ba2bea36ab1af23655a0d1359ae65f3558980c353afde234dcb7e134777cdc3320d03330d8cffe30c6c19f305aae7e2f91c9742ecfceb22e98dd2d2e836b442e3f47642cd726502b0457fa2ac759e128ed2db828e935ec28a5e31328a53d0b287f5f44286f869227898a6e27882bf8277c41b6
  | 5, 2 => 0x70f7a35970428898703a440d6fb784966f2cf4196ef2d4276e76d6a36cd953ae6b6880386b49cd8f6afff52c6ae8da7268f792a6688ecbde66cc2bc066c35b8366823c92663ac2986558009964f39de364b71dab64a4189d641386e262d3267e628f642061f7590660b1402b609bf63260919615602b92986013d9b75ffc89cf5eedac7f5ebdd23d5ea8903d5e51666f5e4d6ea35e1b5d7e5d98a8b75cedc3255cca6c485c10f2625b3de4d059b7eb29582dcbd856fd2a4f55690733548f96f2530a51dd52f21bb6528e9ed9517e783f5169ecd05116e3ef510ab3e85034b3544f237dfa4ede100a4e7fc9854df20d0d4de777ad4d4c8efa4d0f90e14c2aee31
  | 5, 3 => 0x91715b769113e5439112812190ee077c90ae460990a21d878f1f1b2c8e622ab68e4cb8cd8dc247d78d92048f8d3fa9c18d25201e8d13fd868cb380168b79f1ac8a9892ce8a2fb922899bcdb78941085d889fc2ef886e8a94883cb2ac86d46fef86ba5a3085ba174c844a608d8449d6ed8330e1038307a9f7824651dd81d2e59e8192d85a8089796a7f8488637f7fb8ca7ece82187eb2065c7d861bd07d7e3a6a7d774a947cd3e2677bf4df697b4628ff79847222790f5c9478d05f0e779130eb7625c62175ab65d7759d9e3f755288dd75205e6475157bbd74bf188e73d139ae73cd41e2739e5879736d5709735f1aef734b89fc72d5c74e726d9664716bb4fa
  | 5, 4 => 0xb1591820b0aa61b6b0153d82af28914baf1b77e5aee8aad9aea4a4d8ad347a75ad32a242acbe4a29ac4fd0d0aba4c1fdab4b065baafeb241aac11702aa84e9acaa6be19ea96f1a36a9029130a8184ae2a6f5d577a63a26eda621f0c6a5c2ec18a558b22ba441e4a1a3db0f5aa3ca47c0a34c523da311d7cea2f81275a1336bd2a119ee80a046aacd9fcf81cd9e9636349e95f3639e3d16699cffa2669cbbc73a9cb7cf6e9c29cabf9c25861c9b5823f09b18bf4a9a47622798c956b6980613a597f39cd797b453849768e6bd96f8c7819653187f961578e295dfbc9395d4ca9d93d367fe937300329305ef0f9254b8a391ea83cf91c3edd49179596a91752b19
  | 5, 5 => 0xd9539bc6d875a33bd7978c0cd74958f1d68c5348d65a8814d4ae2f53d21d34e1d174249dd15eb9ecd05b42decf56b42fcf0c7e52cef0e4cacd7b334acd430eaccd2c3e27cd12c0d5cc9c110bcbfc655acbb75136cb3b0a71ca86a984c9b28e0ec93965b5c86a27c6c745f7c7c6d5942dc68a05b6c62a34f5c6127ec0c55291d2c4034cd6c2655f15c217b8cdc16c6460c0de2a63c0ccab5ac04ea3f9c0373adbc004bcebbfe79ef2bfdd2740bf6bd287bf29607dbf00066ebeb41b1bbe1ab3f8bd61f640bca02984bc9edc84bc82b7debbf07c9bbb78fa15badb6f9fb9ed2077b9cac251b95ae299b6e3a584b5bb3732b432bacfb40706ceb3eb3f4eb3b99276
  | 5, 6 => 0xfe9d9e6cfc0bc481fb940020fac360dbf945d06af816ae38f733dcc6f6fa5c17f6d09d17f630f00ff5e2be37f5ae51f9f4e01924f46833c3f3410454f29d1b9af223f341f154b552f14d9666f0dd32ccf0b75505ef8c025aef5a3071ef290268ef14c281ee866ba1ee65425eede5955dedca53bbec077168e97c1da2e94f7805e8ef4a77e7399e03e69dbd78e5fa3ceee5d29d2ee578cf75e55c07f1e4e9c2f7e4e1d480e4293e0fe40d785ae3690c9ae296daf9e2457025e22f5465e16efe0be1372475dfffd923dee86084de60831addc13115dd9b534edd0fde50dc89deb8dc55676cdc3fe1e6dc0d00b1db9251ffdb0f7688dadc3e9cdacd947fd97fc8e3
  | 5, 7 => 0xff676fb9feac44cbfea69ebf
  | 6, 0 => 0x31a80ded30d8cffe2f4793972e98dd2d2daf2dd92d2ec19c2cd726502c72e1272b7939922b535bcb2b11d46e2adb6a2a2ab47629293946c128d369af28a53d0b2873652326f10ca7253f1e2e24bd8a78240767322360fa392313ceb7214ab4031f67255c1f65d2121d328cd31c311d641c2b91e01bc5544f1bad763619b8168015e2184e15ba0beb15862d3b14fef9e01403f45913d1fcd713ccb4d5134e83c411b4676c1036f8d60fd568ce0e9098fe0e6d31dd0e5af45c0ca2ad550c77c7030b9921e20b8080060aebc7c90ac489600a625f7c0931029206b4a15706a72c5f065d060b0620e99a044434100387678202c3087e029e0a3400e4e4890062450f
  | 6, 1 => 0x6cb2dc486c842e416b7825c16b26dd0e69e39a5d696d0a1368b6b4d468420393670c46a465cf387665a160255fa284fe5f4ab62b5edd3ff35e63dae35e51666f5dd032dd5d6d0d235cf4d2525cd6dbfb5bafac8c5affdcdf5a1c09195921b8ea58f63c6558f1d0035777458f56fd873c55b5a91d523241d6519c681a518fca975096e820501b71054efe11f44d82162a4c2eb4744c2c264e4c0bcfb04bc13e3c4b7aca9c4658a33d4638bc0344c40fa44400fa3743e5a6ea4370c8e142ab3da940f90cd13f6af7753ecca5da3d1938443cee81e53a9ef4f83a988a883983e33f38c9eb16385ec8e5380242eb34e5a5513483af6e33a9b2a93339936d32213646
  | 6, 2 => 0xb00c713baec74b75ad33a802ace18048aca4822fac2d6267aac65e3aaa1a58f5a7d8de48a693b882a66c171aa60b8ae6a5e5d455a5a38837a576a76fa533b691a500150fa30732c09f46535d9ed8dd259e744ec59d544d899d1f6fec9712c06a96a54a32961dd611942a331092e607d592590b099113e54390ee077c8f97c61e8f8041d08e622ab68be91fc38b8e71108b7667ce8902944a8850daf3883e11d28747e9818342d4db812576f38114018c7e9735917cbd1d137c8c19e37adef91e7a118aad766ca3b6754192eb74bf188e7493c4e073cc7869734caeea71f4eae17010d4096f4330c96ecfc86e6ecbae436e6252366dc3019c6d380ad06cf1a479
  | 6, 3 => 0xe6f491ece5fda6bee59d0667e414ccf6e3a77b58e3671ea8e021f484de2e8696de1a0e0fddca13cbddc13115dd36efa1dc3fe1e6dc3bea1adc3b20a1dc013c14daf47542dadc3e9cda23181fd9ec5d2dd7f7b97cd6e04b7ad57ca830d579ca03d50c53cbd4ec02b3d4e77a2bd3d117a3d35782aad2d9e1aad0fd7416d0fbbdb5d0c36bd4ce1d5439ce10085dccbee9cecc7c29d1cb4886e5cb3b0a71cafe0c58ca1aedeac97e0056c91fe863c84a408cc7074105c4261685c354cf67c2e35fefc1a9de74c0b515ecbffd4df6bf67a6ecbf2c1017bd59f062bb78fa15b960281ab8ac1506b81bfaa1b6520438b5f0be62b5871bcfb4999669b3a8f7dab356ac17
  | 6, 4 => 0xff8168a2ff7f26a1fe8d4fd5fe84211afe78a72afdd207b7fd1d9b12fc9147a8fc34942dfba20aa8fb749747fb1cd9a6fa4cc9e4f733dcc6f6194ea3f61500dbf3410454f33df63bf14d9666f0dd32ccef6113a7ef5a3071eec460d1ee82f3c0ee6432c6ee28bf84ebb17d13eac8395dea01995be9ceeface9716f70e7934b7b
  | 7, 0 => 0xff8168a2ff13f26aebb17d13e4fac21bcf7e460eb5f0be62aec74b75a967b509a693b8829d544d899374a8b29113e5437e50c0867d6da2187c729c917a230fa47407ca1a6ecbae436cb2dc48638b81de5bafac8c4638bc033d562263104786800f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f000000000000f000f000a000a00f0000000f000000c0c0c0c08080808f0f0f0f0a0a0a0af0f0f0f00000000f000f000f000f00c0c0f0c0c0c0f0c
  | 0, 1 => 0xf0f0c0c0f0f0c0cf0f0f0f0a080a08505050505050505f0f00000f0f0000f000f0000000000f0f00000a0a0000f0f00000a0a0a0ac0c0c0c0c0c0c0c
  | 0, 2 => 0xa080a080a080a08a0a0a0a0a0a0a0a30300030303000300000000f0f0f0ff000f000e000e0000f000f050f050fc000c000c000c00f0c0f0c0a080a08
  | 0, 3 => 0xf0c0f0c00000000f0f0c0c0000000000000000a0a0a0af0f000005050505f000c000f000f00c030c030c030c030000f0f00000f0ff000c000f000c00
  | 0, 4 => 0xf0000000a000000a0a0a080a0a0a08303030307070707f000f00000f000fc0c0f0c0c0c0c0cc0c0c0c0c080c08f0f0c0c0a0a0808c0c0c0c00000000
  | 0, 5 => 0x303030303030303303000003030000e0e0e0e0a0a0a0af0c00000f0c000000f000f0f000f0000f000f000f000ff0f0c0c0f0f0808c0c0c0c03030303
  | 0, 6 => 0xf0f0c0000000000f0f0f0f0f000f0080808080a0a0a0a000030300000000f0f00000f0f0505000000005050505f0c0f0c0f0c0f0cf0f0c0c0c0c0c0c
  | 0, 7 => 0xc0c000c0c0c000cf0f00000c0c0000003000300030003f0f00000f0f0c0cf0f0f0a0a0a0a0a0000000000f000ff0000000f0f0000f0c0c0c0f0c0c0c
  | 0, 8 => 0x30300000303f0c0f0c0f000f00f00000000000000f0f00000f0f0f0ff0f00000f0a0000f0f0f0f0c0c0c0cf0000000f000f00f0f000f0f0f000f
  | 0, 9 => 0xf0e0f0e00000000f0f0c0c0f0f0000a000a000a0a0a0af0f0c0f0f0f0c0ff0f000f0f0f0f0ff0f00000f000000003030300030303c0c0c0c0c0c0808
  | 0, 10 => 0xc0c0c0c0d0d0d0d0000f0000000000f000c000c000c00f000c0000000000f0f0e0e00000000f000f000f050f050000f0f00000000f0000000f0f0f0f
  | 0, 11 => 0xa0f0a0f0a0a0a0af0a0f0a0a0a0a0af0f00000e0e0000f0f0f0f0f0f0000f0c0c0c00000000f000e000f000e00f0f000f00000000f0f00000f0f0f00
  | 0, 12 => 0x300000003000000f0e0f0e0a0a0a0af0f0f0f000f000ff0f0f0f0f0f0c0cf0f00000f0f000fb0b0b0b0a0a0a0af0f00030f0f0003f0f000f000f000f
  | 0, 13 => 0x101010105050505303030302020202f0f0c0c0f0f0f0f00f000f0f0f0f0ff0f00050f0f0005000030303030303c0c0c0c000c000cc0c0c0c0f0c0f0c
  | 0, 14 => 0xf0f000f0f0f0000f0c0f0c0c0c0c0c0000f0f00000f00f0f0f0c0f0f0f0cf0a0f0a0f0a0f0af0f0f0c00000000a0a00000a0a0a0a504050405040504
  | 0, 15 => 0xf0a0f0a00000000f0f0a0a00000000c0c0c0c0f0f0f0f00000000c0c0c0c00300030f0f0f0ff0f00000f0f030300f030f000f030f000030f0000030f
  | 1, 0 => 0xf0f0c000f0f0c00f0f0f0000000000c0f0c0f0c0f0c0f00c000c000c000cf0f0c000c000c00f0f0f0f0f0a0f0a00f000f000000000000f0000000f00
  | 1, 1 => 0xf0f00000c0cf0a00000a0a00000000f0f00000a0af000f000f000a0000f000f000a000a000030300000f0ff000c000f000000f0f0e0e0a0a0a0a
  | 1, 2 => 0xf0a00000f0a0000000000003030303f0f0000000f0000a0b0a0b0a0b0a0bf0c000000000000f0f0f0f00030003000030000000300a0a0f0f0a0a0a0a
  | 1, 3 => 0xf000f000f0c0f0cf0a0c080f0a0c08f0c0c0c0f000000f0f0f000f0f0f000000f0a00000f0ae0e0e0e00000000f000f000f0f0f0f00000000f000f00
  | 1, 4 => 0xf0c0f0c0050005050505050000f0c00000f0cf0f0c0c0e0e0c0cc0c0f0f0c0c0c0cf0f000c0f0f000cf0f0f0f0e0e0e0ef0f0c0c0f000c00
  | 1, 5 => 0xa0a0a0a0f0f0f0f000000f0000000ff0f0f0f0c000c00f0f0a0a0f0f0a0af0e0f0e0f0e0f0ef0f0e0e0f0f0e0e00003030f0f0f0fe000e000e000e00
  | 1, 6 => 0xe0e0e0e0e0e0e0e300030003000300a0f0a0f0a0f0a0ff000f000c000c00000000000000f0ff0f0f0f0f0c0f0cf0f0f0f0f0f0a0af0f0f0f0f0f0f00
  | 1, 7 => 0x101010101010101f0f0f000f0f0000000050500000505005000500050005f0f0f0a0f0f0f0af000f000f000000f000a000f000a00303030300000000
  | 1, 8 => 0xe0a0e0a0e0a0e0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x21808174020116154090108144020c13044020c04124020c101140c100b084020f060440e0c0b0840201000d40c060b044020a06044020901084020706044020605044030201004
  | 4, 0, 1 => 0x10016144021808264020c062540c2408164020123164020c062240221060840c0b20174020c060440c1f111741e01081d4021c01084021b08164020c1a164020604194020100164
  | 4, 0, 2 => 0xc08162b40c06041440200162a40216152a40229060440c01281641b0816144020627044
  | 5, 0, 0 => 0x20c010604501080d191450c010b2d085023801080d502370108165360c0b081650c0108351450201081634503010b0819502330108325020f010826502312c11165023001162f50108162e145020c2d082a5022c01080d5
  | 5, 0, 1 => 0x3024301085420120161950f010816145030c1f01085021e0108165014108161450240013f165023e01080d502010416195020c11163d53c010816145023b0c01085020f01081d5030c01081450c0b08163a501390816145
  | 5, 0, 2 => 0x3022901045024b0108165020c0816125364a0b081650201081649503020c014850f1f010816530010816145020c01043250c012f141d5023118081650208162a4750c460b08165020a08162a5360b45081654408162a145
  | 5, 0, 3 => 0x2015508165020c100108503440108145020154081650208162e2a502330108165530f010816503020c520850201162f515015008161450240080d2a50c4f0108165024e01080d503020c060450c01084d145024c08162a5
  | 5, 0, 4 => 0x25908162a50244010816502580108165020c0157325030c010b085030c01041450701162f145024001162f50105162f145020c130816503020c082a50302010847502010816565020118162f502080d2a19502300120165
  | 5, 0, 5 => 0x30201082e503025d01085030201050450c311f11165023008162a5070108141d5020608161955c1e01081650c1f01080d5025b0108165010508141d501081651145020f08162a50c31111614503020627085020c5a08165
  | 5, 0, 6 => 0x26008162a50c310b20165022c010817502073111165020c060832502210108165020c085f2a502310511165020c5e012f50c162f2a145020108191d540010816145020c012f325011808161450302070104503010b45085
  | 5, 0, 7 => 0x3020a010450205162f2a5020c01681650201162f6751f0108161950c661f01085360218081650c082a141d503650c0108503020f01085641e010816503020c062f502630108165020c01622f502610108165020c5e06085
  | 5, 0, 8 => 0x30c012f145026b0108165020108166a5030c010b0450201080d4750c5e0108145020c69162a5360c0b162f50c0108143254401080d1450201000816501162f2e145020c015716503020c042a50207162f2a503023001085
  | 5, 0, 9 => 0x20c01086f5025e010508502070108325024008162a50508162a14503020c016e5026d0108165021808162a502010508325020c01172f50f01162f145360c08166c5021e01162f5030c06081450208162a51502012d08195
  | 5, 0, 10 => 0x3020706085027708162a5030c310b0850c760120165020108167550302060508502741808165020c7306085030207012f50201080d2e5030201052f502075e01085720f01081650708162a14502440108715020c0108705
  | 5, 0, 11 => 0x360b0508165027a010816502162f2e2a5020a01083250c01081714502010816795024a01162f500020100164020108167851e01081614503020f0104503020108515020c520832503020c311150f0108141d5023101162e5
  | 5, 0, 12 => 0xc017d167c5030701081450c010b0832503020c2f2a50c1f0108175023001080d50c1f0108165030240010850301050814503020a012f5423e0120165020c5e082a50c0108167b536070b0816503020118085020c082a325
  | 5, 0, 13 => 0x4a0108161450283010816582020c06085650c08168150201162f80502070108175020f162f2a5030c7f01085030c060b085020105081750c010d2f145024401162f5030c010b2f5020c0608045037e0c0108503020a06085
  | 5, 0, 14 => 0x2010016805020189081650201050d2f502880f01085020c5208165030c082a14587010816145024401081d5030a01081450302012f2e503860c01085020c0604165020c8516845030c01086c5020c0120175530c0108165
  | 5, 0, 15 => 0x1162f19145020c08162a5020f5e0108502010816475023801162f50f08162a145020f0108325440108161455801081614503020c8c085021e08162a503020c088b502403f162a5020108168a5022c01162f50207010d2f5
  | 5, 1, 0 => 0x30207082a5024c010816500020c0604403020f06085023e01162f5030205082a5020108168f5025e8e010850201080d5150c01041614503020f012f5030201088d5010816801451e010b08165020c31110d5020c08172a5
  | 5, 1, 1 => 0x20105041650c0108711452c010816145920c01081650701080d145020c0d2f2a5010819141d5024001080d50105080d145020108169150307010b085020118080d536030c0b08503010b050850206270816502010890515
  | 5, 1, 2 => 0x29508162a53e01081614503020a082a5420701201650231111619542010520165030f01081451f2c0108165020c01089451f930108165024a08162a538010816145360f0b0816503021e010850207010416503020104195
  | 5, 1, 3 => 0xc080d2a145024408162a50c990816985020f010817503020c08125030c0b082a502010d2f2e5030a010b085029701162f502590108165020c06162f5020141081650c0120169650240162f2a50c016816145028708162a5
  | 5, 1, 4 => 0x6d0108161454e01081614507019a08165020c01085f5020f010d2f50c01162f145420c20162a50c010b041650302330108503024a0108502380120165020c04162a50208162a805020a0104165020c012f1d502162f2a195
  | 5, 1, 5 => 0x360c0b080d5421e0108165022c08162a50c1f01162f50207080d2a5720c01081659701081614503020c1308503028701085020c3f162a5440108711450c060816145020150081650205080d2a5026001081654008162a145
  | 5, 1, 6 => 0x302060819502060508165030f010b085021e01080d5023e08162a503020c0104503650c082a5030201088050302012f19503020f082a5025e010819508162a19145020c01166e503024401085023808162a502010819325
  | 5, 1, 7 => 0x2a001081650c9f081614503022c0108503022101085020701081d5029e0108165020105081d5029d0108165029c1808165020c311117542030c01205020f5a081650f01080d1450207060816502380111165020108169b5
  | 5, 1, 8 => 0x3023e01085020a0608165024e08162a50c012d08145020c162f2a50201162f47502a208162a503020c012250301081914502400108165020a01162f5030238010854401162f14502011808165a1020c01045360b0816195
  | 5, 1, 9 => 0x28701080d50302a401085440108141d502881e01085360c5e0b08503020c0157502010817195020c6601085030c019a08502770108165071f01081650201a308165029708162a5024a01080d51f010508165030c0108985
  | 5, 1, 10 => 0x2010d2f195020f080d2a5020c5e010850c08162a145010816471450c010816a75020c01083250a010816145024401080d5020c0108a6502010816a550207012d08503020c012550201052d08502880c01085020c082a1d5
  | 5, 1, 11 => 0x302082a19502010816a950205a808165020108168d5420c01200d50302970108503020c06085020c01086250c1f08162a5020c8c08165030240082a5020c08168b50302290108503024e0108503020c012f50201080d805
  | 5, 1, 12 => 0x20f0608165025e0145085020c0b08175
  | 6, 0, 0 => 0x3029c0c0108600021e010816502aa0f0108166420201050816665020c08162a60f0c010816146020c01080d14602740c010816600030c0108145021e0c010816603020c010b08600360c0b081650302070108166020c3101162f6030201050816600020708162a5
  | 6, 0, 1 => 0x30207010850c3101081614603020c08162a60302ac0c01086000302010508503020a0108166029c0f0108166020108162f19603020c010811642020c0120166020c010816966000f0108161450c010816147c6020cab01081664202070108166020f010b08166
  | 6, 0, 2 => 0x28701081650003020a010850207310108166020c019a08166020c0108200d6023101050816602870c0108166020c01081698664020c010816642020c08162a6020fac0108166020108161914600020c010d2f582020c01081660c311f0108166030c010b08166
  | 6, 0, 3 => 0x201162f19500020f08162a5000c01080d1450002440108165b103020c01086020c010b080d600030c010b085b0020c0108166020f0c08162a6020f0108164760c0108af16146020c010816ae6ad020c010816602440c0108166020c3101201660003020c082a5
  | 6, 0, 4 => 0x3020f0c01086020c31011116600020701080d542020f010816600020105080d5020c0108110d6a103020c01086020108201619600420c012016536020c01162f6020c3108162a64203020c01086029c0c01080d600020c010416503020f01081660002010816805
  | 6, 0, 5 => 0x2739701081660201081116196020c5e010b08603020c3101086020c01162f2a6020c1f0108166020c010816816020c7301162f6360c0108161460003020f01085020c01081614600010816191450002380108165b2020c01081660c9901081614602010b0816196
  | 6, 0, 6 => 0x42020c01080d6020c010816b865c020c01162f600024e010816500020c01162f53602070108166020c01b7162f63602010508166020c010816b6602400c08162a6024e0c0108166020c08b5162a6020f310108166020c01b408166020c010816b3600020c080d2a5
  | 6, 0, 7 => 0x20c010b081660273010508166020c012d0816602aa0c0108166020f0c01080d60302010816196020c018508166020c01ba08166000208162a195024401081614603020c010608600020c06081650c0108162a1460c73010816146020c01b90816600024008162a5
  | 6, 0, 8 => 0x2010b4508166020c3101080d6020f011808166000c1f010816502bb0c010816603020c01083264202010816196360c010b081665c0c01081614600020f01080d502070108162a6000c010816145020773010816636020c08162a60c01b7081614602010508162a6
  | 6, 0, 9 => 0x20cb708162a600440108161450231010816196020c01081647636020f0108166440c01081614665020c0108166020c010816bd6020c010816bc63603020c01086020c7308162a60c0108161498600020c012d085020701b7081660003020108195020105b708166
  | 6, 0, 10 => 0x3020c01b7086a1020c0108166020f0108162a6020f730108166020c0108141d642020c01081660c0108162f14603020c01082a603020c7301086b1020c010816602be0c0108166020c01162f1465c020c08162a600020c08162a50002010816475020c017d08166
  | 6, 0, 11 => 0x5c020f010816600020f0108165020f01b70816603020c010804602070108162f636020c01080d602010508162f6020c01162fb865c03020c010860003020c0108502740f0108166020c010816bf6020f1e0108166020c01162fb66000201080d195020c310b08166
  | 6, 0, 12 => 0x3602010816196029c0c01162f6020c01080d2a6020c08162f2a664020f0108166020c7f0108166000c01162f145020c010b162f6027e0c010816603020c0104166020c310108176020c3101081660207010816146000230010816502010508161468203020c01086
  | 6, 0, 13 => 0x5c020c01080d6020c08162a816020c01060816602400108162a60c010b0816146020c0108af1660003020c0104500020701162f502ac0c01162f6020c76010816600020105162f5020c08162a146000c0108141d502860c01081660c01082016146020c0108166c6
  | 6, 0, 14 => 0x36020c0b08166000201180816502010b05081660c0108111614642023e010816602400c0108166020c011808166020108162a1960273010816196020c0108b516603020c01082f69c0c0108161460002010816515020701082016600020c31111650201050820166
  | 6, 0, 15 => 0x2312c0108166020f010816146020c0820162a603020c0608166020c9901081660201b7081619603020c01162f6020c5e0108166000701081614503020c010814600020c162f2a5ac0c01081614600024001081650001050816145020c0108163260207010b08166
  | 6, 1, 0 => 0x3020c012f5030c01081614600020c5e01085000c08162a1450c017d081614600020c0108325020c0b08162a6020c0108163a6020c0108163d6000201162f2e536020c0108166020c8508162a642020c01162f60c010b082016602070108111660201050811166
  | 6, 1, 1 => 0x20c0108162a602ac0c08162a6020c01c00816600020508162a536024a0108166020c01080d2f6420c010816146020c01a808166020c0811162a6020c08162a84600020f01162f503020c0108206020c4601081660003020c06085029c0c08162a6020f0c01162f6
  | 7, 0, 0 => 0x3020c010816600020c08162a5000207010816502ac0c01081660002010508165020c010811166029c0c0108166000c010816145020c010b08166020c01082016600020c01162f5020c010816146020c0108162f65c020c010816600020c0108165020c01b708166
  | 7, 0, 1 => 0x20c0108162a6020c73010816636020c0108166000201081619500020c01080d5020c31010816600020f0108165020f0c01081660003020c0108542020c0108166
  | 8, 0, 0 => 0x20c0108165
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff020003c3c80a0f003c003c0c8080fffe0e8ffff80a0f0f3c3c3c3cccfc
  | 0, 1 => 0xff33ff33fff80a05355f173fc0ff00f0f20283fc08300ff020c0fc0ccccc
  | 0, 2 => 0xa0a20282b2a83a30f0ccc0c0007f5ff0f303803c37f5ff0330303c3c80a0
  | 0, 3 => 0xf0f20283fcc808000000c0ffc0fc5cf033c343fcfc3c300fc03ffc0cf0c0
  | 0, 4 => 0xf0020002b2883a00fcdfdffc3c8faff0f333b3c0cc0c0ff320e03c0c8080
  | 0, 5 => 0xfcccccc3c03300fcba0e8fc00fc000f0dc1403c30f0fff33fe03c0cb393
  | 0, 6 => 0xff320203ffff0f0a0220e0c0330020ff03fd700007c5cf0f3f3f3fcccccc
  | 0, 7 => 0xf0033033fc0cc000f0c0c0ffc0ff4cfffa0e8c0000f0ff003fc03c0cfccc
  | 0, 8 => 0xcc00cfc3cf0f0f0020003fc0ff5fff03cc03fffccecf003c143fc3ff0f
  | 0, 9 => 0xfcfa0283fccff80a0a20e8ffcfffcfff0ffd7ffc0f0000fcc0ccfc0ccc80
  | 0, 10 => 0xf033f37003c00a0f0330303c0c8080ffba0283c3cfcfc00fc0283c00ff5f
  | 0, 11 => 0xafae0e8ff3e83a3ff033c03fffffa0f0320203c2cf0e0ff0e0003fc0ff50
  | 0, 12 => 0xc003f3e83a3fffe3ebffffffecff03fc3ebfb83a3ff0ffc0ffc38f0f
  | 0, 13 => 0x345f1703f30323ff33ff7c3c37f5fff07fc300333333f0323233c0cfcdc
  | 0, 14 => 0xff0ffc03c3cccec00fc03c3ffcfffcfcfbcfcfffc80a0ac020c0d4147c5c
  | 0, 15 => 0xfcfa0283fea80a0f033ff7c0004c4c0f0dfd7ffc0ff130fcc3cfc033003f
  | 1, 0 => 0xff33ff03ffc80a0ff3f3f3c0000c0cff330303ffff3f30f0c000003c00f0
  | 1, 1 => 0xfc03b3f00830000fc028fc3cf0a00f0c0c0c033007ff033c203fee83a3
  | 1, 2 => 0xfc03cc000003313ff023c02beb83a3f0020003fff83a300c000c2b3f83a3
  | 1, 3 => 0xf0f3f3f3f0cf3c0f033c203ffcfff000f803cff2e80a0f0f3fffc0007050
  | 1, 4 => 0x1f1700c17c5c00f003f3fcccfccf0ff33b3fc0ff0cffff3fbffccf0c0
  | 1, 5 => 0xacabfffc003000fffff0383feaffa3fcfbfffffeeffef00cdfdffc2cc0e0
  | 1, 6 => 0xfcbb3fbc0303030afae3ebfc3cc0e00000017fffffcfcfffffe8fffffff0
  | 1, 7 => 0x344c043ffcffa0005401700c10c0cfffbffcfc3cf0a0f0a3c2803f30020
  | 1, 8 => 0x3f2ec3e3
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc0a0032b0f2f2cac3c800d4fcdcdfffffffffff2808cac3cbc8d4fcdff
  | 0, 1 => 0xffffff37fffffff5354a023ff0ff00cac08003ff0ff00ffc3ffdcd4fcdcd
  | 0, 2 => 0xacab5fdeb2ad7f7cac0c800000d7f7cac3cbc8d4f0d0d00030303fffffff
  | 0, 3 => 0xfffca023fff280800035fdfff02800cac3cbc8000c0c0003c03ff2b0f2c0
  | 0, 4 => 0xcac3c802b2ad7f7cac0c8cb2b02505353f3734d4fcdcdffffff34d4f0808
  | 0, 5 => 0xcac0c8cb2b03200bdbf7fffff0ff00353f6be8d4f0d0dffffff34d4f1a3a
  | 0, 6 => 0xffc0a003ffffafa242b5fdc0000000ffc3fc000000000fffffffffffedcd
  | 0, 7 => 0x353f3437ff0ed0000000003ff0ffc5ffebffdc0000505cac3dc03fffffcd
  | 0, 8 => 0xcbffffafacac08003ff0fff7ffc3fc03fffedcdcac3cbcbfffff0d
  | 0, 9 => 0xfffca023fffff0888835fdffffffcdffffffffff0fa00000000c8d4fcdcd
  | 0, 10 => 0x353f37340000000cac383032b02000fffca0232b0f2f2003c00232b0f7f7
  | 0, 11 => 0xbdbf7fffbbaf7f7ffc3fc03fffff08fffca0232b0f2f2fffca023ff0fff2
  | 0, 12 => 0xcac0c803ffffffffffcb437fffffcdffc3fc17bbaf7f7ffc3fc03fff2d0d
  | 0, 13 => 0x424080032b03232fffffffcd4fdfffffd7fc200001232353c3434d4fdfff
  | 0, 14 => 0xfffffc23fffedcd003c03ebfffffffeeebdfdffff2808ac835fdd4d52808
  | 0, 15 => 0xeee88003ffa2800353f7ffc000c5c500035fdfff0ff32353c34fc00f003f
  | 1, 0 => 0xffc3ff03ff02800353f3734d4f0d0dffc3a303fffffff353c202000000f2
  | 1, 1 => 0x3c0337bb0f700003c03ff2b0f2f2353c343400000f7cac3c803fffffff
  | 1, 2 => 0xeec3dc000001232ffc0b402b2ad7f7ffc0a003fff2808000000cab2fd7ff
  | 1, 3 => 0xcac3dfdfbbaf7c5ffffe823ff0fff2002803def6f0808cac3dfdc000d2f2
  | 1, 4 => 0x35fdc4450808003c03fffffffcd353f3737fffff0dffffffffffffac8
  | 1, 5 => 0xacab5fdc00f000dffffa323ffafff7fffffffffffffff00035fde220d2f2
  | 1, 6 => 0xbdbf7fff2b03232bdbf7fff2b0e0c0000003dffffffffffffffffffffffa
  | 1, 7 => 0x42408003ff0ff00001400204450808ffebffdf2b0f200cac3cbcb2b02000
  | 1, 8 => 0x2b2ad7f7
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 193 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 193 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 193 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 193 then wireAt i else 0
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
  | 4 => 5
  | 5 => 212
  | 6 => 223
  | 7 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd7452df6afd5b0be9614b490936849213aa35403
  | 5, 0 => 0x49a5ccad4829327247dd7ae0466eb71d45ff56eb454106bc45351f0644f886f044c40fa44400fa374357125c407d5d44400634443fba30543e852ccd3dd61a693cd9898b39ce784a39760cc438c9eb163858689d3445a0f333a9b2a9338667e63303b3fb3221364631a80ded2f4793972a3a5d152a1210ca29de22a2299a3a0628736523285a5d1526f10ca7253c66e62520032621c98ad121827c36210edb5c202340e1201e6a521fc687291fa458411e5c204c1d3265f71c610f1f1c2b91e01717e8fc167381c415e2184e14432db41403f459120552cc11fd69f3114796f110ea060d10e3eabe0f63a6900f0260ba0df2d9a50a9bda5a0062450f00190844
  | 5, 1 => 0x996e1d1498bebe6397aa600c967b719a92cd018492949db78c8674768c0dee0e8a730b7f883ef1be882c7dcb869e665784e5d0f2822a8ccd81f6134b81c1732780115c127fb0ffcd7e9735917e50c0867daeae6a7c8c19e37c729c917c2a5ca87bd2efd47b925eb2785405cf7731055c7520b0f5715d64c870c25ed16f4330c96eecf4856ecbae436e7577b76e5a87dc690e5af168a4bde0673df37c670c46a4670125ba623ee862623e14e260c3122b5fe255cd5fa284fe5f3956a25cd6dbfb5bafac8c5b97631f5b794efd5a3a522a59b93f2a598ab8d458d6e59b5638fbf351f90725518fca9750a8cb804cc654164c7765ce4c170be74c1250dc4a526bcd
  | 5, 2 => 0xe9931083e97dba26e6b4508fe62e0954e4fac21be3f08d34e1cc03b7dfba8a3ade1a0e0fdcdcf473dc3bea1ad91be07fd88ed5d1d6440ce0d5e303f2d36e9d64d35782aad2d3d01bd1a9c82ad0fd7416cf7e460ecef92f5fcbdfaa51cb448163cafe0c58ca950bc3ca2b79edc91fe863c7074105c560f015c3e5d254c34d2613c24164b4c1458dd3c11a98cdc094ed98bfb7ce64ba2d1269b91c8594b8d7e6bcb7a9af40b73e619fb5153884b4999669b3f266e7b38994f1b2341c6ab0c9d09daec74b75aebaed4cae877c75a98427cda85ebfeda7ffce91a693b882a66b73d0a33e8780a3339caca17b73b2a1385776a1366c639e7293a89afea2c39a6e4a0c
  | 5, 3 => 0xffc1f434fee1683cfe84211afe38acecfd4cf349fb749747fb64177ffa965ba6f893baeaf840a0b2f73f4caff4d6245ef42597fdf37f994ff3333f2af0fdd276f03fe5f4ee28bf84ea6e787fea0025f7
  | 6, 0 => 0x3e7591563e70bac73dffed743de9876c3d5622633d45a29b3cfbeaba3c55fb053aa69dd8396d0f6e378eeb7936af15f834c5507734996d14330ef5223303b3fb30d9886e2f46b81a2c4877812bb26c992bad960a29dfe90329d448a429cf7215296ec67b2956333e27a96b34270ebb51249d610821c98ad12191763b213b33881e885fc91c69f4651c610f1f1c2d5a561c2883c71afd6b9b1a7060ed19e7fa5f19c45e5418b614d5170178b316d7f0e01550288014ecd21f128d66fb1227ae8812161f0e108281e2104786800fb6f6d10f63a6900f0260ba0ea45ded0e310d2b0d6ebd470bbb60490911589f090c821007e169e403506c9902ba013b00190844
  | 6, 1 => 0x89a9dbc0864fd87f8471b48a81729c49807c05e37f95e64c7f60166a7ebb14a77eb9f2877e50c0867db7c2577d6da2187cf787ec7c729c917bb003667a230fa47990861f795292f678f12a1a7738fc96772c83777713062574c3f4f97407ca1a73f2fc8a730a82926daaec26673df37c641c84cb638b81de61acb038608556705fa23d215f90f1ee5f5742815f4421ba5ebcee5f5d0e41fb5d06a59a5c28f7885c2420f95b25c0045af908cd58550ce054a8fd25541ee3ac53f5649553f08e0653de03915366037952c575da50fd74fb4a002b7b49ce25c849a5ccad495a244b48d48d6a46fc9e734446364143cbfcf342ab7d4b41a37f50400634443f647938
  | 6, 2 => 0xd929f383d8ba77a3d88f1b14d7735298d6dc53aed6572792d32056b5d2dbdfc6d0b1d339cfcf355bcf7e460ecdef792acdeaa29bc6d05b76c5dd817cc59e75ecc5700b44c3c051f7c3ad22c1c1458dd3c03d848abf8fd7bebc640ccdbc5f363ebb341e12bb2aee5ab6be870cb5238496b3e83135b31a5cbfb2a3e9edb2341c6ab1857134b15ffd1fb13c38cab0895a51b038cdb0aea3e454ac119fa2a967b509a828d88ca4a5e337a3ff4a9ca3f04d9fa3954a7ca2c94220a17b73b2a15648f7a01711039fad33469cf27d5b9c1bdd46949eeb849394140d9374a8b292cc13e3925c6e2e9257979f907948c5903d756d8feb42498f5fb4df8da572488a001e73
  | 6, 3 => 0xff39a215ff13f26afd61eb87fccb9055fc4496c0fb02aea3f9c16b4bf9248aaef8f83b8cf71a1797f0dc2aa3efa8af33ecbc01e4ec490353eaddddefe9732949e8c92918e7ec2142e6a25b7be63fe7e1e4fac21be390e7aee35629e6e17805f1df9b2bafdd329d31dd1b0d1edceac13fdc502ae6db5d54bbdb2cfe62
  | 7, 0 => 0xdf9b2bafdd329d31bc640ccdbc5f363ebb341e1289a9dbc078f12a1a7713062543cbfcf3
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x851010010220000018400006008000002101001902000003840400620800000a100001082000000840000000010000e100000000000001840400608808000a10100000002d02048020840900310c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x208400
  | 5, 0 => 0x48caa18dee6b58b48c6a4a4a72a508194e731483
  | 5, 1 => 0x18de65992970c87194694c0e944a3018cc822c85
  | 5, 2 => 0x63a32340e4194f2734e94bcc35b8a99c8e64a111
  | 5, 3 => 0x7a4aa7207318d8951130199234946e2466349133
  | 5, 4 => 0x60dd031de36ac8328cea189894a0e349c61190cd
  | 5, 5 => 0x9b8f219d25741ce48c891ba693a649315e645107
  | 5, 6 => 0x4a883724831c8668c1a739929
  | 6, 0 => 0x18c684392960c634b8691947239ca73c94a32463
  | 6, 1 => 0x948e7491091c2073a5a33c4cf7a96b98d2338ca7
  | 6, 2 => 0x61c7238cf398c6949ce738ca719c6c39c671a46e
  | 6, 3 => 0x38c6aa0c6938c6798e0948c6928ce318c673a483
  | 6, 4 => 0x3a5634a46318ce340c6983c63224e76314918ce3
  | 6, 5 => 0x3b8e7729271a4e73a6463986349ce71a56343d27
  | 6, 6 => 0xce799c8323d6748ce34192318e6318ce948ce3
  | 7, 0 => 0x339ce338c67
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 40 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 40 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_448 : ∀ i, 448 ≤ i → i < 451 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 448 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 451 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split z5_112 (range_split z5_128 z5_144)) (range_split (range_split z5_160 z5_176) (range_split z5_192 z5_208)))) (range_split (range_split (range_split z5_224 (range_split z5_240 z5_256)) (range_split (range_split z5_272 z5_288) (range_split z5_304 z5_320))) (range_split (range_split (range_split z5_336 z5_352) (range_split z5_368 z5_384)) (range_split (range_split z5_400 z5_416) (range_split z5_432 z5_448)))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 288 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272)))))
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

theorem low_61 : Lower dom_61 roots_61 goal_61 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 1, 5)] (by decide +kernel) (by decide +kernel) low_57

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 34), (18, 50), (20, 52), (22, 54), (24, 56), (28, 60), (32, 34), (38, 34), (42, 34), (36, 52), (38, 54), (40, 56), (44, 60), (48, 50), (48, 52), (48, 56), (58, 50), (62, 54), (58, 56), (62, 60)]
def r1sG : List Nat := [2, 18, 20, 22, 24, 28, 32, 38, 42, 36, 38, 40, 44, 48, 48, 48, 58, 62, 58, 62]
def r2sG : List Nat := [34, 50, 52, 54, 56, 60, 34, 34, 34, 52, 54, 56, 60, 50, 52, 56, 50, 54, 56, 60]
def mpG : Nat := 0xfffff
def pool6G : List Nat := [68437051318818]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 4 => 232
  | 5 => 861
  | 6 => 448
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x49eb2e7747df0e984756e8374700b1ba469b1cc445c12d5f45b3f86b44e20bc844aab2f043c94ff243b6646643b431a0439f6c9c42ef50393cc85aa83cb6d9ae3b9813073b4445673abc1b2a39c973d03906686d36931f8531a8eb632f9d0f432af1a4d62698c9e4264322d42432f7bd23065d0b217f3ab82116f679205cb0491f0e37611e468cbf1e2e505b1e06c67e19347eb6187722a31572021b1509deeb134015c1124c612111895608103f29530fc43a420f6f91cb0ec4f0fa0e407f340cd1d2de0c5782d30bb1f1ba0baf4f1b0936035a08787ffa081c058d07add01f0744335b05e557ff04a7da9a0490a14e03e4cf81028619d701c30ebe0157fe60
  | 4, 1 => 0x8ea44d0e8c7a8a6b8c6c20938af716cf8ac4a4db879056498673fef184523e2e82e213a582dfe0df82663b0b8246ebae7fb6a7b07d69ab407bf716f97bd0b1567aef1990791c9c7b78cf786a77a33dbc76adb7a773ffceb972af63137212212970ca83cd6fc524b96e5290726d22e8ae6a32c6fb6a12656469eca0e969ea6e23680b02a76795080e6787608366c8d2a5640257ec635ce99462320c4a61e2da9a617329c0605b1526604d055a5fae83df5f82cb025effdb915da61f285d07181e5c1b33905b1101dc5b09c74858bb58d5577007025742b1a95523181c53fcc46d526bc500526b4ec65268ac27523168e1516e076b4d5253444d4e953f4b833212
  | 4, 2 => 0xcd2d5bfdccfa0c78cb97cfd2cb7ea81ecb056564cb02a9f4c9ec3392c8e0e931c8bf4e86c8a1afe3c89f7d1dc84327dbc7bfec9cc6e311a0c5750a71c32380e9c3190c9dc1b01efdbf88d576bf36f538beb598ebbd6714b3bccb776ebbd76b17bba9b82ebaf82279badaf463ba9ea154ba303497b9666253b8a9be06b87ce091b5748616b56770a3b50bed7eb352c553b1944da3ad9e8daaac5d1cf2aaee8a5faacaef53a9a38fa5a9906e15a95e763aa724064ca721d386a7147232a6c0b74da5024589a49439f9a3ba615ba0772d9b9ca71e549be5f5559b46e2cf9a32fcb697f45ee9979b1644970e310e968a3cbb9469c92792f0fab791fcbc498ff00b72
  | 4, 3 => 0xfd7e4900fc51cf55fbc7d744fb92fdb6f977cda6f967e789f6041016f0265ebcefd9c279efce1ebcec64be83eb9802eae979aae1e8f32f36e8f0fc70e8e3b237e8320637e7964246e78d6d35e5898a45e43b423fe4390f79e42d32bde2538b79e11caf73e0b95c3de04a89c7dfa2dcdade143eb9dd53f4ecd9df22abd8a7307bd84b422bd3cbe533d1998f8fd106108bd0d68476d025fcf4cda068e1cd9e361b
  | 5, 0 => 0x126095711210bf4411ba88c711951cb111904abf117fa3d5113c6f3e111c310c107b046c10781b7c1070e0e8106dcf7810623ff70f17ffe40f066df00ef75dc40e910dd50e703b730e4961a70e2272750dde06f80d8767bb0d4243070d397a5d0ce714fe0cd720a20c18cef30aa9338a0a97b53a0a233a6909f26c9d098b3ff0083efaa00828355e08022d1007ff8c3a07d2dea00783e91f066213db0651ea14062bbea305f68a8805f0759505c913300575f23704d4737d04a7da9a04834add045f2a9003e4cf8103c03f7a037d894602e4069402b5aedf02794a4301e81d1501cbdcec01c93a4d01bb2a8101b9289101b1090d012ae32a00988da000037caf
  | 5, 1 => 0x24f3c32c24da804724d84d8123b9aa1223752fe2233f3a9822f8e06122b8bf84228a024e227228a42229de0f221290ae216b000f212ffa8e20e6e7142023dbfb20098efc1fdcef291f94676c1f797f041ecff32c1e9ff53d1e00fb631dd343ee1d2639a31cf8d6ef1ceb3fee1c2fec451bfb21891bf8eec31bd02c961a5d984f1a3a08f21a1dfed91a18cacd1985909019672b1d18a8bded18a0e26d18086c4c17f23f0017b655ee179925ea176294b516e6f19a16b6ec3d1622c43816102f2d15c22ec615b41efa157cfb5d157252041561d68415114b1914ceaaaf14cda21d14b24b82148688ef142c87fd1404bb7013d7e10b13b4ace2130d38c81298e5a5
  | 5, 2 => 0x36152b5635f67f4f35dc274b354bb4d8351dc15034ec9e0834cc3c7134a9574834a677f633f4e57033bd75e8339d4547329c41d1327f06ce324edf1b32187f6c31cca9f431c95a6231bf9ad531a0e2fe315e3099314ddef6300ad86e2fbb21332eb85ff82e83b61b2e36920a2e345f442e2480bb2e1b71dc2e16c0a12def36912d59d0e02cf08da32cebe3572ccd53c72ca14c712c23c3b82c14d1472b7272bc2b3f0d572b178ed22b14ec332b06dc672a685aec2a3ca20f2a1beedf29b9b29e28e5b93a2856b96c2851e8f427f10b6c27d7c76c27cbf79727793ac9276d3ad12755477b26d50a9d2640087c262eed1925cad8e92583e21c255adc7524f7bb4a
  | 5, 3 => 0x4a707ebd49d0e2c749a6e91149310f4348b25dcc489c8e6a4880832c4848cd314837852f482203a64802599047d9835147c0968d476cd554473ad308472b3b794719ce5f470ef8f446c2f73a46af985e45c12d5f455725124511fc2244f4c26f444fa683444b92d344406da4440aa56a43894f7741d33a3341b1e79641951b124105dd5c40e74bdf40e4d7d03f70beee3f6e8c283f6de0e93f50ed853ed3d5ed3eb9a5c63dd6c8953d693a203d6713523d64e4133d58fba73d2b0f413cf76fe93cd1cc4f3ccbf8363bdb18913bd8e5cb3b998eaa3b8c9aa93b845ada3b36806939b957ce3942597139093b6b3864d23737e0ff3437dcbfbb37233e3a36381318
  | 5, 4 => 0x60681beb603208f35fa26cd85eb3ccf55df997295d5b533a5d3a2cd05d12e8915cab52455c2b48135c1c76c65be7f3b75b4bc1515aea7fe15aa9e27f5a5310a25a38622259857ed8596cacad595b8f7f59568a545953b3ff59217afb58f819c75815664757346178571dee3f56f4c69e56d595ca5583d5cc55446f7e54df598f54c37c5b548d85c3545de8d75456f3c75364a29c532cdb6352c5a8c2528b202d524a2d56514d0ef5513642ae512dd5fe510f466e50683d5d5007a29d4fd1da444efb8ecc4e968eae4d9beab24d553e544d3d1eea4d2012184d022fe44d00c2bb4cfad8264c93db9b4c44caa54bbee31c4baf2d784b2642954aa3a3bd4a70dfc0
  | 5, 5 => 0x72cb50fe72aa8ea87232910e71dddd5971d0ebde71ce493f717a8e5a70cc923d7088518670420e037005baf47003882e6fc524b96f3687ad6ecd7bf36eca3d306e83df5d6e5dae086e5290726e31569b6de3fa316d5f90896d5180bd6d1ae5d06c0e5ac06b93dd536b6d2e206b3104a86ace8a4369d63d0c69a3de726917d41668d84e0868cfb52868b992cf68afd34268157d3f66d13a1266a9a9316657cf196600b9dc65bfd4386556dc7d6556586865354bb86526ca7764ecd3c364b7d75f63b233fb6305a74a630509b462c5624062ae35f66254ed516249735262026a24620039d9614413c8613e3fed6125490b6112ac83611079bd60d5fbae606f122e
  | 5, 6 => 0x87117d99869142248673fef1866f397486638f3b864e39a9863e8df18609b886860715e785f9061b85d3f3cd858032948558786184ea0ba4839af2e88363951382a74165829fc5f6829f65e5829afc9c8261261881b8aeee80fee97280bd029d802147b07f5ae5a77f1d07dc7f169c8c7f0950ca7ef5e5897e6759967e2b0b757daa417b7c09e8487b57183c7ae8697d7aa93d247a940d237a7b205f7a46a6707a276411793c9e8578eb17d278e8753378cf786a78a42ebf785864b777eb00a37716e0c7770db1d176d1424576be56b976bc23f376adb7a775a8616c75169325750af48174eb6ee6745954d174184d47741428677398834c72fa960072d199f0
  | 5, 7 => 0x97baa51997139868970e20b19683c913962b473a962075dd95bf3c7195bd750395bc810195b1a36795254fac950e84e494a60a9f9494d1ac937b58599379259393787a54935b86f0934d38a792fcfee892ecc42192de6f5892cee96f9255111d919ce8ad91849fe690b9b47f9070b0a2902ee17e8fbe66258f9dc4538f1df8f58ee70f248e6c59458e6304858e273e0b8dd2e3aa8dc23ded8db25bcb8db2054b8d8631e28d7e56628d0d9a748d0aa9208cee669b8cbb23138c69f60a8c4008aa8c291bf88c1114268c0431338ad430168a791d118a42ac838a1ab9c689b5e12f8909fbf288ff49d688fb9ec388e8f749883b9cb887ff7edb87de0d0b876958ab
  | 5, 8 => 0xaa4b6cf0a9d16a99a8f5fdf6a8f08073a8ce15c6a8a81ed1a8994e5ea80dcbf9a787b90aa76f3c07a724064ca721d386a71dad94a71b7acea6f5f361a562a871a540dc19a535385ca49f91a7a3610788a2b30b6ba2947bdba1f1117fa1e1c372a1cbd823a1a78d4aa164cc12a050f84aa026ed83a01cbcfaa01a1a5ba00c0a8f9fc886759e7b792b9e4acbd79d991fd79d86193c9d3462e59cfd5be69cf4933c9cf486d59cf260769ce929d89ccdc9b19c53669c9be4ca569bd701849bbfe7989b905b839b12a2229af0a3e59ad007119a6e621e99a5797d99970b1d99944c5d997696ea98985bec98823993987a5e0a985a3fee980acfef97e7330a97be21ea
  | 5, 9 => 0xbea9c8f6be433de0be350009bdf73368bddf999abd471705bd45822dbd14e9bfbcc42c3abc706b01bc6d47d4bae035c9bab3ddb6baa3090dba9ea154ba65a208b9f7baeeb9dfadc1b9cfb1bcb976ac6ab88e7d9fb759fc01b71e9590b6da1d6bb6bce268b6540cbdb5ea05f8b5e7d332b59c0c33b5748616b48a3f21b448b408b43381eeb3ad0643b2fa5377b2ebdd44b2e562a0b26930b2b25e0b83b2501953b24750a9b2043094b1d1265eb1b8e8f5b1b2ae18b099661ab0476fefb01a4755b00030ecafefd75eafb5a60faf019ff7aef5194cae94dfbcad3c570aad0d6286ace1ede3ac1fffb2ac1077e1abecc795abe02783ab1672f0ab0460d4aa5cb3e7
  | 5, 10 => 0xcfe563becfaf10a7cf61b1a7cf4a785bcef26c7bce9ea68ece5bb87ccdde3c43cdbd7ab2cda1382dcda068e1cd943b3ecd48c652cc11d56dcbd7156ccb6918becb67a69bcb3cc365cb02a9f4cadbdbb0cac6bd5eca68b2c1ca14d81eca04b6adc9f661f8c94fd7bcc8a72f61c88586a7c84d10e4c8339ab7c80db6dbc7eddfbdc7a31cb7c74f5b7ec73099e4c6330426c5df3041c5ceb85ec5a642f3c56a1bd2c492eaf1c46aab2ec45c95b9c42c0a9ac3abbc83c36312c6c26bec06c1c6abdbc16cde61c1190b5ac11668bbc10858efc0ec30c6c0bde723c075afcbc018f42bc00db739bfcd47a0bfa8b71bbf88d576bf75ace5bf4752b5bf153c0dbec472a5
  | 5, 11 => 0xe3cd3122e2f1a88fe27fe795e27191d9e09bde8be04aa215e02bd928dffddc00dfc3b5f8dfb4f3aadf554226df179724de77c993de757f0eddfa8a64ddaf1bacdd996b19dd918f99dd06382edc432d15dc311486dc0cefd6dbffe384dbc7e1f0dbb596a2dbb2f321db8bb68adb137164daea8121da2bf89fda29c5d9da2968d8da0c2736d99a115dd91d3529d8c2ba5cd86d76abd80a37dcd7a932b2d78ba9ebd75a1b79d6e65458d6ddadced67e1019d60b7d9ed5b1f887d547a33ed530cd1bd4c4cac4d44c2001d3efda67d3ada65fd3a1ab94d34a8e6bd3325707d267a72cd2377178d1fe0a68d1d3ad1dd1b39290d14b7666d0ed21dfd06cbe76d05819b9
  | 5, 12 => 0xf536819af52675d8f49abda9f491f4fff438599cf4275665f3fe8707f3d3597ef3ad2509f3746347f22f7448f21e370cf1e9703ff1cc353cf152a0f1f0ff2ca7f0fcf9e1f0cd18e7f0ab5f07f03c218ef02334caeffdea40efd9c279ef8549cbef7eb60cef5806dcee513f88ee4f0cc2edef289cedc03418eda1a488ed901689ed5d92dfed4f052aec3911c5ebd0cd86eb39a5a2eb34814ceb18ba1ceaa59e17ea31aa91e9df755be9c80e6ee959691fe92639b5e8c09d8be8418b92e7f78fa9e7edc4f0e7d07f26e7ce4c60e7bec0efe741b66ee7100503e7033ddae6e04a8fe6e00fcbe6089e82e6066bbce5569bbee53ba0aae4a80ae3e3ee55c3e3e6ddbf
  | 5, 13 => 0xffe1bfb8ffc5f228ff34a6effebb0f57fe935524fe56065bfd233c93fd232329fd04ad03fcd3ed26fcb99204fc5da3f2fbc740d9fb2846fffb261439fb191737fae869e3fa5da689fa492568fa297dfcf9915147f96939e6f9620031f90c5900f906863cf85669d9f7ac6f8df7a4940df6da1489
  | 6, 0 => 0x28d6cd9d27dd5e9b2764099426448e612633abdd24f7bb4a24da80472470867523c4c7a823b9aa122398703b226651e7209953102078518b1f7c0f2b1f475cd01f0af8121e20ac6f1dec13431dd343ee1b59f4e91b5608241a3d9d9119b565d91943b97d18c456a217f6f5f717b655ee177835fd176753791678ba2915d62bce1543760313804650133c174a133a5a3912f1c33112c26cda12a146701131d25410c692c6107b046c106662df0fda308c0fcbd32f0f9f7bc20f0569e00d603d620d3c54130bd1c6850b5e997d0b281df30b1203990a421ed20a2a95fb09f49f63083efdbb0838bf6e0812d2b4064671b605ae739b0247aafc01faf53b0095fe58
  | 6, 1 => 0x4a7d49104a759e844a70dfc04a5d770a4a14bcb44968b5bc49310f434853ddc147fdffd5473ad30845631431445e367d4453100343f6759243ca1e2543894f7742a4d7b04255803b41c788de41add2ab41782dc641682c4a41453e964136c7c441198cc140d4c2e93f3ca5fc3f2ed2b23f087e6b3ea55e613d28e4263bdb18913bd653143bb55b303b4d48c63b0dd7453a05754b3917851538eb2da8389af75a376d759b36c831cd364db46035c232b43484217c345db57f33f56268339225153369aa4f31c95a623163803e2e6c0b082e36920a2e345f442deafb612d4f1bbe2c246c532c14d1472bcc83902b64b4e42b28e93b29fd525229e206dc29186e54
  | 6, 2 => 0x71dddd5971d784a1709df2ce7005baf46f04b53c6db4f8616d738d916d4e52e86cd73de56c23fc086b6d2e206af18b0569f158c16936b51668fa4e3568e5567068cf341767f6157267ee39f267ae6a496787a0be6526ca776505540265007d2a6304fc6861920126607d8c905e5d17965e0f38715dce554d5d17c2825d0ee82a5cb7dc245c0cc67b5c0800fe5afa38845a72549f5a55580959fb86ad58e11518586bdc58582b078f581a250b57a83da8558e07235520dbb953ac821552d2492152c5a8c2512dd5fe51291081510f466e4eddb08a4e683ff44e0866dc4d54d3a94d2dc2674ce1e6e64cdf4d914c93db9b4c8498174bb708f84baf2d784a868108
  | 6, 3 => 0x9373b4d791ff3365915cd87790cb0ee88f4fdf338f166cc68d99ad0a8cc61c418c8082e88c55a9f28c44c76e8c26b56e8c218fa68ac78e468a42ac838a2be4648a016f898973a6038730977f87271ee186b9d3308634cdb6862d5f67861b12ef85d4c82285d3f3cd858032948558786184de9fd183a96fbb83862630830851cd8176b9758165d6f180d0325e80af3a7a80a3dd05802e5d237f6bd04d7deca0477dd10da07db42a847d2307bf7d1800dc7c97b3847bfba4d77b62296b7b5fe0e67b57183c7b35d1fe7aa9ae6b7a74a3777a39868478cf786a7881bafb77c6a69976a859d576534a66761d2a1975d049fd74685c7d742b8c457414286773aa5780
  | 6, 4 => 0xb849ed96b81aee53b6cffbabb548d958b4e09519b413402cb29a675cb28a5633b26930b2b2043094b199e6d8b0c2758fafb786ceae1cb33dadf05bd0ad39bea2ad0c9604ace0a7a0ac41e629ac1fffb2ac1b3a35aa6ecab7a9ad1fc7a962e3a7a540dc19a4e5cfaca4310341a3a24136a2f73029a2130047a1bc92ada16944b8a02e17639f91547c9ec082bf9e8d53559e7b792b9e144f3c9d54de909cef1a329c421e9a9c0957f79c0899409b89bde99b776ebf9aa2ba4a99ffdb2c99f2e1fe99ac4388988dc7ea985b0f3a985a3fee9850b4ea984e124b98029d5f9622efcb95bc81019564aadd950e84e494be8dba944c8af89409aec993dd575c93787a54
  | 6, 5 => 0xddd7c22addb90294dc5800a5dc4a21ccdbd60819db1c1704daa5b390da3f6721da2bf89fda29c5d9d9d1d6f1d98acbffd92b8a6bd90338b4d86d9421d7c1ea25d6aa553ed6177c6fd5cacec8d2f8d1add25ff08fd1229a47d0e595b0d0d7ae80d0c273b1d0aa4ca2cff6be27cf61b1a7cf19019dceecaa30cea83d2cce9ea68ece85b9caccad6bd0cb5264adcac8f024ca5f3207c872f5e8c7a31cb7c6adc8bbc6834aacc68117e6c6330426c62e3ea9c5cda1a8c492eaf1c3c15dcbc3b07b47c2a3927fc17fe893c018f42bbef25990bef230a9be66fc16bda61440bd4a6355bcda4e93bcc42c3abc860c49ba626884b9cd01b3b90b1695b89ae6efb88e7d9f
  | 6, 6 => 0xffa517e6ff679edaff632e55feb5ff2afdfd34e7fddc0404fd6d7d12fd38dddbfd04ad03fc7971e2fc761294fb2846fffafa2682fa9491ecfa5da689f89ee378f67be79df66b0519f65de482f64e657ff5fbaaeaf4d5c5ecf4275665f34d38eef33de235f2c01547f2919e79f1e2ab49f124f1daf115197feff19a92ef945754ef7eb60ceedaa07ced559ffbed2bffb1ebe9d19bead57825ea4e3e79ea1070e8e95bff10e7b2adfce72a8d09e718df22e707fc9ee6b4f896e6089e82e5223ad3e3fe4f6be3e22931e36f554fe3289260e276f2b0e1607d66e12916b5e11833dfe0d1f76be04aa215e02c2911e01bad91df8881bcdf87792adf503134dec720ce
  | 7, 0 => 0xfd6d7d12f438b0ceef945754e8572463d98acbffd1229a47c872f5e8b88e7d9fb0c2758fa92b7524a4e5cfaca21300479e7b792b9c08994085d3f3cd8159b5297d2307bf616ad6cd5f32b75e4e683ff44a8681084a759e8443894f773ee011902e36920a20b8053b1a3d9d911a38d8140c99170a02274ca801faf53b
  | 8, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888888888888888941414141414141408888888aaaaaaaa8000555555555555aaaa0000000000015541554155415542a802a802a802a804444444444004400
  | 0, 1 => 0xaa00aa00000000011111111111011102aaa80002aaa800055505550000000008888888880808081111111100000000002a802a800000005050505055555555
  | 0, 2 => 0xa0a0a0a0a0a0a0b55540001540000028282828280028005544554455005500aaa0a0a0aaa0a0a155515550000000022002200220022005550555050505050
  | 0, 3 => 0xaa00aa00aa0aaa0a141414141414000002a802a802a802ad550555044404440aaaa00000000aaab1111111111100002aaaa222000000004444000044440000
  | 0, 4 => 0xaaaa0000aaab4141414151515152aaaaa802a802a805500000000000000aaaa000088880001540154015555555402a802a802a80005050505040404040
  | 0, 5 => 0x222222222222222355540001100000008888888800000000055005555555555aa00aa00880088014141414000000002a802a80280028004444444455555555
  | 0, 6 => 0xa8a0a8a0a8a0a8a110011000000000002828282800000000005000500000000aaa00000aaa000011111111155551112aa82aa82a802a805500550055000000
  | 0, 7 => 0xaaa0a0a00000000000140015555555568282828282800005454505050505050a0a08080a0a0808154015401540155568282020000000005500550000550055
  | 0, 8 => 0xaa008800880088004445111044451112aa82aa82aaaaaaac444111144441111aaaaaaaa00000001100155551001555488888888888aaaad500440055000000
  | 0, 9 => 0xaa88aa88aa88aa8910011001555555568282828282aa82ad45054505050505000a000a000a000a14141414141415556208a208a208a2088000555555550000
  | 0, 10 => 0x2222aaaaaaab5555100000000000888aaaa8888aaaad5550005000000008880888088808881540001555400015488888888a8a8a8ad544554400000000
  | 0, 11 => 0xa0a08080a0a000015151414151514142aaaaa80000000001111111144444444aa008800aa0088015540000000000002a8000002a8000000505050505000500
  | 0, 12 => 0x88880000000000015555100110011002a82aa82aa802a801111111111551155888888008888880154011000000000022222222220000000050005000000000
  | 0, 13 => 0xaaaa2222aaab55540001555555562222222222222005500550055445544000a000a000a000b11111111551155128282020202020200055005500500050
  | 0, 14 => 0xa0a0a0a0a2a2a2a311115555111155540002222000022225555444455554444a8a8a8a0a8a8a8a15541414141414142222222208888888c444444444444040
  | 0, 15 => 0xaaaa888888888889554000014140000000000002aaaaaaad555440055554400aaaaaaaaaaa0aaa15555555510011002aaaa2222aaa80005555555550505050
  | 1, 0 => 0xaaaa0000aaaa22235555555400015402a2a2a2a2a2a2a2a4444404044444040aaaaaaaa222222234541454145414540000000002828282d555555555005500
  | 1, 1 => 0xaaaaaaaaaaaa00011111111000011112a88aa88aa88aa88d555555544444444aaaaaa00aaaaaa0155540001414000000002aaa800000005555000011110000
  | 1, 2 => 0xa8a8a8a8a0a0a0a15555555400015554000000000002aaad500550055555500aa00aa22aa00aa235554000151500002aaaa8282aaaa8285454000054540000
  | 1, 3 => 0xa0a0a0a00000a0a15555515000000002aaa80002aaa8282d550505055000000aaa0aaa0aaa000004444444440404042aaaaaaaaa8000000000005500000055
  | 1, 4 => 0xaa00aa008800880000000001540154080828280808282d555000555550005a2a20000a2a200015401555554015556aaa2aaa2aaa2aaa0000555500005050
  | 1, 5 => 0xaaa08880aaa08880001555540015555400000002aaa800050505050555550500a0a0a0a0808080955555554000044440000888800008888000555505055555
  | 1, 6 => 0xaaa80000aaa80001554000015400000000000002aaaa2225555555055555550aaa8aaa0aaa8aaa000015554000111100000000222222220000000011111111
  | 1, 7 => 0x20a020a020a020a0001540000015402aaa80002aa800001100110011001100aaaaaaaaaaaaaa015151515000000002aaa80002aa200005050555050505550
  | 1, 8 => 0xa8a0a8a0000000000001554000015542a802a8008800880000500050505050500220022002200235551414155514142a2a2828222200000000555500005500
  | 1, 9 => 0xaa00aa00aa22aa2200004554000045548888888888880005555440055550000a0a0a0a0202020214141414155415542aaa80002aaaa2225555555544440000
  | 1, 10 => 0xaaaa0000aaaa00aa01540000015400000002aaa802aaaaac444444445454545888888888888aaab5555414141414142aaa8888aaaa88889111000011110000
  | 1, 11 => 0xaa008800aa00880000000045544556a282a28220022000005000500550055a8a8a0a0000000000000000154015402aaaa828000000005500550000005500
  | 1, 12 => 0xa0a0a2a2a0a0a2a355555510000000022222aa222222aa20044004400440044000a0a0a000a0a0b55555555555541428282828200020001111111111001100
  | 1, 13 => 0xaaaaaaaaaa88aa8955555401555400028282aaaa8282aaad544554444444444aaaaaaaaa8a8a8a955540001555554002828202028282024444444444554455
  | 1, 14 => 0x2020202020202035555555555551112aa200002aa200000000050500000505aa888888aa8888895511540155115402aaaaa2a2aaaaa2a5151515151515151
  | 1, 15 => 0x5555554455555544
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x302011a4190118174160f060a40d0f150a40314061140313010a40d120611403100f0a40302010e40d0c010b403010807403060a094030106054010807044010605044030201004
  | 4, 0, 1 => 0x301260742524060a423220607403060b1d40306072140d0f200a4031f060740301071e4010a170440308071d40306051d40d1c010a41b01060740302070940d0c0a11401060b044
  | 4, 0, 2 => 0x301080a40d0c0f0a40310010a40330061a40322062f42301060042302010a42e01060040d22062d403060a2c40301082840d2b2a0a4030a171d4030f2a0a40329060a4220628274
  | 4, 0, 3 => 0xd120211403020a36403012f3540301073440d0f2a004030f060a40302010540c33010a42306070940d22063240322071740d22281740f060a0440d310f0a40d2b200a4190f06184
  | 4, 0, 4 => 0x3010017403020a1140d010a3e403013d0a403013c0a419013b184033a06074190139184012a0a044160f060040d0f150040302010b40d062d0940d38060740301370a419012a184
  | 4, 0, 5 => 0x430d0649403011a1740106074840347060a4430106464034501074032a0a1d44301064444302074240301150a403013b0a403010641403062f0940340060a40d3f010a40301390a4
  | 4, 0, 6 => 0x2301060540f2a0a2740301060a40d4f064e401060a04403014d07403014c0a403010a4b403014a0741901061840d0c010a40301200a4030717094032b060a40322080740d2208284
  | 4, 0, 7 => 0xd1201534030f0600423010a1740d0f2a05443520607403020f0a403060a1d4060a1d04403222a0740d222a284030f07354030106514030a1d4b41906181d40d0c0a1d40d502a114
  | 4, 0, 8 => 0x220607044195b061845a01060a40301051740d0c220740d0c590a403012a004030107584030f061a40331010a40106185740301082f45601060a4190106554540106074030c010a4
  | 4, 0, 9 => 0x3010735403015e0a40d0c01004010735044190201184035b060a419015e18403013d1a45d59060a40d02074e40d01065c4032a070940322060740d220628403011500403012a1a4
  | 4, 0, 10 => 0x307351d4035006114030106004190106634196206184010600044230f060a40301066140307096040d0c010e40c5a010a40302010a403015f0a40302240a40329060b402010a044
  | 4, 0, 11 => 0x306001d46601060a423012a0a40607090440365010740301061a403010664401061a0440322062840345220740d452228403020a1d40362060a40307094b40301060e40d0c07094
  | 4, 0, 12 => 0x232b060a40d2a0a2c403010a6b403012a0540322060a4030f060b40d22066a403061a1d40301690a4540201074030f08074030607684030f060541901066740306070940d0628094
  | 4, 0, 13 => 0x2301060a401060a6f403010a3546e22062840301066d40302220740d02222842e01060a40302590a40330060a40c010a274025a010a4036c060740d6c062842301200a4030f0a174
  | 4, 0, 14 => 0x23060a1d40372010a40d01067140d0c0a3645401076b40d0c01054031406364030106704
  | 5, 0, 0 => 0x78030f0607500030106054430d22062f543010600275430d01770754303013707543255906075430302012f5431606071d5430d15071d5430d3b071d54303010a175430106767554374015e18503012a070a5430d0173075
  | 5, 0, 1 => 0x740301060a5437e0f060750d02071d7d5430d0f2f17543012a07045437c010717543740201185430d01080a57b030201075430d012f6b5780301060b57a0d0107175430d10010a54379010618500030108074430d30061a5
  | 5, 0, 2 => 0x430d20071d5430d22071750301060a2754303013d075430d02592f5012a07277d5430d30062f50d01082f7d50d01066a7d54303013c0750d2301060a56e06071d7d5800f060727543330107535430d012a2857f0301060a5
  | 5, 0, 3 => 0x430d0185845430d012f355430d01073454306070927579030106075830d01062d5430d01822f50301060a7d5430d0f060a543030207115430d01073e5430d0201055000301060b403010607815800d0f060054301061a275
  | 5, 0, 4 => 0x430301150754303013b07543130107275030108060750003010a17486010607275031401060750301060709543100f07275430d07116b5190d0f0607543740106635436e01080750d120106075430d3f01075430d020a365
  | 5, 0, 5 => 0x438a01060b5430d028d2f5433301060a58c0d0f060a5438b59060a5438a0f06075430f0607895430d01370a5430d30071754301062f27543032a071d50d0f062f7d57c0106077d543880106075430d0f5e07543870106075
  | 5, 0, 6 => 0xd01076b7d5430d3a06075830301062f543032b06075430d01068e56e0106287d5436e0f060750d2206077d5430d5b2a075800301060a5430d02010b543034706075030201077d50d0201287d5190106071850d0c01070a5
  | 5, 0, 7 => 0x43740106675030106070a50d0106280a5430d0c01075430d013d0a5800d0f062f5190d012a0750106070a045430301200750306071d095430d013c0a50d0f07177d5439101900758f0330060750d0301080750d030106055
  | 5, 0, 8 => 0x430d5b3b075430d94060758c0d012a0a50d0259077d580030201075430d9306075430301074b543012a078950d3006077d5430d0100175437f01066750d012a2f7d5430d020a1154392010607543062f1d27543023301075
  | 5, 0, 9 => 0x430d100f2f5780d0c01075430d2a0a1d5436e012a0750d0301060b50d0107357d543010607045190d01390754301062d275431601060a5430d01150a5430d013b0a5430d0106415430d062f09503010607955430d40060a5
  | 5, 0, 10 => 0x43590607985010607277d5030197060750d03010a175430d0c071d50d02010a7d54307171d275960d01060a5190d013b075430f2a0727543030106075430d0106285430d13012f543290607275430d4501075800d0f07175
  | 5, 0, 11 => 0x434f06112754316020107599030106075780106070454303071d4b5430d0717095430d2b060a5034f01060a5430d22080756e01060a7d50d0106052d54306072c275430233071d50306070a1d5430d011a17543030f060a5
  | 5, 0, 12 => 0x439d0106075430d010a4b5430306071d5430d06281d5430d9c010758f0301061a5430d014a075437e01060754306071d045430d9b01075430d31071d5430d01069a596010607895430d01200a5432301062f50d0106007d5
  | 5, 0, 13 => 0x430d0f076b58c0d01200a54303012a0a5032206077d50d2206287d506071d277d50d4522077d56e0201077d5430d014d0758c0d2b060a5430d014c0a543010607a0543019f072758b0301060a59e0d01060754303020f075
  | 5, 0, 14 => 0x43a401060750d010f2a0a5430d29062f5437c012a07500030f060a443030c01075780306071d57a0d012a0750d0607097d58f0301062f54301a3062f5430d02a2075430d01060a5432301071750d01061a7d5430da102115
  | 5, 0, 15 => 0x430d0a1d4b543560106075430d0607a75430d015e075430d2f171d543010807275790301060a50d0f08077d50d1301077d50d0f0607a65430d0107a5543010605275431001072750d100f077d5190d0106075430d0f2a2f5
  | 5, 1, 0 => 0x8f030107175430d012d175430d222a075aa0d01060750301060a365430d0f0735543033101075430d010651543010618a958c0d01060a5430d062f2c5031401060a54301060789543010607a85433301076b50d01062f7d5
  | 5, 1, 1 => 0xd22060a7d50003012a0a40d010807ad54301060b275010628277d50d220628075430f060727543023359075430d020f0a5430d0c59075230106077d5430d060a1d5436e0106075430d01ac075430d0107ab543030106285
  | 5, 1, 2 => 0x8c0d060a1d54302012f275430d4f11175438a06071d543010a172754306071d895435a0106075430d31590750d062f1d7d5430d0f06005430d302a075430d07172c5430d5e071d50d12020107543010607ae5190d06071d5
  | 5, 1, 3 => 0x430d10012f5435d59060750d0222077d5436e06071d50d01062d7d5250301060a50d01060ab05802301060754303012f175430daf0107543190106185430233010a5430d303d0750d6c06077d5430d0c010a543013707275
  | 5, 1, 4 => 0x8003010600543035b060754301060a0450d07171d7d5430d0f061a5430d31010a56e2206077d543010607b250d030f060a5430d01082f50d0f2a077d54374011817503010607b150d010628b150d2906077d50301060a115
  | 5, 1, 5 => 0x190301060750d4f06117d501060a277d5030197060a54302071127543010607425030201070a50d06072c7d5430d012a00543013d072750d010607b5543b4330107543790106675430301060a5430d0107585430db301075
  | 5, 1, 6 => 0xd010607575780301060a5000d0c010a48c0301060a5430201070454301150727543013b07275800d0f2a0750301062f7d503010607005430d0f062f5430d01051754303015e075800d01062d50301060a1854331b601075
  | 5, 1, 7 => 0x4303060a1d5436e010628543230f06075430d220607543160106005430d0115005430d012a1a50d03012a0a5740106187d5430c5a0107543030201075430d020128500190106184432a071d2754303022407543b70106075
  | 5, 1, 8 => 0x432b0607275030106071a50d0106327d5030107177d50d0128177d50001060a044430d013d1a5430d0285115433301062f54301b807275438b59062f5430d2a07095430d01076b5020107277d5430d01372f543133301075
  | 5, 1, 9 => 0x430302071d5190d5b060750d0108077d58c0d2206075bb0301060750d0106057d50d1001077d50d0fba06075430120072757803020107580160f06075800d0f15075000301060a443b90106075430d5b060a5800301062f5
  | 5, 1, 10 => 0x438a01060a5430d8d06bc54301060a8958003010717543660106075430d071d6b54323012a075430d02112f5430d015e0a58f030f060750d0c01060a54301074b275438b5907175430d0f062d5430d013d2f5190d01060a5
  | 5, 1, 11 => 0xd01060b7d5430d01066150003060a1d4910301060a5430d0709605430da10153543bd0106075431601062f5430d01152f5430d013b2f5430106072750d0f06077d5430d02010a5430d015f0a543330607115430d29060b5
  | 5, 1, 12 => 0x430d01c10750d010a177d5190d01061857a03010607543010607c05430d0106005430d0107bf5430f060a275190d020107543a20607be50d08071d7d543a40201075430d028d075436e01060a5430d2a2f1d50d50012a075
  | 5, 1, 13 => 0x6e01062f7d58b5906077d58c0d02010a58f03012a075430d07351d5430d012a2d54303016907583030106075438a0201075430201078950d0137077d543030f062f503010f060a543071d4b275430d50061150d02012f7d5
  | 5, 1, 14 => 0x4306071d275430d45220758c0d0106005430d020a1d50d01060a045436e0201075430d01202f58f03013d075430d07094b543740f0618543160107175430d0611c35430d01060e5430d2b062f5430dc201075330106077d5
  | 5, 1, 15 => 0x43030f0717543020107ae5220607277d543232b06075190d6206075430d2a072c5430d65010750d0126077d5430d01061a5430301076b5430d0f07c450d0301060a5430d010664543020f0727543032206075430d2206285
  | 5, 2, 0 => 0x430d0f060550106070489543025a010750d0207117d5430d2b071750d220f060756e0107177d5432301200755d0d01060a5430d4f2a11543012a0a2750d013d077d5430d06070954301068e275430d06001d5430d012f4b5
  | 5, 2, 1 => 0x190301060a5430d01062f5432e01060754303025907543010607c650301060789543033006075030108077d5430c01072750d0108287d5430dc5062f503010607a65430d0f08075230106070a54303012a2f5430d0607685
  | 5, 2, 2 => 0x43230106075430106076f543310107275430d061a1d50d03060a1d56e0301060750d2a071d7d5437c01060a543030107355430d59076b58c0d06070954374012a1857a0d01060a5160106077d50d0115077d50d013b077d5
  | 5, 2, 3 => 0xc90106077d50d2b06077d59601060a275c8030106075430d22060a50d01060a2d5438801062f5430d0f060b5430d01c70754301062827500032206074000d2206284030f06077d50d0f06287d5430302010a5430d2f1d4b5
  | 5, 2, 4 => 0xd01ca077d5030106070550d22062f7d50d0106074e5430d6c0607543a401076b5430d020f2f5430d0f0a1750d0120077d5430d062f1d54374013b1850d0f2a070a543030106005030185060a5430d010a6b5430d012a055
  | 5, 2, 5 => 0x430d01066d5430d022207580030f06075430d02590a5432306071d58f0301060754301a306075430d30060a50d01080a7d5430d01062d50d01074b7d543037201075430d01cb2f543b702010758f01060704543330f06075
  | 5, 2, 6 => 0x430306070957b0d0c01075430d0185535430d0f3d0750d0106077d5430301061a5430d010a355430233012f50301060a2f5436e220607503012a077d50d012a287d5430d0c012f5000301073540301060a04543012f17275
  | 5, 2, 7 => 0x430d0106cd5c80d01060a5438b592a0754301062f04543031301075430d31012f54302a2072754303100f0754301060a2750d0f060a7d5030106070b5430d010670543cc01060a5435b0607275000302010a40d2207177d5
  | 5, 2, 8 => 0x301070a17543160f06075430d0f15075430d0f3b0750d020c010a5430d140636519010607275430301062f58f0306071d56e0108077d5430d062d1d5000301060040d071d4b7d5430dcf0607543010607ce5030124060a5
  | 5, 2, 9 => 0x430201072750d020f077d5d20301060a50d06071d7d5437f01061858c01060a275430d1c01075430233071154374010618543d10106d057b030106075430d0c0711501062f277d50d03220607543015e072758003012a075
  | 5, 2, 10 => 0x430d0106d450d012a0a7d5000301061a4430d0106325430d012817543060a1d27543107e0f0750301060a6756e0f06077d5780301062f5430107170450d01060aad5800d0f060a5430d0107c4543bd0201075430d0106d35
  | 5, 2, 11 => 0x4316012a0750d0c01077d5430d0108075430d060a0950301ba06075430d0106055010717277d5430d0f200754303062f1d50301060a1d5000306070948003011507503500106075430d0201005430d3107115030201060a5
  | 5, 2, 12 => 0xd90d01060a50d9406077d5430d140611543252406075430301062d5430d5b062f5430d13010a5430d100f0a5437406181d5430d02010e543d806072750d03010735543d70106075023301077d5430d0207d6543010607d55
  | 5, 2, 13 => 0xd4501077d5430d2b2a075190d01062f56e012a077d5430307171d5010607047d58c0d0106055430d02011a50d3101077d543030f2a0750d0302010a5430329060756e010607ad5430d01db0754302071d2750d220607da5
  | 5, 2, 14 => 0x438a01062f54301062f895430d08071d5430d06051d5432301060a50d010607de5430306072c50d030106005430d01dd07543160115075800d0c01075430d015e2f5430d0107dc5030106077d50d0106287d5430d0207095
  | 5, 2, 15 => 0x190d0107175436e01062f5e20301060757a0106072750d2208077d5430d02012f5430d1f0607543913301075430d01071e57803290607543020107c657a0d01e107543034f06115430d0106e05430d5b07175430d0607df5
  | 5, 3, 0 => 0x7f0d01060a50306071d7d50d06281d7d5437401065550d0301061a5432302010750d012f177d57a0d01060050301060a05580030106075800d0106285430d0107e358c2301060a5430f062f275430d060721580010607045
  | 5, 3, 1 => 0xd5b06077d54301076b275430d0f2a0a5430d29060a5430d013c075430d01e707543220607275e60d0106075430106e52750d030607095430d01260758f0301060a58c0d010a175430d060b1d543010717895430d0207e45
  | 5, 3, 2 => 0x430d0108285433306071d5430d0c0f0754303010605543031001075430d0106e85002301060a48b1901060750d01060a7d5430f0717275032201060750d220106285430d022f1d5430d0a171d5436e0107175030159060a5
  | 5, 3, 3 => 0x430259072750d015e077d543300607275010807277d58f03020107543160106075438a2906075430d02012d5800306071d543012a2f275430d2b20075430d0107e954302330f075030f06070a5430d060a2c543030108075
  | 5, 3, 4 => 0x43030f06075430d0f062857a0d01062f57a2e01060750d0201077d5430c3301075430d3d071d50d222a077d54301073527543745b06185ea0106077d5430f0607045430d310f0758a0106077d5010607897d50d220607ad5
  | 5, 3, 5 => 0xd0f2a0a4430da106115741901061850f0607277d54302010a27543c901060750d060a1d7d543107e010756e0106077d5437c01062f5430301060b50d01ac077d5030106287d5
  | 6, 0, 0 => 0x430d4f0106186430d0f8506076430da101060760d020106077d6430d0607181d6430d024f01076430d2206077d6004303012a075430dec0f060760d0106077dda6438b0d01060a68f430d01061a6eb430d0106076800d0301060768c430d010607699430d0106076
  | 6, 0, 1 => 0x437401060727600430d071d4b5430d0159062f643790d01060a6438b0d02010764325030106076430d010607b0643030106070a6430d01060775600430d0f060a5430d160106076430d010607d0678430d06071d68c430d06071d68f430d01062f60d0106071d7d6
  | 6, 0, 2 => 0x430301060718643010607277d6430d015907176000d2206077d500430d020f07543d10d01062f600430d06071d58f430d01071766e0d0106077d6430d01ed06076430d01060a366004301062f275430d0f06072f6430d030f06076430d1401060a64303010607116
  | 6, 0, 3 => 0x4301060727be643910d06071d643ee0d0f06076430d012a072f6430d03012a076004302330107500030106070a5430d010607a96784303010607600430d0c010758c430301060760043010717275430d010607556430d010607986430d8d01062f600430d012a0a5
  | 6, 0, 4 => 0x430d0197060a600010607277d5430d0201070a680430d0106006004303010607500430d010628543740d01062f60d015906077d6430d020f060760043010607045430d010607b1600430d3101075430d01060a11680430106072760d0106077dad68f0d0106077d6
  | 6, 0, 5 => 0x439103010607643910d0185076430dec010607600430d012f175430d015e0718678430d01060a68c430d01060a643740d01071760078030106075430d01062f7d6430d0106070064302330106076430d0c0106076430d01060a186430d01062f27643190d0106076
  | 6, 0, 6 => 0x80430d01062f64303010f06076430d0106071a6434f010607276430d0107177d600430d5b0607578438a0106076430d0233010760d030106070a6430d019006076430d020107186ef430d01060764301067607276430d010717276430d012a071d600430306071d5
  | 6, 0, 7 => 0x430d01f0062f6430d030106076000d01062f7d5438b0106072768f430d0f06076430da2010607600430d015e075430d010607046740d0106077d600190d0106075bb430d0106076430d010607536438b74010607678430d02010768c430d020107600430d01060a5
  | 6, 0, 8 => 0x430f060727500430d060a1d543910d01060a600436e0106075435d0d010607600430d02010750d010607277d680430d0107176430da1020107643f10d0106076430d010607636008c0d01060a5430d8506071d600438a01060750043010607895430d0106072f6
  | 6, 0, 9 => 0x800d0106077d600430d02071d543910d020107643d20d010607643ee0d0106076430d4f01062f6430d015e060768f430d012a07683430d0106076430d06072f1d6430d0306071d6430d010f060a67a430d0106076000d0107177d5780d030106076430df20106076
  | 6, 0, 10 => 0x430106070a276430d8a0106076430d010607896430d0108077d6430d010607a6600430301060a5430d4f01071760d220106077d6438b0d01062f60043012a0727543030185060769643010607276430d0106072d6430d010607676430d01592a0768f430d013d076
  | 6, 0, 11 => 0x430d2206075430d0f06077d643740106071860043030201075430d0f0607276438b0d01071764301060711276436e0d0106076430d0206071d643030106072f600430d0f062f500437c01060754303010607046007a0d010607543740d0f06076430d4f0607116
  | 6, 0, 12 => 0xd0108077d58c43010607276430d010607056430d01850611600430d012a2f500000301060a4430df3010607643740d012a0764301060718276430d020c0107600430d0f07175430d0185060a60d4f0106077d6430301240607600430d01076b5c8430d0106076
  | 6, 0, 13 => 0x430d01060a2f6430d0301060a64303020106076430d020185076430d012a077d600430d01073554303010607676430d010607ad6430d012a0727680430d0f060768f430d01060768b0d0106077d643d203010607600430d0259075784301060727600430d3006075
  | 6, 0, 14 => 0x430106072775643d10d0106076437c0d0106076430d0106070b6430d01062fbc60d010628077d6430d020107536430d0106112f6430d010607f460043010607275000d0f06077d500430d02010a5430d0106076b6430d01850618643740d013b07643030106071d6
  | 6, 0, 15 => 0x43910106072764301ed060727600800d0f06075430d010711176430d0106182f67b430d0106076430d8d0106076430d02590607680430d012a076430d0201072f6430d030201076430d01070a1760d010806077d68f430d06071d600430d010600543d90d0106076
  | 6, 1, 0 => 0x430d01ba06076430df50106076430d01060a1d600430d0607095804316010607680430d0115076430d500106076430d0201060a600430d01061a5430d4f0f06076000d0301060a5430d01060a676000d012a077d578430d01062f68c430d01062f6004306071d275
  | 6, 1, 1 => 0xd010607117d643b40d01060768f430301060768c430d010717600430d01062f5438b0d0f06076437f0d0106076430d01060784600430d1301075430d010607c3643740d01060760d0106070a7d600430d100f0758c43230106076430d01071817643010f0607276
  | 6, 1, 2 => 0x430d130106076438b0d012a076430d100f0607600430d062f1d543910d01062f678430d290607643740d06071d60d010607187d60043230106075430d0106077d6430d4f012a076430d010607f764303015906076430d010607276430d01062fd06f6430d0106076
  | 6, 1, 3 => 0x430d0159060a6430185060727600430d07171d500430d0f2a07500430d29060758f430d01060a6430d010f062f6430d06071d7d6008f03010607500430d01062d5430d01060a05680430d0106076430d06071d276780d0106077d68c0d0106077d6e2430d0106076
  | 6, 1, 4 => 0x43a2010607276430d23010607600430301062f5437f0301060768f430d020107680430d06071d64374030106076430d010f0717600430d4f06115004301060a275430d0f06070a600430d06072c5808c0d0106076430d220106076430d01f006076000d0106077d5
  | 6, 1, 5 => 0x430d10010750d010f06077d6430d012a070a60043030107175430d0f0607186430d4f01060760043020107275430d0201076b643030106077d6430d0106287d6000d06071d7d5910d0106077d6430d0106760760043740106185430106072f2764303010607276
  | 6, 1, 6 => 0x74190d0106076430d4f06071d6430d010607d6643740d01060a68043030106076438b0d01060767b430d020107643740d5b06076430d0185062f678430d01060b6430d012a0711600430d010807578430d0f060768c430d0f060768f0d03010607600430d0106055
  | 6, 1, 7 => 0x43740d02010768c430d012a076430d0301062f643790d0106076430d01060a7d600430d01060b5430106071d276430d01062807600030106077d5000d0106287d5430d01060781600430d0f06075430d012a07186430d01060a27643020106072760d0106077db16
  | 6, 1, 8 => 0x43f80d0106076430d020107276430d06071dd66004333010607500438b590607543b40d0201076430106072789600430d013707543740d010618600430d02012f5430d01080607600430d010a175430d140106076430d010607096430d100106076438b0d06071d6
  | 6, 1, 9 => 0xd01060a7d500430d0207115430d010607e46430d06071d0968f430d30060760d018506077d683430d01062f643034f0106076436e0106077d680430d01060a643910d0f06076430d01072f176430d030107176430d0201077d6008003010607596430d0106076
  | 6, 1, 10 => 0xd0106072f7d60d030106077d68f430106072768c430d012007600430d2a071d5430d0106079560043160106075430d01062f1d68c430d2b06076438b03010607680430d0201076430d01370607643250d0106076430d0201062f6430d01062f2d6430d0106070a6
  | 6, 1, 11 => 0x430d020607116430d330106076430d4f01060a6438b0d5906076430d0107171d600430d2b06075430d010607186430d06070a1d6006e0106077d5430d019706076430d010f2a0760043030f06075430d06071de464301590607276000d0201077d58c0d0106070a6
  | 7, 0, 0 => 0x430d0159060768f430d0106076430d0106071d6430d02010607600430d0201075430d0106072f6430d03010607600430d01060a5430d0185060760043030106075430d010f0607600430d06071d543910d010607600430d010607578430d01060768c430d0106076
  | 7, 0, 1 => 0x430d010607186430d010607116430d0106070a600430d012a07500430d0f06075438b0d0106076430d4f0106076000d0106077d580430d010607600430d0107175430d0106077d6430d01060727600430d01062f543740d01060760043010607275
  | 8, 0, 0 => 0x430d0106075
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf058ba16ac0fa7f01ffffe000f1fbcf1930f0580
  | 0, 1 => 0xf1900f0588fe03ef1f80f0588f05800e6c0a16bf
  | 0, 2 => 0x5e953fe030a16a0f1db0f16bcf1f80f0100f1fac
  | 0, 3 => 0xf19335e9520e6cff1f88fe001f058afe580f000a
  | 0, 4 => 0x1fc1a16afff930f0000fe00af193f0e6cea1688
  | 0, 5 => 0xfa74fe0000fa400e6fff1900a1680f1920f05bf
  | 0, 6 => 0xf17acf01005e9400e040f003cf05bff1fb0f1930
  | 0, 7 => 0xf16800e07fa16acf16aca04acf1931a0480f190f
  | 0, 8 => 0xf01000e5b5f1fbff1a4afffc0f1fc10fa75f0130
  | 0, 9 => 0xf1dbbf013fa16aff17ac0068ca16adfe34401ffe
  | 0, 10 => 0x1a7ffe1000fff5fe040f0588f06f10fa77f1d80
  | 0, 11 => 0xa04acf16aeff9000fa4bf0130f0000f00305e950
  | 0, 12 => 0xf0000fe100ff9700fa7ff010af0100f058000680
  | 0, 13 => 0x1ff5fe03ff058af193b0e043f05bba04880e6cc
  | 0, 14 => 0xa16bcf1fcb00581fe5bff17aef16acf05b4f058a
  | 0, 15 => 0xfe58bf002c0003ffe13effffcfffc0fe5befffec
  | 1, 0 => 0xfe03efffc0f17aff048affff4a1ebc00013ffff0
  | 1, 1 => 0xffffef0581ffb74fffcbff93efe02c01fc0fe034
  | 1, 2 => 0xf17acfffc100001f193ef1b70fe02eff6bef002e
  | 1, 3 => 0xa1680ff780fe03ff16b0f1fbc0fa64ffff0006c1
  | 1, 4 => 0xe6cb0000f0e951fe07fae03cf1ff1f1fbf01fc0
  | 1, 5 => 0xf05bc0ffc30003ea16be5e943fffc001a4001fd3
  | 1, 6 => 0xf003ef00300003ffffbef1fbe01fc10000b00034
  | 1, 7 => 0xe85301900fe03c01830ffffef1780fe03aa1fac
  | 1, 8 => 0xf178001f80f19300e0530e244f16bef168a01fc0
  | 1, 9 => 0xf193401ec10fa74fe13ea16a4a16bcfe03ffffca
  | 1, 10 => 0xfe03f0e00e01fcff059bf058bff6acffa7e0e034
  | 1, 11 => 0xe48f0003ff17800e04ff168000030ff680f1900
  | 1, 12 => 0xa1eecffd80f1d8b0048b0e943ffffea16800fa70
  | 1, 13 => 0xffffbff93ea1fedf1d8bfffeffe03e5e113f058f
  | 1, 14 => 0xe850ffffff003a00941f05bbf193aff7bfafefc
  | 1, 15 => 0xffdbf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x325cba562ccda34001c1ffe3eede3cc9830325cb
  | 0, 1 => 0xc9830325cbffe3eede3c325cb325cb367cfa562c
  | 0, 2 => 0x5a9d3ffe3ea562cfbdfbede3cfffff00000ede3c
  | 0, 3 => 0xc98305a9d3367cfede3cffe3e325cbfffff3240a
  | 0, 4 => 0x1c1a562cffe3ec9830ffe3ec9830367cfa562c
  | 0, 5 => 0xcda34ffe3ecda34367cfc9830a562cc9830325cb
  | 0, 6 => 0xa562c000005a9d3121c3ede3c325cbede3cc9830
  | 0, 7 => 0xede3c121c3a562cb762ea562cc9830a562cc9830
  | 0, 8 => 0xc9830cdbf5ede3c3240afffff001c1cda34c9830
  | 0, 9 => 0xfbdfb00000a562ca562c2460ca562c04204001c1
  | 0, 10 => 0xffe3ecdbf5fffff20408c99f1cda34fbdfb
  | 0, 11 => 0xa562cb762effe3ecda34c9830ede3cc98305a9d3
  | 0, 12 => 0x3240affe3edb9f3cda343240ac9830325cb2460c
  | 0, 13 => 0x1c1ffe3e325cbc9830121c3325cba562c367cf
  | 0, 14 => 0xa562c325cb001c1fffffb762eede3c325cb325cb
  | 0, 15 => 0xfffffede3c00000ffe3effffffffffffffffffff
  | 1, 0 => 0xffe3efffffb77ef3240afffffede3c00000fffff
  | 1, 1 => 0xfffff325cbcda34fffffffe3effe3e001c1ffe3e
  | 1, 2 => 0xb77effffff00000c9830c9830ffe3effe3eb762e
  | 1, 3 => 0xa562cfffffffe3eede3cede3ccda34fffff001c1
  | 1, 4 => 0x367cf00000489d1fffffede3cc99f1fffff001c1
  | 1, 5 => 0xede3c121c300000a562c5a9d3fffff00000001c1
  | 1, 6 => 0xffe3eede3c00000ffe3effe3e001c10000000000
  | 1, 7 => 0x5a9d300000ffe3ec9830fffffb77efffe3ea562c
  | 1, 8 => 0xa562c00000c9830121c304204ffe3eb762e001c1
  | 1, 9 => 0xc9830001c1cda34ffe3ea562ca562cffe3efffff
  | 1, 10 => 0xffe3e3660e001c1325cb325cbffe3effe3ecda34
  | 1, 11 => 0x367cf00000a562c121c3b762e00000ffe3ec9830
  | 1, 12 => 0xa562cfffff325cb325cb121c3fffffa562ccda34
  | 1, 13 => 0xfffffffe3ea57edfbdfbfffffffe3e5a9d3325cb
  | 1, 14 => 0x48810ffffffbc3a001c1fbdfbfbc3afffffede3c
  | 1, 15 => 0xfffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 20 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 20 (i % 8)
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
  | 4 => 22
  | 5 => 240
  | 6 => 164
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffe1bfb8ec204d50db3788d2da3007e6d1d0306bacf49e119774874591a8fc4b848d0fc07985739372ca505f720dfcb162dd4999548d85c353884c1a2edbcdf12d3962b1267bf67624cd284a1561d68410623ff709a0c43e
  | 5, 0 => 0x3c8e613d3b24a77e3b0dd74539f4296037e33ffa376d759b36286a0b359d0d1e3381f4dd338071d932fafaa631ed9f05316304a630abf9e22fb4a1712eec8d332ecc07262d9720a62b64b4e42b41498528b28526287e406127bf37c4277516512763ace226307d9c262c4dee2446d08624461b9a226651e71fd04bf71f475cd01c82ae2d1b59f4e91b32c28e1a3d9d9119d4c67b1977ec9f1844633918044fc913804650132b82f412fb2357114826e110ac37220eab98c20df7c87f0ce80e5e0c99170a0bd6997d0b06c7b70ac27d8009f49f6308ef65ba0846ecde07cd8f6e05dbbfc9044b6ec0038ba2ac02134f5101fae8b000f1557d00ec874e004ab143
  | 5, 1 => 0x8279f918802e5d237fbaf07a7f28cd6e7ee383e57c4f0b447c2708247bfba4d77b5fe0e67a3986847896118c77ae751e76db3b9d76cd37d9761d2a1975f683a5723474fc721ffa406fe1c4fc6ef81a526ce913a66c14e0cb6bc6ad086bbb27fb6af18b056ace96a36ac8e4b76936b5166933d38f663afbab6616f5f16557fd2d62d15b9a619201265cd4db005c62d3585c0cc67b5be37f315bc6270e5b898b3c5a79a2105898d05a580b675455a1414a5520dbb953ce298453497b375172f3334e683ff44df9d3374d3314774d3000f34c27f7374c14fc034bb708f84b783e884abed99b4a5df82d443f4aa041682c4a3fab2cee3d24bb8f3cfb09243cb47f22
  | 5, 2 => 0xce85b9cacd4d7ac9caf51128cac8f024c938923dc8c66d5fc82e054ac7ea1b9dc42a0750c3989d2ec066ee06c021dc12c01107eebee69fb9be7fbce9bd2f09d0bcda4e93bb422154bb0d353cba626884ba459516b94b17b8b94478c8b6da245db6cffbabb5ae107cb548d958b4e09519b4a2ecf4b3ab4eccaf2db92caed0d5b3ae09e8d4acc0b3efac6df98dab05de00a9e6a521a9a85b4fa92b7524a29c4ecea0f978979fc0a0459f3174549c421e9a9b776ebf99d5860399cf636a9884efe896f2d205968e5c79958e5927944c8af8915cd87791596b68909ea2728d6c8c098b8c42128a0bb93d88894a5a87374a0b8689eef683706a158337553482c97665
  | 5, 3 => 0xff328e7bfea9777dfddc0404fc31916efc191eadfae52918faa26657fa927145f995a4fef6afbe03f6a6e839f5fbaaeaf424b3c6f416a3faf3223291f2c97a31f1bc4c91f135cd83f0d0b6beef86ff57ef1cfbb3eedaa07ceebcba66ec84f775e9b2a30de8ac3fb9e8572463e8496712e82d74dae4537499e3de8d89e386c55fe3289260e2a07c51e276f2b0e1306140e11833dfe01bad91dc2a4051dc13ce7bdbe31016dba8ad38db1c1704d98acbffd7a5a397d3ffd3b5d32c0161cf92e45d
  | 6, 0 => 0x4af572c74ad47ae3499d5af248e9f6c246c3f182464ecf0e45093d404236b40841ec718f4082b7d03ee011903af0c4b736fc7e4e3607d9b8344a9d853430462c3330c9513011d43a2e5c8bc22d8b32a72b3a08d429a42bec2957f7c726d2e27b244abdba23e0f2e022dd9ca421cc15b120b8053b205b18572051a90c1f7fc63a1e19899d1c40c5291abf16cd1a9e1ee91a38d81417ed39a716a637331539161d1355d8d112ad228512461eb011b6feb81102bcb90df60a700de22c090d746cc50d4f12330c99170a0b085aea0935432406c6225405dbbfc904ef2b3004e11b64040787cf02587f5e02274ca801dd3755018fa1c000ec874e005183e90043396a
  | 6, 1 => 0xca011d10c8b7cda3c79a7315c61350c2c355d57dc328de13c28d1a22c12a65c3bea2891abc7c23c6bb3a59e8ba459516b9f5ec8eb9d7929eb6cb362eb6ae9b28b65c94dfaf9bf0daaf93ea70adf8727fa92b7524a90a14a1a6ce19d9a5170262a48f84a6a403bdbda339ffb7a292d48a9f2d73bc9ec973069eb9aac2983a311f9560467f8f69c98f8efe3bb08be7ff488b32a04a8b03fdee8895658686e7a18384dfda79818518768159b5297b4d420b78007311725c78906b2720b166a0421165eb532362a5bcad62872e25616ad6cd604830345f32b75e5c9b55a65c4358d95aad7f8c547c4b6f54687809529124c9528e114550d64eda4e4b6a1e4bd84eaf
  | 6, 2 => 0xfd4f6edffc0dce55fbc51578f9219bcdf70f6671f6a6e839f649acbcf5f6e56df5584717f4d7710ff438b0cef424b3c6f416a3faf36c5c33f18e07f4f0e624fbec84f775e96adfeae8572463e7de3c41e797c824e640298ae2a4a7fbe171decde106bd8adf9ed77adde55a01db93678edb726faadacb947ad88a11b3d70f1a9dd54d5e5cd4191629cfaf19ffce8156b5
  | 7, 0 => 0xf9219bcde96adfeab9f5ec8e2957f7c712ad2285
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x20440000620800000e10000108200000284000064080340812000000c200000084020840900000c010000000000000000058860100320c0200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1011101000100000100000
  | 5, 0 => 0x2222329a792312233329997837635432
  | 5, 1 => 0xb369292a2a7369292432047923032a34
  | 5, 2 => 0x9ab426222220c02d33226392c2422722
  | 5, 3 => 0x33b20232262422dc22a2232d23a22c20
  | 5, 4 => 0x2272223c22622d22d20c22dd226da622
  | 5, 5 => 0x2229c2373d924bd22d3233c472dd222a
  | 5, 6 => 0x3434b22323393cb2bd2224229242792c
  | 5, 7 => 0x72222232423733d2
  | 6, 0 => 0x339333322333223d3399733323322322
  | 6, 1 => 0x934a2323b3337293a423323373222472
  | 6, 2 => 0xc22a362d33263a33ca2243e223222226
  | 6, 3 => 0x327d3222c3633c32d232323c632a2333
  | 6, 4 => 0x73d332233434333333222d393323c632
  | 6, 5 => 0x3233
  | 7, 0 => 0x33333
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z4_96 : ∀ i, 96 ≤ i → i < 112 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_112 : ∀ i, 112 ≤ i → i < 128 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_128 : ∀ i, 128 ≤ i → i < 144 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_144 : ∀ i, 144 ≤ i → i < 160 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 144 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_160 : ∀ i, 160 ≤ i → i < 176 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 160 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_176 : ∀ i, 176 ≤ i → i < 192 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 176 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_192 : ∀ i, 192 ≤ i → i < 208 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_208 : ∀ i, 208 ≤ i → i < 224 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 208 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_224 : ∀ i, 224 ≤ i → i < 232 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 224 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 232 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split (range_split z4_48 z4_64) (range_split z4_80 z4_96))) (range_split (range_split (range_split z4_112 z4_128) (range_split z4_144 z4_160)) (range_split (range_split z4_176 z4_192) (range_split z4_208 z4_224))))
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
private theorem z5_848 : ∀ i, 848 ≤ i → i < 861 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 848 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 861 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split (range_split z5_144 z5_160) (range_split z5_176 z5_192)))) (range_split (range_split (range_split z5_208 (range_split z5_224 z5_240)) (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304))) (range_split (range_split z5_320 (range_split z5_336 z5_352)) (range_split (range_split z5_368 z5_384) (range_split z5_400 z5_416))))) (range_split (range_split (range_split (range_split z5_432 (range_split z5_448 z5_464)) (range_split z5_480 (range_split z5_496 z5_512))) (range_split (range_split z5_528 (range_split z5_544 z5_560)) (range_split (range_split z5_576 z5_592) (range_split z5_608 z5_624)))) (range_split (range_split (range_split z5_640 (range_split z5_656 z5_672)) (range_split (range_split z5_688 z5_704) (range_split z5_720 z5_736))) (range_split (range_split z5_752 (range_split z5_768 z5_784)) (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848))))))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 448 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split z6_336 (range_split z6_352 z6_368)) (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
def pairsG : List (Nat × Nat) := [(1, 3), (1, 5), (1, 9), (2, 3), (2, 34), (4, 5), (37, 5), (6, 7), (39, 7), (8, 9), (41, 9), (10, 11), (43, 11), (12, 13), (45, 13), (14, 15), (47, 15), (17, 19), (17, 21), (17, 25), (18, 19), (18, 50), (20, 21), (20, 52), (22, 23), (22, 54), (24, 25), (24, 56), (26, 27), (59, 27), (28, 29), (28, 60), (30, 31), (63, 31), (32, 34), (33, 35), (38, 34), (42, 34), (39, 35), (43, 35), (36, 52), (37, 53), (38, 54), (39, 55), (40, 56), (41, 57), (44, 60), (45, 61), (48, 50), (48, 52), (48, 56), (49, 51), (49, 53), (49, 57), (58, 50), (59, 51), (62, 54), (63, 55), (58, 56), (59, 57), (62, 60), (63, 61)]
def r1sG : List Nat := [1, 1, 1, 2, 2, 4, 37, 6, 39, 8, 41, 10, 43, 12, 45, 14, 47, 17, 17, 17, 18, 18, 20, 20, 22, 22, 24, 24, 26, 59, 28, 28, 30, 63, 32, 33, 38, 42, 39, 43, 36, 37, 38, 39, 40, 41, 44, 45, 48, 48, 48, 49, 49, 49, 58, 59, 62, 63, 58, 59, 62, 63]
def r2sG : List Nat := [3, 5, 9, 3, 34, 5, 5, 7, 7, 9, 9, 11, 11, 13, 13, 15, 15, 19, 21, 25, 19, 50, 21, 52, 23, 54, 25, 56, 27, 27, 29, 60, 31, 31, 34, 35, 34, 34, 35, 35, 52, 53, 54, 55, 56, 57, 60, 61, 50, 52, 56, 51, 53, 57, 50, 51, 54, 55, 56, 57, 60, 61]
def mpG : Nat := 0x3fffffffffffffff
def pool6G : List Nat := [69540872651523]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 1
  | 5 => 86
  | 6 => 1169
  | 7 => 1261
  | 8 => 279
  | 9 => 23
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xab5131a8
  | 5, 0 => 0xbc758fbcbbfec185bad96d1aba55dc7cb4a0e1b6ae483fe0ab8d6e7fab1c6eb2a7a9348b9ea2013c9b1a91d4988695c891a3b1728d179a158cd1fdf78c6fecc98b88e1b888cbe5ad8833c11a879ae29b85ba3fe381006e96802983d87e2822a27d53d65b7591df2671b3466770a7b28d6eb3214269ef742569ba2c8268dcbfb465daa64a635a984e553d74ec540a03eb4f39f8244f1e703c4d02581b4c067f574a3811d849208c1546edcb0c45a5673744e5ca433aea562439327674363a31842bb03fb428d7f3c02865622e28645823232477c0229163bf1d3e1ee11b23397317ab9b561154747b1107225d0e2ed6690c645a6d0a3cb66707ede7d10347246e
  | 5, 1 => 0xfe094810f66e1461f0a2df9eed30cfe3eca8b6ede7508a1ae4bdc16be325ae4de2524867e22d262ae1582fc6dcfafcf7d7beeb73d5dd5f8fd554baded4c13dd2d315334cd0e12195cb704190c5f7e16fc090f5e4c06353bf
  | 6, 0 => 0xee77b770ec9978d0e74cb170e46ee300e095f710dc98b000d9b63460d4e1cbc0d213aee0cfdb8200ccb679f0c510c860c42bb1e0c06e40b0bfd10560bf0773e0b487f570af3286c0a7166e00a703ea409f9f70809bd7238092ad87c09141e6f09134cc808bb0c780895bcd50874c03808703363084bce6e0835a92907f2277f07d03541077f82f3066d8e14066cae6a064dd6d10641ee9605708c1c04eafb2704ab5bb504863c1c0462e1350426894b03aba8d1036f6c25033bfe8103213ed40320c43802ed76e002d71b6d02866bef025d0df70218ceea01a28a180196fffc0105604000f627cf00c1ad2b008542390069fb7d006764620042f38400105c45
  | 6, 1 => 0x1b2195711af594791ad8f6cc1a1ef8671a0eeca319ed21991997b05f197e5ef618f7cdec18dd75ab18abf2a118a55b88189c252817fa2a9c17f8c8ce17f1e8e117ed733d17de9cac17c165321719482b16f6a73a16afe7e81672981116261d13160e0796160dd60015cd0f9415b6b4e2154ee41d1530378514fb930c14cead9114166b2a140db9e8140a689f13d54fc113cf5a97130cb0091304df1312faf3b412f3a72e12de68ee12b59481129add9512864c931245d4591212da8d11d5603011bbe654119a96681184376c11692337112f9f7c110c790110fd03cd10ee89f810a1d6f410627b1f102d70340fe349630f8ff4910efd143c0eee34070ee9c9e2
  | 6, 2 => 0x28d46b21280f295428003a5427f9441e27e4d59527b79a4627871f9e27671cd5272f7c3626ca490c26a5ac92269eb28f2683249f267d606326313b0925d704b025cf10ad259371fa256cfb542541bc1b2530bea824e4d1af24df4e5224d24e3624cb68d524a77ca423dc3ce323d8055b23d30b4e2366f02a2326c9e922754e2c21fb0e2121509b0f214d8aa92118927c20bbbeae20b19859209fa9bc203f1e5b2007e0fa1ffc4d621ff809a01fe2f4151fd40c831fa50bb11f33ddc61ea293401e79dbcf1e7421331d8a488d1d7957c91d20eb931c91253d1c640a981c19efbe1bed0e7c1be437611be25dea1bd2550b1bbbcf971b9341671b4698101b233973
  | 6, 3 => 0x3555071c3501b11734c63196349fbb7134786f8d342f12e23426453c33e8833533ac9caf33347131327fdad332791373322a5ee831ccea53318d1ce13165f6e63127429830c099c92fe323cc2fe1ca022fcee7592f7583602f56204c2f5223272f5212f42f4ce1c52f46d2a82f3f851a2f28a87a2efcab8a2eb4d0ed2ead6b832e72fc752dd7cf012dc6b1082d91cead2d0d6b072d02c8e62cf229f82cbad3ca2cae2f452c85a2af2c6e30362bcc1edc2bacb7152ba9181b2b62efa12b0a374a2b07b5642affed782aee85942ae88feb2ad4a7602abd21892aab80a62a8b6f5c2a570f582a4f32b02a2680d1299cc7b92934269c2923be042923783228dfcf20
  | 6, 4 => 0x460cd73045b06bba4563c22e45235c164414f82343ba774143aebfc64395c5f443348b3c427ce32a4274edd6424b10224227481b421e5f3742116f9a4103894f40c8e88a40acb5cf4097c0004077b54f407172463fdd0eb23f6521bc3f3923a63e63a37a3e0b40b93cf77a573c9118313c7649183c186ddc3bd6dcde3bae741c3b8623143b710ea23b7044b73af3b84e3aeb25d03a385c683a2d36c33a1d4fe83a0053d5399dfd2439876b153925fe3a38cb08c4384c197a381aa4aa3814eae737f139a437e54e96377d550c377c4b01377807653754eacf370be3c736e535b636d94c8836ac6e8f368022d53660cb9f3632d9b6361551a135d92fb935bf1563
  | 6, 5 => 0x52e5a07952b952e352ae888c52a0169d524192fe521c677652157e7451e2c00d5191d7c9510266035096886850762370501f4bd54fa811424f8b47d34f54b1164f2ec2534f071d314ed4acbb4eb663804e7dc5fb4de8e2e04d95772d4d62eb2a4d5c4bda4cef0d564c945e084c7f3ba84c477a5c4c0ed8414bc4983a4ba465e54b979dd44b832bd94b7285534b0b17e04ad313894ab431214a6264ec4a5528784a4eff0d4a4343e74a14f42e4a0f03f149b5f0f54994a0484920d6ec48ae1010488923fe4881bf2a48447722483270da481d910d477d6ea6473ca83a4735e2f946c40a4146a6243246909b6746870bba4672d8e6464d26204647dc5146267239
  | 6, 6 => 0x5ec234615ec004205ea6abae5e543ad15e3dec605d9fa6425d38dd815cd140445cad2def5c9ff4f35c4419b05c1f765c5c1617a65bf9aeeb5bc1a6585b7027a85b5d9a145b3effde5b3695a65ae659be5aca48005aa5613e5aa52d265a80e8d05a7db39f5a54c0195a1567d959e1a8b859a9fd7f59818db1597b9993596d1b5658b996705884cb3a586ce36c586780305866b3ea57a89cdc56e45ebd56d8314f568083ed564746e856452278562f86fa55c817fb55949778558acbc455747fe0550cdbfc54fa77a554f291ea54ec5d3454be2f245480b7ea54350db254019b6753c0d87f53a4b88253868987536efaf4536e40b5534e6f64532a125d5311ad60
  | 6, 7 => 0x6fbff2a86fb454936f6f30f36f530d7e6e69bf076dda53436dc003176daed7776d755ed26d507a286d0cc8936d0085086cdc089f6caf0d1f6caaa7e06ca730586c8c79db6c5021486c3da8676c3a40cc6bfb8e676bc7aec46a80966d6a758cf26a1e6dc26a1d90d96a0f2bb46a0d4c99691ba78768aa3264689fd8656895da96682aec91680a2ad367d0e3a7679b003966ac140f668e9d036644e84766366fae662b61bb661b136a65e8ec0e65a0d37a64a379876408d8d963e8ac1963cbb929635e23ba6344a1506328006462fcb58762b4937861da81d361708cc7612f21066126743f60e01a6060bfe80b604f27d6602469935ffd16df5fe17d645f77e489
  | 6, 8 => 0x7fb5f3407f77153e7f1e31077e3af6ce7e002d067dceb9d57db6bb4f7da3b6e27d8b3ae07d10977a7cee8af27ccddb537ca540a67c61e0737c45e5137ba371467b87bf487b62aada7b4b54ee7ad9ad497ab868457a4ae74b7a2cd5bb790abfa678820bf377e0071277c70d9877b7dfa177acd67a776d048f773a62897728179476dd44457669297e7637723a762f21f475b9d7797578e366752d4076752c93bd74e902777499b33d7494b89b748ffe6f7483cf4d747f43c9747b658e745f32d374455b6d743c103473eac14a73a6880273696c9d735f264672e2d3c072a78534729b476d728c6a747267581d726102e571a6f7d570b27d287028c61c7020915d
  | 6, 9 => 0x8e8dc9388e60a4bf8e4dcc5e8e300c108dc754398d8bf1178d7b78328d622b388d238c5c8d0e12bb8cf736bc8c3d70238b8c64198b7e7e938b60d2df8a4027068989ed488938c81c890fb8be88e557b988e3309288c9a136887e3034887b419c86d2b38a86b61f4786981d7d86848f05864825f3861407f385f7b29685e593b385ded3b385c25d3885c0ec0c85a5e440859bce8f854f6518851451288501bbc684f20f8684ec720184c1f536845fc13a83e092d283702bae835d4e4b834ed982834e00d082dd114a82d82eaf829024de824407b7821b50468213353a820368e081ddbffe8166d931810c342a81011c218075b4dc802203bf800a27997fbc1ccc
  | 6, 10 => 0x9c369adb9c2a12409b9bbeaf9b8360ab9b7349069b71761f9b6fc4fa9b111d2a9ab167429a907e1a99f7654b99f1aaaf997e1e7b99443a19990af57e986194e09860ebff98397d0a980eaeb997f96b1397b5c4cf974e26899722b82796c84add96aa6da7969fb933963e5cd89617d9aa9606adf09602e23c958c761f958954a2958045ca9514a87794ba19ce949a5b3394929764944a6c339419aea493833e7993761e32936d6a479362aa4c934be6fa92bf3908927be67391f0218d91cf34e19181452b9166152c9146a3e2913106059116bcdf90e8dc4d90adc1019072edc29043e7308fe5b8198f9ba5c68f93f4a68f4176b68f3fca548f15cb7a8f0cc2cb
  | 6, 11 => 0xa8f42578a8c2fd16a8b9bb9ea88ad1d4a8753fcca843fe72a8431daaa83062dca7ebb9b2a7d83ee8a7c82357a7c105eaa78ae7f6a77e9d0ea726a197a6e0791da679eac1a65e83d0a62929a3a61bfdc1a6069ca6a58b94d8a56ad1b6a5222040a4e8b9f6a4a14780a40d91bba3c4bb63a3717a65a3584960a3445205a33ee326a310743da2e5b973a2e2cd4da281e4d9a27e7007a271aea1a270399ea2281719a224ac01a1f77a17a1554f9ca14986b0a13545c7a110fb76a0f35c63a094a980a069d6e7a066ade5a064d46ea03e461b9f9a07cf9f8e774a9f5b6d509f4fcb259f3501339eed53da9e611cfd9e41e16c9e3127279dfc12819dd9d0df9c7cb6b4
  | 6, 12 => 0xb719c7bfb6fcf53eb6fb89f7b6edce33b616323bb60bbeb6b57a337bb557aee2b5406b4ab503e711b4578653b441f038b38ae8ecb36ff215b2617938b231e9cfb22b9b1db192db1db15633e6b12d77bcb0fb773db0ef6a38b096beedb092519eb09081cdb068aecfb021f742afc34abbafac9c5eaf8cadceaf7ea0c3af39124bae8ffddbae772087ae360c66adf95254ada7e864ad3427daad3219c1ace38062acd284efacab19eeac833dd9ac798a61abe99359ab94a992ab4cbf90ab2de287ab012036aacf9c70aac45c24aab5d5e2aab3b18daab08adcaa7c8eadaa6333eaaa50b8bbaa1320d4a9d8fc9da9d2cdfaa9d09da6a958ac7fa951e031a929f328
  | 6, 13 => 0xc9b31dd5c99e741fc7c035c4c78bb3dcc78408d3c77120e8c671b60cc650e25ec560d225c5337a71c52ff14bc4e15754c4da5dd3c4b9976ac415a3e0c3b63180c39f4cb6c39e8b56c37d8d2ec2f089aec293fae6c1f06262c1a4ab1cbf9b2362bf7743febf472077bf3800bdbf1ccb07bf124768bf056f01bee50fd6becb2a00be9e3ab2be4d5dcabe46a19dbe027eb2bdfd1b76bdfa6ca6bdf23c03bcfc6962bcf7a035bcce8ffebc6ed483bb5a982ebb2a32bebaac6a97ba6fe61dba52c938ba3a6d03ba346190ba17c9c5b99daaaeb99150b7b93a53c8b9300589b8e40aaab88005dbb82f1333b78c3a0cb761df8cb7552c59b729a2c5b7262f7cb71a3c2c
  | 6, 14 => 0xd6db2390d6a6a5e6d6832777d682d296d67d4d73d67444b8d63ec23cd618d8d6d5ed8b78d5da941dd5caa3e2d5bf8b8cd59e56b2d4fb7134d46fa588d40bdba8d4007c08d3d7279ad3225edfd3024829d2ff8b1ed28902dad280aa08d27fb160d24a5c85d23c3949d2221521d2139a01d145a177d129373cd116d48cd116d349d1078711cfac646ccf8b4cdecf78fe53cf1c8ddeced79efcced17591ce401871ce36dc5fce2f3b1dcdeba86acdc2bf0ecd309b7fcd0f3027cc7ab000cc657226cc136903cbdadb09cb6841d3cb3e53c3cb135c76cb08d14fcaeb9b70cae9f2bbca9881b8ca523637ca4d8886ca4b65bdca46d7f1ca365a8aca153915c9c07a80
  | 6, 15 => 0xe22d262ae210c6dce1d334e5e1ce3c1de1a14a83e1849bdae153b965e1313a59e12fd88be11e5cf6e1056d3be0695d07dfa9a7cedf72a7f7df68d042df38a3b7df1f9b6ddf02bf41ded7a1d4ded3cf8fdeb39d3ade757a1fde387dc2de15b0eede096950ddef91dadd4d7ae7dd2f09aadd17e90edcf96bd4dcbb40a5dc95ac6fdc8627fbdc805b17dc757a1adc474f79dbd7a951dbc5e7b5db8b5d89db7aa05bdb412aaadb3d64fadb171a89db0d3fefdadbd700dad1a625dac178d7da2599b5da211fe0da1100d4d9b07496d98f5280d96ed04bd91d2fbed9170e30d911b05ad8eaf548d8ce0834d88411ebd84a9352d83dfa3ad81d7e6fd7e8a131d7302f56
  | 6, 16 => 0xefe932f1efde8312efd5c24cefc2e4e9efadfb7cefacfaedef5729abef31c7dfef2e6223ef043183ee78cbd8ee19a85eedf4eddbedebff52ede70a39eda95c80ed661578ed53a706ed30cfe3ed10e6fdecd4aef9ecb4ec0fec884faeebe74499ebd68b98eb7b2ef9eb45ff38eb321ddeeac3e778ea87aaccea372ad1e9d40e6ce999270de9762e18e9149328e86b229de828315ce80808dae7d9a2fde7cdaac4e7c6ce44e7b0eb8ce7aa76e8e77917e3e7453840e73b553fe7319f12e7226f19e7107349e6c47bbfe657fb50e5f3166ee5afe7d6e52af8a7e42c0559e427bbe0e3fa5b0de3b9b88de318fd0ae2ca414fe2c92bb5e2c062e4e2842638e283b555
  | 6, 17 => 0xfbbd212cfbb8e150fb86e601faf88835fa96939bfa4be21efa3cc41afa376e01fa1d1dbafa0c154ef9f6a795f9d7acc9f9b10c6bf973a959f93444cbf918d9bff901ba4df88e5610f86d37cef86cebf8f828fe86f792694cf751c9baf71dbdf1f71792a9f6e2f457f6c8de6af66107acf653ab01f6445815f6403441f6296e59f5b89c88f54aee57f534f3acf5345e19f532cb9bf518f9f9f517c31cf50e23fcf4e81859f4e26d08f4c60bb9f436cb17f4146239f406d2f5f3e367a4f3871eb3f37be6c6f317cc08f2f32f8ef25acdc1f23f7728f2199926f20a2114f1eb5897f1acab70f15e7f23f15cf9f4f13254abf0f4ffa0f0d5787cf0aa1d39eff58dc4
  | 6, 18 => 0xffcdcdbcff5c23cdfef62520fedad7c7fe93793efe5a9ac6fe26c8bbfe1affcffdfde2c1fd66229ffd43eebafd3b5006fd382704fd03f230fcf76e6ffccef389fc38ae25
  | 7, 0 => 0xe61175a0e41de8b0dfa82c30d6a41550cfdf2310cf8593e0ce42a4b0cc42d5e0c9338bf0c5be1980c3ee54d0bf0773e0bd00f4f0b2284d00b0d46330ae4e73e0a5146f40a200d4a0a0b71d409cb55da09baeccb099cb74d09607aa109539c7e0933d49e09280bb208c98cc608a115d808485be9084532e708438de3079720e00781522d076b26c607423ad50740f164073325e006c2272c06a471e5065b88aa05eae67805b329cf05aa69090558271f04fa6d9d04e90f2c0462e135045b3bb6042a2dfb03fe5f7803ddc97903be3ec003b959fb037a43b10297582001e7700301dfe0b301753c12015da23b015108950091daa400868fed0063460a003b0509
  | 7, 1 => 0x1dff6e551df4fadf1de93ccb1ddc6ac51dbff0491daf1d221d57bc371d05ad701ce26c131cc7102c1cb356241c4adf0d1c1695531abfbc0d1a4ae68b1a40b7171a370f6f1a0a201f19bfab7f198dc9d619799bfd19729319196939d219324a89190eaf2f18f5ed8f18a17c411882894117fec14d17e0543f17c3cde0179e164b17919cb6164c0b3b15f03c1c1540caa615189b671502270914b11a8914a4732913c8185b13b70686135b2fff1326d68d12e9494d1235f00a122fef111227f72312238fbb1213e25411bbe65411b319ac116cda67112ec5f510fdcf4610c9a5761082e40b0f7f57400f3e2b760ef3a7ae0ef2837c0ee9c9e20eca1dba0e86cb51
  | 7, 2 => 0x2c2b3afa2be2ae532baa35632ba9181b2b84ea3c2b763e862b641f9a2b070f5f2afc2a3f2ad714aa2aa3544e2a71ab6e2a3349942a0d87572971cc942955d397292d555f2892c935287debf9287632fc286f845228668bff2830cf20282ec36b279e312026ca490c26c8b5c626c330b526b85e4826a5ac9226313b0925f87f7325e5b38a25b7f02025a5a0052563fe1925529520251f66e024c03f5024a77ca424a43335243fc6452422aaa323d298d42372b9f223125b18227a492c224e6b1f22471aec21e3cc052199873d21677a512118d8ca20fa4ce020b6d82820814bc4202b40b220067cd61fe54f8e1fde30151f8c9a121f5033921ea7e76f1e4f8fcf
  | 7, 3 => 0x36f8386a36b623fe3663604b3613c518360d776e35d968a535ca2d6c35b6a56d359b177d3595534135937adb3545db6c351b3eba3508848334b7dd4434a5df69348e20d43459aef934310db233daf672338b1457330a93f332f1e17832e33874327706ba3276ea7c321a0be231f3ad76319eff823191a2d7318797d63175512830dac11430b5147d30ae3005309c69a13081708d307c57413039d3cb303247ff2ff39f242fdf8edc2f9ebac62f5c13f82f5711392f3d7c162f2d333f2f0b04fa2ecf95bd2eb036902e4aff5f2e19b6e22e0e95bc2de9eb052dd5e4112da924992d93fbea2d91cead2cedeee82cdf50062cb458b02c74331b2c60eef42c498b2b
  | 7, 4 => 0x42b50acd4258c7cf4234b33241cae4854197cdb1416dd7824132cf2540c82245409f8ab4407e9ace40256fd83ff414543ff162513faaa6243f6a061b3efb16aa3ee040cc3ede5bbe3ed7510f3e6e132a3e611e2d3dcc107a3d1bc8603c73594c3c4e2a8a3c482e173c05e1c63bbbe1ed3bb88a8e3bb498143b8623143b6818b73b62a3043ac4a9f33ac044d03aa944ff3a8c70293a1f1d1f3a046aa13a009a2339f7320a39cae74639965848398b1c6a396fe223393591f538b1b4993889bf72387aa2db38727b7f386bc6cf384c197a381e276037f6dad437ec5dff37bb3b283795ded7377e2b5d376f6246374bf4fe374100aa373751283722316636fb12e0
  | 7, 5 => 0x4e7d149a4e5a8cf94e4f2e174e40162e4e1ccc4b4de363084db9c2c54d9f9e9d4d6d7cb44d3699634d0e53624cde4bde4cba35bc4c36b62c4c077a304bf2554c4bc4983a4b9c124d4b59e9114b4480574b43e8b94b3060ba4b0cff514aa74b354a5d12814a5528784a058ddf49b261b149a58b5a496e59f3496931e6491b5252491a095849002cac486b9cc5485e935b4819470e4807b8db47e2fba24799623f479295b9473a9da3472579bf4722435946e5d29f46da15bd46c5dd064690e5f24627e0b8461ee95a461702c445f94b6d45c4616d45b3e406453113c344637b7c445dffdf443331984407371f43f299ad43ce55d043a46cb74366279842d94c2d
  | 7, 6 => 0x5f1383455ef57da95ec004205eba33625eafb42c5e6399fe5e46b5315e3dec605e1eb9435e1717b35e01afb45d75ad0c5d0c7e285c4de8f15c4051925bcfb5ce5abf23985a8a78315a3cffa559bf3e1359adaf26596d1b56595c2f3c58fc5c9c58f8a3ab58c7185158a4fd8f5852a2d857f89b74574a3c0757104ce156f3747f56cd3b85565e118d5646190355ca8454558acbc455204f8054c85e9854c010f65473c0445466d4b053f6003c538571565359b3fb53272c7c52def36352856c845277ab615272ddc352242f62519975f25154e8345144eb74508168075028c2034ffb3acc4fbcef414f961a4d4f8965244f767be14f36880c4ec129fe4e9faf81
  | 7, 7 => 0x6d7663b46d70ac7d6cca26066c85efd36c7367036c1e65046c0ecbaf6b80cd876b5c0c8e6b3dc66a6b2a84696afca83a6ac103f16aa680f36a758cf268e2fc2568c5faea68832f49687ddba6685238756845e9646822486e67ac52be678ebb35677d10146742a7d36722c01366af1a9a66ae513366650b9c6625159d661f526265f6238265f614bb658fd573652273bc651e778564f66f0d6487385b643c9fe56424ceda640df6756328006462ec535c62d8cb5d62d4eeda62af288e6242053b616c44916158d64e614251e6612d715260fba71a60e01a606088d7de60808b516051f21a601ec3da60140768600783885fcd68955fb0237e5fae7b465f4dc09b
  | 7, 8 => 0x79a6a9347998894b796d3e7d795defdc7952a44e78cd0efa789e7b0c783581f4780bf536780206cc77f91bf47772dcd1776e799376ea9c3776883f0f7685a3e8767b2076767020b6765f42f575c406ed75b101247579e84874fde932747f6528746f8f6a745316af7446e12374343046743129e87412504373c4e75773b11193736b23c9731d845a727d8857726581d47218c06d71d3a02871c312f171bdbdbd71ae856e7162bd457160043b713cd90c70ddc82b70cd5ae470bb007b7048f871704395356ffe82386f68f40b6f60f1206f45d2e66f1509bd6ef970426ee717a36ebfcb176e9f0d0f6e8e3d2d6e09f0ed6dc1dc046db48a826d9722a26d7b8cdc
  | 7, 9 => 0x865860d186525567864345b386355d738588fb50857aead48568cd8f854f6518850f3f83850bebc384eb872d84cdc56e84b1beab846faa3f8469e18484688ee0844541cb843e65c484366cf783ff89a683b23af88394a9d4836fb0fb8369c1f5835d4e4b834096fd82b0af5c827719248236f38f820cd8fc81f0dfff81bf7812816cf5d781447e1d8115682e810a09c78077f719803070bd802a692c80245b577fc2e3f07f77153e7f4b0fa57f348d087f18940b7ed0a91e7e71d2907e6e11447e6c32297e6b005c7dded1907dd271057d945c937d77b8657d2f3e4d7c8d51b07c0008787be4edde7bbd92cb7b38ee6a7adbcb397a810ceb79bb6d6379abc871
  | 7, 10 => 0x9115af4390e9c82590be542290830544906c05738fd25d908fa4fb548f93f4a68ef536da8ec18bb78e7d37918e61a9a18e5910f58e46ca478e3d634f8e23e19e8dd613028db64b228d52e9ac8d20411d8d181fe48d13410b8d0f09468d0a84aa8cfa119c8ce6acb38ccad26d8cac4f718ca552fe8c98d2ec8c6c13748c577a938c1f60708c03c8b18be93fc38ba664528b8fc7fa8aeb1c628addff2e8a7a9db88a64a52c8a5a917d8a22a43e89fb74e689dea0d689bf68078947147c891c294588ed1fa588ddb23a889a43b0887c2bf1887bae828856635b881da35d87a6116287846d878778d808874a584a871ac4fd87142e6986f1b24686b07d298669e687
  | 7, 11 => 0x9cce248b9ca75a479c8088b19c5935c29c3461a49c2888319c14133a9bbca7d79bafd4dd9ba312b49b53a29d9b0590289af586d79aa8ebcf9a5e5fd59a3b7aaf9a201cbc99f7654b99b5398f9972845b9944d26b98d545b398c68592989e750f986311b79832d0fe9830983f981d3ae3981968249812780897c4975d97796826976ca5fd9729b94e96fce5c696f0963e965c9589964fe9e0963d4f46959c81e3954c1bfa95290c4d950fa57494ca9ff794a11c3294945a0994929764944cb5389419aea4940012bd93d56e6b9377b4189376524a9368ce44935b51389344516792e53e379270e190923924e791f0218d91ecb7d991d39d78916c1ade911fadd9
  | 7, 12 => 0xa89c906ba894e215a862bd1da82bb8c1a7e9d052a7c839a2a778c454a73abbe9a73ab329a72e8ba0a7271011a726a197a721042fa715035ca68498dba6661967a63aab05a629e163a5f1ecc4a5ef34eaa5c26085a5ae4bb6a56665aea4a55f71a4a14780a4626ff5a3f6f2dea3ee151ea3e4157ba3cadf5ba3b74bbea3625f11a35dcf08a34868fda342579da33be304a2cb5c4aa28e19baa227a957a21c3c0ba1b336d1a19ac5dda1827db4a135799ca0bf4597a06a0ba9a04acc1ea02ba446a014cdc39fbd4fc19f2bf38e9edc811a9e5944149e45cb3d9e2dbe589e08ec0a9debb0569dc1a8b89db847829d4e037f9d4057b29d1758709d13c6a39ce503cd
  | 7, 13 => 0xb566e59fb54a1540b533f09fb52a20c7b4ddd1dfb4a387b6b45d4cd6b4265a72b3ffe0c5b3f82c57b3afc57eb3a41bfab3520c41b3510a55b34bd9ffb2ecebc2b29c2d66b2896d43b20837f8b1fdac51b1e9f931b176d427b170656cb1514e89b1498684b13c9edfb098c836b08687b5b0860dffb06d427ab06524d7b061798eafac9c5eaf81c9c5af7ea0c3af4456e2aeb1faadae9ed6f3ae58c01fae515de8ae3592bcae0e74b6adfd644fad8ef0bcad7136f2ad4fc582ad444677ad06ab7eac08012babf9e0bdabec8067ab94a992ab5f537eab387fadab20a736aabb0592aab3b18daa229dbaaa076f32a99cd265a9375109a9208db7a90f5829a8ef89a3
  | 7, 14 => 0xc46caf09c4475fabc4454f72c41bd9efc3c143e6c3c03851c3b7189cc3afd2a5c3638169c359c793c33c1f16c332d223c3101f35c2b8271fc2a56e5cc24e86fec1c565cdc158b17ac1438dfbc12df536c124aa0ac1009540c0c4effcc08a7c9fc088584ac029c79dc00f909ebfb0bb14bf66a834bf449ec5bf1f539ebef26534bee9f73abed6f643be82d9b1be16890ebe1300c5bd8ef916bd517ba9bd1ab141bcf03cf9bc60d16abbce6b82bb9f5d81bb35131dbb018637bac02397bab6ad22ba4894cfba3f7614b9f6f76eb9f42381b9ad9701b9a2eb25b99ad637b8b9d042b8b38436b8750d6ab7869644b6fea666b6e5a233b68ad78fb5e1844eb5b5e5e4
  | 7, 15 => 0xd4d44b3ed466f399d42c8184d41890d1d3fcff7dd3b44c3bd3571d07d2c7c583d278c520d26c02f7d2613f8ed25fdb2ad25bba20d195e9f8d17225bbd160c262d1085540d0b92cb0cf2241feced79efcce9d354ace8f36dcce8a9911ce5aae32ce43ae61ce317d5acdb98681cd2585ccccee6e7cccc274f0ccb788b8cc339b58cc1411e4cc06253ecbcbe528cba4b9ddcb914436cb3a78bdcad1ba8acac05273ca997948ca523637ca33ecfcca06b25cc9fb10a3c9d81675c95e3942c895517ac88bdcdec885a4f9c86c96d2c85246a6c806908cc7db9be1c7482359c722c4afc71ebd6ac7152750c6a40ad0c698a4f3c68530b0c50fba8ac50db908c46e2e25
  | 7, 16 => 0xe0063acedfd0ba67df8b7ff1df831af8df4b8991df4942a5df18e78bdef4a904dea768b3de90a8c9de41b497de3480bcde15f73cde03c3c1ddf86865ddf77be3ddef91daddc853e3dd580b4fdd32f182dd2f2104dd039b48dcf84bf0dc95ac6fdc733d9ddc6418d6dc23e06fdb7aa05bdb4cae41db3dab48dae8ff88dabfe321dab5fe11daa45531da910cc1da803c01da7c49b4da6f878bda3fbdddda2b4f54d9e8bc7bd9dbfa52d9b07496d8b666fdd8ada960d874624dd81d7e6fd813239dd7773867d707e308d6d828a2d698b7bcd68c982fd62f68fbd622b6a2d6002dffd5f4e3d1d553e3d4d5512cccd54892c3d5297ddcd509cd6ed4f171c4d4da15be
  | 7, 17 => 0xed00522aecf6989eeca9c9afec96075bec80b68aec3903c7ec089689eb9e1ad9eb9a23a6eb9304d6eb363fbceaa78c21ea59e197e9e08265e9ccde17e9a4ea40e9a0ee09e93d8c93e93213fee8f2e84ee8bab8e2e8a7455ee8735cf8e869473ce854581de80a0357e72c0a9ce7287141e717492ce6e4ee01e645392be60d4725e5f3166ee5bab4fce5aaa3dae59b1a55e59b1104e54da510e4b2c0f1e42ad462e4136412e3aae467e381f648e2f59de5e2d0f16ee2c4d993e2ba2073e2a82170e23a18e3e2299d8be21c76ede21911f7e1e99779e1e80fc0e1e29518e1b3b1c9e183f5d5e1739e37e13a07ffe065c2a8e06090f5e01d51f1e016a831e00d90b2
  | 7, 18 => 0xf7d411bdf7778d82f709e546f6f4507cf6e029bef6da13f8f6c8de6af6a2564ef68c7876f6883adcf5db641af581bfe3f5410f6bf53d76fff4f4422af4e031e2f49f418ef488d54ef469dc77f43e1f1cf41c0488f3afeee8f386524ef36f7df3f367d1f7f35748e4f3031826f2f32f8ef2b7ec05f2a8dc51f263002ef24ee6cbf238c863f21bf636f207e5eef205c88bf1fe0360f1c0a248f1b4fbb6f165d328f14f1966f1232c5af1175549f0e80b01f0ba83bff0b07dbdf0aa1d39f09c0395f07522b8f0652044f02c724beffa4072efbd2c4eef8ab43aeedcafc2ee7e9e40ee726f9aee5fdd46ee5ee79bedf4eddbedd63798ed9f710eed91321bed26731f
  | 7, 19 => 0xffa8b529ff9838c8ff4ad4d5ff2fc474ff2cfa84fef2921bfef07387feedb52afedad7c7fe9ebb85fe88f2a9fe3de3e7fd90beb6fd8afa16fd82fa4ffd03f230fc89bda6fc28594efc0a051bfbfcccbffbfba3a5fbf8db70fbbcb1d0fbb39904fba0428cfb9c1d90fb2abd33fb292497fb0e3fb5fafd96fafabea793fa9321d7fa6aefcffa5d4e62fa0187f4f964d1c6f9208f7cf8fe698af8f541e1f88e5610f88e20f6f86c146ef833c14bf821a1bdf7dbd9a9
  | 8, 0 => 0x3b8c25f93ac228413a9cdd1a3a4a87f93889bf72386dc675380b1a5e37c164933795ded736b623fe35db2393352b3a5934bd92e3343759be33833edf3263f9b8315f0dca30b17a1b2fdad6522f21b87a2d6782ad2cf45da32cc710002bdf030a2b384c9528a5bcb426c5dee726b609292563fe19241a19e721a76adf213fea011d3ebfa81c3bd1d8196939d2194eea6e168319a414c25be7134220d9126f593f108d2ef0104829730f970d4b0f52f7e70e62c7b30db6ae630cc838990b15b6280a3f153309efeca509d69a71088c92c208165c680766c93f06940e5505a02dba0499b2c1046aa92102c7e1c6026f3bc201cfdee301c0cf2f00ccee94002f4827
  | 8, 1 => 0x7a98c065773a3b4c76a6ae13768bc931764401fc740bdf8c73e927a1739f2b396f36b6b86ee55b736d7b8cdc6d6ed5cb6874221a67108e52655e0be16438425e63e033f7618ad0a15db7a25f5d6720f55cb7917b5be34c245a72328059bf3e135975055f596d1b56588124c4563d6c9d563a36375619d07f55fdc57d55da718055a8d8d053ebb6ee5390ad19533d435d51bfab7251726d4d50a840dd4df64e9c4de98c734dcff4e94b8b4c2a49d837ae49c137dd49370ffd48a30f48479295b9470ecdb2464f4406452bb7f64433319843cfd02242de0743429c46e6409f8ab4408d44063ff1a89f3f99636b3e22f7d83d41059b3cc117773c05e1c63bcc4b8e
  | 8, 2 => 0xacd99b96ac584a90ac2bb981ab7128a0ab5d1858aad49ab5aabb0592a9536d8da90f5829a831e22ca7de7870a7787976a68498dba4ef5610a4c9dd97a451de4ea3fb7575a3ac4ce7a240ba31a1232981a05927dd9ef0436e9df24a1a9dd97e959d3b975e9cf9c3bc9cee05e09c4dfd449c26fc249b8406529b0132a19972845b99661cd8979476b897941ecf95c87007950b53529492ddb29452b81d938081be91c994b7917f8e9791505196905c70fb902d5b0c9021fca58ea1b5b78d8425078d29a2818cea63e38cac4f718afce0bc8969c3558899f1fd8875e2ba868acfaf859d96c68513d73f816c4ed88130b34b80d5b09b8077f7197e2a903d7dd7bdf5
  | 8, 3 => 0xedfb11d3ece046c1ecc677f9ec4ae460ec4713e2eb7c0bb4eb5881baea929339ea64a11fea3d5493e9877a69e8f3ed30e78c552be72b167be6fe5703e46085a1e183f5d5e173acfedefad26fde2570bcddef91dadce9ce0ddbcf7b96db9c4d56db747efcdb2c04c2dabcacbbd69e5019d35f5289d304bc80d2c7c583d271ba71d24ac501d0c3bd27d045e814cf7791e2cb78c448c9d81675c7fd48dcc638f60bc3753fb4c3101f35c1ad5ec7c088584ac016ba9bbfb0bb14bd4946fdbd15572dbae78f97ba7a062eb7f0e2c8b6e02c80b535655eb41a71fab275c1e6b1914e94b1342ee9aff87daeafd73875af8e44b8adf473f8ad7136f2ad1f9a1cad052152
  | 8, 4 => 0xfffdfc59ffe6185cffb3f673ff7d1322ff123350fdf4a2a0fd8a6278fd76da79fbadfa39fab21684fa4e329af80adb2cf6a010b9f5b49804f4ed8e48f3c7c4c5f36e4cfcf2c5148df1dccc71f1419069ef2e9b0feee8ad45ee9b0dd6
  | 9, 0 => 0xf9554771f61649e1ee12c54deab44034c708d5a6c0a94172bc1d1430b749d50ab40748eeb3136853b158ad0fb03b1c5fa4234630a0e1879562a89ff75d017f515a785beb46d957713ef2c9301957081117a485a0167ebc1d0efe0b3a
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000055555555ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccc88888888ffff0000ffff0000fffcfffcaaa8aaa8fff0fff000000000cc00cc00cc00cc00
  | 0, 1 => 0xffff0000aaaaaaaacccccccccccccccc00ff00ff00ff00ff00000000ffffffffff00ff0000ff00ffaaaaaaaaaaaaaaaa3333333333333333ffffffff00000000
  | 0, 2 => 0xffff0000ffff3333cccccccc33333333000f000f555f555f0000ffff55555555ffff000000000000fff0fff0aaa0aaa00000ffff0000ffffff00ff00aa55aa55
  | 0, 3 => 0xffff0000ffffffffff00ff0000000000ff00ff005555555533333333ccccccccffffffffaaaaaaaacc33cc33cc33cc33fff0fff0fff0fff0fff0fff0eee0eee0
  | 0, 4 => 0xfffcfffcfffcfffcf0f0f0f0f5f5f5f5cc0fcc0fcc0fcc0f000c000c000c000cfff0fff0000f000fcc00cc0088008800ff00ff00aa00aa000000ffffaaaaaaaa
  | 0, 5 => 0xffff00000000ffffffff0000aaaa000000ff00ff00aa00aaffff0000cccc0000cc0ccc0c000c000c000f000f000f000fccccccccddddddddcccccccccc88cc88
  | 0, 6 => 0xff00ff00ff55ff55cc0c000ccc0c000cfff00000aaa00000cccc3333cccc333300000000cccccccccc03cc03cc03cc03fff00000fff00000ccccccccccc8ccc8
  | 0, 7 => 0xcccccccc00000000000f000ffff0fff0cccccccc99999999ffff000fffff000fffff0000aaaa5555ff000000ff0000003333333366666666ccc0ccc0ccc0ccc0
  | 0, 8 => 0xfff0fff0f0f0f0f0fcfcf0f0fcfcf0f0fffc0000fffc0000ff00ff00aaaaaaaaccc3ccc3ccc3ccc3eeeeeeeeaaaaaaaaffff0000ffff00ff3333333377777777
  | 0, 9 => 0xcc00cc00cccccccc000f000f0f0f0f0fff00ff00ff55ff0000030003000300030000000055555555fffcfffc00000000ff00ff00ff44ff44ffffcc00ffff8800
  | 0, 10 => 0xffff0000ccccfff0fff0faf0faf0ffffffffeeaaeeaaffff0000ffff0055ffffeeeeeeeeeeeecccc888888888888ffffff00ffffff00ffccffccffccffcc
  | 0, 11 => 0xffffffff33333333ccccccccffffffff0000000033333333fffefffeaaaaaaaa00ff00ff00000000ffff000033330000fcf0fcf0fcf0fcf0ffffffffff00ff00
  | 0, 12 => 0xffff00003333ffff0000ffffff003333333322222222ff00ff00ffffffff00000000fffcfffcffffffffcccccccc0000ffff3333ffff0055005555555555
  | 0, 13 => 0xffff0000ffff55550000ffff5555ffffffff0000fff00000aaafaaafaaaaaaaaffffeeeeffffaaaaeeee0000aaaa0000ffffffffffaaffaaff33ff33ff33ff33
  | 0, 14 => 0xf000fffffeeeeaaaaaaaaff00ee00aa00aa00cccccccccccccc88aaaaffffaaaaaaaa0000ffff0000aaaa0000fff00000fff0bbbbbbbbaaaaaaaa
  | 0, 15 => 0xffffffff11111111cccccccccccc8888ffff3333ffff333333330000333300000000ffffffffffff0000333300003333ffff0000ffff550000ff00ff55ff55ff
  | 1, 0 => 0xccccccccddccddccffff0003ffff0003ffff0000ffffccccffffffffeeeeeeee0011001155555555ff33ff3300000000fff0fff0fff5fff5f0f0f0f0fcfcfcfc
  | 1, 1 => 0xffffffeeaaaaaaaafffafffaaaaaaaaa000055555555555500ff00ff11ff11ffff00ff00ffccffccffff0000eeee0000ffff000f000f000ffff00000ffffffff
  | 1, 2 => 0xcccccccc55555555ccccccccfffcfffcfffffffffff0fff03333333333337777ffffffff0000cccc0000ffff0000000000ff00ff00ee00eeffff0000fffffff0
  | 1, 3 => 0xcccc000088880000ff00ff00ee00ee00ffffccccaaaa8888cccc0000cccc0000f0f0f0f0fff0fff0ffffffff000f000f0000fff000000000f3f0f3f0f3f0f3f0
  | 1, 4 => 0xf0f0f0f0f4f4f4f4ffff0000ff00000033333333ffffffff0000000055550000ff00ff00ff00ff551111111155555555ff00ff33ff00ff33ffffccccffff8888
  | 1, 5 => 0xffffcc00ffffffffffffaaaaaaaaaaaaff00ff0033003300ffff0000ffee0000cccfcccfcccfcccfaaffaaffaaaaaaaaff00ff00ff00aa00ffff0000bbbb0000
  | 1, 6 => 0x555500005555555500000000ffccffccffffffffffffaaaaf0f0f0f0f0f5f0f5ffaaffaaaaaaaaaa0000000000005555cccc000ccccc000cccccccccffccffcc
  | 1, 7 => 0xf0f0f0f0f5f5f0f03300330033003300ffffccccffffccccff000000ffffffff000f000f050f050ffff0000000000000ffff0000ffcc0000ffff0000ffaa0000
  | 1, 8 => 0xcc00cc00ffffffff5500550055555555ffccffccaa88aa88cccc0000cccccccc030f030f030f030fffffeeee00000000fff00000fff0fff00000ffff0000ff00
  | 1, 9 => 0xfff0fff0fcf0fcf0ff00cc00ff00ff003333333300000000ffffffffffffccccffff000f00000000ffffcccc00000000fff0f0f0fff0f0f0fffffffc00000000
  | 1, 10 => 0xff00ff00cc00cc00ff00ffffff00ff000005000555555555ffff000000ff00ff000f000f000a000aff00ff00ff00ee00ffffbbbbaaaaaaaaccccccccaaaaaaaa
  | 1, 11 => 0xff00ffccccfffcccccfffcf0f0f0f0f5f0f5f0ff00ff00ff33ff330000ffff0000fff0ff0fff0fff00ff00cccccccc000c000c00030003ffffffff
  | 1, 12 => 0xfffcfffcfff0fff000000000ff00ff0000ff00ff00ff00aaffeeffeeaaaaaaaafff0fff0fffcfffcfff0f0f0fff0fff00000ffffccccffffffffcc00ffffcccc
  | 1, 13 => 0x33003300330033ffffcc00ffffcc00ffff0000ffff111100cc00cc00cc00cc4444444455555555000f000f00000000fcf0fcf0f8f0f8f0ff000000ff00ff00
  | 1, 14 => 0xfffcfffcccccccccffffffffffff0000ffff0000ccccccccffffffff55550000ccccffffcccccccc0000cccc00000000ff0fff0f000f000fffff000fffff0f0f
  | 1, 15 => 0x3333333333773377ffff000cffff000c0000ffff0000ffaaaabbaabbaaaaaaaaffff0000ffff0033fcfcf0f0fcfcfcfcffffff00ffffffffaaaaeeeeaaaaaaaa
  | 2, 0 => 0xff00ff00ff0fff0f000f000fffffffffff0f000fff0f000fffffccccffffffffcccccccccccc0000ffff0000333333330000000011111111ffff0000fffa0000
  | 2, 1 => 0xff00ff00330033000000000000ffff33333333ff33ff33fffc000000000000ffff0000ffff000f00ff00ff00cc00ccffffffff33330000fcfcf0f0f8f8f0f0
  | 2, 2 => 0xffffaaaaccccccccddddccccff33ff33ff00ff00fffffffaaaaaaaaa0000cccc0000ccccffff0000ffffffcc00000000fff0fff0ffffffff00005555
  | 2, 3 => 0xfff0fff0fef0fef00000fffc0000fffcffff000fffffffff00000000ffff0000ffffffffeeeeaaaaf0f0f0f0f0f0f5f5fff0fff0fff0aaa0ffffffff55005500
  | 2, 4 => 0xccccccccccddccddff00ff00bb00bb00cc00cc00ff00ff00ff0cff0cff0cff0c0000000055005500f0f0f0f0fcfcf0f0ffbbffbbaaaaaaaa0c0f0c0f0c0f0c0f
  | 2, 5 => 0xfff0fff0fffffffffffa0000aaaa0000fffffffffffafffaffff0000000f000000ff00ff00f000f00000000000550055f0f0f3f3f0f0f0f0ff00ff00ffccff00
  | 2, 6 => 0xff00ff00ff00ffff0000ffff0000ffccff00ff00ff11ff11ffccffccff88ff880000ffff0000eeeeffff0000ffff33ffffff0000ffffcc00ffffffffbbbbbbbb
  | 2, 7 => 0xaaaabbbbaaaaaaaa0f0f0f0f03030303ffffffff4444444400000000ffffccccccccccccccccddddfcf0fcf0fcfcfcfcffff0000ffff4444f0f0f0f0f1f1f1f1
  | 2, 8 => 0xfcf0fcf0fff0fff0cccccccccc8888880000111155555555fff00000ffff0000fffffff0000000003333333300330033ffffffff00030003ffff000fffff0000
  | 2, 9 => 0xf0f0f0f0fffcfffc00000000eeeeeeeef0f0f0f0fcf0fcf0aaabaaabaaabaaabffffcc00ffffff000000000044444444fcf0fcf0a8a0a8a033333333aaaaaaaa
  | 2, 10 => 0xf0f0f0f000f000f00ff00ffccffccff3330333033303330ff00ff33ff00ff00333333333333222233333333332233220000ffffcccccccc0000ffff1111ffff
  | 2, 11 => 0xffffffffcccc0000fffffff0ffff0000ccccccccccffccffffffffff00cc00ccffffcccceeeeccccffff333300000000ffff333333333333ffff3333ffff0000
  | 2, 12 => 0x3333333333003300ffffffffffccffccffffffffcc00cc00ffffffffccc0ccc000003333ffffffffffffffffffffffaa3333333333330000ffffffffffeeffee
  | 2, 13 => 0x333333333333ffffffffffffff000000000000ffffff0000000f0000000fffccffccffffffffffffccccffff000000000000000000ffffccffcccccccccc
  | 2, 14 => 0xfffffff0fffffff0ffccffccff00ff00ffffccccccccccccffffffccffffffccffccffcc00000000ffffffccffffff00ffffffffff000000cccccccccc00cc00
  | 2, 15 => 0xffccccccffccccccffffffff330033000033003300000000fffffffcfffffffc0000000000330033ccccccccccccffff0000000000003333000000003333ffff
  | 3, 0 => 0xffffffffffccccccccffccffcccccccc00000000cc00cc00fff0ccc0fff0ccc0ffffffcc00000000ffffffccff00ff0000003333000000000000003300000033
  | 3, 1 => 0xffffccc0ffffccc00000000033ff33fffffcfffcfcfcfcfcffffffffffffffccfff0fff0fff00000ffffffccffff0000ffffccccffffcc00cccc0000ffffffff
  | 3, 2 => 0xffffffff00003333000033330000ffffccccccccffffccccfffffffffcf0fcf0fffffffffffcfffcffffccccff00cc00ffccffcceecceeccffffffffffaaaaaa
  | 3, 3 => 0xcccc0000ffff0000ffeeffeeeeeeeeeeffeeffeeffaaffaa00000000cccc0000ffffffffffffeeeefff0fff0ccc0ccc0fffffffffffffff0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x98180a160528180a1605045436030301438a1b0400c0a1a5078640c0e06282006180301142e060285814a08038180a0e50400c0c040aa8180a0e0a031410130901808a0809018081150400c200507283c0a0e068314060b0282812a08038180a045
  | 5, 0, 1 => 0x78180a04062820061202001410070301452a0801848080d50400c240614286c06270080141007030981ca0309018080c50400c4a0a12280c4606070294100f0301412a080184808225078840a0e0628200c05048814361f0c8781ca08018643a0e5
  | 5, 0, 2 => 0x400c0419002820243103011410030901860a030c8182c0a50403c0a0e06a84c0c05050714362f030141ca060282838115040b824060228200612070b540c050708018a2c030142c0a5018142c0a06a820062b050a9410030907808a08038180a095
  | 5, 0, 3 => 0x40ec0c0507280c0a1a0503140602008181ca0801848740450400c0c051ca8200602030e141003090dc1ca1b0182c0a0e50401c0a0e06a8201e1903039410031b02854a08090d40c04503014680a06283c0c05070cd410060283828a0801864640a5
  | 5, 0, 4 => 0x2082c0a0e05282006120310141007108141ca03030142c0a50403c0c050228bc0c050502541e06028387ea0303038143e5040180a041028200606028f543603030142ca081e09c000a5078180a090628b00c0505071410070c8181ca08078840a0e5
  | 5, 0, 5 => 0x36080301468a030c9101c0c50400c0c430528200c050708140606029082ca08038dc0a0e5
  | 6, 0, 0 => 0x414c2606029498a23a02828120c6019400a4f050318102c03014840e60400c0c0a04939894450c8181c0a60400c9a050712d81003030e0144c60400c0a090692d8064a0c8781c0a60d82006490283983608240180a0460407c8e060702983603031181c0c6040c40c0a048a9810450c81814096
  | 6, 0, 1 => 0x2f80c0c052f02980606029087e5d60400cb8190303983608018600c0e60400c32061492d8061907028b60c60d820b406028398360801818b20462c00c1605070298102722818700a6040180a0e0515d836032b004420e60d82006190310183608170640c0962a820060602811836082a0180a0e6
  | 6, 0, 2 => 0x404c0c05210258106d03038142a60400c3206071b18106b03014d40e6348200621028a183608288e80a04604064626807029810060282812676160141c0a068318cc0602828120c60d8200619031958100332038142a6040180a4204845806190303814636310180a3f051858060602838c00c6
  | 6, 0, 3 => 0xd82032310302583608018dc0a046040b80c260712d806010303814776041d80675028398360602810220c63106c06051f83583608018180a746000200c051a02943e0602838e60c60d8200c05021c98100607028547160181888050703180606029c0120c60d820de050703583608030141c6e6
  | 6, 0, 4 => 0xd8200606029f98060e00028540c60d8203e21028398fa0602828f80c6310180a3f051ed81006028d0147a60d8200c0514045836030c8381a0c60d84c0c050203181079030141c4b60d80c0206070a983e19070281a0c63106c5806028fd80a0a04834220c60d8200605021e18100303014084b6
  | 6, 0, 5 => 0x3b00c0c050703183608170180a4060400c0a700483583608098180a2860421832060702990a0602978143364202006190301181003058141c0a6041bc42050712d8101903038224b60400c0c050720d810030ca08140960d8200681030398100303200bc0a60d9fc06060283982605050241a0c6
  | 6, 0, 6 => 0x400c0c0504a358c403030fc142a60d8200605072318360801864c80e642a2c0a0e050318102e03014524b61e0181c0a1503183608450180a0960407c326407029836030c8040c0460d8200a0406845810130c8181c4b6042243206070298328803038140c60400c0c054392d836080186442096
  | 6, 0, 7 => 0xd820060507245836080c8181c7160407d1605070298061934028120c6480640c0e05031810030c818124b60d820da190303980606028587e0a60d8205c060299583608018981c0d60423c0606028398360809814080d6208180a0e050318061e07028540c601a383206070318106f1b8141c4b6
  | 6, 0, 8 => 0xd8180a0e49031806644d838140c60da68061903039810190303814996018180a0e398318361f03014120c601819300e0503181076018141c0d60400c0c050725d8360801a2c0a0e60400c32064b02992a01188181c0a60407c0c590702983608018180a946498180a0e0524980008038180a0e5
  | 6, 0, 9 => 0x160640c0e050318362e028381a0c60400c32a1070298360801814520d60d80c32011d0398100313800142a6041040a0e05035836030c838000c62506462060702981003470641c0d60d821400602a7d9080801a780a0460400c42260712d836084e8180a9c60f8641c00050318d203108141c0c6
  | 6, 0, 10 => 0x400c0ca70712d83e190f038140c60d820062102901836a6030141c0c60d8205c210282583608378640c0e6310180a0a52845810031b8981c4b6041bc0c050729183608030141c7260d8200656108258d208018480c0e60d82006a30283990808170180a0463100c0c051fa898102718818700a6
  | 6, 0, 11 => 0xd8200c0e150458100310814524b62c1043c05070298100302aa8120d60c8181409088318c4130301414a560d82006a9029f983608330180a0e60d82150060283983608018141c7860d820063702839836030c8781c0c63106c0619030fd83608028381a9260400c32640702981006029cc12926
  | 6, 0, 12 => 0x312b82606028fd8c406028fc145763100c0c0505071806ad02828120c60d8215806028398261903028120c60400c0c05021958100303014804b60d8200621029958102e03014124b60400cd00e050a98103c032ac1c0a60d8200c05049ed82e0602838140c6310b00c05210fd8361f030141c3f6
  | 6, 0, 13 => 0x19900a0e052d996a08170180a046040f01c00050a980c0507029240c60400c6e051492d81006029cc121160400c3206380258360801819680e601acc0c05048318102e030141cb260d80c0c055803181003032c4142a60d8202606070a983e0602828120c60f8180ab005031810af030141c0a6
  | 6, 0, 14 => 0x405c0a0e050358100607028549260d8200606048a983603090181c0c60d8200621072ed8100303014ca4b60d82006270c801810060282812616032001c0a0883181003470641c0065707c0c05070318108e0cae80c0e6312e40c051f829810b8030141c4b60d82032060204581006028396e926
  | 6, 0, 15 => 0xd820064d0283981076018640c0e6420200621028118102102838224b60400c0cbf0712d8781903038140c6040f03c0e050a98106f03014084b60407c0a0a0483580668028297c0c60daf40c054e031836080f8180a04609819000e05031810031d028122a60d820261903011806195e038140c6
  | 6, 1, 0 => 0x5e8180ac40503183608018481c0d60000c0c05050714000801814340a50404c42050712d83608028385a116188181c0a150318c41b170180a3f6228640c0e0503183608160180a096018181c0a618318060640028120c6612b8060602839832c103038140c6040180a0e5b84580c0507029800c6
  | 6, 1, 1 => 0x18180ab0050318068b028fc140c6018641cc70503181003030142c0a60400c0c05073198362e0c8181c0c60d8202605070b58360801b140a0060d8200619030a58103702838224b60410432060702980606070289c0c60d8200619340398100602828127b601814bc0a068cd82e06028fc145d6
  | 6, 1, 2 => 0x400c0c260212d810031b814124b60432c0c0e050a99940602838149260d82006191d02580c0507028ce0c60d82032060724980c0521038220c60d8200605048b581003648181c4b60d80cac010303981003548141c4b60404c6e050712d8b01b018780a0966400c3206070298100310814124b6
  | 6, 1, 3 => 0x404c0c050728983619188181c0c6041d85c06028398be130301414cd60d820f206028398060602839a00c6030147e0a089758360801b3c0c0e6040180a0e5104583ece02838140c6018180a16051758be06028299a1160d8205c06130399982c030147e0a6098180a42070318064a03038142a6
  | 6, 1, 4 => 0x400c320607355810d4030141c0a63106c0621028fd81003031181c4b60400c0cab050918061900818840e604014840e0684583608018481c0060d82006060734d83608378840a0e60d82006d20283982606028fc145d60da140c0507031810030301480656018180a4204831810d1018180a096
  | 6, 1, 5 => 0xd80c3221070318103c0c838000a64a86c06010303980606028294a5d60d821700602811806196b838140c60d8205c06028a5836080f8180a0e60407d660602839810030301412a260404c0a4207035810170c8181c0a60d83c0c05070318360801ab40a0e604065ac0e0524983608018180a876
  | 6, 1, 6 => 0xd8200647030258361f030780a0e60d80c0c051403180606028391a0c60400db40e050a98100303364142a60d82006120f0398c403030147e4b64a80c023a070298368a030141c0c60407c320605025806190303814d860400c000a1509181003030740a0e6041bc0c050712d83608378dc0a0e6
  | 6, 1, 7 => 0x400c0cdd0712d8066402ac0140c60400c32dc07029806ce02838140c6040640c0e0536d8100602828125760d8200627030e18103c0c8781c0a601928323a070298061903178143360d80ca0050003183608108140811642819000e0503183603250640c0e60f9400a00050318101f078180a0e6
  | 6, 1, 8 => 0xd820060640039806064d828120c60d8211405070358061945838140c6042383231030399c00602838140c6018640264070298101f032001c0a60d80c3c050737d83603028101a0c60d820062113039836084f0141c116040640cde051c583608098840a0460d820b40602825806c903028120c6
  | 6, 1, 9 => 0x400c320e0692d83608018dc4c0e60404c0c050212d8360801aa40a0460d8200c053f045810e4030141c116040646268050258360801814500d601b8d160e050318360809a780a0e6042e40c05050258065c250640c0e60fb880c0e050318100602810224b6428180a0e05031810060282812e16
  | 6, 1, 10 => 0xd87c0a0e0683183608098180a7e60d8200606748118101f0cba01c0a60409c0c0e051c58100347064420e60d80cac210703181013720180a0e60d820069e02825806e7008181c0a6019900a0a04b998360801b240c0460d8200c05049b983608018194e0e60d8200605073958101f030141c0a6
  | 6, 1, 11 => 0x18141caa068318064a0c8181c0a60d80c4e0103039810cb0c8181c0a60d8200606029018068b02978140c6018188c0a0483183608768180a0e60d82006560302580c05071cd240c60d8200619073b181003030141ceb60400c0c05148118362e108141c0c60d8200621028a5934030303814ea6
  | 6, 1, 12 => 0x310147e0a068458100378838142a60d820060602995810130c818840e6043c00c0e051398060500029de0c60404c0c0504a3583608170480c0e60d8204205072498100303014524b60d8200637028a58064a238181c0a6040640c42070458360602838f60c60d821dc060282581003078180a0e6
  | 6, 1, 13 => 0xd82006065f839810030c838004b67a00c0c050712d83608378180a0460d80c0c0e150318100602bcc14f26040180a0e4912d8c413028fc140d60d82006190208980c0507028c20c60400c320e5516d83e0607028540c6040141c7306a4983608018188c0460407c0c052103980c05071cc220c6
  | 6, 1, 14 => 0xd80c3206020319f2e802838140c6040180a0e7c249810030cb681c0a60c8c4c80e050318065002b1c140c60d82006062c82583e05070281a0c60400dee1900029806064c028120c67b04c0c050712d8060b0283814df6040b80a0e0692d9ea0602838140c60d8200606072ed8063a07028540c6
  | 6, 1, 15 => 0xd8200619030a1810130c9901c0a60400c0c05073f183608288e80a0960400c321e0712d83608450640c0e601864140906831810fb030141c0a60d8b00c0507031836081b8141c116042980c050712d8068b029781433604064c80e050458c42c0301414a560f819f40e0503183608090c40c0e6
  | 6, 2, 0 => 0xd87c32060703192a6d008181c0a60400c3264050258360801819360e6040180a0e7c0458360602824220c60400c24060701183608018641c5b60407c0c9b070298c4ca03015380a60d8200c05073f58360803014127260422c0a0e050458101f648181c0a60d82026370283980c054e028f40c6
  | 6, 2, 1 => 0xb8180a0a048318106d0c818140960d84c0c050483183e191d038140c60400d1c06070a983608160141c0d601a001c0a0683183603028385a0c60d82150060282580606400fc140c60d8640206070458360801864080d60d8200605049e181013458141c0a60d82006061301183608018dc0a096
  | 6, 2, 2 => 0x400c1c25050a983608028241a116030141409490318101f031181c0a60d821149e02839810bd03015384b60d82200190303983608018180aff60d8180a0e1fa498100334028122a6040640c0a049c581076018180a0460400c24060712d836130c8040c0e60d80c323a07031810fe03038142a6
  | 6, 2, 3 => 0x612b826060283983608378180a0e63104c32061f8298360809814120d60d820060e000a9836083e8180a7c60003c0c05070314106f030981c4b6040640c0e39a498061900028120c60d8b80c0502031806067d038140c60400c0c050240583608090d40c0e6310640c3f05045836030c8040c096
  | 6, 2, 4 => 0x404c0c05071c1a080602b10140c60d8207806070a98c41303016060a634820062102811836080301408926530180a0a048318102e0c8181c4b6044080c050702981003038180a0e6018180a0e51031810030cbc41c0a6040180a0e3804583608170180a2863107c0c051f8298102c03038142a6
  | 6, 2, 5 => 0x41bc0c051492d810030cc1c1c0a60d80c3206074198100605024541160400e0a0e050a98260602828120c601814840e0683183608208180a0e60d8205c050203583e4703038140c6040f0740e050a983608018781c2a60d820061902001806190f028120c60f8640c0e0503181005050241a926
  | 6, 2, 6 => 0x18147e0a0697590808018180a4060400c0a0e5103580c0507028ae0c60d8214c06028118360801819300e60404c0c0a048a98101f030141c7360400c320e0542983709018180a0e60d82006066e8398360801864d00960400d1c191d039836080181a100460d80c8e06070319ec1b098180a046
  | 6, 2, 7 => 0x4064d00e0504583608160640c0e60d80c4205020318062725064000a62543032060702980606028382c0a60406462060712d8821e0283814df65700c0c05048319720602838140c6019901c0a1503180c0507029c20c60442c32060702985806028fc145d60407c320e0503583608018643c046
  | 6, 2, 8 => 0xd8200621028a1810130c9a01c0a60d80d3c0507031a240602838140c60d80c32060744581005070281a576040651006070298360602838dc0c60400c0c050507183710018180a0e60d82114210283981076018180a0e6000bc0c0507029406050702a1e0c60d84c0c0507439806060282a1a0c6
  | 6, 2, 9 => 0x1b900c0507031806e303038140c6042280c050712d8104503038142a60d8200606028a5836080c81812116041040c050702983608018480c0460d80cac060703196a08170180a0960400c32210712d810030cc541c0a60400c0c261492d81114018640c0e6040f00c0e050a98100602bcc15136
  | 6, 2, 10 => 0x400c32370712d82606028391a0c60d8203e060282583608170181c2a60400c0c058b12d8360801ab40a0960d8202619030258060640178140c60dbb80c05070318100303014504b60d80c0c053f03183608018641c2d60d87c420507031998ca03015380a604240320607029836080b8180a0e6
  | 6, 2, 11 => 0x40640c0a04a4983603030141d1760d80c326407031836f4018180a0e60400c0c055502583e0602978143360400c0a040692d81003010640c0e60407c320e0002983e1932038140c60d8200c0507249810033226c1c0a6041bc0c050492d810030c8384a0a62d0180a0e050318100328014004b6
  | 6, 2, 12 => 0xd87c0c050747183603458141c0c6018640c960503183e062c838140c60d820066802af9a3608018180a0460fa2c0a0e050318100613038224b60d82006068d0398360801c640c0e68c00c0c050712d8360801814fc0d60d82006121d03980619031081c0c60d8205c19030118360303014bc336
  | 6, 2, 13 => 0x40640c0e0547983608018181cc360d821400602a718323103028120c6040f0323a0702980619030fc145d60400cac210712d81013030981c4b60d8200c0507301810030c8181ca260d87c26060283983603031641c0c64a8040c0e050458101f0c8781c0a604474320607029836081e0640c0e6
  | 6, 2, 14 => 0xd8205c05070b58100303098124b601819005e050cd836511d0141c0c66604c0c058182983608018181c4e6250640c0e0504588205070281a0c60d8200c052004581017030141c0a64a84c0206070298102e108141c4b60d8206206070a9810030cc141c0a6428180a0a0483183608228640c0e6
  | 6, 2, 15 => 0x181a440e050318102e1b8141c4b60d8200619030c181003908180a0e60400dae0e050a992a030081814096099283206070298100303028132060d820060602ac181027030e014116040180a0e3d92d83608098180a406040180a290892d8360801c7d3c0e60407c0c05050258101f03015600a6
  | 6, 3, 0 => 0x400d02370712d810064003814116042b83e06028398061907494140c601864c80e050318101313818700a60400e480e050a98101303014524b60400c6e050748d8068b40038140c60400c0c05758258360803014ca116040640c0e0515d83608018841c2a60d8203231030118360602838e40c6
  | 6, 3, 1 => 0xc8181c0a388318100303038544b60400c0d29070298072802838140c60404c0c800702983608018180b276368640c0e05031810030caf01c0a601bdc32061f82983608098180a6560d8200726028398064a0c818140960d9980c05070318060602978143360d80c0a0e3c0318c42c028fc140d6
  | 6, 3, 2 => 0xd8141c0d0883181019608181c0a60d820de061303983608028381a7260400c320e054ad8062725018700a60400c4205074a98061e0282812df60d821140602811836085c0180a0960d8205821028398061900838145b6040f032060702995e0602838140c601a2c0a0e05031836080186442046
  | 6, 3, 3 => 0xd82006196b8398100313804000a60d87c0c0502031810030c8398e0a60423a5c1903039836081081412116968200612030398112c03038142a6040b00c050712d83613028381a0c60400c32060212d908080301408116040180a420724981007030141c4b64a80c0c0e0541983608018653c0e6
  | 6, 3, 4 => 0x988180a0e0503180003058141c0a502838140d4903181053018180a5260d820de06028a583603028241a0c60d8200c050708183608098840a096040180a0e1a02983e05050241a0c6980200606029958061932038151167b04c0c052103983608018640c7e601cbc0c0e0544590808098180a046
  | 6, 3, 5 => 0x43c08e06070298060602838e00c60d8200656108118101303014124b60d82006a9028258101f670141c0a60d8200c05074cd81132030141c0a60400c0a0e1692d80c0505024f60c603038142a08831810060283814676040180a090892d8b0030f0141c4b60d80c320107035810a603014840e6
  | 6, 3, 6 => 0x44e40c050712d8360803014087b601818140915031806270c800140c60d8205c9e0283983608428180a0e60d82006069c03983608170840a0460d82006c9030258260607028540c60400c0c0507341810030ccdc1c0a6040180a0e054d9810030c8e81c4b60d8200735028398360801cd00a226
  | 6, 3, 7 => 0xd86402ba0303983608018188c0963106c0c051f84583608170180a7e60002006120301141003028398c0d60d8200606130a58100302838e00d6018180a5e052d983608078180a0e60f8180a0e054f1810030ca081c0a60d820060602ced8102e03014084b6310b032061f829806069d038140c6
  | 6, 3, 8 => 0xd82006191b8398be0303014e0cd60d820060602c598c417030147e0a60d8640c0e088318101f28014000a6018181c0a9f03181007098180a0e63106c2606028fd83608018180a2860d8200606020a9a7a03030141c4b6160180a0a0483196a2e030141c0c60d8203206071c9836030c8041c006
  | 6, 3, 9 => 0x404c0c05380258c406028fc14926041bc5c0602839810030c828125b63106c060602a958361f030141c0c60facc0c0507031836080181400ef60400cc8055802981006029c0121160d84c32060703181003238181c4b60d820de060282581003248141c4b6040f00cb1050a98061934038140c6
  | 6, 3, 10 => 0x400c0c05074fd83e0f030141c0c6178180a0e0543983608030981c1160c8181c0a49031836085c0180a2860d8200c0507185806190713c140c6040b00a0a048358060602839540c60d80c32060483183718018180a0e60407dc406070298100303014126060f8640c0a0483183608160180a046
  | 6, 3, 11 => 0xd8203e050703595c1303014120c60d82006064c0258b01b018780a0460403c0c05070318c4a6030147e0a6041d80c05070458100310814084b60d87c0c050739983608098184c0e6045000c0e050a9810030c8480c0463100c0c050b02983608018e81c2a60dc24060602825806191d028120c6
  | 6, 3, 12 => 0x423832060704583608018184c0963104c0c051f82983603032001c0c6018180a0aa10318100345814bc0a6041d8260602839810034f0141c4b60d8200621029f98360801814082d60f819000e050318106f028381a4b6040180a0e3712d8100602838e6926a080c320607029806cf03038140c6
  | 6, 3, 13 => 0xd8200c054e1e98360801cd00a0060d8205c37028398101934028121160cd100c0e0503183743018640c0e64202114060281183608030141c7b60400cac060712d8360803014521160400c6e050212d8065002c94140c60d82006191d0118100300028122a6040646206210398360801864120d6
  | 6, 3, 14 => 0x404c32680502592a03470040c0e60400c32000513181003408181c4b60d82006811b839810ee030141c4b60d87c0c05070cd83608098180a2960400c0c053f12d83e0602838140c6041d8060602825806ad02838140c60400c6e210283981013470640c0e60400c0c05075158102e030141c4b6
  | 6, 3, 15 => 0xc0c050b02950a05070281a0c6041040c05050259ec2f030141c0a60181a8e0e050318c4ae018180a3f6310180a421f845810030f028122a60400d1c19030258101f03038142a60400c3315050258103c138181c0a6040f00c0a048a983608018180b4660f865d00e05031810030c8181c706
  | 6, 4, 0 => 0x4a80c020e050358b40602828120c60400c0c05398258101f02838140d60189c0c380503181003130381a4b63104c0c05210fd810f5030141c0a60183c0c05070318362e0c8040c0e6041d97a0602a7181003030141d4860191c0c0a048318360303014800c60d8b80c0504831810bd03014680a6
  | 6, 4, 1 => 0xd8200647030118360801864000960400c0c590712d83e06029081c0c60407c0cfa070298102f030141c0a634820062102825810f9740141c0a60400c0c0514d298360803014129260d80c0c053283181019189901c0a60400ca00563829836080181a920e60dae00c050703183608038180a0e6
  | 6, 4, 2 => 0x400c0a290692d8b01f0f0141c0a6000200c0507081410ad02828121160d8840a0e088318100303038d82a60d97c060602b358260602828130e60d8204205071c99ec1b098180a09601928320e050358102c0c818140960d8200605200358360817014120d6040f0320658829810030c9a014cd6
  | 6, 4, 3 => 0x404d5a05050258061907029d80c60d82006190f025836080f8640c0e60d82006053283583613108141c0c66100c0c052103983619008c40c0e60400c0c05072dd80606a6838140c60d8214c0602825810030c8181d4c60400c42050712d83603030147e5d60414474050712da960602838140c6
  | 6, 4, 4 => 0x770180a0a048318100302838f04b60400c6e050712d81017030141409603014bc0a088cd9080303014080c60d82024060704583608030141d5060407c323a070298326407028220c60181a9e0e050318106f0c8181c4b6040180a0e3912d9941f030141c0a60d8200605070b583603030141d4e6
  | 6, 4, 5 => 0xd820060602d4d83608030141c5760fb240c0e0503183608018180b5260d820071f03039836030c804420e6098180a5e050cd81006029081c7b60d820069e0281183608098480c0e60d80d5205070318261932038140c60d8200c05021b98100602838155160d80c420504831811400c8181c0a6
  | 6, 4, 6 => 0x9a2c0a0e0503180606029081c0c601864c80a04831810d1018180a0e60d80c0c9b070318108903038142a60d82272060283983e064d838140c60d8200656030118c419188187e0a6040180a0a04a4992a0300838000a64a80574060702981003908180a0960d80d9206070319160507028220c6
  | 6, 4, 7 => 0x400c0c42070a9806050702aac0c60d82006060705590a1903038140c601928320e0002983608770180a0460d82007260282580619008181c4b642020060502035810030c9a015556040141c0d0892d81003aa0141c0a60189c02061f829836085c8180a0e6000201e060283943608018480c096
  | 6, 4, 8 => 0xf8188c0e05031810060282812c060407c320607029806060702aae0c6044100c056202983e13030141409601818b20a048318373d018180a0e6040f032060502583603320141ce660f8180a0a04c718068b02828120c6018180a3f0517596a08170180a7e60404c0a0e0692d83e640283814e66
  | 6, 4, 9 => 0x369a018181c2a6
  | 7, 0, 0 => 0xd820a2bd030141ce620400c8e0607029c3608ad80c0c05073a10360801a780a0e73106c102e030141ce0801864c80e05031c115a018180a0a04b8200650320141c0a7040180a0a04844f4e000d82006470303981159098180a0a04bad43608018640c0e7000200605210381ac08ac00c0c0507029c1013030141c0a66b86c1003030141c927
  | 7, 0, 1 => 0x407c0c3a0283814f5f0d820060602839d081b040b80c0507380006064d838140c6320180a0e0504418e08af00c320607029c100303016ba0e0538203e060283814117ae02006060283814e03030141c0a76031c3608018183c0504b80006c903038140c66600c0c050702818e080b8180a0e05175c0008030141c0a2bb02006060297814337
  | 7, 0, 2 => 0xd820060602839beebd030141c0a08831c2664030141c0a0638003608018840a046040180a5e0702822e1b0400c0c0507101c3608170180a0e04b86c1003030141d1c70407c26060283814e0801818b20e05031ec01b0400c0c0507380010ae018180a0960407c0c050702a38e0801a2c0a0e05031c100302839540d2db8203231030387e0a7
  | 7, 0, 3 => 0x8200c0c050702818e03320180a0a04831c10511d0141c0a0638203e030301414097660200605070281aebd098180a0e05031c36085000c0c05023800360801a780a0e60404c0c052f03814e00019900a0e053998100303014520e25b8003608030141c6e60400c0c0505026c2e620400c0c052f029c065002838000a0638202e03030141c0a7
  | 7, 0, 4 => 0xb106c1003030141ce1b0400c0c05072f9c001b0400c0c053f32d43608170180a0e7019403c050702818ebd018180a0a04831c000801b900c0507302006060297814097040180a0e05044bae00018188c0e05031810270c8c40c0e0538003608019580c0e66602058060283814e000400c0c050212d8d21b0400c0c0514386c1003030141c657
  | 7, 0, 5 => 0x400c0c0505024bae1b018180a0e1f831c103c018640c0e05387c0c05070fc140c73106c1003108141ce1b0400c0a0e0696dcc408770180a0e05380c325003038140c7041980c050702818e000404c0c050723581013030141c0a2ebad43608018180a7e70400c320607028f4f640400c320607029c1003030141c0ab1b8003608770180a0e6
  | 7, 0, 6 => 0x3102006060283896e0802838140d08831c1003030141409b3b86ca203030141c0c7000200619031081cd66040180a0e05045c1003030141c0a6fb8217a0302828120d7b30214c060283814e840400c0c0507011d081b0400c42050739443e0602838140c70d8217a030301408ecc6500c0c0507029c3608378180a0e25bd943608018180a0e7
  | 7, 0, 7 => 0x2032310302812d6a018180a0e05031c1003030141c0ab4b86c1003030141d1374202006060283896e1b0400ed00602839c065003014bc0a063a54100303038142a70404c0a0e0503418e000d82006062c83980062018147e0a06b5981013030141c0a7018180a0e0516c18e1b0400c420507025c0619008181c0a063820068e0c8040c0e7
  | 7, 0, 8 => 0xd820a0060283822e08030141c3f051edc001b0414474050730180a0e05044183370400c0a0a0483418e08018180a4207045c076b030141c0a063d9810030301414097018180a0a04831cce00018641c0a0683183608018180a04063820060602838124b7040180af30702924e620400c0c5907029c0062160180a3f05306c1003028387e0d7
  | 7, 0, 9 => 0x6602006190303814e1f030141c0a06831c001b030141c1106300c0c05070fc140c70404c3206070e014e1b0404ca00602839c36085000c0c050738003608030141c7260d82006061303896e13030141c0a060cdcc408288e80a0e053820061303014840e73486c06060283818eb50d820062102839c101903038700a08b820061900838140d7
  | 7, 0, 10 => 0x400c0a0e0503614e08018181c3f050a9c001b098180a0e06300c0c0505024183370400d04060282812e580f8180a0e05031d6a08018180a0e25b9880c0507028220c70d8203e060283818e000d8200605071e18b008018141c0a2db86c0606028381a0c7040180af30702822e000d8200637028398000801864c80e053022d40302838140d7
  | 7, 0, 11 => 0x404c0c050702adee080f9900c0507029d2a1b0400c32060738003e0602828120c6b706c1003030141ce690d820060507035c1003030141c0ab6b988260602838140c700020068b0283814c08018640c0e055b1c360801818420504b80c0a0e0503418df7041400c050702924e00040640c0e051c58b01b018180a0e06386c1003280180a097
  | 7, 0, 12 => 0x42f43e060283814e1b0400d140602839c100303038142a753820060602838153c70414594060283814e000d80c32010303980c050702812110638003608028381a1164a82006191d03814e00030141c0a4903183608019900c0507386c100303014524b70006c06060282418c620d80c0c05070fdc060602828127c063820060602908d40e7
  | 7, 0, 13 => 0x1dcc0c050702818e08b900c0c0507029c260602838140906382006640283814df70006c1013028381acf60f8180a0e05031c1003138181c0a1539881005070281a117019a00c050502418e0303014840e1f831cc408030147e0a08b8205806028387e0a70000c320e0002818c62018180a0a04831ee208018180a0a04b86c1003030141d707
  | 7, 0, 14 => 0x4982006060283814e00530180a0e0503181003978640c0e0538200606028387ea27040180a0e053bc22e620404c0a0e05035c1019030381411063820060602838e0097310202606028fc14e7d018180a0e05031c10bd018640c0a04b80c0c0507028190e70400c32010700014e080c805740607029dec1b018180a0e0639603608018141c0d7
  | 7, 0, 15 => 0x2f80c0c050702818e080f8180a0e05031c1013030141c0a77b86c060602838000c73106c10030301408e0802838140906845c10130c8181c0a06380006190f038140c6001880619030fc14c00040141c0a06a49810060283814a508b8200c051f828121170d87c06060283818e1f030141c0005031c001b0400c0a0906b06c10060283808117
  | 7, 1, 0 => 0xd80c0c052f03818e1b0400c0a0e068b5c1013030141c0a52b800100602828127b60404c0c051f82812e1b0400c0c054e025c000803038142a08b02006b3030141c0c70004c0c050702818c1b0404c0c0507011c3e06029781c0a0638210a03030141c0a7310200605050241ae1b0400c3206070fdc1003508180a0e05398810030301414a57
  | 7, 1, 1 => 0x18180a0e0533418e000404c0c0e050a98360801dd80c0507386c1003030141d0370400dce190303814e1b045d4260602839c1174018180a0a04b820061903028120c70400c0a0e050361ce000400c0c05071c19081b0400c0c05023bd83608018141c0d70d8200c050704496e62040b00c0505025c101302838140906b960060602838140c7
  | 7, 1, 2 => 0x45a806190303814e1b0400c4e1903039c3608018180a0e733800100313864000a60400c0c05071cd24e080f8180a0e05399cc403030147e0a08b86c06060f0141c0c78482006060282812e1b0404c0c050712dc1003320180a0e0538215c13030141c3f72c02006060702854e1b0400c0c0502025c000303015600a06307c0c1e02838140c7
  | 7, 1, 3 => 0xd82006060283964e083e8180a0a04845d0a0602838140c19b820a20602838147a7002f40c054e02818c0801819000e05031c100602838149279382006270c8e81c0a77b00c0c050702818e1b0400c0c050492dc10ae098180a0e46b9880613030147e0a70d8200606028a41ce08bb80c0c0e050a9c00ae018180a0e063000100303028122a6
  | 7, 1, 4 => 0x40640c0e050a822e620400d9e0607029c101f030141c0a19b820060602838974a70002058060282812c005a8205c06028398107d098180a0a04bd98100328014000a73486c10030c8181ce1f018180a0e05031d6a1b0400c0c0502382082060283814df77b02006060702854e08a180c320607029c10030283814cd06b820062e030141c4b7
  | 7, 1, 5 => 0x3102032060702822e08098640c0e050a9cb00803014140908b8200c050702822f270400c0c050702af2e58042980c0505025c000801864d00e05306c102e030141c3f7018180a5e0702818e03032f00a0e05031cb01b0400c3c0507386c1003030141c3370d8200c050704524e5f040180a0a04845c1003030141c0abc380036080c8181c116
  | 7, 1, 6 => 0x20de060283896c083e8180a0e051e9c1003030141c0abdb8200c05050259a1172c02026060282812e002c00c3c050502583608018180a0e3e386c10ca018180a0e72c06c10030c8181ce000d8203e06028398100303016f40e05397c101303014140970d82006c5030141ce085e80c0c0521039c001b0404c3206073020a6ae098180a0e7
  | 7, 1, 7 => 0x2032060702924c03030141c0a06175c3608bb80c3206073822b00303014140970404c0c05050259ae620400d660602839c0008018180a0e5530003608018640c096045d406060282812e08018640c0a048a9c066402838140d063988101f030141c0a7042b8060602838a4e080f80c0a0e05035c10030c8181c0a75398810130c8181c0a7
  | 7, 1, 8 => 0x45f006190303814ef60d820061903039c00085704c0c0504b020261903038140970400c0c052103818e03030141cc705031dec0803014140908b98810030c818140975e80c0a0e0503418e58019900a0e05031c1003029781c0a06b80010030c8e8140960d8200606028113ee1b0400c580602839c101903038140908b86c1003340180a0e7
  | 7, 1, 9 => 0x1dfc0c050702818e08018141c0a06975c360801818740504b8200606028fc145d7002140c050702818c1b0400c0c0504845c0019188181c0a0631a43608170180a0e74a820da190303814e5f0400c0c0505335efc08018180a0a04bbd99403030141c0a77b02026060282812e08018180a0e055f5c10030c8181c0a8738203e060283814097
  | 7, 1, 10 => 0x2c06c102e030141ce004a80c02060702981183018180a0e0538219403030141c0a70460806060283814e000407c0c0507029836085e8180a0e4e3820060602838158170d8200621028387ee08018180a0e05601c0008018184c0e25b020580602838145d70d82006130301412f66018180a0e05031c1019008c40c0e05380c0c052f03814337
  | 7, 1, 11 => 0xf9400c050702818e086b0180a0e05249c0003250640c0e0535981003030147e0a70d820062e0301408e1b0400c0c05071e9c00080191c0c0a04b0003608018180a4060400d92060702818e08018180a0e1f92dc001b040b80c0504b020065002838145b70400c0c050502524e08018640c0e05335c3608018180a0932b82006060702854247
  | 7, 1, 12 => 0xd80c0c210283818e082880c0c050712decc08160180a0e053800100313818700a6041457a060282812e000400c0c051492d806066b8141c0a06386c1003030141d017018640c0e1c02818e1b019400c0507031c10060283814116fb82006064d838140c70d8200606028257ce08530180a0e0537dc000328014000a063598100302838140d7
  | 7, 1, 13 => 0xb880c0c050702818e030c9900c0e05031cc4bd018180a3f05382006640283814e670407c06190303814e083b2f4060602839c3608030141c1189bd7c100303014140970002006064003814c1f030141cc405031c001b0400c0c0532b02026060283814df70000c3c0507029becf60d8205c0602839c001b042e00c05073000105a0301414096
  | 7, 1, 14 => 0x4a80c32010303814e0801b700c0507029c10030c818bc0e0538003608108141c1160400c0c460702818e1b0400ca00507035d3408018181c0a15386c1003280180a3f7310200606029081ce0302838140d060cdc10030301414096fb80c0c051f82818337b3160061e0283814ef90f8180a0e05031c10030301414098e39a43608018840a0e7
  | 7, 1, 15 => 0x3100c0c051f82818e00040180a0e0892d8060602838140cc2b82006190303815557040180a0e0524a26e580d820062102839c0c05070fc14110638003603028381a0c600020061907029d8c690400c0c050712dc001b0404c42050730200619c20181c0a701a2c0c050702818e08018180a0e0515dc001f02838140d0632f4061903038140c7
  | 7, 2, 0 => 0x6c1003548141cc62160180a0e05031c1003138640c380538003608018840a0960400c320607028bae00030141c0a3d83180008770180a0a04b04c0c05070fc140c70d80c0c050727018e08018170c0e05035c1003030141c0d25b9880605070281a0c704146d4060283814e1f030141c9c05031c00840400c0c05023020060602838147a7
  | 7, 2, 1 => 0x18180a0e0529418e03030147e0a04831c3603030141c04063820065003038142a70d820060602839d8e080181414090696decc085c8180a0e053800360801b240c0e65a86c1003548141ce03030141c0a77831d981b0400c0c050739601003030141c4b7c382006060283814f74018180a0e05031c101f033a00a0e0538001013030141c4b6
  | 7, 2, 2 => 0x400c0c050762014e08018180a0e25c8dca203030141409063800060607028540c60d82006060283850e620400c0a3f05035ecc08018780a0e053800100303014124b6b282006060282812e030c8040c0e1f829cc40801b240c0e053bd83608018840a0e7018180a0e6202818e08028387e0a06845c10bd018180b0305380c0a0e050241a0c7
  | 7, 2, 3 => 0x400dee190303814e000400c0c590502581003032ac1c0a15386c10bd098180a0e77b02006060283896e08018641c0a06831c0c0507028220c873d9810030c8181c0a70400c02060702854e62040b00a0e05035c100303014bc0a2eb86c1003280141c007310205806028fc14e08098141c3f05035df203030141c0a06386c10bd030141c117
  | 7, 2, 4 => 0xd8200c050704418e000414474050502581003030141c0025b86c1003280780a0e70d8217a030301412e030c8181c0a06445c36082880c0c05023800580602838140c60d82006060281044e000d82006062303981003030141caa2dba4c100602838141179806c1003030141ce1b0400c0a0e02035c11040f8180a0e05386c1003030141d4a7
  | 7, 2, 5 => 0x4a82032060702822e1b0404c0c0507031c00620d80c0c051fb06c10030c9400c0e76602006060283814e7d018180a0a04831c061903038140c19b8231203030141c0a7041d99403030141ce000d820de060283983608018141c0d25b9600c0507028220c7041400c050502422e58530180a0e05031c10bd030141c0a4939881003031181c0a7
  | 7, 2, 6 => 0x4a82026190303814e08018183c050712deea03030141c0a06380c320607028540c70f8180a0e0524818e0303014140906831c0008018180a0e30346c3608018180a0e70007c32060702818c08650180a0e4e029c1064030141c0a08b8000c0505024220c6310180a0e1f82822e58098180a0e05031c1013280180a0a04b80010030c838145b6
  | 7, 2, 7 => 0x40180a0e0524818e0001864740e050318b003030141409063988100303016e00a70404cc8060283814e1b0400c0c0504831d3408018640c0e053800260602828120c63104c0c05070fc14e08030141c7308a49cc403160180a3f0538200c05075c0141172f80c0c050502418e080f8180a0a04831c10a6030141d7005380036030c8181c0c6
  | 7, 2, 8 => 0x2b826060283818c0303014bc0a060cdc10030c804740e05386c1003030141c5b74a82006190302812f6e0400c0c0505025c10030c838000a06382026060283ae00a7000200606029c012c5801864020607029dec06028381411063820060602838e0cd73486c10030301408e62018640c0e05031c360801864020607380ca06402838140c7
  | 7, 2, 9 => 0x6c10130301408c1f030e80a0e05031c3603030141c11063822ea03030147e0a77b06c0606028387ee1b0400c0c05071c9c3e060283814110638001005050241a1160d8200606028101ae1b045a8060602839dec13030141c0a063d9810036b8141c0a70441006060283814e08019900c0505025c001b040180a0408b00c0c05050259a0c7
  | 7, 2, 10 => 0xd80c0c050703238e1f098180a0e05031c000809814140906b0214c0602838140c700020060e0002854c580d820060602811c3603030e80a0e063bd826060283a060a7040640c0e1f82822e00041f40c05051f183e0602838140c8e38217a0303014140970400ca006028299ae030c8181c0a04831c001b0400c320e06b0003608018184c0e6
  | 7, 2, 11 => 0x98180a5e0702818e62040b0320607029c101f030141c3f053822ec060283814117040180a0e8182822e08098640c0e1f829cc40303014bc0a0638001076018180a0e6310200619070281ae1b0184c0c0507031c10030c8781c0a06398810030c8187e0a77b00c0c050502418e580400c0a0a04835c0c052f0381411063822ee03138181c0a7
  | 7, 2, 12 => 0x2082060283814c082887c0c0507029c060602838149206380010030f038142a600020068e0c8181cc1b0400c320607011c1013bb0180a0e05382026060283a060a7018180a000502418f5c0400c0a0e05035c0605070281aec063800103c03038142a60f80c0c050502418e620400c0c0581829c3608171400c050738200605050259a0d7
  | 7, 2, 13 => 0x3106c1013030141ce08018640cab07029c100602839380a3d3822ea1303014140977b0200605050241ae08c500c0c0507029c10ae098180a0e29380010030c9a014096018180a5e0502418ef60d820060602811c0003238181c0a063000362e030141c0c60409c32060702822e620d8200c0507045c001b0400c0c0514b020060602ac0140c7
  | 7, 2, 14 => 0x1a41003108141cc000d8200c050724983608018180a04003822d403030141c0a7018183c050502418e08019400c052f029c3608018180a093e38001003030141c7360400c338b0303814e1b0400c32060712dc10ae018180a0e063a103608030141c1170400c0c050712d48e620405c0c0507029ca2bd030141c0a06382026270c8181c0a7
  | 7, 2, 15 => 0x6c102e028381ac08018180a0e05429cc408030141c0a49386c1003340180a0970400ed6060283814e03458141c0a060cdc060602828120c2eb8003608018641c0060400c4e190302812e620d820060602825c10030c838000a153d7c060602838140c74206c1013030141ce003100c0c05210fd810bd03015380a06386c10060283812117
  | 7, 3, 0 => 0xd82006060f01408e08098180a0e050cdd081b0400c0c0504b86c107d018180a0e70d82006060283a1ce620400c320e00029c0013030141c0a873020d60303014840e7018180a0e05031bee007b06c26060283980627250640c0e0538203e0602838150e70d8200773030141ce080c8c40c0e1c029c3608098180a0e04b8200c050702822337
  | 7, 3, 1 => 0xd97c1003030141ce62042980c0507029c10ca098180a0e053e301003030141c0a70d8200650108141ceb50d8200c0507045c10060283814094938003608018643c0e60400c321e0702854e0303014bc0e1f829c36084e80c0c050738203e0602838140d70006c10a6030141cc08650180a0e05045dec62098180a0e053820781903038142a7
  | 7, 3, 2 => 0x2026190302812c000d80c4205070319ec13030141c0a04b8200605070281adf7003b80c050702818c03030141c0a5f031d6a1b0404c0c0507398810030c8781c0a7000202e060283814c08340180a0e05045cb008018780a0a04b822d40303014840e72c0203e060283814e1b040b80c0507011c100602828121149380010190302812116
  | 7, 3, 3 => 0x18141c0a0696c18e1b040b80c050712dc0606028387e0a2eb8001003598180a0960400ca0060283896e1b0400c0c0507335c10ca018180a0a04b8202668030141c0a70400c0c050702b1ce580400c320605025cd21b042e00c05073800101f03014140960400f1a470303814ecc3100c0c051f829cc408098180a0e05380010035681414096
  | 7, 3, 4 => 0x400c58060282812ef60407c0c0507029c3608018180a0e16b800060602978143360006c1003090181cd65018180a0e05031c1177018640c0a04b988100303014140970000c32640702818c1b0400c0c050748dc10030c818140966bad43608018180a0970400c0c210283896e0801c540c0507029c0008030141c0a4930214c060283814097
  | 7, 3, 5 => 0x2078190303814c000f8180a0e0547180003458141c0a0633d810030c81814097000200668028297cc082880c0c0521039cc4085700c0c050738210a0602838140c70400c6e060283896f900d820060602839c001b042f40c054e3020323103038140c70400c0c050702a1ce58018780a0e0537dc10bd650180a9c0538231e030c8181c0a7
  | 7, 3, 6 => 0x18180a0e0503278e00040c40c0e050a98106f018180a0e25b80010030303814c36018141c3f0503418e03030141c0a89831c3603320180a0e0638200c05070282257701da00c050702818e00040180a0e05301836080f80c0c0507398810bd03015380a70407c0c050700014e000f84c0c050702983e64030141c0a06380006062c838140c6
  | 7, 3, 7 => 0xd82006060283a54ecc0400c0c0581829c00511d0141c0a06306c1003108141c0470456806060283814e000400c0c0e05139836bd018180a0e0638200c0507028227a7042b806060283812e1b0400c0c052f039c360801e444205073822b213030141c0a75e87c0c050702818e950400c020607029c0008018141c0d25b0203e06029781c0a7
  | 7, 3, 8 => 0x400c0c050701096e08018640c0a04d55cbe03030141c0a2eb86c1003108141c4b70d822b62e030141ce620400c32d707029c360801864240607384ca00602838140c701cbc32060702818e08019400a0005031c1003250640c0e053820260602838147a70407c0c1e0283814e08018180a0e4e12dca0060283814110638003608170640c0e6
  | 7, 3, 9 => 0x464806060283814e08018640c0e0537dcb008018180a42073820060602838156170400c0c0e1c02854e000404c0c052103981050030147e0a08b86c1003030141c7e7019400c050502418e1b042f4060507035d0a03030141c0a063820061e0283814df70400c0c0505024f4e00330180a0e0503183608018180a0e2eb8001006029081c116
  | 7, 3, 10 => 0x2006060290812c0803014140908c4dc0005070281a1106300036080c8c40c0e6018180a0a5282418e085e8180a9c051e9c1019188181c0a15380c0c0507494140c7019900c050702818e08099400c051f829cc56a018180a3f0538203e03030141c0a74206c108a030141ce95018640c0e05031edc03030141c0a06386c10031b8141c4b7
  | 7, 3, 11 => 0xca02006062c83814e1b0400c0a0e06831c3608018b80c0504b8002605070281a0c6663d826060283814e1b0400ca00602811cc4080c8c40c0e053d983608018180a0e7c982006190303814e1b018180a0e06399c101f02838140d06386c1003bf8180a0e70400c0c052f03814e0801819780507029c06060283ae00a06387c0c050702818e67
  | 7, 3, 12 => 0x400cc805070281ae08019680c0505025c001b042280c050730000605050241a0c60d82006064f0141ce08030141c0a3d831d2a08018641c0a06bb30100602838141170006c06060281018c000d820061910839810bd018181c0a153bd8100303014840e70400c4e010303814e58018141c0a06831c3608018184205023820064703038144e7
  | 7, 3, 13 => 0x6c10032801400c08018180a0e0559dc3608018180a0e52386c06060283818337018180a9c0502418e580400cc80507029c0619030387e0a063988a203030147e0a70f8180a0e0503066e000d8200606028a180008018180a0e46b1885806028387e0a76602026060283814e08018180a0e05175c1019188181c0a04bcc03608018180a097
  | 7, 3, 14 => 0x210a060283814c1f018141c0a06831c001b0400c0a0406b000361f030141c0c63102006500280014e000400d9206050258100303038142a06380eec0602838140c7018180a0e8182818ecc0400c0c0505025eea13030141c0a063bd80605070281a0c70d82006066b8141ce08018180a0e63829c3608018640c0e1c380010030c8181c4b6
  | 7, 3, 15 => 0x400c0c05380259af970400c0c0507029c360801cd00c0502380c0a5e070281a0c7660217a0602a7014e08018180a0e0892dc10bd03014140908bd981003030141c0a70189c32060702818e620d80c0c0507031c3608018180a044e382006060283815967b886c1003030141ce1b040180a0e089c9c060602e541c0a0639883e0602838140c7
  | 7, 4, 0 => 0x6c102e108141cc1f030141c0a04831c0062030147e0a08b25410030c838000a70400c26060283896e085e84c0c0505025c001b0400cac210734b43608018640c0e74206c06060283818e08160180a0e05031c060640038140c19b86c10bd018640c0e7045d42606028fc14e62040180a0e05185c10039b8180a0e05382006061d0141c4b7
  | 7, 4, 1 => 0x400d04060283814e583100c0c051f829c101f280180a0e0538180a0e05045240c70400c4e19070281ae620d820060507035c0008018141caa06b000320607028220c60400c4e19030fc14e620d8200606028fdc0062098180a3f05300010030311814096cc02006190303814e1b040180a0e1f845c0008030141c7349306c060602838120c7
  | 7, 4, 2 => 0x7c0c050702818c1b0400c0c05073bdc000801814000a77b06c1174018180a0e70d82006190303818e00098640c0e0503192a08018643c0e053800102e030141c4b60406402060702822e620d820580602839c101f0c8181c0a0638003608030141c7b60d8202606028387ee0803014140908831c3608018180a0425b960061e02838140c7
  | 7, 4, 3 => 0x400c33990303814e1b0400c0c0507295c101f030141cc405386c1003030147e0970404c32010303814e00040180a0e39845810030c8e81c0a06380006b3030141c0c6018180a0e051f018e58041040c0507029d9403030141c0a063800c4030301414a560404c0c050502418e62040180a0e051edd081b0400c0a0e06b960061903038140c7
  | 7, 4, 4 => 0x19a00c050702818e000d8200606070a98100303014840e513820060602e181c0a7bb80c32060702818e1b0400c6e0602839c10f90f8180a0e0538215c13030141c0c73100c0c050702818e0801864c80607029c00030c81814090632d43603030141c0c7040180a0e1f82924e08b50180a0e05045c3608018141c0906b820060602bcc1c0a7
  | 7, 4, 5 => 0x203e05070281ac1b041bc060602839c36085e8b80c05073800100303260140963486c10060283822e08018180a0a0496dcc408018181c0a153bd82606028387e0a700020063a0702854c08030141c0a049edc10030c8040c0a04b822d413030141c0a7018b00c050702818e1b04144060602825dec62018180a3f053820060602838156f7
  | 7, 4, 6 => 0xf80c32060702818e000400c320a048358101f030141c9c0538003608160180a0e6018180a0a0484418e0001819000e050318d21b0404c0c05073ad43608018141c0d7018180a0e2782818e000d8200619030118116a018180a0a04b8214c06028387e0a72a86c1003030141ce0303015600e05031c10ca018141c0a06bbd8061903038140c7
  | 7, 4, 7 => 0x18640c5e0702818ebd030141c9c05031cd21b0400c0c0504b86c107d018180a0970d8200791030141cf9a0d820060602839c360801cd00c05073800100602a70147a62c06c10060283822e03098180a0a04831cb01b042980c0507380c0c0505024191c70400c0c0e0502454e03030e80a0a04831c1003138641c0005380cc8050702818e67
  | 7, 4, 8 => 0x3100c0c051f828bae1b0400c3206070a9c1003138643c0e05386c100303014120d70400f3806029081ce1b0400c0c0502045c001b040180a0908b020061903038147772c06c1013030141ce08018640c0e05131c00580d80c3c050730001003108141c4b60400c8e060702818e08018640c0e05419c3608170180a0e06380c0c0507028199b7
  | 7, 4, 9 => 0x42b80606028387ee08340180a0a04845c1006029081c3f08b821f203030141c0a7018180a0e051e818e1b0400c0c0502101c001b0404c0c0504b188100602828121170409c8a190303814e08160180a0e05025c365f0400c0c0504b960c4030f0141c0a77b04c0c050702a1ce1b0400c0c3a02811c001b0400c0a0e16b06c1175018180a0e7
  | 7, 4, 10 => 0x41f40c050702822e03030141c0a062d9cc4ca018180a0e05398810130301414097040180a0e050461cef60d8200c0507045cb008030141c0a493988100303014843f7018180a0a04af818e620d820061903039c1173030141c0a08b80010031b8141c4b60006c10030c8e81cc580d820060602825c36080184c0c0502382006191d038142a7
  | 7, 4, 11 => 0x310200c0507028aee083e84c0c0507029c36085e80c4205073820260602838150e74206c10030c8181ce0801c540c0505025c00080301414094930215c03030141c8d70400f3ab3030141cef60d820260602839c1013b98180a0e05386c10030301412cd73102006191d03814e1f033a00a0e05031c1013340180a0a04b8202606029081c3f7
  | 7, 4, 12 => 0x18180a0ec402818ef60d820060602825c00f6098180a0a04b00c0c0507678140c70410406060283814e08018141c0a069e9ecc62018180a3f05397c100602838141170d82006190303812e08018640c0e05445c000303014840e06300010030c800140960006c102e0301408c081e00c0c0e050a9c0c0507028231306398810ae098180a0e7
  | 7, 4, 13 => 0x40180a0e0533422e085704c0c0507025c0003030147e0a2eb0001003030141ca26042f406060283896e9504064620607029cc4085c8180a0e053d98100303016e00a72f82026060283814e03280141c0a06831cb008030141c0a603800be030301414cd67b0200c050702924e08018180a0a04c39c0650030147e0a06386c062e030141c0c7
  | 7, 4, 14 => 0x2006680301414cd70414d5c03030141ce1b0400c0c0500025c101f030141c0a49382194030c8181c0a7310200606028299ae1b0400c420507031c0008018643c0a04b000101f0c8181c0a60d820060507035d8e08770180a0e05031e081f030141c0a06380010a60301414096
  | 8, 0, 0 => 0x6c1003098180a0e73102006060283814118003d8100303014140970006c1003030e80a0e700020061903038140970006c1003030141c1177b1601003030141c0a8003d81013030141c0a70002006060282812cd70000010ae098180a0e6003d8100602838141170018810030c8181c0a70000010030c8e81c0a6001601003030141409700000101303014140960017c10030301414097
  | 8, 0, 1 => 0xb31601003030141c0a8042f4060602838140c80002006060283814df70400cc80602838140c80057c1003030141c0a70002006060f0141409700020a2bd030141c0a70400c26060283814098000001003238181c0a6000003608170180a0e60400c0c05070281211800020060602838149270002006060280014097000200605070281aec7310200613030141c0a83102006061d0141c0a8
  | 8, 0, 2 => 0x20a00602838141170000010511d0141c0a60006c10bd018180a0e7042f59403030141c0a8000200605070fc140d70002006060283815137000200768030141c0a7000001003031641c0a60400c0c050702818e6800144060602838140c7000001003030141c4b6005941003030141c0a70000c0c05070fc140c7000200605070281a5b7000003608018840a0e60000010ee030141c0a6
  | 8, 0, 3 => 0x1880606028387e0a70025410030c8181c0a7005b81003030141c0a731020060602838140c800160060602838140c70002006500301414097042f4060602838140980006c1003030141c0c700000260602838140c6000203e0602838140c70000c0c05070281a0c72c0200650030141c0a8000000c0507028220c6000202650030141c0a70400c0c050702818338310217a03030141c0a8
  | 8, 0, 4 => 0x20060602a7014097000200619030387e0a70000c0c0507000140c70007c060602838140c700000100302828120d6042f4060602838147a8000003608018180a046003d8060602838140c700160100302838140d70400c0c0507028120c800000101302838140d60002006060283ae00a77b0200650030141c0a8000001005070281a116000200664030141c0a700000060602828120c6
  | 8, 0, 5 => 0x10190303814116b30200650030141c0a80006c1003030141c0970400c0c0507028127c831020062c030141c0a8002103608018180a0e70400c2606028387e0a80002006270c8181c0a7001883608018180a0e70400c0c05070fc141180000c0c1e02838140c7000200776030141c0a70002006060283a060a700022ea13030141c0a7003d8100302838140d70000c0c052f038140c7
  | 8, 0, 6 => 0x2c02006060283814df8003d810030c8181c0a7000200668030141c0a700022ee030c8181c0a70000010030c81814096002d43608018180a0e7000001003598180a0e6000219403030141c0a70016010030c8181c0a700000101f030141c0a60000010130c8181c0a60016010030f0141c0a700020060602838143373102006060283814098000200c050702822927660217a03030141c0a8
  | 8, 0, 7 => 0x605070281a0c600020065002838140d7000200650030147e0a70006c1003170180a0e7042f40606028387e0a800000100303014840e6661881003030141c0a8000200c0507028231370000ca00602838140c70002006060282812be700020060602838147a7045d00650030141c0a8000217a0602839380a700020061303014140970002006061d014140970002006060282812117
  | 8, 0, 8 => 0xb73d81003030141c0a80002006500f0141c0a7000217a030301414097000001003031181c0a62c0217a03030141c0a82c02006060283ae00a8000217a13030141c0a700020065002838000a7000217a060283814117b71601003030141c0a804144060602838140c80002006060283814ec7000001003648181c0a6003301003030141c0a70400c0c05070fc140c80000c0c0507270140c7
  | 8, 0, 9 => 0x7b020060602838140c831020a203030141c0a800020060602838145b7000200619008181c0a70006c1051018180a0e700020060602828120c7310200606028387e0a800000061903038140c60006c1003030141c3f77b0217a03030141c0a82c020060602838140c800020260602838140c700000c403030147e0a6000200619280181c0a70400c0c05070281a0c8000200c0507028220c7
  | 8, 0, 10 => 0x3608098180a0e600188100602838141170006c1003030141c0d7000003608030141c1160400c0c052f038140c8001a43608018180a0e70400c0c0507000140c80000c260602838140c704144060602838140980407c060602838140c80000c0c0507028191c77b02006060283a060a80000c0c3a02838140c70000010030c838140d60000c0c0507028220c700022d403030141c0a7
  | 8, 0, 11 => 0x1ec13030141c0a6000200773030141c0a700020260602838140970002006680301414097000200606029081c3f70000010030c838000a60018810030301414097000200c0507028121170000010060283814926000003608018180a09600020060602828127c72c1881003030141c0a8001881013030141c0a7001603608018180a0e731020060602838140d80400c0c1e02838140c8
  | 8, 0, 12 => 0x10ae018180a0e63102006060f0141c0a80006c1003030780a0e70002006060283814cd77b0200606028381409831020060602838000a80017c1003030141c0a70006c1003030141c0070000010030c8781c0a60400c0c050702812cd80000010a6030141c0a67b1881003030141c0a800020fa03030141c0a700020060602838150e72c02006060283814098003d83608018180a0e7
  | 8, 0, 13 => 0x20077f030141c0a7045a80606028387e0a8000001019188181c0a63102006066b8141c0a8000217a0302838140d700020060602838145d70400ca00602838140c8b31881003030141c0a8002f4060602838140c7000200606029781c0a7045d17a03030141c0a80000cc80602838140c7042f40650030141c0a8000203e03030141c0a731020060602838145d80000010bd03015380a6
  | 8, 0, 14 => 0x188060602838140c7005c41003030141c0a7000003603030141c0c6310200650030141c0a8000003e0602838140c60006c1003030840a0e700020061903038700a70006c1003280180a0e7041440606028387e0a800000100328014000a60000c0c0507028183370400c0c0507270140c8000200605070281a0c7663d81003030141c0a8005981003030141c0a70000c0c050702818e67
  | 8, 0, 15 => 0x6c1003030141c0470002006060283814ef731020060602839380a800022e803030141c0a700020061903038140c700188102c030141c0a72c0200606028387e0a800000100602838147b6000202606028387e0a70006c1003030141c9c700188100302838140d7001881003030147e0a7000200c05070fc141170000c0c0507028120c7000003608018141c0d6000217a030c8181c0a7
  | 8, 1, 0 => 0xb0030f0141c0a600020fa03030141409700160100602838141170016010a6030141c0a700000102c030141c0a60400c260602838140c80400c0c0507028191c80400c0c3a02838140c80400c0c0507028220c87b0200606028387e0a80006c1003030141c4b700020a203030141409700000100303038142a600020060507028120d70002006060283814a57000200606028fc14097
  | 8, 1, 1 => 0x7b020060602838150e8000003608018640c0e600022ea03030141c0a700020061903038142a700020060602828120d70000010060282812116001601013030141c0a7
  | 9, 0, 0 => 0x2006060282812c580400c0c0507029c0008098180a0e053020060602838140d7000200c050702822c082880c0c0507029c1003030141c3f053820060602838140973102006060283814e000d82006060283981003030141c0a0638217a03030141c0a70400c26060283814e0801818740507029c1003030141c0a08b80010030c8181c0a6
  | 9, 0, 1 => 0x8018180a0e4e029c0008018141c0a06b000060602838140c60400ca0060283814e08018183c0507029c1003030141c00053bd81003030141c0a7
  | 10, 0, 0 => 0x1003030141c0a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 67
  | 10 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfffc000fffc2aae3fc0f0a3fc01fe00cc033d4f0f078783fc00cf220011100fffc000ffff80003fc0fff220015540ff03ffc880055503fc000a330019800
  | 0, 1 => 0xfffc00088038001ffc00cf33331999800fc3d700ff807fc0000001dffeaabfff03c2888ffd52feab8aaca200f554700ffcc333339999fffffffe20015540
  | 0, 2 => 0xfffc000ffff8889ffc00cf2eccf332700fc00377ffaaafc000fffddff1fff8fffc000880000003fc0fff2200155400003fff00007fffffc0f0a223f154b8
  | 0, 3 => 0xfffc000ffffaaafffc0f0a220015400ff03c28fffc7fae003ff30d1330ccd8fffffff8803d551ffff03af30cf9867ff03ffcfff07ff83fc0fff33301ddc0
  | 0, 4 => 0xff03ffcfffc7ffe3300cf53dff1ebf8fffc02bcc0fe607c000000000300018ff03ffc880fd557ffc000a220011000ff03c28880055000000fffc000f5547
  | 0, 5 => 0xfffc00088002aafffff0002200e000000fc3d700038051ffff000333300000ff00028880c4406003f000c003e001fff0033cfffc6eee3fc00cf330019900
  | 0, 6 => 0xff03c28fffc7fae3fc0000330300018ff00000880000003fc0f30f33306667000000044cc22263fff00af300f9807ff00000fff000003fc00cf333019980
  | 0, 7 => 0xff0033c88004440003f000ddfc0aaa0ff0033cbb304cc83fff000ffffe001ffffc0008803aaae3fc00003fc00000000ffcc344cfb337ffc00cf333019980
  | 0, 8 => 0xff03ffcf8f07d783fc0cf53f3f1e1e0ff00000fffc00003fc0f0a2200f5407fffc33fccc3e661fff8aefa200f5547fffc000ffff802fc03ff30ddffeeeff
  | 0, 9 => 0xff00028cccc6626003f000c1c3e0a1fff03c28fffc7f80003f000c000e0007000000077fc2aae3fc0fff220015540ff03c28ffcc7fa63fff00a3ffff1000
  | 0, 10 => 0x3fff000077763fc0fff3e3c1f5e0fffffffcc03f751ffff0003fffe00b8fffebbecccff777ffc008c220011100ffffc28ffffff803fc0fcf3ff31ff98
  | 0, 11 => 0xfffffffbb33ddd9ffc00cf3ffffbbbf000000033338889fff8fffa200f554700fc3d7000000503fff0002ecce0000ff033fcfcf07e783ffffffffc01ff40
  | 0, 12 => 0x3fff00005dd9ffff0003fffeaa0000ffcc300039111ffc0f0a3fffffebf000000077fc2aae3fffffff3331ddd80003fff3333ffffc0070515dff0aab8
  | 0, 13 => 0xfffc000ffffaaae0000fffddff1fffffffc000fff000002abfaace200f5547fffebbeffffd551fff80002200e0000fffffffff03ffd1fffff3affccffe67
  | 0, 14 => 0xf8007ffffaefa200f5547ff02828880055003fc00cf333319900aae3fff8803d551c000fffc000155470003ffc00007ff82abffbce200f5547
  | 0, 15 => 0xfffffffbb305dd83fc00cf333311100ffffcc3ffff9999c03f0000ccce00000003fff77ffffffc000f30c00006667fffc000ffffaa80003f0f5ddffeabff
  | 1, 0 => 0xff0033cffcc6ee63fff000ffffe0007fffc000ffffa2263fffffff333fdddf001c04177fc2aae3ffff3ae20015440ff03ffcfffc7ffe3300cf53d3f1e9f8
  | 1, 1 => 0xfffffbe8803d551fff8fffa200f5547000154d77fc2aae003f0f5ccffe23ffff03c28ffcc7fa63fff0003333e0000fffc003880f8007ffc00003fffeaabf
  | 1, 2 => 0xff0033cfffc6eee3fc00cf3fff1bbb8ffffffffff07ff8003ff30cccceeefffffffff880077760000fffc0001554000fc3d700cf8077ffff0003fffeaaa0
  | 1, 3 => 0xff00000880000003fc0f0a33001dc00fffc33c8803c4403fc0000333300000cc033d4f7f07af83ffffffe203f555f0003ffc000055503300ff53cfc1e7e0
  | 1, 4 => 0xcc033d4f4fc7a7e3fff0003fc00000000ffcc377ffbbbfc0000001dff00000ff03c28ff007fae00075105dff0aab8ff03cebff007f99ffff0cf3ffff1100
  | 1, 5 => 0xfffc028ffffeeafffffaaca200f5547ff03c28bb005d803fff0003ff3e0000fffc33fcccfe667eabfafde200f5547ff03c28ff0055003fff0002ecce0000
  | 1, 6 => 0x551c00077fc2aae00000001df30aa98fffffffffffd551f300cf53c3f1e1f8ffe3eba8803d551c00000000000aab8ff00000cccc00063fc00cf3ff31bb98
  | 1, 7 => 0xcc033d4f7fc78780000f000cc006600fffc33cffffe6663fc00003fffeaabf00fc003070f8287ffc0000220000000fffc000ffcc00003fff0003fc0e0000
  | 1, 8 => 0xff00028ffffeeafd5405021dff0aab8ff03f3c880055403fc000033330889800fcc03030f8187ffffaefa20015540ff00000fff02aa80000fffc0001ff40
  | 1, 9 => 0xff03ffcfcf07f783fc000a3fc01ba0000ffcc3000011103fffffffffffddd8fffc003880000003fff0cf220011100ff033d4fff078783ffffff220015540
  | 1, 10 => 0xff03c28cc0077003fc0fffffc01ff40001c00177fc2aae3fff000223fe00bf00fc00300038001ffc0f0a3fc01dc00ffffef38803d551ffc00cf2200f1107
  | 1, 11 => 0xff802fffc0fff33331fff8cc033d4f7f07af83fc0f0a3fccffe270003fff00007ff83ffff0affc01fe00ff0033c880c4446003f000ddffeaabf
  | 1, 12 => 0xff03ffcfff07ff800000001dc00aa0000fc3d700ff8051fff8fefa200f5547ff03ffcfffc7ffe3fc0cf53ffc1ebe00003fff44cc7fffffff00a3ffff9898
  | 1, 13 => 0xfc0c300338019ffff00a3ffff9800fffc000ffff888800000c5003300198550010c77fc2aae003f000c00000000ff033fcf8f07c783fc00003fc00aa00
  | 1, 14 => 0xff03ffccccc77763fffffffffff5540fffc000cccc22263ffffffffff15540ff03fffcccc777600000cf000011100ffffc2b880fd507ffff000ffffe0a1f
  | 1, 15 => 0xffcc333ff99bfffff0003fffe00180003fff00007fd1eabfabce200f5547fffc000ffff8009ffc0cf53f3f1e9f8ffffc28ffffffafeab8aefa200f5547
  | 2, 0 => 0xff03c28ff0fff87c03f000ddffeaabffffc003ff0f8007ffff0cf3ffffbbbfff0033ccccc44403fff0002ecce22270000000333008883fff0003ffce0000
  | 2, 1 => 0xfc3d700338059c00000000000aabf00ffcc37733bb99ffc0000220000000fffc000ffff8007c03f0f5c033001d8fffffffbb33d5503fc0cf53e3c1e1e0
  | 2, 2 => 0x77ff8001ffc00cf3fff19998ffffcebff007f903ffffffa200f5547000033c000066663fff0003fffeaa98000000077f02aa83ffffffe2001fff8
  | 2, 3 => 0xff03ffcfcf07f780000fff00001fff8fffc003ffffaaafc0000001dffe0000fffffffcccfd551f300cf53c3c1ebf8ff03ffcfff055503ffffffffc01ff40
  | 2, 4 => 0xff0033cccfc666e3fc0f0a2ec017600ff00028ff006e803fc0f0a3fc31fe18000000077002a803300cf53d3f1e1e0ffffefb8803d551ccff00ac303e181f
  | 2, 5 => 0xff03ffcfffffffffff80002200e0000ffffffffff3fff9ffff0002203e000000fc3d700f000780000000003f000b8cc03fd7f0f079783fc0f0a3ff31fe00
  | 2, 6 => 0xff03c28ff007fafc000fffc0001ffd8ff03c28ff307f883fc0fcf3fc01ff000003fff00007777ffff0003fffe22bffffc000ffffa2003ffffffeeccf7767
  | 2, 7 => 0xaae3ef38803d551ccff30ac2c0e1607fffffffcccc777600000001dffe8898ff0033ccccc6eee3fc0cff3f3f1f9f8fffc000ffffa2263300cf53cfc1e3e0
  | 2, 8 => 0xff033fcfff07ef83fc00cf330011100000144177fc2aae3fc00003fffe0000ffffffc88005550003ff30c00ce4467fffffff8803d551ffff000ffffe0000
  | 2, 9 => 0xcc033d4f7fc7afe00000001133e889fcc033d4f4f07a782abfaace200f5547fffc028ffffee800000000113308898ff033fc88005450003ff30c000e4447
  | 2, 10 => 0x33fcc2b080f8507c03f0f5d13fe89ff0003cc0333019983fc0f3affc01fe4000ffcc333339111c03ff30ccc0e66470003fff44cc77760000fffcccc1ffff
  | 2, 11 => 0xfffffffcccc55503ffffff3ffff5540ff0033cccffe66ffffffffe233155d8fffc33ccccfe6663ffff30e20004440ffffcc3bb339999fffff30ffffe4440
  | 2, 12 => 0xffcc3330019903fffffffff31ffd8fffffffcc0077503fffffff3301ddc00003cc377ffbbbfffffffffffffff4700ffcc3333391103fffffffff3fffdf
  | 2, 13 => 0x3cc333339999ffffffffffffff40000000000ffaaafc000000c0000001fff03f3cffffffefffff0cf3ffff110000000000000002fffc0fcf33331dd98
  | 2, 14 => 0xffffffcfffffff83fc0fcf3fc01ff00fffc33ccccc66663ffffcf3ffffff98ff03f3c880055403ffffcf3ffffff00fffffffff0055503fc00cf330019900
  | 2, 15 => 0xff0033cffcc66663ffffffeec01774000fc0c3000000103ffffff3fffffff8000000000338009ffc00cf33331bbbf000000000000889c0000000ccceaabf
  | 3, 0 => 0xfffffffffcc77763fff0fff333199d80000000440022003fc00cf3ffc19980fffff3c880055403ffffcf3fc01ff000003cc3000011100000030c00000067
  | 3, 1 => 0xfffc33cffffe66000000000cffe22bfff03ffcfcfc7f7e3fffffffffffffd8ff03ffcfff055503ffffcf3ffff5500fffc33cffffe6403fc00003fffeaabf
  | 3, 2 => 0xfffffff88005dd9c000f30c0000eeffff0033cffffe6663ffffffff3c1fde0ffffffffffc7ffe3fff0cf3fc019900ff03f3ccccc77663ffffffffc0f5547
  | 3, 3 => 0x3fc00003fffe0000ffe3fbecccff777fff8fefbfc0fff47000000044cc00003fffffffffffdddfff03ffcccc077703fffffffffffffe0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffc022a800003c24f003fc09fe04cc4b3c0f0f1787883c90cff33339999fffffc0ffff80003ffffffffffffffffcdbfc022a000000000000330019800
  | 0, 1 => 0xfffffc0fffffffbc3c90cff333399990f6c3ff00fd807ec0000003755fffeff093c002255807aeab8aacb755fffeff0dbcc033331999bffffffc8aa00010
  | 0, 2 => 0xfffffc0ffff999983c90cfc466c6676032403f000c8006400000fc00000010fffffc022a800003f36ff03ffcdffe6000003f00007ffffc24f003fc09fe04
  | 0, 3 => 0xfffffc0fffffffbfc24f00088000000f093c00220000003c36f303b9939989fffffffffffffffc012030330c59862fcdbfc0fff37ff9bf36ff03ffcdffe6
  | 0, 4 => 0xffffffffffffffff312cf03c3c5e1e2032403fcc0ce60640c900fc00320019fcdbfc022a480024000000330019800f093c00ff027f81000000ff755fffff
  | 0, 5 => 0xfffffc022a87ffbffffff03fffe00000f6c3ff00fd807effffff03bbb20000032403f000c800640c900fc003200190f2433fcccce66643c90cff33339999
  | 0, 6 => 0xf093c00ff027f8100c900ff30320019fcdbfc0fff3000003c90c03333266660000000cc44e6624000000330019800fcdbfc0fff3000003c90cff33339999
  | 0, 7 => 0xf2433f0088000400c900ff756dfff60f2433fcccce6667ffffffffffe0019fffffc0ffff80003c24f003fc080000f0dbcc03333199983000c0333019980
  | 0, 8 => 0xfcdbfc0f2f17878b3dbcf03f3f7e1e2fffffc0ffff80003c24f003fd5fffef0c00300ccc066602bf9aeff777ffffffffffc0ffff807afc36f300cccc6666
  | 0, 9 => 0xcc44e66240c900fc343a1e1df093c00ff027f8100000000000000000000000000000003ffffffc8aa00010f093c00ff027f813fffff03ffff9800
  | 0, 10 => 0x3f000066667f36ff03ffcdffe6fffffffffffffffffffff03fffe0000fffffffffffffffc3c90ccb33339989fffffc0ffffff813fedfcffff3bff9d
  | 0, 11 => 0xfffffff33bb199d83c90cff777fffff000000011131999bfffffffffffffff0f6c3ff00a800043fffff00ceec0000cc4b3c0fcf17e78bffffffffea9fe14
  | 0, 12 => 0x3f0000199dbfffff03fffffe04f0dbcc033331999bc24f003fd5fffef0000000dd57fffbffffffffbbb39999000003f11137fffc143053402a00010
  | 0, 13 => 0xfffffc0ffff8000000000fc0001fffffffffc0fffb00002af9aaff757ffffffffffffffffffffebf9ae03777e0000ffffffffffffffffc36f303fccdfe66
  | 0, 14 => 0x480027ffffffffffffffff093c00ff027f8103c90cff33339999aae2abfdd57ffffc00000fc0001ffff000000000007ff9bebefbcbfddfffef
  | 0, 15 => 0xfffffff22a8000403c90cff33339999fffffc0ffff9999bc36f300cccc0000000003fdd57ffffc000000000006666fffffc0ffff800003db0ffc03f601fb
  | 1, 0 => 0xf2433fcccce6667fffff03fffe0000fffffc0ffffe6627fffffffffffffff0008040002000003c36f30088800000fcdbfc0fff37ff9b312cf03f3d7f9eb
  | 1, 1 => 0xfffffffffffffffffbeffcbffdfffef000000d0000000403db0ffc03f601fbf093c00ff46ffe37fffff03fffe0000fffffff22ac80067f36ff03ffdfffef
  | 1, 2 => 0xf2433f0088000403c90cff777fffffffffffffffb7ffdbc36f300cccc6666fffffff22a86666400000fc000000100f6c3ff00fd807effffff03ffffffe6
  | 1, 3 => 0xf24300cccc80003c24f003fc09fe04fffffffffffe66643c90c0333320000cc4b3c0fdf37ff9bffffffc8ab200190000000000000003f36ff03cfcde7e6
  | 1, 4 => 0xcc4b3c0f0f17878bfffff03fea80000f0dbcc0ff77fffbc000000000000000f093c00ff027f811406510088800000f093c00ff027f99bfffffffffff9999
  | 1, 5 => 0xfffffc0fffffffbffffffcbffffffeff093c00330219813fffff03fffe00000f2433fcccce6666bfbafff77fffffff093c00ff027f813fffff03fffe0000
  | 1, 6 => 0x551d54022a8000000000003751bff8dffffffffffffffff312cf03c3c5e1e2faf3eb2ff57fffbc0000000000000000f2433fcccc800643c90cff773bff9d
  | 1, 7 => 0xcc4b3c0f0f17878bc24f000cc086604fffffffffffe6667c24f003fd5fffef032403f000c80067f36ff008a800000fffffc0ffee80003fffff03fffe0000
  | 1, 8 => 0xdd57fffbd404500088000000ffb7f3fffceffe743c90c033333998933b4c3f030e81877ffffffc8aa00010fcdbfc0fff37ff9800000fc0001fe14
  | 1, 9 => 0xfcdbfc0fef17e78bc24f003fc09fe04f0dbcc0222000003fffffffffff9999fffffff22a800043ffffffc8aa00010fcdbfc0fff37878bffffffc8aa00010
  | 1, 10 => 0xf093c00ee0066003c24f0fffc09fe14010400d000800043fffff008bf601eb032403f000c80067c24f003fc09fe04ffffff2fffffffbc3c90cff777fffff
  | 1, 11 => 0x55807ac3c90cff3333ffffcc4b3c0f0f17878bc24f003fc4dfe66000003f00007ffdbcedf0fffc29fe140f2433f008c800640000003755fffef
  | 1, 12 => 0xffffffffffb7ffd800000037409fe040f6c3ff00fd807efffdfeffff7ffffffcdbfc0fff7fffbff36ff03ffcdffe6000003fcc44ffffffffff03ffff9989
  | 1, 13 => 0x480c000310018bfffff03ffff9800fffffc0ffff800003c90cfc03320199050410d0088000400c900fc00200010cc4b3c0fcf17e78bc24f003fc09fe04
  | 1, 14 => 0xfffffffeeece6667ffffffffffe0010fffffc0eeece6627ffffffc8aa000100f2433fcccce666400000fc00000010f3b7c3f220c80067ffffffffffe1e1d
  | 1, 15 => 0xf0dbcc033331999bffffffffffe0019000003f00007fffeabaabcb75dfffeffffffc0ffff8018b3dbcf03f3f7f9ebfffffc0fffffffbeab8aaff755fffff
  | 2, 0 => 0xf093c00ff06ff8340c900ff757ffffff3b7c3fff0e80067fffffffffffffff0f2433fcccc80043fffff00ceec66660000000000000003fffff03fffe0000
  | 2, 1 => 0xf6c3ff00b9001c800000000001ffeff0dbcc0ff337f99bfffff008aa00000fffffc0ffff800243db0ffc03b20199fffffff33bb000433dbcf03f3f7e1e2
  | 2, 2 => 0xdd57fffbc3c90cff33339999f0dbcc0ff227f813fffffcbffffffef000003f000066667fffff03ffffff8d0000000dd537ff9bffffffc8aa00010
  | 2, 3 => 0xfcdbfc0fff37ff9800000fc0001fffffffffffffffffffc0000003755e0000ffffffffffffffff312cf03c3c5e1e2fcdbfc0fff37ff9bffffffc8aa00010
  | 2, 4 => 0xf2433fcccce6667c24f003fc09fe040000000dd027f813cedf0fffc3bfe1d0000000000000003312cf03f3d7e1e2fafbef2ff77fffbc0c900fc30321819
  | 2, 5 => 0xfcdbfc0fff7fffbffbeff03ffde0000fffffffffffffffffffff008ab200000f6c3ff00f9007c8000000000000000cc4b3c0f0f17878bc24f003fd1bfe04
  | 2, 6 => 0xf093c00ff027ffbc00000fc0001ff9df093c00ff027f813fedfcffff3bff9d000003f00007fffffffff03fffe67effffffc0ffffe6003fffffffffffffff
  | 2, 7 => 0xaae2ab2dd57fffbcced30fc0c280614fffffff22a8000400000003755f99890f2433fcccce6667312cf03f3d7f9ebfffffc0ffff80003312cf03c3c5e1e2
  | 2, 8 => 0xcc4b3c0fdf37ff983c90cff333399990000000000000003f36ff03ffde0000fffffc022a800003c36f30088c40062fffffff22a800043ffffffffffe0010
  | 2, 9 => 0xcc4b3c0fdf7fffbc0000003755fffefcc4b3c0fcf17e78aab8aacb755fffeffffffc0ffffff810000000000000000cc4b3c0fcf17e78bc36f303fddfffef
  | 2, 10 => 0x33b4c3f020c800643db0fff33f799fbf0dbcc033331999bc24f003fc09fe04f0dbcc033331999bc36f300cccc6666000003fcc44e666400000fc0001ffff
  | 2, 11 => 0xfffffffeeec80043fffff03fffe00000f2433fccdde67efffffffc8bb20199fffffffffffe6667fffff008aa00000fffffc033bb1999bfffff03fffe0000
  | 2, 12 => 0xf0dbcc0332219813fffffffffbbff9dfffffffeea866043fffffffbba199900000000dd57fffbfffffffffffffffff0dbcc0333300003fffffffffffffff
  | 2, 13 => 0x11131999bffffffffffffe1400000000055fffbc00000fc00000019ffb7f3fffdffffffffffffffffe001000000000000007affedfcffbb339999
  | 2, 14 => 0xfffffc0fffffff9bfedfcfffe29fe14fffffffeeece6667fffffffffffff9dffb7f3f228800043ffffffffffffe14fffffffffaa000403c90cff32219810
  | 2, 15 => 0xffb7f3fffcee6667ffffffccea8661400480c0002000003fffffffffffffff00000000011001883c90cff3333ffff00000000000199980000000444dffef
  | 3, 0 => 0xfffffffffeee66643db0fff33b399990000000cc0066003f36ff03ffcd9980fffffff22a800043ffffffffea9fe140000000000000000000000000000062
  | 3, 1 => 0xfffffc0ffffe66000000000455e67efffffffffefdfe7effffffffffffff9dfcdbfc0fff300003ffffffffffe0010fffffffffffe60403c90c03777fffef
  | 3, 2 => 0xfffffff22a8199d800000000001ffef0f2433fdddfe6667ffffffffbe5f9f2ffffffffffffffffffffffffea99810ffb7f3fffceffe77fffffffffffffff
  | 3, 3 => 0x3c90c03777e0000fff7fbfffdffffffffdfeffff7fffff0000000cc4480003ffffffffffffffffcdbfc0eee066603ffffffffffffff6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 62 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 62 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 415 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 415 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 415 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 415 then wireAt i else 0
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
  | 5 => 87
  | 6 => 1688
  | 7 => 3493
  | 8 => 874
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa87947a6a8640c0da2278ce2a22682d7a1f8ee349fa5aff79f36a4059da007c899a73606929e8c548ef611028eb317c78abcccd588d4b34787abeef687a0c22685cd714980ff648b7e2718977db6bb4f7a4a2dd679b6cafb77cb72c47716b5097627bde871eb9ddd65646afc6403262863de7ca157db07b95664a381564d246c55e8eedc4d0bc2944cd75e004ba9d3944b6922134b420c8e496dd0a847c0e65a3cda92fb3c17580f3a04f297393f0c1b377d550c3685e49234af332732dec133327ed9a0287756c2259184cf24de996622e638931c4b9f001bc771ce1b6c52a70e35e3ff0d8b82390c3f047e0c3dfa7309db09ea03b77b1a00df2f26007b4b3c
  | 5, 1 => 0xffead2d5f9ebae8cf93444cbf7b71cb2f587db7ceacc2411e860f325e322fa65e1e2ea60de580b2fddb10104dceb117dd1b11efacfeb57c4c78408d3c4035024b8d70ca5b6eed59cb5ba84a6b45fded7b28ef75faf1f9ea9adfc631c
  | 6, 0 => 0xab8d7b40a7854df0a6ac5950a5cc6ef0a5702b30a23dd510a058a5009d61b6709d5ab8409887061091b5e6b090c0b1d0902167108d7f62e088b9c37086be08e086ae8f6085c73e4084687ce081ce4ff07f26b3c07baf99f07afc1ac07785c61073fa10a0703ac2b0702bdb006e8e2c806245a92061e846305990d430588c934057edfab055323a5051c37b704ca549204baf98704a19d21046aa921042b60370418c0ab03f98bc2036395010348ace50336944e02f06bd40279de260258faf402537e1f024a0205020b99dd01cfdee301c57b5701c4834801c2de77019d86f8015b8838014872f400ccee94008cb68b0076e39b006ac78d00346c85000f7f4d
  | 6, 1 => 0x140f2c7213eb40de13d552ec13bcc61c13b98fff13b70686132fc29c13060ab112d5f09712c9ce0512bedf7a12b4ecaf1227f72311d0d96d1110513d10fd06f810f7781810deba9210d9f11710d4193910d141fe109a170e109840da109231f3108d2ef0106c985b104829731047d286101ac3c80ff5ac130fb4d4270fb28dd10f8659650f6b2c8f0f503cfe0f4b7f560f407a3c0ed037d30eb1975e0e61065d0e58dfaa0dea18640dbff4e60d644e110d587b960d0dc8ec0d0aaccc0ce2f2fa0cdc88330cc42d5e0cbe03f30cae0d710c9261c60c5be1980c578e490c4b6fa60be6965e0be457110b759c260b697d6d0b3a18e20b34bfd80adf3ec50abd53d0
  | 6, 2 => 0x1fe9baa51fde28751fa5d02c1f90264b1f6134931ec1db811ea7e76f1e90bd9f1e800abd1e761ca51e6d9eed1df611d51de52b521d82cd3d1d1a56c61d1321901cf514841ccd84381cc77e8a1ca4ab141c9480be1c32a7581c20a7001be6d6b51b8176e61b177a501acf6e3b1aab0e221a8cd03f1a8610df1a612f3d1a2c019b1a28d89919c3a55a19776d1f196ca7cb195c3283191e828419150de81909f3b318a79c2518125066180bbfa317f01eb517ace86d177746df175e167e1725f12316a2ab74168a082116597d23163ee16815ee6c3615b151a615a838b115972b6e158d38a315731abd153a047214887efa1482c62e1469f1a514672cb314230f88
  | 6, 3 => 0x29de3782299f1e26298a0e0a296c170929685c022947837928f13aa928dd6d6c28dbca7e28d42aad287debf92877c28e2876b755286ceb26283930ec2809cfe6278d8b4527758ce0272ee6e72718c40626db24d926da533426c5dee72698892426335f5e262f46852618eeb5261362bd25abbe0d259f769a258a0daf2560e4f825247027251116c2250bb38624cddb2f24bb5570245903c3244b149624290f712421da3b2402d8e523c2d767233ec40c232148b1231faf7322ed4ba922e8d00c225f40f3223980872238cace220bc6df21fd2f8721a76adf2195a08c213fea012120052b20ea8b7320d764162048ebd81ff590c91ff2a2ba1ff2102c1feb6d84
  | 6, 4 => 0x3342e2e63316cea8330864a333059a9732fc7e7c32c0a61d3297d7d3326e74053254692432485b9d32301f68322895b232124cbd31f1b50c31dfd5b231c8f54031b4bb66319bbac530fa978930ecdbf730b9362330b17a1b3081708d2fe85a292fe1eb8f2fa769322f790ebb2f5711392f4c27a32f49b48e2f446cbe2f1e33df2f1da5932f1607bd2f14dd212ec611c52e5adc162e2ecac82de9eb052d967d9c2d4540af2d27a7602d2392b82d0ab1f02ca3e9682c6f9da32c49295d2c45e7eb2c225dae2bedc5d12bdf030a2b8f179a2b4f69f52b12a0a22afc2a3f2ae8a3782ae32fc22abe31a82ab3b9702aaee2cb2a4c7b362a47a3d02a0d875729fe92b5
  | 6, 5 => 0x3c07c4dd3bcc4b8e3bb28d163b662b8c3b2d0ade3b2ba6703b01737d3aa86d9d3a835f6739d6d79639cc79d439cae7463981d6d23962b99b394f27183942ce693916c23338ecccb138e67e4c38dee90f37e2012537e0547037d021a937ce5083379a7acf3795ded7378eaa3337887a153782646c374d3922372a3b333718b0ca371861b53703b4ad36f539b936be49ba3686f27e3684d47c367f527d367f0fb335fdb20b35ef20c435ebfe2135dd867f35b6a56d35ac75f9359553413509b53134fc6e0d34de24d234bd92e334b1b3d934a5d147348add3634702ab83462e0c63459aef9343f338f3435ed883428210f3425479a341cedc5339a84403381b392
  | 6, 6 => 0x4515a4e944e9f5b344c7bb1c44c698cd445aac6c444b5482442d3e5443f79a7043d6b92f43cfd02243bb1fb4439b7ac94330fd7e432f65294313fcd2430754ec42c7b645429c46e6428224a84280323e427a8bbf426a60974253c623423be0fc4221703d42113a804203092541b5495e41826078415c31d1412982ce40e77ec1401dbc004016a8403fbc50513faebb4c3fa7e64a3f99636b3f8dd92d3f38ee8c3f373c643f0f685b3f082ffe3eef8d6c3ededa543edcd11c3eb17c733e83a7693e6e132a3e0f32cd3e0c31803e055b533dc299f73db1d30b3d2e4fad3d2c4ded3d0af6d73cf5e3d93cf33d923ce774a63cc117773c3b058f3c3297763c124471
  | 6, 7 => 0x4d9f91bd4d9975324d76225e4d52f8644d0fe2684cfd61b94cc88a4c4cc343f64cb9add84c58674c4c02f4b54bfcf7b04bea62a54b36316c4b32e1e84b301cf64b14d1164af8559c4ac7970b4a85b65f4a28c3a049f37a7b49e161e449a0f77c499ee0da4992be48498899ad496c7361496931e649621bfa495ab5b54955725d493fb5a748e58c7a48deb8924899c9b04870ceb4483ff95b482009a84802432547e2fba247dcf64447c5f0db479a32414787814f474b86e3473fe44546e3b40b46b69ef5469dcd85466924ec4668f618466769b346341cd2462d02084624d83145f3489e45c4616d45b3e406459c0cd8459882c0456b3530452c0c9445232a8f
  | 6, 8 => 0x568ac96b56812784564852af562a24d655defb2255dafeeb55a8d8d0559e7544558763e854f9274b54ef863654bf90f254ac4700548cf9b353ff44fb53baaf1453b3078f539d20245387d2d2536d6fd3536c430f536b20c0535293845333b2bb532cafce5306af2e5289c709527c0f4d5267297c52242f6251985e7e519642dc518c755f514f0122511305de50c40aee50b611dc509d4e44503948c54fefea444fc23a494f4be36e4ef75bee4ee83b0d4ee7389f4edb40a94ed4afe64ebf839c4e9b687f4e7d149a4e695ed14e5ffcbe4e5a38bd4e4b60e54e2d657f4dfd3adc4df6cd324debbefa4deb31674dc9058e4dbcde6e4dbc9e274db9c2c54db3f04e
  | 6, 9 => 0x625a42536242053b6214991e61d9cf5661b193bb61a85c25617316406123e49b611822f360caaf6d606f42a85fc1d67d5f3c4d2a5f0037915efb7d265eb755875e2d01575df57b305d9d67645d8e50585d46aa885d3315db5d0484b15cb7917b5c79ee345c5f338c5c3ecf5d5bb707345ba39ea55b7f1d505b6204cd5b54550f5b1531f45b1404d95af1ffb45aeaca7e5a8a78315a785beb5a7232805a2cc3f45a11148a5a03089359cf3f5f5986e79859091f71590857bb590270ca58b1494258ac932658a4fd8f589f25b158901a31588124c45876c138581efdbd57ec099357c7f6495797a3cc575532cd574e865e5738c89656d8347a56b9e81456aa5b50
  | 6, 10 => 0x6b4b85036b3c127a6b2a84696b098d316aba7bd46a5e31556a5796a36a5370716a5094cd6a1cc2606a03f52d69d154e669a6912569904ec969899660696725d26955a1116951ac2568db5e16685c6e2d683af68c6839638a6813f8506806c57568009b7367ee548b67ea1ea167ae2a06674ca3c66737a7dc6733f57c6733223e671453ae66b1d0ff66b14a6c664a7a62664a29b6661d0848661a281665743888653d59ad653c621564f0b7ac647457d264648ed96424ceda6402fd4163f097a363e1ccfa639418666371ddc2636418e56341dc2263388de663164c4463045fa462ee4f1262dd466262d8cb5d62cd95c862c582a062af288e62adb87e62603772
  | 6, 11 => 0x761cdd9b76066d947601decf75a7ca97756c313e752c734374bbb44474a7e396749c8a0274867f4574758db07443e456740bdf8c734b4dae72fef25272ef6dca72c1ec46728e6272727c0bc37277645f7243d4d9723ee3757221156d721dfa4d71f496b37181ce557177db8a70d935b470c895ac7079a0e97064020f704d62967048f871704395356fbff5d36fa1a96d6f5ac7b56f1509bd6f0d190b6efce6786ef970426ed9c95b6ebe91926eaf98a36e90ea576e47da8b6de1a10d6d9722a26d7516a26d5c5bc56d3a59d76d2ca9456d1dcc316c9a03236c91467e6c2e19146c1c778f6bda43776bcf3dbd6ba55db16b7aa41c6b6249ff6b5c0c8e6b4cdb95
  | 6, 12 => 0x7eb41dca7e9ba62c7e6df5507e613e5c7e54a4e97e0776c07dd684707dd1079b7d7f8f387d5d0eb67d34b5237cf8a2fe7ce4f4d87cd22ef97cc5fc707cac1d017c9e395f7c8d51b07c661e2a7c6173037bf46d177be851097be6dbbb7ba8071c7b35ce717b3424817b27c8d97afc5a777af883207ab6fefd7a9d76287a98c0657a840ff77a7db1137a2752307a1fd69779edb07c79be123479a4c7f0799401b8797ed1357962f6f2794ac51579345de278f7f86478da2ac378b5b080789e77a97897780d78310b0f782415f178240e8377d78b3a77cbc24e77a5651f7775a612776e65347741813577188e517706196e76ec128576e8e983769aaf14767611b1
  | 6, 13 => 0x880feb42880f0f4387f12cb487d13e0487c0449a87846d8787799777875d8dfa874b1cb587191cef86f325a286bf5bc386b9f3ba8614d3b185fe4e51858313cc85483074852ef1ec85281c19852329008518e0c085093c9e84bfbd7584b6ff16847f9fed846e4bd084626575845997cf844379378440503583ea604f83c3ad1c83be8d0f83a23d2d839fbd4d8373aa1f8321578f82f9832882c5e7f382be7ae08280472c826bcef78230f0aa8200577681e3df6c81d9eca181bf78128115682e810f3ec3810b98a480fc692780e85ccc80dc303580d5b09b8069b93f80565904801cb2438003ba847fa5f8127f7560ff7f39bef77f2019eb7f1a54887edd3ffe
  | 6, 14 => 0x9208fdc892064e7b91de223791db2e5091774a66917480e2915dcac0914fe468910bd74a909aff78906bfd5f904fd7db904a6b469042beac902d5b0c90004faa8fd713b68fc335a98fbc8f668f5c3f0c8f51b47a8eed3c198eaec0838e953daa8e62c6258dfb372a8d18d41b8d181fe48d1506128d0ac3398d0646ed8cd5ebcc8cceb1fd8c83f89b8c78e2518c7501948c70e8d88c5be1158c577a938c5726068c43bf138c4297358c3f56b88c1f60708c1beac18c17a08a8bf2842a8bf166dc8b8622af8afce0bc8ad191888a8b6f578a4dc14f8a16b9ce89f5a01189e863db89a35a4889904c7b8965372889521f4588ed1fa588add6bb885d042a88263da4
  | 6, 15 => 0x9c8e36279c7227e79c0552589be26f4e9bbdaff39bbca7d79baf4b2c9b8406529b7b9e5b9b79a2c69b2ba8639b2521f89aa8ebcf9a70e2ba9a201cbc99eb286999233296990c7eae98dd8961989e750f9876725698729e009857c97098535c6f983c068398376fc097e1941497df0c9897b030d49779e6bc975e90869750851b973cdc4f9716021d9703dd1496534ff1963432ba960a59bb96053d6d95d1ada795b0622e95a66215959c81e3957f7d7c955bc7c29559bfc5952710f09511974f9507a68794f5f19a94b37a4494b1cd8f94a19ac89464905b9410079893cca40c93c6ec7c938081be9377b418936c406693392e0d932823cf92a37a9f926c8ee8
  | 6, 16 => 0xa51ca7a2a4fc1fe6a4f182c7a4e9a085a4751f1ca46de408a453f69fa42eb523a3fb7575a3a4ce13a350e64ea32705eca2fe7b27a2f65150a2e496eaa2da981da2bd0c2ca2a9af4fa2964d82a29054a8a256e95fa24c00c0a24016ada22facb0a21c3c0ba1ee4cffa1959814a1232981a1198510a10dfefda0ed38fca0bf4597a0b5fdf9a03f8b17a03d019ea029c85ea00f492ba000de489fa6bf909f64b6dd9f62151a9f5760bc9f42fae99f29364f9f07bb539f03e6cf9eadf23b9ea95a049e8e2c509e6ad5259e69ce5e9e2dbe589df309729dc1a8b89dbb069f9da0f9089d9911b39d83ca5e9d6591c79d643a469d13f6189ce633969cbd6d7e9c9d8ea7
  | 6, 17 => 0xade3a625add6a1b3ad9cc5a2ad78166fad5d5f2ead40f3b4ad3432bfacd99b96ac7db598ac5be4e7ac420587ac3f37e2abe9c4a4ab99d814ab5f537eab282316aad49ab5aaca3729aac73e0aaaa6fe25aa85696daa852882aa1769a9aa143df1a98398f3a9773c2da9771513a9708d75a94d0b44a93e4e04a93194d0a91fb509a91d09a4a90f5829a8b1c6dca8a450bfa887b98da831e22ca829c4eda7e64a35a7c9cebba7bb4ddfa7a225f7a772bcdea71c59b5a6f5219ba69ef039a69872bda67d1a07a6661967a65948dca6305aeaa626eb7ca623b7f8a5ff9715a5ca04b2a5c26085a5b2e411a5a86507a5723b8aa55b40eca559da9aa52a588ea528a9ad
  | 6, 18 => 0xb6ee62cbb693826fb66ed010b66b8bb7b5fbb771b5da9890b5cee40bb5a63041b58c69a5b57d0e0db55a25c5b5502b78b5359e55b4ff604eb4df2618b4c057e5b452139cb42e0a14b3ffc8dfb374ae85b36ec320b3593b0cb3136853b2f6302eb2b1414cb299b370b2896d43b258df3cb219bac1b206da24b1fcdbf9b1de551bb1c99e09b1c54abab199ecffb1987754b182b1eeb179c7a8b15e33afb13c9edfb1342ee9b129cb5db0defedbb092d4f2b06e9943b06d427ab05e1bdcb04e3721b03ee8f2b03dbc2eb0118e1eafd73875afa5aa8bafa2d116af81c9c5af606850aeef14f9aeecfec6aec02b60aeb9fd09ae722408ae5ee0cdae0ed249adf958a8
  | 6, 19 => 0xc3eae3b2c3b1e833c31ba2d5c3184186c28fbb74c2211295c18c4bafc1199654c0dfaa11c0b8958fc06c4a8bc05fca4bc04356e1c0359204c035039abfc8ddfebfaac7d0bf8eb4d8bf7523ecbf72a266bf434a01be93742bbe70e360be631743be3dda44bdff3c05bdfdf51cbde92b22bd8092a1bd72d70fbd68f4d0bd2750a1bd15572dbcd5b388bcce6738bc934f9cbbafbfacbb40d747bb018637bae78f97bacef56fbacc42f9bab4c5e0ba8ac511ba5cc9c7ba598f6dba2f05efb9d5fdd0b9c6aebfb9b88f02b9b32cc0b924c2f7b91592cfb8d51384b8abd929b8688b53b863fa9bb7c5596ab7987886b795b394b745099ab734dde3b703ac90b6ee981e
  | 6, 20 => 0xcd596064cd4fd068cd15e7faccffac12ccfd22fdccf2ca85ccec3d11ccc26fdfcc795271cc43ab06cc38057dcbf00133cbe9ecc4cba2afb8cb8a8ddccb8a5236cb8111c2cb6beadbcb6a8b0bcb42919ccb391579cae5c6ecca58b31cca523962ca1a7e91c9981b6dc96b7c42c93a27a3c8fc963dc8e82436c8d081e0c8abe78ac8a44b06c88d6be4c86c96d2c86a45a8c862f4afc8373754c80c1e2cc790e7f0c74aa50bc734eda2c7152750c702a8c2c6f01574c6ebab11c6a003f9c69e3414c68404a5c6452087c631ba9dc5e416d2c59cbd4bc5680768c55eeb60c4eff10dc4e12339c4d21492c4c37536c48632b8c4725917c42a5ccec41bd9efc417532c
  | 6, 21 => 0xd7d13b2cd6e9a000d69b396ed68258fed66853fad661a58ed639ab6ad62b055dd622b6a2d60998b1d6071225d5f81b1ed5ef2cfed5d4bc3fd5c97183d5ace93ed5957c62d5927251d540d39ed53a1283d51fc4c8d4985496d476b411d4329c49d3d56981d3c62a58d3c2ed7ad3af649cd39c8739d32ec631d31fcf2ad31f8632d316e10ad31429b3d2fc704bd296ddb4d27943b6d266dc14d2526e28d239df1ed22b0b99d1fe0d69d1c5a1a2d171a6f8d1085540d0e8a551d061f1fed0562e41d0470ebed045e814d03e2045d02ff431d0200eb4cfd56ef1cfb5a55ecf69f642cf54d149ceab3a24ce42d6ffce1dc8c9ce1da019ce172a59cdd2383acd830333
  | 6, 22 => 0xe1284535e11d910ae0f3df85e0e2663ae0caea52e0b2410be086f69edf4942a5df299cfedefad26fdeaa2a7ade92befede5a2d51de3480bcddee2986dde36ecbddbc46c3ddb9d5ebdda9708add460a4add277413dd039b48dd033ff8dcfacda2dcf87b18dcefdbbfdc9a1694dc4c820edc02a0d6dbba730adb92675ddb8dfd38db6dcae3db5aaafedb4594cfdb2c04c2db030fb2daf33047daedcd0bda6dbe56da4737abda3fbdddda3d7edcda2e87d5da2281aeda19d691da0b28f6da026e8dd9c76b6ad9bf4193d9a3a818d96f9af5d9632627d9570617d94aa282d9493f0ed92490a7d8b09f57d8415a78d82cde3ad82c76d1d81ae453d8074790d7f777b0
  | 6, 23 => 0xeade08a1eaccb049eabc86e9ea929339ea7a6ff4ea53a415ea214d14e97ffb95e945c1bce921cf7fe9153832e8f2e84ee8ecbee3e8e49188e8d9e541e8c709a1e8b5c59fe8b0117fe8aa32c1e8a7455ee8341b1be8168eeae800842de7ec6d60e7e08718e770c596e7378986e707d935e706ac71e7058a22e6fe5703e6ca6511e67c6747e5b16829e59a4bdce56290e4e5498edee53fc161e4d7c28ce4ada8a1e49cac36e4769927e4743979e466baede458c67ce44106b2e4136412e3f61f20e3eb8413e3e5b9d8e3c61d80e3a33646e339de26e3311f07e27142eae267756de253cd1ce247227ae221aa09e2218e99e1c6ddf4e1989ce6e17c7701e14e59b0
  | 6, 24 => 0xf39d235ef397577bf36996e1f35c3fdff3494bcaf3277f36f31360dbf2e3ca36f2c11dc7f2a326c6f2943e85f2846906f26672fff2395103f22ea55df22d40e1f1fdf85bf1f32301f1ecc14cf1b4fbb6f1aed24bf17f684bf1750596f1419069f13d3433f1255413f108d86cf0f78c6ff0e113eaf0deda81f0b33849f0aac9f2f09eee13f09e1d2bf02d9d93f01a137ef0173cb9f006fa02eff99ceeefcf98e1ef8c03b5ef86ee2def84ff26ef517096ef3523a6ef2b7e91eed68657eec80053ee5ee79bee19e8d1ee12c54dedb65495edb36c6aed9b83c9ed72202fed4c8aeded2150faeccec6e0ec97d44eec7e4d77ebbfa004eb9f5595eb9e1ad9eb21a077
  | 6, 25 => 0xfd76da79fd20ee2dfd0400cdfcdeedd5fcdc5496fcc1ccb5fcc09be0fc27dba3fbcd83a0fbc3f7b9fb9b04d5fb80c5dbfb7f6b5afb5fa56ffb4e554cfaf2ea7bfad11a49fab74873fa9da367fa7c0257fa545f83fa3e2c7cf9e49318f921ba41f901dbacf90141f2f8fd18b4f8aa5e9ff8a879e7f880c44bf86fabf9f84d177af84becdef8351437f829a67df827ae2cf81bc2dbf80adb2cf7fd2182f7defc7ff791ebd3f790e489f7560a7bf74e7a6df74462caf70c4724f6fe8247f6c99846f6c159f9f6b970f6f61dae62f55cc843f55bac38f539d3a3f524d58ef4fc176df4cb6ef5f4c82c48f49b58e2f457b43ff4426c57f42cb1ecf4158027f3f14c52
  | 6, 26 => 0xffe6185cffbdd9b1ffb73292ffb5f004ff74d7cdff3ccf3aff334de9ff240698ff1d46c9ff1593c9ff002797feedb52afeec4facfed22586fecf36c9fec3e67afe702700fe6e9466fe43b8d5fe26a140fdf4a2a0fde95873fde93dc1fd90beb6
  | 7, 0 => 0x458ae0704297839041cbc31040ee78f040548760404f84603f28e3f03eaa8bf03ddb4b703d42f3f03d0d83403c0f45003bc375b03bac9c503ad58cf03a9625c0395147d037feef903702a8603494a340336944e0331cac6032ca92b03255ed00311c44902b1aac402afeddd02a36d9d02828f6e0263fddc02428f47023e56a5023c57310229321f02253f14021dfac801f9a20601eb815801be086c01b60d1501b3c5c5019520ef01925d2d018e690b0188bf720173fc52016df37001417d7101387c5e01271ba70118105d00fc658000fb7f9100f5f67c00bcc88900a0b27c008e8ae40068b81b003d46f1002f482700284ad20025265100242408000f7f4d
  | 7, 1 => 0x88051fc087d45640859fcba0858cb6a0835910108165c68080df7c00809d37408028ac807e972c507cb813407c8d1c207983db6078e9574078c5152077a6c370766c93f07609fd4073fa10a073f3580072330e40702e55506f02b1e06da0c8306d1977a06d133fa06afd4fc06a947f1068d4b130687df060672c3e8065d11f006487f4b06465de5063a8b9e0620bd3c0609d93005f81c9c05f51a5005e09f5605d2cb9505b2eac505ab6a7705aa94bf05a43f9e0581b0c605800c510573298d0563ee9c0560aa72055e89bc055b94ea0540afd10532d237052c63330500254e04ddb5730499b2c104943b9c048a6e1f0479dfb404715e16046aa9210461af31
  | 7, 2 => 0xc7ef5830c7e4ac30c578e490c4eb6810c3025590c2ff16d0c2d1daa0c20d2270c10da480c0600430bdfa0850bcd61570bb7eabe0bac83940ba9e6860b9d7a580b9899110b77d3700b7680840b4d58720b0ddcf50afaed940aea02530ad98a7b0accc1990acbc8520abbeaee0ab3f5760a9cd3050a87be5c0a61674a0a5db90d0a5222730a3f15330a38ebc80a3643350a17817409f7460b09d41c9d09a9e36e09a5fecf09a5801e09a2b5fc099aa7e7099a7b44098a34cd097f42550971ca1b094b711c0945f34c093930600918ed400912ab750901138908f9093008f2644d08cdc9ff08cb9ce108c04d1d08aa557f089658ad088b9c37088669570883b66b
  | 7, 3 => 0x109aa94310931f54108dfb00108daa1e108beb8e107fb85f10737b161068fb73104dd56b10391595101cf3100fef386f0fcf05c80fcc143d0fb89c5c0fa21c940f9f8c4e0f998de60f83d7b30f5e8c8c0f52f7e70f4449ac0f27162b0f08714d0f05699e0efe0b3a0efcde790ea73b9b0ea5ad4b0e7b5b730e78c9aa0e5b61820e5a0b6a0e5684bd0e4dee2b0e4468b30e43a0310dea18640de5c5b50de1de8b0de050250dde4b6f0dcca99c0dc257af0db6ae630d8687440d7454fe0d6773300d5babb30d4fbf520d4c96070d4b6ee40d47c3920d4180e80d39b4950d2f75e70d23212a0d16ec7b0ceaf2070cd1b97c0c9600b60c9069710c8fcf4b0c8c3c3f
  | 7, 4 => 0x15dd810b15c5698315ac8e7e1585b98815653d6815613a2615598cad15522f70154ef3781548cb7615395a0c14fbddd214e20fca14b7c4bd14a6cc4314a0bc1214887efa145b12dd145317e41441040d142e49d61425a5261419704e1407416d13fda56313eef65413e81e5613b98fff138177d51345c7c5133bd6551311618912f594ea12f53f0412e4a74a12dc1a0212c2494212a62bda1290e8501289117b1288b046128628ed127d3d8e1238dec21231c29f122391de120497431200824011ff621f11b80c6111a63a90119e2c7b1185825a1182c6e9117fb2ac117d4039115a8b5e11514c77112ed0b1112d3dbb111b7f22110addc810c7913810ab6a75
  | 7, 5 => 0x1a41add11a3f53a11a2448241a0fd8341a00dfab19f1274919ed676819e4ba8219d6e25419d3606619792341195e483819570811192f3fd6191c8807190ce7aa18f5929718f4e10a18dcd1c218cd0d01189eabce189a75c218917f94186b8f5c18601674184e84e3182077a4181b6ec8180e465a17e2109e17e17fa417ddab7317bee38a17bd685317bc20f017af592817a611ad17a485a01783d36c1782dbd4176707ad1751b7921747ce40172babbb172893b71702826616d5f15716c7550716c4ecbb16b0e23816a0d74d16936a43168319a41682538b167ebc1d1674e95d165a0db71635ced6161b6076161ad83316144504160913421607502e15e3d4b9
  | 7, 6 => 0x1eb85a291eaefdcf1e9a33da1e99e7201e85d81f1e84ebd11e83ac2c1e82e74f1e6e6ef41e1b2e8b1e05f2111dfba7131df8bf6f1df5c4f81df400891dc98a3c1daf8ff81daa88951da47ef71da33ebf1d859dc01d844cf21d69801d1d64beba1d2535041d225e6e1d1ff9bc1d1a31a91d134ea11cb7f2231ca7f7bd1c970e8c1c54452b1c3dc4361c3b866a1c36942c1c198c1f1c146a841c0377111bf985a21bf4d3fb1bd07d241bcdde8b1b8240731b77905d1b6452c51b47721f1b10f3781b0cee2b1b01564c1af8c3981af585161af0de741acbd2a21ac1d9641abce2391aa0a2381a9a638c1a946ce41a8dde0a1a81704b1a812e9f1a583b2f1a528cec
  | 7, 7 => 0x237b121b2371f15e23457a66231faf732304dae022eebb1f22e36ade22d2ad7b22b7fe0e22b1a1ff22b12ef0229b1a9e22971076226708832261afbb222a6a2d2220166321da66e821da3c2021d6d25821a80e7621a141742191528421914e6a218a64562161cccc2156469b214a42e32146bae8214525f5213fea01213b8299212bd532212aa4002125b167210940e420fd3a8320ea4c2120d7641620bac5ef208cb324206d00e3205de9b42051b98a204cfb9c20044b421ff8840e1ff253b41fe518381fd1f4941fcadddc1fc587ca1f90ec081f865e5b1f7674491f73ab831f69c4671f2f304f1f25c4b81edbc3051ecad99b1ec8b1a91ec8714f1eb90690
  | 7, 8 => 0x28ab8693289b69732898a3ce289037b828708577285eafc8281e7a94281da14c2817f98f280ef3e6280899262803e48427bf8f0327bcdd6727ba96aa2794709c27872db9277194f4275edabd273c4f3c27360ac126df479926d06c1026c8057926b60929269e6fbc26716826266ce79725c7bf3b25c57f8825c5372925a2fee7259918d02591c76d25897ae425838850257d279f2571cc68256c50fc25651281253426f524f7543824df9f9524d0b13d24cde72424c4815c24c358fb24af1e4c24a4de902494566b24805a6a246bc811245dbecd243a18c024394782241a19e723efb98523e18cd823dff6a623bebf2123b0b5072399309c23949ba323941853
  | 7, 9 => 0x2ceadb072ce519742cc710002c8637172c7d24fb2c39acb42c35d6762bf88c202be357312bd7f9582bd487d02bd14d9c2bc312f32b93415e2b85f8632b811fed2b73b5672b70efc22b6d142c2b67fde22b53e7822b48fefa2b411ce62b3290202b2f03cf2b18b8892b0b53372b08aee72aff1c0f2afbe5a92af6c6882ae3339f2addf1cc2abf74ef2ab0e0152a95295b2a71985b2a6a88422a5f79ad2a5af2ea2a3e98622a14a1692a12e8b729ff93fd29ebd86a29e3d32f29c9cb4929c62cd829bfe79b29a256b9298901d7297400f8296a6fd9295b5b7b293c0fd5293af78029354f5d28ef1db128e07b2128d0eb4928c5433128b6c72128afa33d28acf73c
  | 7, 10 => 0x31c427d7317940ed316e3c873123b9bd30fb29e030fa978930f9efca30e8222930c0ac5130af0b2730aefd9e30ae889130a3e249309c69e33092718e308a8d7e306461c7305231523033c9c62ff0c8502fea18ad2fe2ed982fd4ace72fb4080e2fb342932fa75c792fa0d4092f7b6cba2f56ff032f33f4072f23f8c02f0c6aa62ef501342ee9e7722ecb96122ea6e4492e80ed852e7449d82e4116f72e36b4d12e2ecac82e20d3d72e1f778a2e11824d2dffefc02dfd8d012dea309e2de39f2b2de0fadb2dde0e0c2dca65fb2dc41def2dbe6ef12dbb7f932dba570b2db947482db8ca292da1094b2d8a2b0a2d42d4362d3b57e62d1928f62d0b08af2cf45da3
  | 7, 11 => 0x3754d5b5374a03d6371be02136b145a036a0ff78364e2908364c80133629f56a3622fc1e3601f30235db239335d7765e35d192ad35cdfdea35ccf2f835c472663592f5843572de9c3570fd183564cd083532e67c350e8d4335098d5e350939373502d308350161a034f37d2134d143a234cc7b8334c8134534c730bd34b3dda734986d8f348f1b313487b4ef34824e4b347b000a346824cf3464738834480fe03446887b3434cfff33f8bf9833e7440a33c0d8fd33c06e1d3398f845337c2e3d337098c0335987b83342e2e6333fecef32f5b1f632c69f34329dd293328aacd0327951d1325c7c57325af17f325820543247800a3228d0673217679231ceea53
  | 7, 12 => 0x3bdc24613bd58c493bd23dc43b9777a23b6fd6b23b6f5c593b5fe5fb3b49e5a83b22fa393b1437703b0b4b273aea12e13ad5b8b23ac40a993ac39a043ac228413ab24f0e3a9cdd1a3a99cd023a99935d3a8e31643a8916763a7a6f103a790fc33a498e253a48df3c3a1fbb533a1a85c339f42c1539ad638a3977cb6c395f96ae392117af391117933909eeaf3902415e38f9f1d038de45a838d450d138cd6f3938b69c4f38acdaf9389b03763893beba38879a07387cf5323873d4223865c14c38610513384577a03807062b37fe93b637f723b837eb4e1037e3137037cf64fc37c1649337b29af4378eaa33378e7fbd378e0f84378a8f7f377ae475375cfd24
  | 7, 13 => 0x40fb4cd040f9279140bd4a3540b7d67f407c31f540781d32406eef1240557fc2400b153240063302400220a33fff9f8a3fe1dd833fe0c39e3fd339723fcfecc43fc708f23f9fabee3f74bb453f3d4f783efbbcfe3ef2c9303ef07cea3ebf5c103e682fc53e4191e33e3a6ae73e3948983e2a98cc3e22f7d83e1749ac3e1624123e0dd0ab3e098a5f3dec83643dbad8253d967a183d71fd593d6f2a1f3d4499333d38ae153d35d18c3d21da193d1f58a03d1bf2473d01db403cf4fcd73ce794db3cdd86b93cdb8ba63cb7623b3ca233863c7bdb083c771e663c6d2fe13c5d338d3c3d1c933c1bc95e3c0b81023c08061b3bfbc27a3bf553763bec9c393be9d407
  | 7, 14 => 0x465f33be465ec4094646852c462101e54607b6bc45f92e7345f3d85945d63c9845d1619045bd00e645b6924c459706d34590247d4566e49145516817454206b54516de6e4516096f4515a4e9450d58f644de045e44b53eb5448b12d84476dde0445f21a6445bc3804421a80f43ff470e43f8d80a43f8662a43bdc42543a8dd2c43a70ae5436bb9d5435959b443524e704351291243473b0643327a6c432efcf843174d5442fd434042f9159c42b2771e4281d55142706254425bc251423d3c4e423aaae64222f01b421dd01a421d8d754203092541f8e2d841eec1fc41e0677f41dcf2c141be401941ab85e24194b89541842d454183d824415846d04109df9d
  | 7, 15 => 0x4b43dff14b2460544b2026574aee95694aeaa70c4adb20da4ac781234abeb5da4ab441164aac883f4a97a0934a8512674a0a94454a08361b4a07ce474a04c69849f1948249d837ae49d371a349c58c3f49c137dd49c0607b49a50a45499b5245496f2afd496d8ee3495d70bd495a2b5d494f193049370ffd48ebab6c48d983f048c22d9b4899c9b048954cda487aac79487273a64860daab485a83124859eb604810870c480b1a1647f6dbed47de67bc47c2ddf347ae76a24798a982479405e3478d14404783ddaa476d8aaf474faf68473b00e6472fea27471f5054471241884702e8f446f9f40346f8474e46ec16d446e8148746d957714697f60b4691b308
  | 7, 16 => 0x50cad4c950c5ab7250af841c5092b1545073a0255047705c5038f49e5032ee8650039fe04fee5b804fd43a464f6b3fb94f68bd364f5a6fd74f47ef4c4f3760584f25ad804f23cdd54f1775264ee1a3464ed4afe64eba17464eabf50f4e68e09d4e42b01a4e3ea2d24e2ff7f04e2e2ce84e1aa7d54e10be834df6d1214df6cd324df64e9c4def43ed4d6207e44d5415874d4c34e14d2efb144d20604a4d1a63024d121f5c4ced57874cd4e6414cd1cbe04cc9e0764cb59cef4cb2d9fd4cacc4fc4c87034d4c585a194c46d9084c3307674c2e2dab4c1de4d44bfbeabe4bed02054be6b0d44b8b4c2a4b76f04d4b685d854b5cde484b5a26174b52f86d4b4abf9a
  | 7, 17 => 0x5539a68b551ac308550ed8f5550d954955055c33550243ad55003ca554ee6dc754e78c69548cc5b55478803b54617bf9545ca44a5453c8715431b23f542bf39c540efd8e53e480d453e05ed253c5cb0d53b861bf539e2506539ce4735390ad19538a83ae5375f2bd53623069534bec195302965c52f219fd52e9b53252ca0c5852bc8da352b8d9aa52996d6752873152527ce920524b30b65247580752368d01522f6d7b521c2316520fac4c520b52db52084b2c51e1ba9751d54e5151c6070151a88ed95184410351750ba651726d4d5169d97f515e990d5127dd34510843e45100548151004d2d50e9e2c950dee51150d7c99f50d632f750d022c950ceb648
  | 7, 18 => 0x5896b7bc589122cd588647da58832e41586d653b58558d3658304ff058224c15581791b1581087b957e5e13d57e37e5757d590a857d2034457d107b557c7823d57c6b9bb57c5e87c57c41e7d57c3080957b0cc4c578e7901578a7e975789f01b578258d0576511a95739c7ed5737fc865729058f57238f005708d88256ff0b0556fc166256f76e8856f73cc156f51c3656e55a4156d3c25556cabbf056c6698056b838e556ac9100563a363756382b025626438a561e2c69561dc4fa56020f0d55fdc57d55fd98a955f8209255f262bd55eb47d255e35862559f23945597600d5594d9975593c9de558362095582580355627fea5544f4e6553eb09b553ccb0f
  | 7, 19 => 0x5c4617e25c3a62465c2fca875c2c90b25bfd26725be34c245bd2e1685bd0ba145bcb68945bc170ea5bb9c0fe5ba069075b96d7675b85b24d5b839bca5b7860305b7034a45b6ec2425b6d297d5b5d46ae5b5840ee5b4c7f215b3f96d95b26af105b0b2c715b0429155b00b3515affc35a5af33ad65aef23a75aeaca7e5ac252a75ab8a9c85aad72ab5a9fbe915a9b53fd5a96d7c95a8df7525a79a54a5a799ce85a785beb5a5f46385a5206195a2cc3f45a2b544f5a24f22f5a10487a5a0bff775a06035559f31a5b59d8d2e559cb464e59cb15b459b77461599800ca5992e51b594545ac58e8301f58d6117158c393c658ac932658a7c81058a549a958a0143c
  | 7, 20 => 0x603fd01260322b7f6006332e5ff422a35fbe902e5fb03bb65fb0106b5f9df1bd5f7fb7645f6459b65f3975ba5f165cf25f0fe0325f0f6f2c5f0d19ab5ef7b5895eedc2ef5ee0e9d25ee0352e5ed1d7c75ed0c0195ebfc50c5ebaaa545e7bfcba5e7b8a525e6d15f35e4e7aea5e4575715e3d32e05e2b0c335e26fa185e229c3d5e053f7f5dfefb045deb6f4c5de69a595dc76f9b5db7a25f5d995c535d90f5bc5d7ee7f45d6f4c635d6f23bd5d6df2175d5e9f395d42352f5d37922c5d2de73a5d1815015d10e5535d03c1395d017f515cfa007d5cd6a9295ccbe32c5cb2738c5c90af7e5c8c99095c8704475c7c04cf5c7b507f5c5b81815c4c78935c47f104
  | 7, 21 => 0x649f79ed649f58fb649434126493563e64584ea064499c766438425e640d61ef6404482963d45e7463d1e19963c6203c63a97e4063a5592a639144e46367ce01636314566360cb4263609ad2633cbe4b63303bd66319f45762fec6b962d48ebc62bc2e5c62b5130262b0a60762a89ff7629b960b628562b1628435ed6283139e626b7b616245d47962415fa3623ca5aa623567bb622d0e09621675d861eea8e661e32ffe61ddd20d61d19e6d61cd3fa361c7627361ac135561a87c9561a59074616dfee361652a28615be73e615159d7614561e76144815f610ef60f610d06df610788a560fd5a8260fae83160dd91ac60d6c195608f820d605f5b2360554c08
  | 7, 22 => 0x68badc8d68adb53968a3fc9b689eda76688c5c72688509b6687b5fa5686279fb685576ae684bd0556842313068349a4e6821124f68155dca6803f4df6802b2e767fa551567f8c41b67dd5bb267d6a2c867d5fceb67d1992867bb7b7267a89e0f67a62199679a9a756793ee4667833bf867712c076767de4a67611c1c675290e667287c6166f5077866e46e6666e04c88667312616671fa7166704cbc66596ce56658320f66531f0b662141df6616fde366150a3f6603f6496602245b65f7ea3565a37f6d6596e1066594865565947a50657bce9e657665f06570ece9656f58fa656ec0cc655c4e5a6543c755651e206d64f86a7064ef0a7e64e3ac1764b7656c
  | 7, 23 => 0x6cb901196c98962f6c7692176c6b07056c5ff4bd6c5e9d666c55ce416c4760526c1c778f6c07ccbd6bd9db566bce55006bb6e4266bb684a46ba70ca76b8d8ef06b8cbb396b78b4ba6b77266a6b751fc56b629f416b3af8516b38a08c6b2864856afd64966af0fd6a6ae415186ad97ffd6acefa126accd4e26ac987926ac4e77d6abf7fc56aaeeebc6aae48df6aab1d2a6aa9d6126a8a551b6a8a1f796a80edbd6a5f38936a5e2e496a4b76f66a43025a6a402a3e6a38ec4f6a2102706a08220869f45ddb69cae70769c67d5369bc6b2669904ec9698f8f77696fc92569548d2469506ea26940e9cc690848476905631368fbc66e68e6a22a68e6746468e057d5
  | 7, 24 => 0x71f73c7071f389d171ebea7c71afb55271784562717102b97152b6dd7150919e70e8ab9670e680b970e3dc6970cf873f70be612170b75d1f707653cd707543f1704a65907045b5c4703922b37032d0ab700eb7ac70065eca6fe4a1f76fc2e2136fa224ac6f9d96116f9d17036f93c2616f508a4a6f43ea976f2eb18f6f1b3ddd6f14e0f76eec8df16ee55b736ed9c95b6ecf3bf56e98553f6e8d7ace6e7b8b376e7696f56e73d1506e550da16e41ed3d6e3433cd6e25ed676e05b5cd6df9a8166df1abd96dea05066dc0b0506dbf36646da3d86c6d9d33716d8d14aa6d8340c86d72199c6d60d6bf6d42aa7a6d2430ba6cfd717f6cee2f236ce2ddcd6cdf4af9
  | 7, 25 => 0x77188e5176d3d05b76d0c1e376c34fab76b71ad4769bd9d3768d3e1e767f0fcb7677772d7660a0317655fd2f764a298a763ec4507629f68876084c9a76003e8575eb829275e8794b75c014537581b5ae75651cdf75621c94755f44847545b33a750e8dcf74e94d0974e27ce574ce106174a7de20749b279f74882a607480d2477471bfb5746d4f6b746af0207455d6487450cb7a74381a6274019e5873e5a4f873e002d573b59d9373a76150739f2b397371dd967370e2837336ca98732b86d67328641772fae8f172f65dc372f25dc672df806372d86db472d043c072ba3b11729b2e077289d0a0727e079d727c0bc3727562f7723416fc7228d63e72110115
  | 7, 26 => 0x7bd6da417bd66e1b7bb1f6017ba9e04a7b7191ae7b6ea85d7b46484d7b4211197b235cc07b2108ee7af261497acc1eb87ab727927aade3e47a8096417a7db1137a5716df7a30160979fd2fbd79ef6f1079ee01c979ed7fb279d94eb879c81d3079b33d18799b0f3d798c309f796641d9796200be795d7669792ecc97790cff8978f708f978ebe05e78d9e79778d8d13c78d2b4a078d0df7878c2f5cf78c05d8878ae11817881ab04786dfc59786b96e1786a66567860e639785978f07858dcaa784d1d88783f8df47821371377df76e277c16df677b8817277a60b1177a5651f77863a787773739377496a0977478b1177323623772ed445771e7005771e3820
  | 7, 27 => 0x80b63ae38099c133808a579e8071031e805199b4803b48608037151c8032d8128024bba780231ba0801ec00a7fd637837fb49baf7f995f227f964a277f89bf0c7f7cb5047f6c93bd7f68323b7f6207707f5e3d1d7f5ad5a27f1ff1bc7f1a8fd67eeda02d7ede64a67eb870de7eb41dca7ea1ebe67e9acbe47e6bc8717e62c7897e5a1eeb7e3a6b087e1b87197e151cff7e059f457e04ecbd7dec58af7de629e77ddb6c327dd684707dd1079b7dcc479a7dc78b817dc1594a7d87da7a7d7f8f387d7bf56b7d5e01fc7d33648f7d2f62d37d2d3b247cf70da37cf4097c7cee56067ca36db37ca027e27c9655797c8756477c85f1297c8289ae7c2dd0197c0522ec
  | 7, 28 => 0x8564d4d48539b2dc85079a638507931584f275e384ef8e1684bfbd758498e7e78490d644846eb85684430e138428a1a98422c729841ff6a4841531ea8413e229841371a8840a61a283facee083c05fee83b647ca839abc238391425983875cf0834f36938342e145832a835982f7f5b382f3d04e82e7ea2982b94e7b82b6236a82b183cc82a2a964828b485b828ac9e3826ea9e082578a7e82476245823c15fd8232e66481eb3d0c819b4b08817c43b381741dcb816d22cc8168cc8a8161385c8157242d8147aab08130b34b812d517a81223ed68119fa02810ac0a18106891180fcaa6180ed68f380e3c6c680de33ee80db4ead80d7ef3f80cd1d6080c69aef
  | 7, 29 => 0x8ad241ee8ab5c30a8aa94f158a7ad5648a7a67f58a4dc14f8a3ba25a8a32fdbe8a105d9089f3be1789e0b40d89dd480289c21aea89bec86f89af8da289a6227a89934ba9896485a989634f31895dfe56895789e7894e9e1a8945ac3a89148cd388d6051288d4431e88b6d63c8875e2ba884d31468838fbc38833f551881a721688138a32880feb4287f2a10a87dd26fb87d4a50f87cfd3d487c93d7087b8204387a85dfc8778745f875675128738119c8737715887276c6e871b03d486e6c53d86e1696f86d42db2869ca7628696a950868a74a68687ba56866c953e863c78f285fefde185f5de5b85cfa42e85c3ca7585a98f218594d674858e9a8c8574e552
  | 7, 30 => 0x8f166a708f1133548f088a868eff01518ef342fb8ed6728c8ecc9f218ec451bd8ec351418eaed1808e99f7f88e9288ef8e91d6ee8e9072808e902fad8e731e668e5f8db58e4b49138e2e82d68e2e01ec8e29d7d78e0c09808dc869d08dc02d048db99b488db00d7e8da11cc88d9225708d8425078d7869e68d4cb4338d3bd3218d145d498d11a7158d0b17a98cf249c28cefa32f8cb5433f8caa9db28c86d0e28c83f89b8c839dfd8c7501948c51a2b58c39f18b8c2f38628c030e3a8bea21d78bdc7e198bd6858c8ba1dbf28b9e40b78b8bc8538b72b9708b55b5f88b4159a38b40d7fb8b37c86b8b3698a28b33bd8c8b04dcb88af2be0a8adf88748ad418d1
  | 7, 31 => 0x93c2f0c093a98caf938d5b47938103539350940a934ff48a9328fb649327034d931bfd9992fb6e8992ddd80692dcf08392dc81ee92db9ffa92b99b959281b4d3927da6629270417092646ea3925aa1b3924e033292415073923619c0922628d291d7069f91c994b791c36b4c91b8a0d191b813ea91b629f491b1ec5e91b1205b9194d78b917a50eb917016bd91687ba1916519d0916040ff914d95599132cadd911bc30c910a752e90f916c990f0a43990cd29dd9091e73c908d554b907751c8906a716490646ba7905c70fb90553c579050b5da904a09fe9019f77c900e35ef90004faa8fab11048f9bd03b8f75500a8f69047f8f4ddcde8f49017c8f295bc4
  | 7, 32 => 0x9824d7819811ba83981060a6980954bf97fd6b5a97d2aaca97d1cea797a6b384979e957997941ecf9791bdef9785ee349781008d977abe1e9773616097725d77977147d69767597b975793bd974a88e2974a5a39972d529c96fae3b896c5104b969d7c8c9693f7149681d8a39677bd2a96732c7b96730e9296598e6896517699964ecda79646efc495d4e43e95d3ba7d95d0067795cdd5a695c62ad9959ee858956ad32895522fc3954a07bc951eb3b895128dda950e65b4950529e7949c5780949a11839493f2d89492ddb29490db3e94905fde948722919477edca94726a86945669b6941f7fc4941f45fe940b25729408ca4794082bf193ecc45793dc1d7d
  | 7, 33 => 0x9d7137169d36a0be9d185a189d132a089cee05e09ce83a339cdc8e519cc7cc5f9c8456499c5bac0c9c4613889c451dba9c44bee19c13384c9c0945a09bd8f2ff9bd4a9df9bc675549bab3d6d9ba8ca2e9b5bb1f19b1ee4639b0132a19ae8c2cb9ad9e68b9ad5b74e9ac99b499ab8455a9ab0844d9a9d4eb79a8e50cb9a850e289a74fbb99a6b6b2f9a67f3379a594c819a533c539a4815a89a35e3a59a22a62d9a1ec7f199dc033199d7264b99aa2bc399a91c429971750a99709f4d996bf053993469fb9924c18d990e95b2990056b998f5fe4c98c6cc9598a6219a989a8eb0989a6e7d9897bb259889b7f19874b75a986e80b79851bf2298455cd79836ef26
  | 7, 34 => 0xa1920643a1605bd4a14a8c27a14856ffa1473807a138fd27a11d0016a11bb6aaa11a685fa1146739a10849b1a101dc92a0e18795a0cfbfc5a0ca5129a0b0d0eba0a63845a093d74aa0855b69a07a564ba072054ba06bbb55a05b89aba0522798a049830aa03a73baa022680ca01fd2f5a0195ee5a00d221b9fe5ac439fde78129fc81bf19fc086279fbed9729fbbef0b9fa3366c9f96c7ed9f67cab99f607b5b9f55c7409f444fe89f0c24059f0572e49ef0436e9ee191949edb144d9e99c5e79e99574a9e8fb9389e846bb59e7b41be9e68ddc59e672afb9e5912e49e2ffdbd9e09df1e9e08b2919de491ff9dd97e959da25e409d7ab9039d78979d9d7453f3
  | 7, 35 => 0xa5a8627ba59d7b87a59d0498a56961e6a559da9aa54ef55ca54714f0a53f8738a530e5c9a521b2e4a5079786a4fda607a4f94880a4f18a74a4e9a085a4e92ca5a4d4300ea47fefc1a473baa0a46f45c9a4484375a4333b0ba4234630a41810d8a411ee8ba3fb7575a3f54c0aa3f3bc78a3ecebe3a3d1a40ca3cc32b4a3bd8ff3a3b71eeaa3a80bb9a35b4c3ba33c0575a333f748a3285326a317fe4ba30914bca304b735a2fae475a2f81ee9a2ed7ad8a2e496eaa2c33024a2bb4040a2a0d34ba26fa34ca26b9c69a2669696a263db6ca259ecaba241a4fda240ba31a24016ada23a90c6a2328996a226f57ba21667e8a21612a0a1e7ef97a1bcf586a1b60c82
  | 7, 36 => 0xaa4c8017aa452991aa439b41aa246dc5aa0d79b5aa0163e3a9f47719a9eec780a9d86592a9bb4e09a9a14ac9a99fc019a987160ea9621619a9536d8da946f7e0a93bbb2ea9387733a927f774a917ebcda905a2eda8ee3e95a8e171a6a8cd2faea8b4835da894d850a888dcdca8615918a8612d33a84135a5a8359e37a82101fba7e3b322a7de7870a7db6d6fa7d19474a7ca4bdba7a225f7a79b420aa78d32dea78974f5a76b4f4da74ed718a7352dc1a73369e3a72b3a68a71603c1a7147ac5a70c7473a6ff0d79a6ea3a7fa6c7a8e9a6b0199ca69a1caaa6964205a6768364a672bf8ba66aaf8fa6602b3fa65cb2a4a640a41ca6365dcfa61f1203a60fb293
  | 7, 37 => 0xaf853de5af7e5c2daf7bb86daf5eac3aaf368f00aee1256baedd696eaebe4c37aea402e0ae955f3bae7a07f8ae49084eae448bcfae43e66cae40f7faadfa4f33adf95653adf473f8adcd7a96adc5e519adbb5be8ada61f2ead907b79ad74bff1ad6ee3eaad5c62cbad4fb26fad467ebcad3d93c1ad1aed5fad13ee5aad09eef0ad02f475acfef7e7acf4fbe3acf2e6cbacebc603acd485b0acc1cb79acb391a9aca5b365ac6a27a0ac67b741ac584a90ac477421ac2bb981ac08d977abf783c4abdbb680abbb8f22ab7128a0ab5d1858ab49c28aab48556bab40f18dab377bdcab277858ab0dea2baad49ab5aac73e0aaab3f282aa939139aa92669daa6547cd
  | 7, 38 => 0xb34d471eb33c0441b334a6f3b3246ad4b3215fadb3136853b2f35618b2d3882cb2b1414cb299699db2902c5ab28e26c3b275c1e6b272d08db256d604b23ccd8fb236f82eb21e88f4b1b90588b1b7160bb1a8b6d9b1a60c98b196982bb194a214b18b2529b18017d5b17f7c7eb17c750cb16c6387b1678ff8b165918ab158ad0fb144edafb1342ee9b1215442b1200722b118dd33b10a5595b101f2b3b101dcd9b0ec7e09b0dd6cd1b0c4a235b0b0c1eab0a5c68ab0912b08b08e7f29b086c2b3b085131bb0458977b044ba39b03b1c5fb0053e6bb0039671afedb434afdef203afd73875afd5efccafcd47d7afc411f7afb5dacfafacd1a4af9a176daf8bdd9d
  | 7, 39 => 0xb76cb387b7630317b74adae2b749d50ab7401fceb726f1f6b6e02c80b6c4937ab6b0f2bcb6ae36c8b6967739b691c8dfb68b64efb67142b9b66db2f5b66d64e5b66a5d36b6679c5db66361b7b646b5eab645a547b63e8ff7b6358400b6355c70b62da85bb62871f1b6270e3bb5f9aba1b5b4afceb59cf503b5902909b58b1f69b581834bb57d0e0db5784485b571b591b556e661b52bb7ccb528e0d8b4fddd0cb4e69d69b4e4b74cb4c0b458b4c057e5b4826f84b47e588cb46b6fb3b426fbacb4188cf2b40748eeb403b48eb3fa7eaeb3f85316b3e147d3b3d08424b3c24a54b3b46d2fb3b15ca2b3aebd22b37940e4b36c5df6b36c0fb2b35e9826b35d5f0f
  | 7, 40 => 0xbbec788ebbd43dd2bbccaad0bbbf3c0ebba3fbb2bb8894a4bb7d0bc4bb7c85dabb68a802bb688f1abb6714abbb5f66ffbb53be6abb151e4fbb0bfe56bad421dfba9c640eba765521ba606b29ba5a329cba506113ba301858ba0bd188b9e14439b9a82248b985d49db985498cb97a58bbb959c6a4b954389eb950c380b94ef207b94d0b18b92f5c87b924d9c5b9238bb6b9223513b8ea9b53b8e55231b8db78a7b8d3c4d2b8b97ddfb8b4c543b8afdd4ab893c449b88ec8b7b88af7c5b8888053b86874fdb867cf20b864fe22b8591522b8572b6cb82ebfcdb826e967b8110090b80431b8b7f0e2c8b7eab95db7da88b1b7d3b0e4b7c5596ab7a54ad1b793cbc6
  | 7, 41 => 0xc0e7a473c0e46e0dc0de16d9c0bf9031c0bd54d6c0ad9bb0c0a94172c0a7fd53c09467eac06606e6c053e838c04efcebc03dbb26c0324461c02ee938c0178e5dc00ee2bbc0027b11bff50da0bfd972e2bfccba17bfaac7d0bfa0dae1bf5d6ce4bf5442abbf265091bf073384befebb25bef99761beb90e1abeb0c754bea165c7be766b2cbe5c604abe54e56bbe4929dbbe3ae4efbe12bb2ebe0a9157bde508e2bdd94bcdbdd673c9bdb59ca2bdb23caebd8092a1bd7b9c44bd569d44bd54b113bd40c60fbd3696c7bd266794bd16353ebcf98975bcc92f26bca697d0bc878051bc6a04fabc4e049dbc2ee790bc1d1430bc1ca523bbfbd7aabbf0d615bbecc5ed
  | 7, 42 => 0xc722d832c71fc81ac7147b79c708d5a6c6fe3e7cc6df3be8c6b06b64c6ada672c69e7be3c69991a3c6936dd8c68d83fac654fc98c64c00a3c631ba9dc61262ebc6033fdbc5f1f366c5c7c6c5c5b84604c5aeb032c58fd823c58d9cb2c524134fc522e45bc51c6a56c51047c4c4f3c18dc4d7be61c4c331fbc4add3c3c4828b8bc46975e9c45b15b3c417532cc40a10d2c3f04a81c3cc2dc0c3aa5cb7c399cb16c35cbd48c3559500c32ceaeac317bbbdc30f82eac2f3dd45c290472fc281bd36c2613d87c261341fc25db730c24e1988c240e07dc23b429cc232b877c1ffad26c1ccf96bc1b1a64ec1a1f633c1915a0ec172c3d7c170d21ac10c93d2c108c354
  | 7, 43 => 0xcd43454dcd43284acd359d45cd15e7faccf29522cccc8a9ecccc243acc9caac0cc6e980bcc67d89bcc5e9a47cc3c99e2cc23c59acc0a1f19cbcb0d0ecb82d94acb69ce5ecb50d9e6cb5012d4cb4caac0cb468070cb275507cb24d235cb0ff8adcaec6a76cae35c37cab6d1cbcab3ccd5caa8f2f0caa402a1ca6491a2ca58ca25ca523962ca1edfc3ca17292dc9f3d846c9e6e84dc9c45eccc987d658c976101fc96fe6b4c9499d82c93615f1c9285529c9231250c90b667ac8f2c84cc8d081e0c8c7d5abc8c6b35cc8b20f31c8abae80c89e0ee1c861da35c8122111c7fc6e05c7db80e1c7b58e37c79e44c6c78c45aec7807e31c77fa827c75ad77fc73361a7
  | 7, 44 => 0xd23c8d64d239c9b6d23889ebd234cc71d230adecd2303464d22379dcd21d77dcd2098388d1e29601d1c7e360d1bac628d1b1b30ed1a7ae52d18d030ad1846669d16e2427d16ca0bed15fd15ad146747cd130e37ad118c1f7d11415f4d10eeb0ed1066093d0f8ecdcd0eed897d0e32412d0d31777d0b17bf4d0b1121bd07b5dd5d06fa9abd069dec7d00de939d008a737d00843b7cfed2907cfd785f5cfbba1b6cf787456cf73c5f6cf645d57cf36e63bcf33488ecf0fe20ccf0a6f0eceea398ccee27a34ced1b316cea35902cea14f3fce9afe59ce95d833ce8368cace7c0c76ce6005dece52f9a1ce137925cdcf1489cda55937cd6d5593cd6d1f43cd4803e3
  | 7, 45 => 0xd65e32c6d656c907d64732f5d646215cd5fe0fffd5f52615d5e245bed5d51448d5d24f5ad5cf8f95d5bd0b15d59fc158d58e9e06d573dae1d558a97bd545ee73d5443201d53d1000d5220327d4f0f799d4a02f54d47ffa46d475a5e5d444ecb2d44455f0d43ec294d429d2d6d4144138d4034e1cd3eac63ed3d3e2c2d3c51035d3b61efcd3a57e94d39cc05ad3953179d394c8cad384b116d3730c47d36d52f2d36c2b26d36a3b59d3627602d35f5289d3541a7ad3531a24d3276528d31e59f0d30841fad305e4a5d2e0f32bd2d954e0d2d5e35ad2d53f1ed2d4b27bd2d1b7a4d2c53f02d2b65212d271ba71d2621a14d260174dd252baa2d24c11ead24ac501
  | 7, 46 => 0xdaa03b7eda9cb0a9da8b8405da868036da7dff48da753f05da61dd2cda53f26ada17501bd9f339e1d9e0ee8ed9cd2388d9c6cb2fd9a5162fd9a0fe80d98f9349d984ba31d95b6233d95402cdd94804e8d90bed6ad8efac19d8ed43cdd8d69c0bd8d63aa6d8cd705ed8bfab81d8bf10e2d8b20ce6d88137bcd871e3f2d869cf3fd825c4b2d8114742d801ed6ad7f5b952d7eea344d7e5e446d7e2a73fd7bbce97d7ad4458d7a312cfd793416cd7899138d7806269d76dd3b0d743468ed73f0427d734ab98d732594ad730eb34d71460e3d6ff5fa4d6fbf4abd6fafcddd6d4a6bfd6ccca3bd6918e55d687bc3ad6827ea1d66f8930d66f7231d66d7d6dd66853fa
  | 7, 47 => 0xdff1817adfdca7f2dfd5d81cdfd0a4c9dfca094edfb96348dfa4a646df6e211fdf46cb22df4022ffdf130c3cdf0ece60deec8b08ded7855aded5494ddeb61762de9849e3de8e6cdcde81e920de51811ade4e3778de4dbcd2de498400de49630fde3eec65de165839ddf7daf6dde904dddddb82e6dd89a623dd864f99dd4fc2c2dd2f1d37dd29ad5edd2587bbdd1a26dadd193586dd09945fdce3a4a2dcdbea6bdcd80bdadccae85cdcab9081dc8c6496dc2c4ec1dc06615adbff3966dbc7f80ddbc58fc1dbb7db00dbb620e8dbb4332bdbab7c13dba90328dba5bc52db9b557cdb9623ebdb94482ddb8dfd38db812237db48e004dabcacbbdaa4db9adaa3ea24
  | 7, 48 => 0xe4918f0ee48f5f95e4844c2be458c67ce437d42de41a242ee414a759e3ebd116e3c02791e3b83e5ce3a24f90e398d376e390b449e3764d97e371f8d8e36ea3a8e3561026e3247725e3245969e31c2994e31177c2e3106e12e30df211e2d1c9bae2c8a1c0e2c0314fe2b50a36e2a13387e29557f5e283c095e2785dd5e2664f93e251264ce22ed3e8e22ca416e225d381e2178fcee215d365e20cac3ae1e47322e1b9431ae1a7c6e0e1989ce6e19503d1e173acfee16bb0c1e1591fade1555f30e150e5e9e150abc4e1360107e12ddecce1173859e1152d44e0f9e26ae0e4ad7be0c150d1e08a5211e074de69e057fc0ce0500651e04ddf18e00a998be001f952
  | 7, 49 => 0xe99c786fe98aa9ffe9840b59e964c3aee95f2a89e90a9e26e8eb87c7e8c7fbc5e8988455e88567b5e881f5cbe8756799e847af82e812d2c2e803d04be7e58adae7c7a543e7bc1e00e7965932e76eb6cde767ab89e75621b1e7464db5e7364468e731742de72b167be6f82d98e6cd35a2e6c57e21e6c3bcd6e6aaed47e67c845ee67c6b0ce67a02c0e6792921e6711f6ae6709438e63e8d6de63dafc2e625a1b7e604d47ae6047c7ee5fb0077e5efa957e5aec729e5aa15aee5a85258e59a4bdce5996144e58d562ae56da3e9e54ede62e54c811fe542f83be5419b8be51820dde50cd6afe5071fdce4da0411e4c24696e4b2b426e4aea01ae4a2f4a3e4966ad9
  | 7, 50 => 0xee12c54dee10cbb9ee091011eddbee4dedac2999eda5e1e9ed90dda1ed8d83bded72202fed531e88ed3f1fa7ed365528ed27dc13ed105b43ecce46d9ec99ef6dec8982e4ec88b23eec7c8a23ec65e546ec4ae460ec4713e2ec3b58c1ec2b1493ec20b13cec1a7a9bec14f7caec0e5b5dec0e5227ebdaeb21ebc3d3bbebbf0700ebb08d4feba789a0eba52384eb9fe688eb9e1840eb883869eb7c0bb4eb706397eb44c916eb222eefead8cca8ead47602ead3dda5eacca4d1eab44034eaac3b0bea997467ea929339ea8d3e5aea8b3a97ea41b05aea3d9d77ea372b28ea0fb550ea074306ea043008e9ed1c0de9c3c2e1e9b84d21e9aa103ee9a58196e9a04d5e
  | 7, 51 => 0xf38454f7f35d005ef356f03af353ee98f32a4c71f3201a90f2d2b8d4f2d02965f2c6f385f2c5148df2ac5dc1f2882c51f26c7b8af23c9c2cf23004eef21cdc1ef20babb5f1e406f9f1e29650f1b6377df195bf85f17f684bf16191faf156304df1350785f1255413f1195156f0faafcef0f9089bf0e4d49bf0d7b66ff0be3d76f0746fd6f06e53cbf047ce9cf04317b2f025679cf01bde68f0100574f00052c1efaeb364ef95be8def7db586ef78fe69ef723b61ef57b8faef4b8c84ef45f41fef3f8a25ef335fc1ef30bf63ef2ef44eef2e9b0fef2c4c96ef201bafef04ec8eeee8ad45eea4cc6eee894606ee73e73fee5cbc09ee58be30ee2bf35aee2ae944
  | 7, 52 => 0xf8037aa5f7f54a0af7defc7ff7de38b0f7c41184f7bb4c96f79f96bbf7949bb9f78b4fd6f7813a1af7646537f761f6e7f7568747f75095bbf70ee5b3f6fb34a4f6f0fbb0f6a26468f68f2ba7f66671a5f660409df642186cf62f77eef62f3c0af61f6178f61649e1f60f6f16f60d4914f6019973f5c420aef5a8e5e4f57a86fef54b94daf545a6acf539d9bcf52fd0f7f52de445f52540dbf51f68fdf517e2e5f50dc04cf4fa1d32f4dc5e31f4cc96aaf4b893baf4b7e81ff4b303e2f4a423e9f4a1f9dcf490c481f4782ca3f476af49f4668ff9f457b43ff44f1ff8f4311c8df42ed40ef42435d0f3e6b4a2f3b54d48f3ae7779f3a8a818f3a77070f396896a
  | 7, 53 => 0xfd6ada13fd676c26fd61601cfd456c53fd3a4cc4fd06cb0cfcf9cd2ffcdb532efcb0afc1fc9f4a2efc90b708fc7614e9fc73cc8dfc510e04fc3af37afc27dba3fbee8c9afbc86cf7fbc1bc8dfbadfa39fbab290efba7f2a8fb8bed24fb898e25fb77b89bfb6b81eefb6b568bfb50f6a5fb2e4632fb14681efb06a8d1faff8e96fae83011fadbc699fad792e2facd95fefab74873fa93988afa4e329afa3ddd05fa25c3a2fa25ad8bfa11d0d1f9c6aa98f9b07658f966a265f9643e08f9592829f955981ff9554771f93db070f935f608f91f3fb8f9169e99f8fd18b4f8dbc959f8ce15f2f8b07366f8961f61f874971ff83c1c2af839c25df82e5cddf80adb2c
  | 7, 54 => 0xffff0634fff40832ffdfeef1ffbc9c1dffb58b28ffb3f673ffa77b3eff9d44a4ff92aea0ff7d1322ff640b3dff3d1588ff123350ff0402b5ff002797ff002753feca0541fe9ee10bfe9bb05efe7e7e7afe6a482bfe69f639fe43716ffe36d7f7fe30dc64fe24198cfe206cbefe1daa88fe15900afdfd3b6cfdf307a1fdeaed64fde47742fddd6bbcfd90ee05fd8a6278fd7d37fc
  | 8, 0 => 0x117fcfcb116093e1111d5c611106cdc71101c9f510bcd6ce10af5719108bef30108a262d100de95a0f88aeee0f407a3c0ed133ec0ecd7e060eb2ba8a0e532e160e43a0310de1f81f0dbed9ef0db3a33c0d359d660d2e3d660cda57470cd4669f0c9500f20c11c00d0c041eab0b8bbf6b0b203b970af1fed60ae68dfb0a9f6c030a2c5afc0a1781740a0dfbfc09c8d28f09ab8b68093db68008719fb80801277907f0d0240790ca2a07852a5a075d3abb07540f0806d33f740626d89104be9b5d0451cc9a0426a54103e5727603cabac20346c6ec0327c54502f5fddb020fff7e019bcd0d0193adbd01737d88011dc73700f26ece009cec3f00851c91003d46f1
  | 8, 1 => 0x21d460ea21b44742214b2741212bd53220bd10b42085ba6f1fbe639e1f505e561eb180c41e21c84f1dbf2e791dbda0291da3c2791da0f8bb1d43fbd41d42c60e1c91f0b51c7f660e1c1160c61c02e4e51b9b06e31b96e8611b54b30e1ae554351ac1d9641a52295d1a51558f1a4426601a01f53119edd2a919e4b47719959b0d1917953718ed5c0818b98c20186b8f5c180f157b17c2485d17c02815179ba5681741648716c885cc167ebc1d167506e1161ad833155b0707147be17a147387c8144456111418182c140ddc3213ec0a3313b478a213a260fd133606d9131d3b5412fd05a512d88d1712c7ac7e12b53745128177ed126ac74e11f546a611afac1a
  | 8, 2 => 0x368f6cac368987d236209e1535e8537e35d7bc1835895b0434d1c21a34bca48e33e83ed833c0c90033ac494933740dd133513a6032c96d1e327c9e7a31c32ec331b30d7c3116eaad30fa978930a9414830a6803d307f0a6530797d6f3069bd2d2ff1212a2f75dc922f1583e82ee9e7722ea7d59d2df05a092dbb214e2d7c3bfb2cfda1512c9d909e2b7a0cc62b5379482a5066c529ac83962900b4f728f2496d28707047280d857f27d93e0027928aca26dddbc726c74c062639e61125e00859257200952547379b2538d78524c4815c24ba3ed6244d7067240356ad23fc0e4423bebf2123937e852358f6eb2238b79e220a9a9b2205790021f40ce021da3c20
  | 8, 3 => 0x4be20cd84bba97004b550f714b0d46544a1cb69d4a0c99e0499102a14937a4af490e14d748be36e9482cc711481a343c47e5621747aec13b4749554c46e757da46d9577146ce968746cd9c50465f78f845c57163458b6160455fb1d04541e84844aae8624488eff643fdcee443cc419643a4cbbe438a0115436b49e542d860fb42b0eb23424b4c7341cd32dd41a234a6414c6349412582f0411da5b740f62fdf40b9cff8400015073fd89f2f3fc0243e3f9ad3953f521ef63eca17bc3e0da1cd3e0800243da3a9703da141243d9f9c853d88f5423d0bb5b13ce7d84a3c79d3023b9517d93b6b92a33a97ffb8392a1219387f886f3860df7e37fc88ca376a4f69
  | 8, 4 => 0x6091d258608a602b604bbc7e603fd0126013f4556001d5a75fb55da95f6ce3e65eec2d245ebd6c475e4f53365e4e7aea5e471a635c5597f65c0fa18f5bcd8fcd5b7badac5a5fb9955a24f22f58bcfd2358871ddb58652e3d56cff38d56cdce4e56c6698056a65876564fc878564cc3ef560409b255b00d5b555e780a5514da2a5400b90d53fc1e2653fb90b353e9ff7853e3298153ad13b6538ed0be537f76e65310cae852c0d00a52b2351452377d0751f0701b51529dc45123e0195111b38450d632f750c1bb7d50ba5f8b509f8ca3506e3a1a505960925046c4424fed6a864f2308104ef5be6c4def43ed4d2f3c8a4d2e4be94cfebf194cae6cf64c50a0f3
  | 8, 5 => 0x705b213270519bba70227bd66fef2b266ebd78496ea16f056e3ca8b56e05b5cd6e04382c6dad8e6a6d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26c7692176bf5ec266bf2d3266bee9c076be3cd786bd02c766b3d020a6afb3f026ad542766aae48df6a9da52b6a75398c6a314b076a0e5a8069da458569a97cd66999900369904ec96986998d690b8184690b0d3968b3dea4685bd80f67e36ec2679e3ab867360e8c6722ad006716b473664a2e4d6640f86d6616fde36608c413655be55d651a01eb64ede01563ff7f4763e020e463ce023662ec404962a89ff7621b7fc56131850561279f2a611f665760f5b64260c081b760bf4dc9
  | 8, 6 => 0x82fc963682f7f5b38260f229824f20f6824ebd7681a2fbbd813745fe8129707a8128f3f380e17818805efbd880067e947fbb0c1d7f82a65d7f1e4fa97f129df97dcefbd27db0481d7d57e2b57c40e7c27c3a52057c1b05047bdc910e7b7c8fb07b4367897ab727867a7938dc7a5bb7ea7a51c30479fc07f67985c097795af53878e4f5a278a935797858dcaa780e4084779b444e76e1ad9c76cf8eee76b73a4776abcfae7673e45e7651891876374ac775b7bbb075a337077584e273752fd481751d0c7d749f06a7745985b3740279ad73f742fa73b74bd973793d2472f58c2c7278be20724ff73c71e3fb2171801e44712a2db970e422b070821968706ffaba
  | 8, 7 => 0x9244de839242763791ffdd0791869cbe90dec3a290970119909436918faa1b9f8f9730f68f95124e8f87e3d58f66a91b8f0252678ef8c9ee8e72c8808e5c135a8e3118c78e0e71cc8d4f66ca8d452c7b8cb80d3c8ca877188c90870c8c53b6888c0b847c8b9a7c8c8b659dc48b3625d88b1d15ca8ac1d3288a3f96dd895dd9a18911bc2488f2ca4188c8f86088c3fb8588a3b6dc881c49d687d517c587a84624878389bf877f470c86bb2776868b6671867440dc861b4d85861a5c8185db428985b3ccb185823cea85276cea85203f788518316384fccbd184d0ab2d841693fa8402ce3784013fe783b31a7d838f9fac836cb1a6836a9b7e83490ab083199136
  | 8, 8 => 0xa549f6c7a4e7f955a42a80b8a429100fa3dc3944a3d3d878a304b735a26835d3a203df1fa184c90da12b7e51a0bdc985a04f7c21a022680c9ec303e29e60f45a9deb9d439de491ff9d717a869c6b500d9c0a3ca09c08a19f9bed4a379bea8a5f9bce994c9bca85189ba44aeb9b0e75849a8d182a9a80d3c49a7af97c9a594c8199f9d8c3999e3acc991cda3d98e639c898c8770b98a7fe4397b7adba97b41da897a2ad889790a9e0977c745d97181da996f519d9967edfc8966e67f096608734960bbbd995feb81b95f9626495b97c50958aec45956af0e495546bd094dbd1b494acc95294213f909406f9df93080b4c9301e1e192e1305c92bd460992a93537
  | 8, 9 => 0xbb7faa1fbb5f66ffbb553d6fba53eca2ba11faf3b9fc0058b9c192a0b940c30cb9046fc8b8b93da7b7f96484b7eab95db7acf0edb7794bf6b772dcf2b750509fb6b375dab5c668b8b57d0e0db536f93db3ef6d88b399a266b35ff266b25ec8e9b19f34c8b1838f47b158ad0fb14a7c74b1107f00b0b06ff8b0316723afabcd08af7aafbbaf1d0a4eae5dd3faae08364cadb8d1c0ad70b361ad48081dacab5189aba98afbab8e1314ab858806aaea7c7eaa70fe3da99d0106a92e1f67a91c00b9a8f48ae1a8aceb64a888922ba7697e48a7420870a70cc526a6ea9da8a6bea662a648124ca643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da558841ea54e664b
  | 8, 10 => 0xcdc8ba32cd79adfbcd52d7cdcccd458fcc85cd60cb884e68cb694c08cb5da1a9cad7f953cacb121cca94fea2ca8c625dca5896e9ca1e5d15c9ad816cc9983151c98e47ffc972257ac92fe007c90dcec6c8f91191c87c4895c82a4e78c7abb727c77d5d96c76b3ee8c74aa3c2c6dc9e7ac66c1ee5c6579413c6457565c613a061c5af49adc58557c3c5825014c5547d17c52293c1c4cca2acc492f2f4c33bcbb0c2d474bfc242cba7c2157f87c18ac36bc14eeb0cc09467eac08ae272c026c9e4c02126d4bfa320febf942fc8bf75efa6bed6e330bec4c482be769f18be2c3e52bd95ab3dbd880469bd541193bd124211bcc844cbbc64b401bc41653bbbec788e
  | 8, 11 => 0xdf81d1a5df5c7d15df0b1436deae0fc1de9c7c68de7c5035ddf5fcc6ddba2f26ddb2f137dd93ff54dd44ebefdc851221dc5b1b28dc06615adbff73e2dbe0235adafd40e0dae1e332dab6ff36da70651bda5e734eda1ba67fda025fd3d9e2caf7d982c8fbd97c8480d963f390d916e5cfd90e7f38d80e38fad7cf11d9d7ca020fd7c3a15ed7c1c93cd753c3f4d71460e3d6dad02ad6d37c15d6a4388cd676da41d6363344d5f72ec6d58f793dd544585fd4b4a79ed45050ead3f99519d3f12e28d2b37aa2d23eabb7d1c37e0ed175aa0ed118e234d111535ad0bc3a17d07dc621cff609b7cf54f589cf1a6defcee4c42bceca0d03ceb7c1d8ce904c00ce16f6e3
  | 8, 12 => 0xf1de1c4af1af9c79f198da04f179c596f0715766f071128befb5a3deef7f27d4eecba126eeb98278ee9a4055ee18b783eda65fbaed71f1d3ed6973f8ed070007ed03ec8beccf062fec9f0221ec663512ebf3dd49ebeba476ebe13684ebc5bbfbeb6b0ca8eb5bd121eb500845eb406b8feb1c83beeace13c6eac36ef1eaac3b0bea15debbe9f914b3e9f6ba3be9b88a37e9a376e3e95ac8b5e8a9e5dbe892c0b4e76e1fb8e7125d9fe6c3db03e6a45857e68136c5e5856fa9e5563db7e50d18f3e45de151e4386609e3cc9162e3bfbaace3a3bb46e286305de27df1c3e2182b15e1f09bdde1edd638e1c02f6ee1120fd1e07b3ab3e03fa7b4e010dfbadfcb65f5
  | 8, 13 => 0xff33d146ff18459ffeceb7ccfe5a0e72fdf7bd66fddc089cfc4e4806fc453af5fbd97b37fbcfa734fba0a51cfb8cf931fb3c38d9fb32252bfb1f7172fadbc699fabb6945f98cef47f8efc2edf87f3071f8437cc5f8037aa5f7fa7a3ef7e5a0b6f7af6be0f779aaaaf6b22f67f6b00b97f4da989ff4b6683ef46969daf452118af3caa704f39ec08ff303e5cdf303c3f4f29f8f19f29bf981f28c5bebf26d989ff24622c7f2084b3a
  | 9, 0 => 0xfe971ab2f92dd199e5f2c308d43a869fc68acfd0c43bc065c02871deba47a1389437159c8ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e44efaef6448b58423e51fe3b3d084ce73ba45360358f846f242a74e0196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xeca180b21a8039c35501049003b08082c86200001953200a300c0a3042a008039520480049007b28202c82a000000000000003a2a90a22028000000000214408004aa1809180a6415050124010c92a4a0248030c52144405000000a92a09180e21844040e400000000000000bc8515444050000000000000037610135412400000b24a01c6019521480049007b28402c84a0076101214844002ca180a024802001550c048c06900d28880a004714150085401ec2020b200803d920016205004008620009180800000000e102
  | 1 => 0x1b20b20260000624d5048c04006a804091808000000012103a4a90a2202801d943016435000008c1aa09180d101a521014000023042a006031c60485201005328602809200f64c0058c140142a184a824802000000000001fb28002c80a008000000000000a6290a2202801d841416411003b24202c42a000000032412206eca100b2128020052144404c0000420a8051800000000000004eca180b202800000000001840800caa1809180d2184525014000000000182205d93101631500310c2202092000000000000008
  | 2 => 0xb2004020063109048c0400c6a0207180000c130012301002180b21a600004050d430c000000014071000018c4040a300002180502460200604d5048c04000002a0910080000000c11090028282a086000052548404c0000a4a8880980001014500e3000000086024402000280e048c040042900091808000035412201000328a01c6000000002048804000c9280918080000000061030023007024602000000a048800008aa1803180000853201230100000002022060000000048418000010a801008010c00812301
  | 3 => 0x3108a80c600002540e048c040000000010830000015412201003108082460000000c8018800006c92a091808018542012301001b2420246000063501018c000000000010818010c0588530100000030144000036416414c00000002c809000010c05012301000040b2186020000000000008000d10a071808018d4050c3000010a4a824602004054c424c00000101409180800004300a200000008a1824020060504028c000042a100918080000000000010020242a006020002914038c04000a814091808000000006106
  | 4 => 0x86a184020036085048c0400ca2120718000000454c92060032a8602460000654c8048c0400c6202011808018851501300001aa6a0246000026454048c00004a928031800000040012201000000502440200404c5310c00004a80409180801944040630000318a4a026000036415048c04002a8a8091800000000000009000b20b2026000063115008c040000000428828000205885301003288681c600000001643080400c090a401808001a51101300003028400c6000063101018c00000001c09100800d501812300
  | 5 => 0x3028201c6000043016404c0000c429a80980001944040a3000010a640046020062101018c00004280409180800854500e301002828a10a6020036416434c04004282a0918080000000111030028aa22026000003816404c00000021009100800d920012301000000001a204004040a048c0000862908098000109420023010010a8602460200324c8048c0000c6202801808000000049105000006a8144000002816404c0000a2a98809800008521012300003108081c600002140e048c04006c828091808009521402301
  | 6 => 0x80990400000180a048c0000ca202429800019500812301000000001c2120000085048804006a8140918080184404123000019264024602000010c02880400002028410000000210122000022a8a10a6020051548404c0000000000888300181214123010021805024600000011421480400c0a08031800000a03812300000b2400246020016414048c04004c8280918080000058c9206000328a0146000000094048800000302c809800014143104300000000020220c0020480048c040082a0805180000d925012300
  | 7 => 0x429084000061101038c00000d10a09180801190181230000004070246020036454048c00000a82809180801014300a3000030880814600000011400880400809aa0918000000404c9206002020501c6000042016424c0400c090a0518080101214843000030242a00602006540e048c04006c9280918080141500853010032a8090a6000040505410c00000021009100000005050820000308a4a026000006941430c0000000000508100145059013000032a400246020046141214c0400c628a809800018542002301
  | 8 => 0x30242a1060200000c901881800429aa09180800592501230100302840246000063101048c00000010a8610080105059043000030a6402460200000c8048800004202c429800014c059013000031a808246000005402048c04008082c8618000195214123010000064a0240c004150c410c0000c620209180800d92000230100000a4202400000550c048c0400a629080980001054100e30000218a22026000021414028c04000522807180000150381230100000640144000040406028c00006a92a09180800000000a103
  | 9 => 0x1aa6a0046020001914038c000001014071808009905901300002028600c6000045501018c00000021284100001010180e3000020284a10600000009504880400c422a0118080148059013000020280024602002540a048c04000000001081000854500a301001880b18a600004054c414c000000128031000019540406300001926400460200164c0048c04000021801100800d502812300000348a10a6020063501028c0000caa10091808005920002301001b0a090a602000011402880400000a8051000000035108200
  | 10 => 0x808144000000101400804006a82a091808009525012301002128602460200000c821080000a09a84298080195404c430000000862104020021495008c040000218801008018940406300001b20b2126020063109018c00008402c42980801040590530000034a0a086000036416214c04008aa2803180001894050c3000021a8600c6000065501210c000000228051000000005908201003128081c6000060504048c0000a6288809800008502812301000008a01c40200000000184240086004051808008005885301
  | 11 => 0x1a80b10a6020006855200c0400ca212071808009525002301000004a01c4000036455048c0000ca21a071808019540012301002026a908600003550c048c0400c0a2842980000854300230100034a4202600003540e048c0400c229a809800014405901300001b20b202602005354c404c000042804071808009525012300001aa6a024602000694c404c000086a18091808018143006300002180b21a6020006914038c0400002106410000000000851030012a42824602000010800880400ca20a071800018535412300
  | 12 => 0x2a42824602000011432481800c090a64180801943041230100000809084000000109420804008612a091808011803812300000b24a0046020043006028c00008080c09180000004050c2010023240024602000180a038c0000002100510000101430123000020286200602004040e048c000000192829030010005901301003288081c6000026415048c0400a682c80980000002100a200002820b10a60200404c9320c000000290629000014d5210130000034a2a106020063105410c000000290869000000040002201
  | 13 => 0x2128400c6000061501018c00006aa0209180001855050c300002020b2006020020016204c0400c2a0286180001190180e30000000a2a104020063105018c0000c2a020718000059300023010032a8099260000314c4048c000080a00071808014d5110130000302860246000043016400c040080a2a03180001894040a300000348001c6020016494048c00000028a6490300019450063000030a640046020001816430c0000002000710080118354123000000042a104020062501048c00006ca82821800018c42412300
  | 14 => 0xc070246000061501048c0000caa0262980000c932006300002920b202600000010002880400c620a0918000119504853010032a070246000036484018c0000ca2020718080195300123010010a84004602005254c404c0000c62120118080115450023010032a80990600004350c008c04008402c849800008520002301003188a80c6000000914038c04006ca8242980800d52141230100230608246020043015048c040000290829000010942012301001b20b21a6000030016304c04004280405180800c805885301
  | 15 => 0xa0a10402000011501880000002286290000000204802010000082a184000000105410800000020286100000001548020100000a62124020000000028400000028a841000000042006200003284281c6020036416424c000000218841000018121402301000008401c40000354d4018c00000d1aa0918080181450c53000030a80814600000010c210800008628242980800d8214023010000084a1840200000840388000080a0005180801812140e30100218030246000006854048c00000d282841800010005012301
  | 16 => 0x2002020000000038404000028286100000003041220100000a620a4000000145404800000010207100800004500e2000000042a0240200000d52008040000192031000000003812200000004281c40200000852008040000192641008000040412200000008280c40000001010188000000000860808000051101200000006a82440000000c932080000001aa821000000000012101000004a0244020000141410800000018001100800000080a2010000080a0a400000000043040c000022a42100000000500e201
  | 17 => 0x3024400000010c018800000020a07100000000500a20100000848244020000114018800000010201100800003040e20100000a62124000000080048804000022a64100000000180e200000004a80c400000010d038800000020207100000002148120100000428144020000016430800000002c42900800004101220000000a4a0240000000c1300804000021840900800004350c200000008090a400000010c04880000001028410080000214022010000086824402000000a03880400001aa011008000035012200
  | 18 => 0x6a908400000010d02880400000006408000000000c410000000629884000000109048800000018a861000000035406200000006a024402000001643480000000006408180000454812010000080a1a40000000c80488040000004071008000045085200000006281c400000010902880400000aa601008000030402201000004a824400000010d01880000002808490080000350062000000082014400000014c404804000029a80900000002150d2010000060a184020000101424800000022a4290080000454c9201
  | 19 => 0x6a90a40200000d4008804000028a64100800002150920100000628244000000144434800000002c629000000021412200000002a82440000000840188000000188031000000041006200000000001c20c0000016204804000020209100800004310420000000a090a40200001444248000000212051000000000108101000004a004402000010403880000001a842900800000000e10300000002102000000095400804000028086900800005050c201000008a90a40000000c50188000000028091008000053101200
  | 20 => 0x8681c4020000000214400000010205100800002050020100000a010a4020000085420800000021a0910000000454c420000000809924000000101410800000028a86100000001501220000000828144000000016304804000000064883000002000220100000a299040000000c9048800000010a641008000041412200000000021220000000c00488040000190011008000000084100000002a01c4000000081048804000018a05100000002140a200000000b20a4000000085410800000022a649000000025402201
  | 21 => 0x8a9804020000016424800000002c849008000045081201000006498a400000011500880400001aa801008000042406200000004298240200000c90488040000212861000000021406200000008481c40000000c40488000000202011008000043085200000004281c4000000016404804000000086880800000590d201000008081c4020000016410800000021a011008000035485200000000b10a400000011530480400002026210000000000021010000060814402000010d0288000000000808808000032402201
  | 22 => 0x32440400000008288000000000121000000000180202000000043440000000006288000000000801010000000202200000000001840000000008208000000000c11010000000218200000000003840000000004088080000000c81010000000192200000000021440400001926090080000454c5200000008480440200000003144180000212071008000035481201000008a9904020000115200804000028264100800000000a101000008081440200000004244040000202629000000025504200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x680d0641805c160541404c120441003c0e0000d0300b0280902007000060140400c020040000000
  | 5, 1 => 0xc02f0b82d074250602c098230ac2a0a4230a02409c26098250902308821004200041f0781d0701b
  | 5, 2 => 0x3b0e8390e0370d80c0d4340cc0e0c80109c2a0c8280c41508c260181e
  | 6, 0 => 0xf4530f0521445013c4e1344c0c84b128491204211c461144410c420c04108c251003f0f83d0f00d
  | 6, 1 => 0x198651906318818184600f05f1785d1705b0345a08c590f0230c80d0c8580345715826154480c054
  | 6, 2 => 0x1d073034721c40010c700c81808c261086f180231b8430606d0003c0e4320346c1ac6a1a46819c32
  | 6, 3 => 0x224320548821c862148420c8208c8108c801fc7e1187d1f07b1e87908c321e07713c491d8751b848
  | 6, 4 => 0x2584a03426254941549324860244900f08f0f08e130261708d2302322c2313c001808a0007312060
  | 6, 5 => 0x180aa08c181800f2a4182a0a7000a6294a428ca2284230c8a027c9e1089d2709b0986e2689926097
  | 6, 6 => 0x2bcbe2f48f130bc2ecba2e4262bcb82dcb62d4b42cc602c8230f0b10f0b0000af094ae120ad2b0ab
  | 6, 7 => 0x8cc6278001b8c51a0750340d13c0030c323106030c230c8c2098c12043c0602316423300000f0bf
  | 6, 8 => 0x3443c340cf000b6338c808c7329c601b8cd22426080cc32cca03cc3324480f0c8000c7284231b86e
  | 6, 9 => 0x190e1380df37826230dd0983c370db180da364d830c7c190a624cd7358260c043354d434c0034826
  | 6, 10 => 0x3c48a1b8f0180ef3b8ed30cec3acea3a4e81b82339ce61384808ce5308e41083f098d938c6e08ce2
  | 6, 11 => 0xfb3e8e30c8483e4f808c553dcf63d4f41b83c03c433284308cc33cc933c842034e51086e0c848
  | 6, 12 => 0x418324146e4105710c2636503108ce4086e405003fcfe2bc8c1b8003f4643f06e0003c138f429c48
  | 6, 13 => 0x34c7400e5438d90010d3b869430004002308c6e12c9442d0a3d87113c234242624c18420c340107
  | 6, 14 => 0x13c484609b0991708d150a00f151160f115451134486e0a0852044608d113786027d100983243c6e
  | 6, 15 => 0x48448128004752047cf71011e1091e180861183c10c23474fd4704b3ecda46d1a0c90b4640d22c23
  | 6, 16 => 0x8d0d19000369282cc231b86049c52498424945010c6e000e5490321b8281cc0048c6040c4448823
  | 6, 17 => 0x61304bc4200000288231a860000e51b86e0c83c2c52e2302310c234b52c4ac001680f4a92900058
  | 6, 18 => 0x120441ecda4e4642c4181004f0f1384dc01109364d47c4d0932ac234742321933230323ed324c46e
  | 6, 19 => 0x50860505400f13f4f86e13c600f0234f42321832099004f03210d1d08cb91e13b1493a120230a8bc
  | 6, 20 => 0x2194e0014d08c325306e52c2608c6e528ca524465212808c2351d4651442511000f143248c30c8a7
  | 6, 21 => 0x5606655c180c956554e5550420a0781b864000f62248954c32549512988c08c23061501b84253c32
  | 6, 22 => 0x13c4358d31588425856003c0d30d5f0f4860f15e08d5d30cb0570433955b569592bc320f0b10604f
  | 6, 23 => 0x1c4d1000ae0c82330c944a0180a969251683e5675990b594b13944d1206b0f0433683d5904730c23
  | 6, 24 => 0x2c04f1b8255c8c35c57003d6f0c96b08c0003c651bd6e0996d094cb205362605e1b96c5acc95a832
  | 6, 25 => 0x12816124e603c43035795e15f3856408d775d8b135c425c4000f83d3617508cb34d5740a17303c4e
  | 6, 26 => 0x578323d57c0b1030b11c158ed000c308c4f0615e0c9640f4233c1175ecf929c860a06b0017a39c26
  | 6, 27 => 0x6058005848080f61b8c15fc2658d7e150425f46118025400cb05800118af1714e0f1005acc93dc43
  | 6, 28 => 0xa0641203039c001f09461893425553946408c6e15d2a060236142635cf01818460d821084e08c32
  | 6, 29 => 0xf05f0f026099734513c0998f0998e635116308c1e8ed1a44362d8a6244810c430998810ce550d87
  | 6, 30 => 0x2bc32400804786413823120962247e10d930986e1200009860648af130430f0a2644942c5901903c
  | 6, 31 => 0x2446e000230019b08d4410c433e04c578006681836d1e15d4308ca1664f36613665cc32799665594
  | 6, 32 => 0x40d054c432684261200f4086e10c8c1b9a010c231519f10c420a89f4b894678321219d1a4606706e
  | 6, 33 => 0xc0e50988c6a0ab2302313d3869d37099a64e5a54d0233086e08c3c6906e68ce528881688324b0c3
  | 6, 34 => 0x6b04708cb93d04a0c8480993c0943210c586ac0f4ec48001aa098b10c8a10015510cbc40c25369a9
  | 6, 35 => 0x1902a5b9b436432515676cc006c843489b142d36134432306e099b008daf001ae0f1ad10c4300000
  | 6, 36 => 0xf0ab03db9131b808c6e195b72f0236d8395b820098483285e36464108ee0c8a26d46e63c430988c
  | 6, 37 => 0x8c6e0fc322e5bf6f80013c941b8891b9bd1b8181149437c4203dbc0e5bb0955f395026e86e3b80f
  | 6, 38 => 0x1700f5a0260c8c30004f08c32364bc65c6e4042608c23061310a1c03f4c331c2557c4308cc71240f
  | 6, 39 => 0x8d70098c330c32261100016a109c2098263e8d92303c4350010c2a4a47c10dc108c8c24ca632832
  | 6, 40 => 0x6ddc830c6e71c400f00f1a00042dc65dcb1458555c51d7146e0c8c33ec327102608c6e16504001c3
  | 6, 41 => 0x23dcc0348c0b13172d170f06e10c004d9007288b1cdc93306e4486e290644c44212044394841b882
  | 6, 42 => 0x8c8c28c23379d274423060326308903c237415f1309e401cf3542c400c37391c33c0006043241cd
  | 6, 43 => 0xc92a394c3369860a0ae6dce113c6808cad09842750a930ce54a1bb30c302255c395d37208116423
  | 6, 44 => 0x4f13210cc21b8be2f58e10d2212873395172e885001d77598b338430f0f7755c82cc322f4b209878
  | 6, 45 => 0x1b95c0f0c808c9432143314810980010c0f1c4e50f026099901f000120e510c0008d9a470005cc71
  | 6, 46 => 0x23023034553e0230005f08cdc10cc70352a320434880f148237603c3cc2321843400d10580d65400
  | 6, 47 => 0x2044803c0d5806e0fd02774ae770c31b9db574237680f2c0ca30d280604225144764000f00024c4f
  | 6, 48 => 0x484012803c2878c48000f4109e208cf409832669e17804f0c86b0608c77c32778203a82318023
  | 6, 49 => 0x121af2a40032cb40f4007a0260a88c324286a04879c8112929099e6794fd7915f130c30f0d51b832
  | 6, 50 => 0x7c0262c4c335d0d659ef099ee108287b40000107135ec590260f44f6484713d447adea1ad997a4fe
  | 6, 51 => 0x3c8653fd4d6f0ec4e48108c5e000e512142395632f1f10c16e389ec00032128261906e3942609848
  | 6, 52 => 0x368c90a0164688b6e00d6f4c30e5f40a0437cdf25c84310ce53eced1f060
  | 7, 0 => 0x809da1c601061a31ba0003cff035fe7fc237f86e7f5fc035fb7e9f9205f87dc4c7d80f1b86e7d40d
  | 7, 1 => 0x82e0a8260830c861b84c0349f03c6e2314381e0613e054d80d12a040c83208e031b8321900d03d49
  | 7, 2 => 0x3fe1b86a198621721a167f215851ff1221384a11840001b8c303e0f838c31b8f657d9b1b8428360c
  | 7, 3 => 0x895364660e8522403e2388a0c12a218821f1b83c8786e0340d1b823809f8205168740d1206e1221c
  | 7, 4 => 0x1ba0d1b846034188a04f098328b2268ac30204488a84c1cc48818ce8a4641ba2888a271300d06226
  | 7, 5 => 0x8c2613e358d2338c86e8280068e318c21130c4c3584c8be2d899fa3562e838481222d24c6e1b800
  | 7, 6 => 0x1923d18129820181306e1280d8a80f8f0180355f062025263b035398ea3903e3857e378da247e832
  | 7, 7 => 0x346e12886131f81ba4457859852438106e2040d11a429064050e3f2063e8a0da154c37e4647d830
  | 7, 8 => 0x2c6269260e30e1d13c8c9207303c180346e0606e13c3291c688022287646034327ec6e1208c4da45
  | 7, 9 => 0x93c4210c0f83e2381e1193a4d2186e3d8f610c8c034d6120c303e4c0344c8d0180ca1892e4b92868
  | 7, 10 => 0x1b81888a5303e528a06e946241ce3f696508f84a8fc4293c0d036142041808c4a8cc0d8303c81a04
  | 7, 11 => 0x10d293fe5b5562a8d9fd96a119648113cd40006e0344c0c8e59608c812571b848166569561d95121
  | 7, 12 => 0x1560c66c4f890321082300205034601080d974418a04a1a20b0f0329346e8465c3586e8dc4f03c30
  | 7, 13 => 0x4d86e192661645f982658c83c91a0c992630c81898818986608c66097e5e828c37f89303cce0622b
  | 7, 14 => 0x9ad218ce6a9a613131a39684a7e4182c4320600f0f0437ea0c8ec321ba2e9a0730c042812671ce38
  | 7, 15 => 0x96d9a0004c8106e0006e9be461b8d53a0009b8300ca6d0346e84e6c90c238ea227f9368a00006240
  | 7, 16 => 0x31a1d1b87a92a18132727e80f82e08180182246e0020e466718d0d608d22946704e4180980f08c8c
  | 7, 17 => 0x36a5193e6d812520359a9d0711b8c396e130364e00023956048fa7358929060189b0239326b0c818
  | 7, 18 => 0x219431911924e130020b1ce76129b74d80f0c8180ca5f0c8003525d8a139036750c1221ba241b83c
  | 7, 19 => 0x620b0626c7e6371e8187f064396770362a08c4c4a659108189806e8524b9160b1ba3d66a6103651
  | 7, 20 => 0x66a7d8904c19c0d5267c130189ec0f9e86e3a06e7ee601200d955299dc8c1ba79961194a4189e200
  | 7, 21 => 0x3fe248506e1b864848c38c62f30e7d84c0d8ac000603003d391b90b1ba7e036621825f0606423023
  | 7, 22 => 0x8364182e83a084c098188980d0341803cc37e5199cc0d192811b8260363ba00161b8180627f83c64
  | 7, 23 => 0x8761d85260a190b91231a14da24dfc3a06e0f00d8425b8381824e841ba7782c710365882c320f081
  | 7, 24 => 0xc80d7d9f9944320344387e181305509a3f03426a1c0f85a670c80d0ca0e8222403647525392307a
  | 7, 25 => 0x60ce4a4649f46e098868d2221920b934640368b8586e0c8899395e0c82384e8aa26888984896c6e
  | 7, 26 => 0x130463582357e63a419a83a2a4640d31818a3c0d1904c8880fa3a280f06e8c68d1b818a32108900d
  | 7, 27 => 0x2246e1203c9f0180020587d5e11a120f06e1b86ea44188dd0b0ca1c42c1803c320606e8fc0f10e18
  | 7, 28 => 0x9adfa368189b0001915e1900d8508c1b9f70029257e0403e5d24e2d66a288c4c31b83c9d46e89030
  | 7, 29 => 0x68c0d89e2a03e9586cff898260c24d062947e28a1086e0344f8ddf9060433fc711ba9357e861b9f9
  | 7, 30 => 0x91a0b09a911ba004029842c6e06032034430350b8ba061ba5b85a130600f0c86e036971648124e96
  | 7, 31 => 0xa6c0f0621c0602357a9a9b40d0361d099198fe991b832a5c6e03c688406e08e060367511a6483818
  | 7, 32 => 0xa7a070c80d0987103c6e27c489f6621b82396c938a2910606ea3235a762d8583c1ba9c8bc42a446e
  | 7, 33 => 0xc92da8064a7c32a461d1ba1d35606080937f8c396c6e0f06e4d9009452d882242059a368463fc73
  | 7, 34 => 0x2040da2a8d154421ba6a9ba5b30c73a88608fc3257d29a52a11b80f30c4f1184830c328300d0600f
  | 7, 35 => 0xa980f9c02686c9325081a96349ec6ea4432a4c6e4e67303c328adfa002a40ca7c0c89f1baa39f6a2
  | 7, 36 => 0x9340d8faa8972a71922f062119840d86e2f82c2350c6411a3c8c46484e7d13c931ba2110c6e12a2e
  | 7, 37 => 0x1540f838641b8188019a0342309832130181812913c321906e098ffa9c18aa63e1b86e8400d57c43
  | 7, 38 => 0x206120c06eaae91000301923882c184867e1ba6c0355f1cc4a03642826aa9d143035f90601883251
  | 7, 39 => 0xa642387d5e12aad0627d82c71ab06e108df1b9290c80d09a10845fc3a21410c1830e498ea3436a96
  | 7, 40 => 0x24e268086e8f80f2c44f10c716500f10e0490c0d03e4d76aae83a101b89f8706e85685a340d4586e
  | 7, 41 => 0x360c034649346e7dc0d3688124c0d0621a0c03c10e2c03657060640c032062af034260c86e0606e
  | 7, 42 => 0x204815784f8fc60ac80d1b80d1825312a250cab19321d9d9fcac1b78ada311a871b8d4182340346e
  | 7, 43 => 0x615fa8c3c95ea29446e13c2603c1850dfa94a3e9855f86da503c6e4581888a1b81c4a3d86e0606e
  | 7, 44 => 0xa4e2e91e60128189ed9b9600d1ba88554182324d9400f368d6ad27d9a40d84ab313c4f8dd5e8c268
  | 7, 45 => 0x128e8036340600d1824d0c89436ab54e61a920320604c08c6e036807d20b0606e9de2f0c22208cc3
  | 7, 46 => 0x96c6e83467190183386e9fe95600d53587303c0d12204230731900010c4a098430620c034180628c
  | 7, 47 => 0x3540d99eb810c1848a6f1b8d6adda30606e192b67e8608fa95060186dd5e8440f08dfe0c00f3fc6e
  | 7, 48 => 0x876561200d03610338da812851ba12ae5166dc18060da08e490c06e82c0d8c86e9800f66a2a1ba3a
  | 7, 49 => 0x85919852571223703c6e9486ea4c188120d0f0328a22f1b8ff318328b4811ba4d944600023a00213
  | 7, 50 => 0x621b0620650e368403210d43062001b81837c260c26582d621321b1b81813c6e1206e4a4c300231
  | 7, 51 => 0x1ba1203423a455f4862f0346e0606e55624a59f91040d57a0d17c6e0340f50df90615e0f2311ba4a
  | 7, 52 => 0x34930c89f0c86e24c436dc30aac23ae9214b616ac90b3683c42c18a20810f1f911a081b855a2864
  | 7, 53 => 0xf1f70620e8ec326501850c329800da400f0c84f8d22e860590ca1f4e4000621f0c8320c2651ba76
  | 7, 54 => 0x9765f836510c818aec6e0340d50c187d83023055adc7168e3e68c467da7f1227e7e218002310995f
  | 7, 55 => 0x34189184c8a06e1ba808beb29a60b8422e84818ac5f413269001f99b20a27e280604a42c181b826
  | 7, 56 => 0x50e069465810c438180dab1f727e08062bd846841906e8f2980cabc098e58f1291b8183a21d87549
  | 7, 57 => 0x8ac0d03cda1b919119f71ba180980d08c6e03c4caf9434d8710f27b83a238dd62839f80623113221
  | 7, 58 => 0x8d8184d8c327c0d0f15f86eb610c6eae95e1320d0606e95c6e7e0188b64203da3848189bd9b1b881
  | 7, 59 => 0x7dc6e00018154181b80f1baba03543802481ba2403de7130ff0623e03e2a034460c80d13e280c86e
  | 7, 60 => 0x4e61b8be4299c329828f1904a0c10b1b9a37da5f03c003da8508030850c30ca188de347f06e87218
  | 7, 61 => 0xca5d48a4b2303008d4992c0010a451b84f9a0b18762303626aba3e13226181438b634206220346e
  | 7, 62 => 0xa449f1c60210e011b832034230346e03c6096dfa8fa2713c0d3580d2322c1b82381a122046e08e2a
  | 7, 63 => 0x84081ae61f1228e8586403634a50641301808ebf4e68f8fc600c84f0006e8aa1f0c86e8501842c18
  | 7, 64 => 0x97a1d68e3e66da57f04803c604dac010c00060321b8321286e89a047dc4c0c80d034930ca1d08c43
  | 7, 65 => 0x352478aa08164c315631a1d220c8180340f0606e7d46e99c2686418a34239ccd613c4a91a0b1ba6b
  | 7, 66 => 0x818861cc861ba7d4da29862078bc6e0ca1d89c188306e8d0ff10a3f55442120931325b9c4189ea1c
  | 7, 67 => 0x9a0481b8181086e601361ba12062699e00fabc6e0355f03c3282a3a2044803c6824c4a0c000036c1
  | 7, 68 => 0x1b86e0346e9ce0c8503c400421cea5b0ab0232ae7f0603a6047ea3f8e4e542c320604297c181b88c
  | 7, 69 => 0x3e0b86048992891b8328b494394462500d1cc0d0609311a3eb0ea00c86e80aa30606e000c39815e
  | 7, 70 => 0xa000d0c01896871ad06e888181b8260620c68c6e03e10918189a442b122606043984300601803e2a
  | 7, 71 => 0x1ba0a0c86413260a049310c6e9a40d0346e1b8180f0480624da1064ada1d1ba0d1b80f2266723215
  | 7, 72 => 0x918601080d03c4c4d871950599deab81dfc0c27eb140f1b84392c180c23f1907384c42099fa0346e
  | 7, 73 => 0xca731a04c6506e0004c1b8b110d5e09a0b9443c10d191b9da50e71a5e6e060189a6039743c1b893
  | 7, 74 => 0x606e864da850239a2227d24857c3210d29180c38b43203e1fa66089a66d03c6ea206e964189bc6e
  | 7, 75 => 0xa4661466319106082e913fc4a1ce3427eb1990431800f944181808c1b84a892be66a0c1b86482aa8
  | 7, 76 => 0x42e678fa14a20e8982371ba5f82a334a69b1ba779a8000608182c4c7f273034d48a62616423808d6
  | 7, 77 => 0xa881850c189a04f0602613214b186803e101ba777e6869d423a369fa443206236368c308e0b88093
  | 7, 78 => 0x36088122648800aa80d9a5801b818b009f9e818132bd8e63f89a95122047f8da1ba9b0f06e0c270
  | 7, 79 => 0x3a2248604a946953d8730350b7e8863fc0d0360e94e0b1c65f9c4603a6c703d5e7f20257e0409a80
  | 7, 80 => 0x60187e059adc4c0624806032aa46e80e51a45fe098600604c1ea3f0c99a1ba6c9b00f0004c06274
  | 7, 81 => 0x84c321c44803c8c10e880627d4a418192280015e0995f50e10120482c6918fe0282c6e85c811ba0b
  | 7, 82 => 0xc0c38f2c383a378b86e2300f5780f24c6e944df8b4c3b1c551903221a83a35a58c6ac868681b84a
  | 7, 83 => 0x4e694b068a1b8188da18035b71ba0a918734a62683423036957f06e1ba91219557e60c1923130c18
  | 7, 84 => 0x7f61482e468124517c0d6022da465d1b80f131439150b57c0f975fc098419a5f69c9f91c473b20da
  | 7, 85 => 0x1b8327d0b1190230c018a80180ca450609f060488b62e83a0a0c00d21830aece8980328861f0c842
  | 7, 86 => 0x19246846511ba140619a669f7944188763f08c6e0629137e53062330c8c31b8260f2310347110a26
  | 7, 87 => 0x1219b1b80da52464a6261b83c1662d062089aa1b8fe5b24c18a59b703c0f1b8f68606e0ca067e40d
  | 7, 88 => 0x8860d1ba511e9f685043862c937c68219f750c0f8d0329c032838231baa5890230028d4840d57c6e
  | 7, 89 => 0x5260c668189f40d1b8300ca181663e0f00d9f43208e341802611a1606073818434e61a8fc48b2a74
  | 7, 90 => 0x50c940c06e09832980738ce1b034939804caaa5b21a464a46eb043227e3e1ba510f06e1ba9179c18
  | 7, 91 => 0xc80d0c8559e4238b4467de0b1ba854a46e10a0324c26a1aba1a00d9923e03e2d484641ba9281064
  | 7, 92 => 0x9e43c94832061fc8761aaea0c11a9f27e5d89881ada9185c0d1546e834e81ba8d8aacb42e1d1b8da
  | 7, 93 => 0x82c6e37e8e7dc1827c1813c189e00d0346e0352d24cf68d09f062518d0734e46e1b8306dc1866a02
  | 7, 94 => 0x6251a74289a0009b0438928d919b78f818acd298f9f808e4d841da1ba37060231c67d0f26148832
  | 7, 95 => 0x80aca95c3087634230301a0481225203eb518206aa423036310604a826871b9fa098810c80d11832
  | 7, 96 => 0x8dc6e03c896680f10e84b260d0365c06018841f7a0a1d9806e1b9f70c95e13e111b80f0020b1b929
  | 7, 97 => 0x79c6e1080d3680d50c43981291b8420c84c03ce98329003c6e0c22aae0428b432acdb79446e8f276
  | 7, 98 => 0x3da3a7e042a3432860180600d0606e03c429340d19eb54a5b717c4699a419c46e81842a9460b0481
  | 7, 99 => 0x26f5880f0620b08ecb94032ac86e06060b36611ba2a9704f1bacc03e9103c4a0606e7e86e1b80d
  | 7, 100 => 0x36601283c099b79180dafecc5786e84e86a180d0f00d524930a0321b8e80c0c31bab89a40f1b818
  | 7, 101 => 0x2046e20426464328b4460601885a107eac325222842a5098931b8da8be0b8fc26af03203d2108e8d
  | 7, 102 => 0x360693e7606043adac103ec888ce83588103c32b16af108328126145a4603c6e1820b8b01836abd
  | 7, 103 => 0xb2818a3616182594e69d11a081543c36a9c13c6eac04889287a246e1800f3fd5f0f0320f00f1b826
  | 7, 104 => 0x606e57c326dc7142c1803c6e034e503e5fb24601b8418d23c03c6e7dcd510c730346ea4e041b826
  | 7, 105 => 0x88a681b9f89923180a9a79e5e8304c9886e08c460606e0c84a91eb48bec61b893192308592286c0d
  | 7, 106 => 0xc8d67ea021b9f97dc717e4940c9435903203df81ce8a1b86e0600f191228ba88a444608c468500d
  | 7, 107 => 0x3eb61b8930610b1903c8465f84295a580d858811300db2c0f0603284830b186e122a612823898c3
  | 7, 108 => 0x36181b88c8b6688fe041204f80a0ea442300233812911300d8f44c8c48c08df89464b3a49f1b90b
  | 7, 109 => 0x818ec1819297
  | 8, 0 => 0x1b80d83464b4ed3062a47da5c822a11bad21bac27dad11ba0d06018192c4062d0822cf8780db39f6
  | 8, 1 => 0x62d8a7ad4a2c32b446e1bad3b12d7062cfb09f6822d68346eb480da86ad7d864b12d5062d487a8b
  | 8, 2 => 0xb6a088200db68309b2a1a22ad87a1e036d1b700db580d82064b52881b80db5a08b6edaa92d9a92d5
  | 8, 3 => 0x8226cb1018b12cf972dba2c18036d3a2267b56a4191f6b11f68206eb62d2036d9b703299ed40c06e
  | 8, 4 => 0xb62d282288b6a9ea8464b3818062d31bada03e5d1b86e9b018b49f699edb062d4036dca9032b580d
  | 8, 5 => 0x9b06eb5ad5b5e6c192a4036cfb5a880620d062a199ed01906e03ed5b768b87ad3a8418a92d77d832
  | 8, 6 => 0xb4ed0062a1a7a1e1b9f61b80db4ad30620d8225db5aa4b5ad0b7a88b4a1e0c2d103ecfb6adda86a4
  | 8, 7 => 0x36dab4adc062db1badca2e08062d30629ea92d6822d8b11f6836dbb46d2b72d68346ea2edc99c0d
  | 8, 8 => 0xb6edea840d87ed2062d07dad3b7818b41f6b680d036c487ed103c0da225c87c3206018b66087dad6
  | 8, 9 => 0x1baa18200d8780db38180c2de0340d1baad99c6e87c18036dc036d403c6e06267970180c288a7adc
  | 8, 10 => 0xb3ad41921e035f6b5ed0192d687aa4a78640c018b12d91bad4972c21ba0da9018b100d1b86e7d818
  | 8, 11 => 0x360db7ad3062c2974180ca0d1badcb4a1f8201806018ab6c4b700d1baddab61e0365db700d836d5
  | 8, 12 => 0xb7818062d7b3e6c1baada92a1b4ede9721f1b86e0625db560d1b830b4a1f7dad0a920887ad6b606e
  | 8, 13 => 0xa8418b6e1e9766c06032b4ad7062c2a7acfb7a0d062dcb12d587aa487e1eb600d1b80da786e1ba67
  | 8, 14 => 0xb5a5cb0adea92ad836a11ba8b1bad387ec2b106e7da1f836d5b4e1e7dad8036d3b4a5cb12dda92dc
  | 8, 15 => 0xa92d6b4818ab6cf822d4a92da0628bb080db4e5cab60da92de7dad8976c4a92d29721e7dad6062a4
  | 8, 16 => 0x3ed49b29e062c29760d1ba08b6aad036a40606e1ba0db12d3b66d8a2e1ea22889766c9b2d2b62d6
  | 8, 17 => 0xb6288062ce192dc1ba679b208b56ad060181b86e82018b706e0c288b66a4b526cb6064b46671b80d
  | 8, 18 => 0x36d5b4ec2a86d40625d9b00fb4add0cad9b6c0db4e08a780d9740f034300340db4ac41ba08b66d1
  | 8, 19 => 0x7d818b661f822dd03ed6b4c18b3c18a86ddb5ed9b46db8200db6edda92cf036dcb1018b5ec487ac4
  | 8, 20 => 0xb46d6b6adbb5df6036dc8228bb12dcb4c0d192080cad67dad1b386eb4a9eb7aada9018b46670346e
  | 8, 21 => 0x36c2b5a5c8361fb6c0db12c4062cfb6ade87ace7dadc8360806208b12ddb400db561fb521e0369e
  | 8, 22 => 0xc1f6b100db5e67b4adc8786eab667972dbb660d822d0b45f687ac4a921fb66d11ba88b780db66db
  | 8, 23 => 0x83418b5ac206030b6e0db5a5ca90300c018b12dcb3a1eb128b0c2d8b080db12d3b746483464b765d
  | 8, 24 => 0xb5eceb4ad0976080ca1eb4688ab6d8a2ec28346e0c2a40caceb42da87aada903087ace9b00d0628b
  | 8, 25 => 0xb4a6c87e1e1badc192d7b500d1ba0d1ba67b480d9b2d3b76d00601803688836d3b621e9746eb700d
  | 8, 26 => 0xc21f062d78786eb3ed4a7ac2b486e03c0fb5ad58206eb7ad3b120d972ce97418b4064b3c0fb5add
  | 8, 27 => 0x62d9b7832836d5b72d006018
  | 9, 0 => 0x300c0300c03019030190640c06419030190640c064190301906419064
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 9 s ws hint
  | 2 => checkCutEntry dom_39 roots_39 6 s ws hint
  | 3 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 4 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 6 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 7 s ws hint
  | 7 => checkCutEntry dom_53 roots_53 5 s ws hint
  | 8 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 9 => checkCutEntry dom_43 roots_43 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 86 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 86 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1169 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1168 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1169 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192)) (range_split (range_split z6_208 z6_224) (range_split z6_240 (range_split z6_256 z6_272))))) (range_split (range_split (range_split (range_split z6_288 z6_304) (range_split z6_320 z6_336)) (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416)))) (range_split (range_split (range_split z6_432 z6_448) (range_split z6_464 (range_split z6_480 z6_496))) (range_split (range_split z6_512 z6_528) (range_split z6_544 (range_split z6_560 z6_576)))))) (range_split (range_split (range_split (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640)) (range_split (range_split z6_656 z6_672) (range_split z6_688 (range_split z6_704 z6_720)))) (range_split (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784)) (range_split (range_split z6_800 z6_816) (range_split z6_832 (range_split z6_848 z6_864))))) (range_split (range_split (range_split (range_split z6_880 z6_896) (range_split z6_912 z6_928)) (range_split (range_split z6_944 z6_960) (range_split z6_976 (range_split z6_992 z6_1008)))) (range_split (range_split (range_split z6_1024 z6_1040) (range_split z6_1056 (range_split z6_1072 z6_1088))) (range_split (range_split z6_1104 z6_1120) (range_split z6_1136 (range_split z6_1152 z6_1168)))))))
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
private theorem z7_1248 : ∀ i, 1248 ≤ i → i < 1261 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 1248 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1261 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608)))))) (range_split (range_split (range_split (range_split (range_split z7_624 z7_640) (range_split z7_656 (range_split z7_672 z7_688))) (range_split (range_split z7_704 z7_720) (range_split z7_736 (range_split z7_752 z7_768)))) (range_split (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))) (range_split (range_split z7_864 z7_880) (range_split z7_896 (range_split z7_912 z7_928))))) (range_split (range_split (range_split (range_split z7_944 z7_960) (range_split z7_976 (range_split z7_992 z7_1008))) (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088)))) (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 z7_1200) (range_split z7_1216 (range_split z7_1232 z7_1248)))))))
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
private theorem z8_272 : ∀ i, 272 ≤ i → i < 279 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 272 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 279 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 (range_split z8_112 z8_128)))) (range_split (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)) (range_split (range_split z8_208 z8_224) (range_split z8_240 (range_split z8_256 z8_272)))))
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

def target (x : Fin 6 → Bool) : Bool := (3745869044468198056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [10]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [13, 9]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [15, 7]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_130541__k11_aux

theorem PEqualNP.Outside.V_meta_130541__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745869044468198056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3745869044468198056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130541__k11_aux.upper, PEqualNP.Outside.V_meta_130541__k11_aux.lower⟩
