import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95919__k11_aux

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

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x3770f7f5777ffff03770f7f5777ffff03770f7f5777ffff03770f7f5777ffff
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x57777f7f57777f7f5777ffff5777ffff57777f7f57777f7f5777ffff5777ffff
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0xf7f0f7f7f7f7f7f0f7f0f7fffffffff0f7f0f7f7f7f7f7f0f7f0f7fffffffff
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x3770f7f57777f7f03770f7f5777ffff03770f7f57777f7f03770f7f5777ffff
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(19, 3), (23, 7), (39, 7), (27, 11), (44, 12), (29, 13), (45, 13), (46, 14), (31, 15), (47, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (39, 35), (51, 35), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (45, 41), (46, 42), (58, 42), (47, 43), (59, 43), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57)]
def r1sG : List Nat := [19, 23, 39, 27, 44, 29, 45, 46, 31, 47, 19, 19, 23, 29, 23, 27, 29, 27, 58, 29, 60, 31, 62, 39, 51, 44, 39, 45, 39, 46, 44, 45, 46, 58, 47, 59, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61]
def r2sG : List Nat := [3, 7, 7, 11, 12, 13, 13, 14, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 36, 37, 37, 38, 38, 40, 41, 42, 42, 43, 43, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524738307]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 3
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xb03b1c5f69904ec93e51fe3b
  | 7, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ffffaaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccccccccccccccc5555555555555555
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2b4776b1a39ac6886
  | 7, 0, 0 => 0x2c68e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | 7 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5fe8002d4c73c9dabff6fffffffd402d4fffa017ffd2bfacfea7fa3f8af85fef973f65d7f35e6df8f38c362540090
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff8003ffc31c8d81b76fffffff800000fff0007ffc00f00fc07f83f80f803e7873f60c6f31e64b8f3ce3727e4890
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 8 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 8 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 8 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 8 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 0 → Z 5 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 3 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 0 = true)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 8 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 8 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(19, 3), (23, 7), (71, 7), (27, 11), (29, 13), (31, 15), (79, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (31, 30), (71, 67), (83, 67), (71, 69), (71, 70), (79, 75), (91, 75), (79, 77), (93, 77), (79, 78), (83, 81), (83, 82), (87, 85), (93, 85), (87, 86), (91, 89), (93, 89), (91, 90), (93, 92), (95, 94)]
def r1sG : List Nat := [19, 23, 71, 27, 29, 31, 79, 19, 19, 23, 29, 23, 27, 29, 27, 29, 31, 71, 83, 71, 71, 79, 91, 79, 93, 79, 83, 83, 87, 93, 87, 91, 93, 91, 93, 95]
def r2sG : List Nat := [3, 7, 7, 11, 13, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 28, 30, 67, 67, 69, 70, 75, 75, 77, 77, 78, 81, 82, 85, 85, 86, 89, 89, 90, 92, 94]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 7
  | 6 => 11
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xc61b67ef7477dd813e6510cb3a4cc29e2011581d1ca5c5e616821386
  | 6, 0 => 0xdc0183aab6d73b30981c673a86c03ac177d83d70755dd770674e85b74a3b0f0945c2a0bb28ca70c62045feb6
  | 7, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffcc000000000000ffcc0000cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff0000000000ff00ff00f0f0f0f000000000f0f0f0f0aaaa000000000000aaaa0000888888880000000088888888ffffffff0000000000000000
  | 0, 1 => 0xf0f0f0f000000000f0f0f0ff000f00000000000f000f000f0f0f0f00000000000000000a0a0a0a000000000a0a0a0a0aaaaaaaa00000000aaaa0000ffff000000000000ffff0000f0c0f0c000000000f0c0f0c0aaaaaaaa0000000000000000
  | 0, 2 => 0xffff000000000000ffff555555550000000055555555ff00000000000000ff00000000ff00ff0000000000ff00ffffffffff00000000ffff0000aa00aa0000000000aa00aa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x29c62b55446040aa20ccb5524c50290661214e33140a4188205
  | 6, 0, 0 => 0x144198a0620cc5a8194419a806510c5601953198a0650cc5901943718a068a88331594331600620cc5101944315e06
  | 7, 0, 0 => 0x144198a06
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffd45ffbbadeff5befffffffffffa3e1f478d73bbae76ffd45ffbbadeff5befffffe0044
  | 0, 1 => 0x28c445189d23a1a470d73ba0044d73bbae76fffffffffffd45ffbbd73bbae76ffffe0044
  | 0, 2 => 0x2ba0044000000000fa141f43805c1e0b87ffffffffffa3e1f478
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc801f900a4a77496f1b5ee36fff83e1f078c73998e761b400368000066006fffffe0000
  | 0, 1 => 0x38c667189c03818070c739800000318806761b5ee3680ffc01ff80c439188761b5ee0000
  | 0, 2 => 0x3fe007fe4a11c900f8001f00007c1e0f87fffffff80181e03078
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 22 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 22 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 22 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 22 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_95 == dom_95) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_95 goalM u ys) : RunD dom_95 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_95 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 11 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 0 = true)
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_95 goal_95 := by
    have h0 : isConstB dom_95 goal_95 = false := by decide +kernel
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

end S_95

theorem low_95 : Lower dom_95 roots_95 goal_95 8 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(39, 7), (71, 7), (44, 12), (45, 13), (46, 14), (47, 15), (79, 15), (39, 35), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (45, 41), (46, 42), (47, 43), (71, 67), (71, 69), (71, 70), (79, 75), (108, 76), (79, 77), (109, 77), (79, 78), (110, 78), (103, 99), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (109, 105), (110, 106), (111, 107)]
def r1sG : List Nat := [39, 71, 44, 45, 46, 47, 79, 39, 44, 39, 45, 39, 46, 44, 45, 46, 47, 71, 71, 71, 79, 108, 79, 109, 79, 110, 103, 108, 103, 109, 103, 110, 108, 109, 110, 111]
def r2sG : List Nat := [7, 7, 12, 13, 14, 15, 15, 35, 36, 37, 37, 38, 38, 40, 41, 42, 43, 67, 69, 70, 75, 76, 77, 77, 78, 78, 99, 100, 101, 101, 102, 102, 104, 105, 106, 107]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [122524395113484]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x21164c3f
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff000000000000ffff00000000ff000000ff000000ff000000ff00f0f00000f0f00000f0f00000f0f08888000088880000888800008888ffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x235a86
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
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
  | 0, 0 => 0xcd75f9af3a75df4eebffea1ffbdfabf1f57cfffffffff8555f0ae3ffffe0042
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcc71b98f3a34d746ebffc01ff80f03f1e07c0fbec1f7f8041300e3ffffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 36 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 36 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_111 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_111 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_127
def pairsG : List (Nat × Nat) := [(19, 3), (23, 7), (39, 7), (71, 7), (27, 11), (44, 12), (29, 13), (45, 13), (46, 14), (31, 15), (47, 15), (79, 15), (19, 17), (19, 18), (23, 21), (29, 21), (23, 22), (27, 25), (29, 25), (27, 26), (58, 26), (29, 28), (60, 28), (31, 30), (62, 30), (39, 35), (51, 35), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (45, 41), (46, 42), (58, 42), (47, 43), (59, 43), (51, 49), (51, 50), (58, 50), (60, 52), (55, 53), (61, 53), (55, 54), (62, 54), (58, 56), (60, 56), (59, 57), (61, 57), (71, 67), (83, 67), (71, 69), (71, 70), (79, 75), (91, 75), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (110, 78), (83, 81), (83, 82), (87, 85), (93, 85), (87, 86), (91, 89), (93, 89), (91, 90), (122, 90), (93, 92), (124, 92), (95, 94), (126, 94), (103, 99), (115, 99), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (108, 104), (109, 105), (110, 106), (122, 106), (111, 107), (123, 107), (115, 113), (115, 114), (122, 114), (124, 116), (119, 117), (125, 117), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [19, 23, 39, 71, 27, 44, 29, 45, 46, 31, 47, 79, 19, 19, 23, 29, 23, 27, 29, 27, 58, 29, 60, 31, 62, 39, 51, 44, 39, 45, 39, 46, 44, 45, 46, 58, 47, 59, 51, 51, 58, 60, 55, 61, 55, 62, 58, 60, 59, 61, 71, 83, 71, 71, 79, 91, 108, 79, 93, 109, 79, 110, 83, 83, 87, 93, 87, 91, 93, 91, 122, 93, 124, 95, 126, 103, 115, 108, 103, 109, 103, 110, 108, 109, 110, 122, 111, 123, 115, 115, 122, 124, 119, 125, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [3, 7, 7, 7, 11, 12, 13, 13, 14, 15, 15, 15, 17, 18, 21, 21, 22, 25, 25, 26, 26, 28, 28, 30, 30, 35, 35, 36, 37, 37, 38, 38, 40, 41, 42, 42, 43, 43, 49, 50, 50, 52, 53, 53, 54, 54, 56, 56, 57, 57, 67, 67, 69, 70, 75, 75, 76, 77, 77, 77, 78, 78, 81, 82, 85, 85, 86, 89, 89, 90, 90, 92, 92, 94, 94, 99, 99, 100, 101, 101, 102, 102, 104, 105, 106, 106, 107, 107, 113, 114, 114, 116, 117, 117, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0xfffffffffffffffffffffffff
def pool6G : List Nat := [104863220564739]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 8
  | 6 => 198
  | 7 => 1443
  | 8 => 884
  | 9 => 49
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf50e8d07ef74a30ee97fc8b1defe2c8684f2081a45f78da8124d648703a0a9cf
  | 6, 0 => 0x531e28645125d652507f61134f30967e4e3cdd754e32f4144ddff5874dcb0c904d7c6ba2473343904644405445896b10451be6f1449d0a924231f8b83f3a0bc53edc31563db8981a39f9173f378053da371d2b2036c6876b3533bad53463a858343a81e132b5acb2321b0289316da87630d6b87e2d9969f12c0753bf298ffe9a292decfd282137ce275e69d9274e4af7249fff3d221807d9208178ca203574711fba350e1f98942d1ee9cfb81dfe6e961d03ee5e1bb964cc1afc300b17bfc3b2171d00aa133958aa11e509460ff1683a0eca752a0da6af770b71e6fc099718f8071d07db0456440604306f1f03eb20ac02dc2ea501aae7c3010185fd006cfe9c
  | 6, 1 => 0xa296240fa283c63ca2806129a11a9d879f283bdc9e731fde9a0b3eb698f168ef97ec637e95148696937abedf935ac6bc9183a7a590a9629f907e80cf9042e2738d65d0ed8cf978fa887d42da88412aec86743d728647d490853f677184e2000d840ebd7a8322f9bb7ebb9ab77d5373e27d36d2f47cb59c7b7b483a9178cef915789afcba7603cc8e75917a7a7556a16d7450000c729ee27f727b8fd272020f207131eff76fd65c256fa3efbf68e3c37e68a74c15681f28436774465d660ebd3364e207b664542da7630d346462d7854861e648eb618f6026617279cd5e9f43a45cb52d155a88fd95591270ca5870b3195819549d562a0f6b55f1f0d753fccf8b
  | 6, 2 => 0xf032e1b5ee68c372ec147f8eebec25daebc22e38e704dad0e6dbbd67e2759fb1e0741cc8e072c057ddd6be4addc059c2dda16417dd01a701db7b1335db11e080daaac5edda183262d5dd8500d541616dd391d4d1d25012d9d1e96f40d02266abcdf471e5cda0fae2cc64c6cacbdd043fca63ffa0ca108a16c9ba9aacc76545dfc755bbecc7203ea9c6dc4cfac53009ffc4c3f149c1bf04c5c18618a1c16890d2c1574a79c0ff71a9c001035dbf6e2a88bf508b34be74452dbe67bfb3bd5b8129b6f0723fb40be872b3d276a7b2eb8cfdb2b15729b1bb815aadf4fb33ac70884baab446dcaa7d907ca9c0f997a7f8547ea5e1ca36a58afd1ea47b56a0a4635603
  | 6, 3 => 0xfed3f6a6fde104d5fb1dadecf60f43c4f54f036af1d61b06
  | 7, 0 => 0xbfe21200b7efc6a0b530f2b0b1d8a170b08189a0af3449f0ada0c450aa9374f0a43a2c80a35e04f0a15f3e709ec861709925c58098bc15f097f3202094abd0609380fd40901d23908f275e108ec678308b20ca808a6c06e0863fbfc0829145a0822b4a30800c97f07750b40074f5184072f7f9a06795472067530f506702c4b065e0f15064302cb060a6a3f05af99e505adbcb6057cdf82054958ff04e1b3c904bc78390493437b0484cc9b0466ec34045ad59203a1c3d50392c5b203804ce3037872b202f6ee5302dd727602a8b174025d31940257a05d023fd4bb01d2acc301c0a2e701a196cd017b4a050170ae5b00ef0bbb00ddacaa00bd1dab0076f404
  | 7, 1 => 0x18e33e6c18a974001827dd8517f3691517d3959d17a5ba361791d5471771e381173e0bcc1705552616f21d4116d9da4616bd0a591699bfe7168978ae166030cc1659026b15ff762c15fdd88f15f90cac1581d04515568145152fb4ee150a310714e124ba149c24eb146ac20b145aa53b14445eca13f7d32513a9910b12e2be6d12c994d312acc89b127d75521268587c125300e0124f85dd1246b2cf12462bd412373fbc122f385d1217d21811b81b0611a581a21132116d1101f5591092f7cb1090d4930fccd50c0fbda5f70fb5417d0f49b4150eb93ba60e8866b00e150fb00e0823360dc19b8b0db22c3a0cff68d80ce1019a0ca42c5e0c7135af0c50b140
  | 7, 2 => 0x21fdaa3a21fa3f0921d4aab721b0ac8821a30c4a2195525020f4c86620e5525020ce2b7620b904b820b88aaf20a9d5a320a3afea20924aed206a95232022f7f5201b7f3d2014f6c61fec59ca1fc5d5bb1fadc5b81fa05fb21f87d6fe1f84e77c1f6805141f0c3c231ee4a5a61ed7b4ba1ec5cdd51eb015441ea6debe1e2997161e17b0751e0e51b91dd253aa1d803ecd1d3c2d0e1d207d1e1cd9d5571cbc460c1c5b8e121c1b4f211c1420c01be51b771bda33fb1bcbd4961b5428471b13e7581ae869901aa5aeb51a63583a19dea58d19a37236198e6699196cb196193520121933d4e91931313f1923043019160c4e190ee44f1903508b19011df918f72615
  | 7, 3 => 0x2c9f89672c76e7bc2c6d3d172c6d3bcb2c5edd722c4ef6122c2d5c962c0bc31d2becf9ce2be8b1b12be719652bb7946e2bab9cd32ba14e5f2b8c9e672b30777a2aaf75172a994cca2a26d4ee2a23f4e02a1d15ee2a07321429cea10f29baed72297920bb29689b072920c36128e7c89828e7344628ab0abf2899f5ac2891e9e2286b66a52848147f27da2af827b15065279a93582798bc54277624e82763609f26b2557d2694b2782693d7bd2682ce26267a268c2650a4c82631db7925de164a258e4f99254d36b0250e7a2c24b2ba81249ed5922461f7992460eddc23ffcf1d23f4142323daaaca2347ba412304a4c822b6e41b22b0485022776461221fe481
  | 7, 4 => 0x3ac20c3b3a9dbba63a542d033a4ded1d39d9bc6e39529d45390c942a38548d833816df6338095fd8375336a036fe534f36e9b4de36931247367e9fd2367e3a47367c4482366f70bd364414c6364008a5361e1684360fe990358211e23501054b347febe2347c9b2f3437b002341521d83374073f335a973e32f7a62632cf991732a63d72328181fc32794d97323c3d3d31e7404631df1fd531a237ba31726c9c3143cb5b30e893b330773b9f30166e862fe1f3432fa440a72f89bf642f2ce4cc2f0fa6db2ed47f692ea2529b2e50538c2e2af0ab2e13f8db2df7d7e62ddb2bc12d9d91822d93de222d58501c2d147ac22d0125432cfff2c22cd3970b2cc663a7
  | 7, 5 => 0x4537fad1449cab7f448f6a41446036eb44046dfa43c02be1438de508437aad9d4361a93f435b2a1342d7b8eb42aa1d8c428bfec142843a2242684e7d4224088b41dc4ef441d2ae974163bf0d4131d7c84128b8584121384240d7e2fa40968894407c8821401a2ca240175a8b400fab323fefa2ee3fdd1e233fda6e2d3fc732ad3fb78c003f9b7e3c3f7b91d43f66c3a93f0028873ef440913eed3ec03ea6761b3e5784fc3e43a00d3e19e1073e17aa953df16ff83da1925e3d6d90453cc72e693cafc4243cabcc2d3c7aba583c67488a3c5a87423c3a7fe33c1464d73c0edef13bf15eaf3bdd40a63bcb07e53b94d43b3b8824803b7ba0d23b7af2253b006796
  | 7, 6 => 0x4f9ad1f84f794c924f3dc68f4eee4c044ebea1d94e93473a4e868bff4e520b5f4e3b135b4e1cfbd54deb8f024dc826234da5832d4d77ae3e4d51dbb64d23f2344d005ddb4cd6719a4cbe08404cafc42b4c761c6b4c1cf48f4ba1a81c4b738f9b4b4903c74b302ba04ada42f34acb4e804abd17144a9e4dc54a5f2ddb49fa0c0449da3a1a4991c11b4982a83a497e7129494d308d4935cbf24928cfc248d1af4748ce69e54896ed0a487700a248471d164831d79c47c5eeef47b4accf479cdda9478ebddc477ff63c47690df24764b0df47452028472c79c2471cba9c471319634712b007470b1f8f46d83668465ec54c46163cbf45c41d5d45569c914539aabd
  | 7, 7 => 0x5bd7960f5b73dee65b2b97465b0c3e735ae63bb05aa9b1995a85d80d5a7c5bdc5a6aa0d55a25d20559f28e5759c7dc1a595f39e2593f69f95923a62658d6503158990b0c5896bb395882d64a586e969a585a78fd584281cf57dd024e57bfedd657070c4f56fee7b2568b7174565a280c562a0f6b55e8acb955e5f96d55d7af67557fc666556ef3b3556324d55553719b5551201e54c5c3a154930cbc548979ee548918885463526e5428944e5425533754186c9553e2c529531b31dc52cd7b6552720c6052693dc652313ac051f78f8651cb327951b27c0b519206525180ed0e5174423a5143c95d5105728150bdd60f50984c7750538bb15046531d50068e5d
  | 7, 8 => 0x68ee89f368e6710468afb552687afa54686d8b4c6863a4fe68562d846805d10f67e71fe967764c0967690736676080546740185f668c651665a3f96a6524d4b464e7d4c564e4a61b64b2fce3647e4f74643dc7a9640b0b216407f08863e67dd563d279b5639367c0636292ca632d2c436310e58462f9466b62e9a1cf62ccf2c4629a79386275a1f861c4ca0961bf2c7961bb2db4617e618d6171610a617088556145a553612f212e612af0f560d8711c5feac0205fe8db155f722f0b5f2e7e875ef3819d5e2491bb5e1180a65e0501665dfc1d035dd1ec855d81b6995d514b225d3e69435d3e28165d1d49095c6f7e7f5c604bd35c09abb45bf685265bf3cfaa
  | 7, 9 => 0x7570a5497568e66a749600877477b3817473effc74650842744b2fc67442312e742244c673f4cb4673a42ebe7318b3507304484972edbd6672be5d8772b06053729db504725cb801723b03ce722023d07205036b71f9328571b92bee70e28eb770abd6ca70988420708c04e0705eae6e70303bef7014f6926fc67ec16fabdfc36f766f296f33a72b6f04f9de6eb8d1a76e7d88a06e6448996e542dbc6e304b066dfe3a3b6de910696dc863826db32c936d33b51a6d32df956d035f566d02bbed6cf4bea56cda83836cd8ee756c91e0be6c8a5b1b6c3955c36c1b2c206bdbbe3f6b9ae2176a6ccfd86a61d7f46a31dc9469fa57be69d59c8969bb50d4691db11f
  | 7, 10 => 0x80b44e8480aea1b480980f6f80417eda8008703c7f27a60e7f17214b7f0b4f9f7f0541c27ed3be277ec090487e36f1407e09bf007ddf8e827ddc7ee47dc6b32f7dc0c5337d6d98b07d6c15fc7d65569f7d5f779a7d58310d7d4c2e8a7d3698b97cc6eb497c43909b7c3918fc7bd4c2487bb1d2817b8e61bb7b4e4f277b4e07a07b3f20127af48ec67a3f320a7a31278c79fd4f8379e783ce79a807f87959983a795538f8793f9642793372e678a1101078a0fa42785591a8784437a378273e627821608f7817b8337802883377d0a06477c838b3779110357787a42877322ee8763c3336760a71ff75d861e675d00e4175a260a67595b231759330d2758401bd
  | 7, 11 => 0x89aa108289a4f14a898530ae89693b0d8947aa3b8916932e8903e7df88fc8f4688db1f0e88c88d2d8896c6c188941f05885711bb8822531b87ffda0c87ed9a8b87e6404787cf051687667ba1875bae1686f378b48694873c868e9052867edc2c862eae2a8627a00085d32e13856ed5b2854d7a54853763cd852b067c8524b87e8505c93884ca7b7484a3647c8496e31e848e986f846045eb845849ea840eb8c6840acbf583e9d2f583d8973a83d55b4e83b5fb2483b3d10983ad7fec8395fa128387904d832734518323c835831cc39283134f62830044b182f4d4ae82af60f182327c3682255abc81f99a1681da1edc81b5bea8813a4a108129a3d480eb4c13
  | 7, 12 => 0x965daa89961813fc95b8ea3995ae316295a3c70c955ff46d953208b395100f3094fc078494b41c9b946e819f944ae957944781f6940b710d93da54a193c5aa7593c53f13938c4e49937441ff9347b7de9313eb4992ac29d2928f73b692165aca91e8810f91ca146791b24d659199fc1391560a8891549cab9113a2ba90992a668ff38e718ff1716e8fe67b148fa5c91d8f156fc48ee398e88ed7b53c8e4a8ecf8e40b9f28e112fb38deb1aab8da15e9c8d83a03d8c83b5408c64859f8c4fa5918c4400d88c384a368c36411c8c2d62ba8c1f03558bfecba98bc699bc8ba7fbe18b85b24d8b7973b78af8dd748aeb0d078acb3b1d8a6f722c8a6c67b38a43854f
  | 7, 13 => 0xa27a91eba2618958a25a383aa257c8cfa23a6db9a1e8076da1d88848a1c4a359a15f104fa15a5326a140f655a13bc272a0d8e4b1a0aa0458a08deef7a0801229a07ca7059fcf6de89f9ed0dc9ef5815a9ec982f99ebf4db09eb466349e9479cc9e64f7ce9e36c5729e2165459e0ff80c9dede79d9d8a62739d7fe0ee9d68ba619d30928d9d1ccf2c9d1992669cccecc29cc42ee09cc06a8a9c8dd2db9c542b6c9bfd82819bf03e879b20331f9b0997579b02a3d69a85c86d9a5a1d339a4a440899ffa31e99e8ccdf99e8769b999572f69982f66d993a6305991a769d98d1428798b731ef98aea37a985ee45897b68f5e97ad9c0c97acbdb1972a67f6966ea317
  | 7, 14 => 0xaeeed067aea20834ae1cc239add09ee0adc0bf04ad89a750ad87244fad62c5d4ad52ca0fad1cade9acab0d94ac9d4b7eac52b293ac247027ac013418aba17a17ab52d8f7ab1a4f76ab18a376ab00f988aa2d9db5a9d98de9a9c9db72a960d11da909ccaba8de8f5ca8b96270a89574a1a890d603a8564541a852ecffa84eb3eaa7a7a77fa743bb96a73e3472a73b2015a70b66daa6b5c5a1a69eee82a659c14ca658f42ca6469128a6240787a61e8728a60f0056a60027f2a5c41861a5b70c88a592a6daa5368860a4e76e44a4ade5d4a46f8489a4655b54a458f83ba454e127a40dcb03a3af0e4da380803ba345b2d6a2d4b0bba29e7d11a2939595a2853630
  | 7, 15 => 0xb864182bb8635686b846c6edb7d3b3b2b7a1f54db78e6097b777c4cfb76fe95bb7599c14b7551651b73af671b7170aceb7103733b70cde0bb6f5ea46b6e288a1b6b87180b69d1d95b69361a9b65761bdb655174ab5f71899b5c738d6b5a043ffb57b861fb55bb435b55554a6b53b018cb4e29900b45d2689b398956eb393fd6bb36ec44cb33ac233b33107d2b3269d65b2df2d80b2d7cc3eb2d4fcb7b2aa2beab23a907eb218955db2053b79b1a71836b17be717b15d7dc9b0b8af4db0b3ed14b0a4bdffb09e25f0b09ce0c6b099d506b07dc9feaff01394afe8bc0aafe18784afdf39f1afc067caafa095e0af5c0aa0af489187af476e04af44ccefaf153b88
  | 7, 16 => 0xc5464492c53766f3c510a3f5c4e86bb0c470df7cc45af3f8c44bc600c3e25d53c383d462c320d880c306fc89c306eabcc2cf002dc27c6a58c1ef4465c1b5437ec188410cc18604b2c17ed651c1745c1dc1597586c11c134cc10e17abc10b3891c10080adc0e7d6f4c0b3ed53c0a6ba70c08a4902c07bc497c047c27ec038cd43bff642c5bfc77b96bfba1f23bf8c0a66bf434d19bee998a2bee675f9be8e421abe3c1568be1b4ed0bda6d551bd9fa6f0bcc14c03bcac7970bc041709bb5f80babb5378c8baf17c84ba7e2584ba3f07ccb9ff00ceb9af5be2b9a02ccdb96777a6b949beb2b92198a4b908b936b8bf7028b8b9caf2b89a4bd5b88cd23eb878ed4f
  | 7, 17 => 0xce4a44c1ce2a00c4ce0d0bd6cdda7c42cdd61c36cdd53e1bcd97494dcd88a925cd787ffecd679067cd3c9a44cd23f0a1cd221a8ccd1e63bdcd05974accfe52ceccf20270ccd5d24dccab5ddbcca3d347cc6544b9cc1419cbcc026b57cbf66973cbb32b5bcba89c1ecb8a6b6ccb807fa2cb77d926cb48cbdbcb4673a2cb3a6ee0cb214f4fcb0631c0cac125f8cab28e00cab0b24cca9be243c9f6ecd5c987c7c4c951df9bc94df1b1c945605bc92b83a1c9004430c8ec387fc8d006c4c80901c9c7699c7ac76545dfc74d9a5bc747d50bc72e71cbc7248ca6c70007e1c6d4cfb4c671ebdfc639282cc60be4cfc5d9fc4ec5bcbad1c5b6bb8ac5afee9bc56630fa
  | 7, 18 => 0xd8c49050d8c02ba6d8bcdf0bd85bfd9ed842d3e6d83a4ea8d7f67fb1d7f295bcd7eff94dd7c3d499d7b888aed78b90d3d74b9fccd70ced4bd6e6c563d6d07c34d68507a9d6724d8dd63ff00fd5723b89d54e378ed54ca8d4d4faffb6d4f474f5d4e71ac7d46da0e1d45b1f47d42cda16d40d082cd3e51f19d3b13f3bd3adea41d39e1719d32dbdead317b4a8d2d98212d2ce584ed2c8d0b7d2b6aafed2a34e68d2a0df49d218fcc4d1b9aba3d19e885dd17678aed16d7973d157af5fd11faefdd1154594d06dac55d0563805d02833bad00e1af0cfaec4c8cf87cb7fcf81ad46cf25a303cf0cfdf0cf007eb0cefb10e3cef0f6facecab364cec118a2ceb9b6dd
  | 7, 19 => 0xe554a862e54fd431e54b70f1e514bc35e4cb9d88e4baa0f8e47ff537e47254f9e4210e29e3fe676ce3849698e32b6ebce2e25028e208b0c0e1b23c2ee184f547e16da808e16874dae13c4d92e135bd76e123dac1e1106d36e0466f40e0277a65dfc789acdfa6d682dfa56737df752a01df6b817adf5fc5e3deed5ac8de8040dbde6b731ade2370f6de219390de081068ddf0bf48ddde13f9ddd6be4addb07f9ddda7b50cdd8c6fafdd749ccbdd568e15dd029798dc9f5b07dc48edbadc3e8f5edbf4f892dbe5464adbc9c71cdb6756b3db57c61adb4c28afdb3d6d18db2d59dedabbe70edaa84752da4d867dda412c30da208f12d9ec8cf9d9a4a78ed8ff6506
  | 7, 20 => 0xefe3c371ef1f004cef03871eeef3e85ceed4f82aeeaec14cee9f484bee5d2287ee5af4e4ee369fa9ee090659edd6913fedb1d2a7ed4b5bdbed47d3f3ed338530ed1fa041ed1a1a08ecd489f7ecaff258ec189ec0ebfefb4eebcbaa8ceba35667eb7d6d97eb693e5beb5b6847eb48cf31eaf3ab7deae1240ceac15222eab87239ea9f905bea86bbddea3b138cea10c129e9f04f17e9d2a346e9819e2ce97c109ee963fb27e93fb4ede92f0392e8cc06c2e89fd68fe84e4ac1e8281420e825346ae7ff7344e7e61875e7dad2e7e7aefbcee7a6c6a4e73c13c8e6cf90ece6cb8b8be69c1567e651a75de6036a68e5f53b92e5e7e021e58bbf71e560858ce55aa006
  | 7, 21 => 0xfa61d661fa0eb0fff9ff19d6f9deadd5f9c56c18f9632c00f8d8aad7f89eebc9f89c810cf8987c2ef88a6de2f85308cbf81a5c8df7e6eb49f7aedcd5f7adaf7bf778a92bf777cc50f771dbe4f75f624af75af53cf746a627f7231d4af6abdb76f6819ca5f66878b7f65bf670f6393c69f5edb246f5b5b326f55246cef4dc82a0f4a99a02f4a87c20f494a606f477ebd1f45fc54ff42bc336f417d57ff3f94533f3e928d1f3dc92daf3bcc0f0f3991c26f3709640f360f7fff35e7998f35013a3f2ec0243f2eaf353f264f621f25253aef1fdc921f1910b3ef167fef5f110260ef103ed86f0efa983f0c94cbff0b3b958f0af8180f0a2ede2f09c7637f09ba2f8
  | 7, 22 => 0xfff47b90ffd52eb8ffa11d82ff873e38ff744fa0ff369139fef49eacfef0e492fe7af1dffe4105c2fdcab722fdbdb0b4fd826011fd6d0455fd592f96fd28e004fd1a809ffcef2995fcc303c7fcb7da38fc97c4a3fc7a2c85fc6db308fc699d43fbf45abefbea10dbfbb3eaeffbaa49f4fb7b65c8fb763187fb33ed66fb303ff5fa6baccefa6b5027fa64b857
  | 8, 0 => 0x11aa665d10cf47f7100673930fd78a7a0fccaf800fc3b1df0fb337cb0f0eb80d0f06994d0e6d5e210e6cd5970e249e6c0dcb36fc0d82bce40d3268a60d22c3c10c773f860c5d09e50c51f0e90c0d30c80bec28f30b2b37830a7b81a90a6e173a0a39349c0a1fa6d609ec4ea909de22d109d68ccf09a77f170985763108f35af20833f0810819403207ed17e507db97c8078c2302074f616d074f5184072f7f9a06d3b6a9069910f8068a022605dedabf053879fc04dcbd2404d9263804c0635404ab97a30449746d03b7b653030b9f2e02c61e3b02aad2c5029f3d030262d47701bc876f011ae94c00e490f200e34df100ddf2a300cfb35b00be36b100274461
  | 8, 1 => 0x258b0893254a64ef25050bbd24ebbc0224ad4d77248a766324582c8423c8f7f1234f5f792337f35b22a83ace224ab5592167a449211ed87820d8266620d44a1520d3f0cc20caa210209f6777207832041f598dcd1ec5cdd51dedaf2f1d4ba48b1d29cf891cf51ab41cb620801c4f9d401c429a3b1b7a5e6c1b5837d81b3c53961b23c1681afe2ed51a69146e1a53f0ab1a23b7671a017ca419c2c30a19adf713194af0fa19056fde18d249fc17cf33421795e89717200d3a166637bb15ecdf7b15d5932115bea2f31526407d14e4c638145035bd13e901b913b9b29913741cbf13172ba7128c14af127e08431240e4c8120d0f3e12034bf411f56dd811f2fca4
  | 8, 2 => 0x35d682b2357fa90235758c3a356cfdb3353ad8eb351f28e7345e83af343d60ba3415ef4933c660013396ca9332f7a626321af598320ae77e31cd2cc231a90883316461b03157935131339148311d5e6430f503c1302c15b82fb62c572ee480802ecb0af82eaf12402e5ad0f42e4d59812e0e189b2dbc729b2db352fc2d85324f2d35ae4d2d0125432c07c3d52b7606152b1fd4852adb030f2abe246a2a92cbe42a6313172a4594b82a4383fa2a2b821e2a134ad929d9da5e29cf5f9a29bd37e2298a64c92946da27292cd5a028e43b1e28775138284eb304281f543527b71d742770017726babd8926b675c326404a90263c19f42629e4ba2617efd525b8ea7e
  | 8, 3 => 0x48812873485f64c647aa86504772ad2b4747e7a84729fcca4719203d46e797ba46710d20466ebc01462e36a1460f732745ec0c41455186bb454ab35b44fac76444fa1db344bce07c44a1f9124328eb0142d7b8eb42cb515e4210a9cf41af37b4416b83fa4129e34b4127055141063c8740fbaa5140c7e70740bb7374404f1c0b404bf1993fe11f963e95daab3e5b36bf3d6e44253d5b38783d4653de3d421e443cecc7523c82caf53c5a87423c1a0eb13c0edef13bfeaee53b1380523ad1ad2e3ac240543ab1dd713a93fdb63a5d6d8d3a18cd323958a0f338e13390389f56f0379bce513794f8c737839df3375cae673758d8c1373450f1368ed37d36650291
  | 8, 4 => 0x5c4f4d0e5c09abb45be9bf4c5b642e405b61707b5b104e755abc8ed05ab1743c5a85d80d5a3189ca58e90c7558afec9558804da1586cdc5d57897d18573356b757071c3856f6dacc56e4d518562eb611560e573b55cccda355ca6f1f557aa3be555817c95530597054b7c9be549db724547a381d53064a7252f4ce4052d9dbb352c743405288adbf50a438ce4fd860234fb656414f5e5f244f47666b4f3dc68f4f23b3f54f0792e54efcab694efaa39d4ef8d9b44eee4c044ee79c974ea4dd984e37e7e94dc826234d8b8bdc4c976bcf4c75e6344c3883bc4c197ce34beff0934b8bd0864b68370a4b4e74fa4a3e12424999d4f84982a83a48f6e8af48dc8e64
  | 8, 5 => 0x6ffad12e6ff842d26fe334a96def1a866de7ec256ddf9bf86d3d86646ce1db266ccba2d86c6fb5386c3fb0cc6c2af9786bdfc9916aad1ab56aa615616a2af34b69dfb63469a020e9697b8d36696c7d4d68745794686b79bd685e33e167fd978d67f4ec4c67c3833566a00faf668492776673a3f3661c891c65c4115665a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665241277650d0185640b0b2163edca6b63794d076256236e623d59bb61c4ca0961aab76f61693307615fcb71611f4c9560e2837260de9ed75fe8db155faa0f485f8fb3395f78e8c65f0070025ec4e5225e76f40d5e48a0085e46c38d5e10b92b5df314645dd1ec855cf92bd1
  | 8, 6 => 0x7eb1fcf27eb028c67e66cd0b7e439ce07e29b6107e29734e7e22c1777df89e587ddf8e827dc0c5337dbe67387d7af2fe7c64df8a7bf0e1537be224367be06ce07b8eb8d77b6994847b560a617b4f81ea7b34b1e67b0689127b0410d47a72d5957a4a86af7a3f320a79eed83c79eac4a4796de2c7796cd8a379413ee27885f9ca781b5a2d775fe21d7703944876f5200b76e81b3a769239d87610422375b4b9f875ae762f75a33844757c98e9757993917506df3b748f851c7487d288744b2fc67433b9e773f5bfea73f2d57473effae773c806ee739aba4d73691db572f0848b7276fc04724cc6ed723112c2716e180b7159ccc070c409cc70a561d7709007b3
  | 8, 7 => 0x9036465c90222cbd9016997d8fedac6c8fa7fb968f7e85b78eb3789d8e158a828dbb17a38d9ed34a8d8d8c8c8d3fc2168cf9d90f8c564a1f8bf9ac1f8bd5dd3d8b44b64e8af104c38abc432d8a59084f898adeb0891d8b73890870db8836d17687d44ae6878f7c00878bfb7786ca8c49869920c38679d8ee863e8dca85e9baae85d3a5818552cf1785096e7584be5e8384a3647c84833e2e847d64f584554d6184515c6283f51b858379858d8376031f8315e72a82de9adb82b4986e82912c53826e74648245fc6c81b5bea881a96b4a80f8674380bf2f298099304a80808c4180761e008059a2527fecd8c47fdacc907fd0a08c7f4c37c27f3218677f07cb61
  | 8, 8 => 0xa0cdf1f5a02f27bea025d6c4a01ea3699fe86e8d9fdffdca9f8059509f7083209f665d639efa078e9ea809f79e6b37349e2240289d99e6009d88b8ae9d5b548d9d4346a79d1ccf2c9c2db8489b8539029b1796dd9b0997579ac5a49b9a6fb1559a24df759a1ae87b99f3538199e605dd99e04af999a889eb9980045f99714ea4991d9b8b98a02c33988a940b980b9786972a67f6971b78fa96ebd01496d0746a96bfd52d96a4d8cf9684ea8296215a7395f6170295beaa3695a8cac195a5e40295981966958eb8279575775e941f9bb89415222e9403e07a93ef512a92e93b1e92e0a5cc925f47ca925af4c59250f5f59222e770916cbbed90bdf75290bb5efa
  | 8, 9 => 0xb6b87180b624cd16b5f3d32ab4f34ed4b398956eb38bd90ab359fd8cb2f317fab2eae545b295fdaab24acdc3b1fbc708b1c03c6db09a4fd3afe962b7afe6373aafb0ccd5afa9f389af547629af22ab5cae2e8767ae13f666ad8c860fad50cfe1ad3efc7bad2b887fad274163ace009d8ac905a35ac857047ac6a2aeaac0707d9ac040c56ac03c689aba938e9ab8343f3ab623f55aaab0016aaa0bd87aa5b6ceaa9e83c70a9dcb0daa920f00ca900583aa8557bcba850758ba8249728a7d6ccb2a787170ba7325707a707e295a69ea38aa615137aa5979a20a54897d8a4219285a4050625a390573ea2dc573ea22ad984a1af7b6ca1a54eb9a1227608a11191f4
  | 8, 10 => 0xc894752ec88e04d1c7b2b977c78e6c5ac6c4a684c6961c3bc5abd254c4c8dfafc4c59ecec4c3a943c423cc4ac401c7bcc3c94e1ec35c2706c31a71ffc2838668c267a10bc2501cf3c23db30dc231962ec1c961a3c1c7c6d9c15f4a0cc14a3a8ec0ddd9c7c01f313fbffa6377bf043721beaa9bedbe91d0bebe91cc00be46a967be3cff8dbe33af47be137c31bdadf2e6bceb6dddbcb2b5c1bc61b383bb8c1028bb73ec4ebb533fbabb22517abaf6b536baf17c84bac7e909ba7e2584ba6412eaba5dd02cb9c254c7b995bea1b94a176eb917cd8fb91526ddb8df237ab8d96746b8a6039ab87c35b6b84fe4f7b7f3667ab7d91c3db777c4cfb7304f88b6e81122
  | 8, 11 => 0xdeea97d0ded08536de410a85de2370f6ddcd7784dda70b2cdd836026dd2676c2dcdb46dbdcae7700dc0897e0db9cc1d4db22e5a3db1f1e4fdb1011a3da3e4308d9c165f0d980a4dad9690896d964576dd92f797bd8bf007fd8a058a1d76b586dd7575791d744e4e4d7202886d6d9413cd64c01abd5a17579d58cc4afd5785759d5459bb7d513ef94d4faffb6d4e71ac7d4cda1f0d4029aa7d3803890d3741ba6d3360f72d303e22ad2ef6187d2cc32a8d2949537d127475fd0cad57ccfb04a49cf7e006acf56029bcf539ec1cd221a8ccd12eb77cd087d4bcbf8a2e1cbd11ae8cbc2a3a1cb9ed109cb2b9d74caea6e3dcad798a1caa8a944ca5ab8dac9317ce4
  | 8, 12 => 0xf11ca230f110d2ecf0fd7c3cf0fa02bdf0c94cbff08bbb4af023cf4befe3c371ef8f5aa1ef56e089ef463ff4ef3c85c6ef3b14b5ee9ef714ee41d0e4ed407379ecc251f9ec02065ceb9a0147eb937f53eb6e52dfeb693e5bea52f08fe9c11186e98d012ee98519f3e970ad47e955a311e93f53c7e90c618ae8509b6ce83dbd95e815afe5e7b46f4be7484ecae682d354e646e807e61bc707e5c574c0e5b9d19ce5b3348ae5439b84e54102c5e4ee52bee48b24f7e47ff537e3fb291be3bc4c74e39c45fae2b31bb3e2699555e1daa23be1b418c1e1777f9de145aa89e04b7191dfeb0891dfb9ecf3df752a01df632782df424ec7df40a40bdf333469def13f23
  | 8, 13 => 0xff42f187ff369139ff1600c5ff12e046fe9a5094fe803dfafe1aa226fdcbb131fdae81a5fcfd74c7fc959272fc481500fbd7cab9fbb7c077fbb07c3ffb8c9ad2fb7f6cb6fb443382fad91c3efa8ae9a3fa3b72c5fa227f4ffa15893bf9cf5244f96765a9f9305a69f8df323ff886cad6f7705476f6b1a46cf65a6128f6434feef605fcfef5fca222f5d284e5f59ee1c6f59dd27af584cf2cf50052a3f4d53b27f4ca9a56f4a87c20f4611a7ff4062968f3b5d1abf3481209f2d80fa1f2d2750bf2721ab8f2510bcaf19e7e90f1551f9c
  | 9, 0 => 0xfbb07c3ff4ea3e47f1b3c92fe77c9626ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a68b9523a31aba40a11191f49222e77085e9baae7c19601d7be7163e6aa6156163e0daa35c4f4d0e586cdc5d506e1bf94d8b8bdc4772ad2b4328eb013dd5d1c13d421e4436c21e23343d60ba30be63352efa42272eaf12402a92cbe4227957f715d5932112859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00aa000000ff00ff00aa000000cccccccccccccccccccccccc88880000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff00000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccc8888cccc8888cccc8888cccc0000aaaa0000aaaa0000aaaa0000aaaa0000
  | 0, 1 => 0xcccc0000cccc0000cccc0000cccc0000aaaa8888aaaa8888aaaa8888aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0a0a00000ccccccccccccccccccccccccccccccccffffffff88888888ffffffff00000000eeee0000eeee0000eeee0000eeee000088888888888888888888888888888888ffff0000ffff0000ffff0000ffff0000
  | 0, 2 => 0xcc88cc88cc88cc88cc88cc88cc88cc88fc00f000fc00f000fc00f000fc00f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffff0000000000000000ccccc0c0ccccc0c0cccc0000cccc0000ffffffffaaaa8888ffffffff00000000aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaaaaaaaaaaaaa0000
  | 0, 3 => 0xfffff0f000000000fffff0f000000000f0f0f0f0f0f0f0f0f0f00000f0f00000cc33cc33cc33cc33cc33cc33cc33cc33ff00ff00ff00ff00ff00ff0000000000f0f0f0f0f0f0f0f0f0f0f0f0f000f000cccccccccccccccccccc0000cccc0000aaaaaaaaaaaaaaaaaaaa8888aaaa8888ff00ff00aa00aa00ff00ff00aa00aa00
  | 0, 4 => 0xffaaffaa00000000ffaaffaa00000000aa88aa88aa88aa88aa88aa88aa88aa88aaaaaaaaaaaaaaaa0000000000000000ffffffffffffffffffffffff00000000fffff0f0fffff0f0fffff0f0fffff0f0fcfcccccfcfcccccf0f00000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffff0000ffff0000ffff
  | 0, 5 => 0xcccc8888cccc8888cccc8888cccc8888cccccccccccccccc0000000000000000333333333333333333333333333333330ff00ff00ff00ff00ff00ff00ff00ff0ffffffffffffffffeeee0000eeee0000ffffffffccccccccffffffff00000000cccccccc88888888cccccccc88888888ffffffffffffffffffffffffaaaa0000
  | 0, 6 => 0xff00ff00ff000000ff00ff00ff000000cccccccccccccccccccccccccccc000077777777777777777777777777777777fcfc0000fcfc0000fcfc0000fcfc0000fc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffaaaaffffaaaa000000000000000000ff00ff00ff00ff00ff00ff00ff00ff
  | 0, 7 => 0xffffccccffffccccffff0000ffff000055aa55aa55aa55aa55aa55aa55aa55aaffffffffaaaa0000ffffffffaaaa0000fffff0f0fffff0f0ffff0000ffff0000eeeeeeeeeeeeeeee0000000000000000eecc0000eecc0000eecc0000eecc0000f0f0f0f0f0f0f0f00000000000000000cccccccc88888888cccccccc88880000
  | 0, 8 => 0xf080f080f080f080f080f080f080f080ff88ff8800000000ff88ff8800000000ffffccccffffcccc0000000000000000aa55aa55aa55aa55aa55aa55aa55aa55f0f0f0f0f0f0a0a0f0f0f0f0f0f00000a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5cccc8080cccc8080cccc8080cccc8080fffff0f0aaaa0000fffff0f0aaaa0000
  | 0, 9 => 0xffffffff88888888ffffffff88888888cccccccccccccccccccccccc00000000ff00ff00ff00ff00ff00ff00ff00000033337777333377773333777733337777ffffc0c0ffffc0c0ffff0000ffff0000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0cc00cc00cc00cc00cc00cc00cc00cc00
  | 0, 10 => 0xa8a8a0a0a8a8a0a0a8a8a0a0a8a8a0a0ffccffcc00000000ffccffcc00000000ffffaaaaffffaaaaffffaaaa00000000ffffccccffffccccffffccccffff00000000000000000000ffffffffffffffffcccccccccccc8888cccccccccccc0000ff88ff88ff88ff88ff88ff88ff88ff88aaaaaaaaaaaaaaaaaaaa0000aaaa0000
  | 0, 11 => 0xaaaaaaaa88888888aaaaaaaa00000000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0aa00aa00aa00aa00aa00aa00aa00aa00f00ff00ff00ff00ff00ff00ff00ff00fff880000ff880000ff880000ff880000a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff88ff88aa88aa88ff88ff88aa88aa88cccc8888cccc88880000000000000000
  | 0, 12 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a00000ffffffffaaaa8888ffffffffaaaa0000ff00ff00ff00ff00ff00ff00f000f000f0f0f0f0f0f0f0f0f0f0f0f00000000055555555555555555555555555555555f0f0f0f0f0f0f0f0f0f0f0f0303030305555555555555555555555555555ffffffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 13 => 0xf0f0f0f0f0f00000f0f0f0f0f0f00000ccccccccccccc0c0cccccccccccc0000fff0fff0fff0fff0fff0fff000000000f000f000f000f000f000f000f000f000ffcc0000ffcc0000ffcc0000ffcc00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffccccccccffffffffcccccccccccccccc88888888cccccccc00000000
  | 0, 14 => 0xffaa0000ffaa0000ffaa0000ffaa0000cccccccccccccccccccc8888cccc8888ccccc0c0ccccc0c0ccccc0c0cccc0000ecec0000ecec0000ecec0000ecec0000cccc3333cccc3333cccc3333cccc3333fcfcf0f000000000fcfcf0f000000000fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f00000
  | 0, 15 => 0xff00f000ff00f000ff00f000ff00f0003333333333333333333333333333ffff3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3cfff0fff000000000fff0fff000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0ffcfcfcfc00000000fcfcfcfc00000000fffff0f0ffffc0c0fffff0f0ffff0000aaaaa0a0aaaaa0a0aaaaa0a0aaaa0000
  | 1, 0 => 0xffffffff00000000ffffffffaaaaaaaaaaaaa0a0aaaaaaaaaaaa0000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a01111ffff1111ffff1111ffff1111ffffffffaaaaffffaaaaffffaaaaffff0000aaaaaaaaaaaa8888aaaaaaaaaaaa000055557777555577775555777755557777
  | 1, 1 => 0xffffffffaaaaaaaaffffffff00000000aaaaaaaaaaaa0000aaaaaaaaaaaa000066666666666666666666666666666666f0f0f0f0f0f0f0f0f0f0f0f0f0000000eeaa0000eeaa0000eeaa0000eeaa00005a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5ac3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 1, 2 => 0xaaaa8888aaaa8888000000000000000033cc33cc33cc33cc33cc33cc33cc33cceeeeeeeeeeeeeeeeeeee0000eeee0000aaaa8080aaaa8080aaaa8080aaaa8080fff0fff0fff0fff0000000000000000088888888888888880000000000000000ffffffffffffffffffff0000ffff000099999999999999999999999999999999
  | 1, 3 => 0xff0000ffff0000ffff0000ffff0000ff0f0f0f0f0f0f0f0f0f0f0f0f0f0ffffff0f0f0f0f0f0c0c0f0f0f0f0f0f00000ffffffff00000000fffff0f000000000aaaaaaaaaaaaaaaaaaaaaaaa00000000ffffffff88888888ffffffff88880000f0f0c0c0f0f0c0c0f0f00000f0f00000fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0
  | 1, 4 => 0xfafafafafafafafafafafafa00000000ffccffccffccffcc0000000000000000aaaaaaaaaaaa8888aaaaaaaaaaaa8888aaaa5555aaaa5555aaaa5555aaaa5555ffffccccffffccccffffccccffffccccffff0000ffff0000ffff000000000000ffff0000ffff0000ffff0000aaaa0000ffffc0c0ffffc0c0ffffc0c0ffff0000
  | 1, 5 => 0xff000000ff000000ff000000ff000000ffffffffffffffffcccc0000cccc0000cccccccccccc8888cccccccccccc8888ffffffffffffffffaaaa0000aaaa0000bbbbbbbbbbbbbbbb3333333333333333ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffffffffffffff5500550055005500
  | 1, 6 => 0xfff0fff0fff0fff0fff0fff0fff0fff0dddddddddddddddddddddddddddddddd44444444444444444444444444444444ffaaffaaffaaffaa0000000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8000000003333333300000000ffffffffffffffffffffffffffff0f0fffff0f0ffffffffff0f0f0f0ffff0000f0f00000
  | 1, 7 => 0xffffffffffffffff5555555555555555a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaffffffff00330033ffffffff00330033ff00ff00f000f000ff00ff00f000f000ffffffffffffffff0f0f0f0f0f0f0f0ffcccfcccfcccfcccfcccfcccfcccfcccffffffff0000ffffffffffff00000000
  | 1, 8 => 0xcc888888cc888888cc888888cc88888800000000ffccffcc00000000ffccffccfafafafafafafafa0000000000000000fcfcfcfcfcfcfcfc00000000000000000000ffff0000ffff0000ffff00000000ffffffff00000000ffffffff0000ffffffffffffffffffff0f0f00000f0f0000fffffffffffffffff0f00000f0f00000
  | 1, 9 => 0xf0f0f0f0f0f0f0f03030303030303030f0f0f0f0c0c0c0c0f0f0f0f000000000ffff0000aaaa0000ffff0000aaaa0000ffffffff0a0a0a0affffffff0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a8a8a8a8a8a8a8a80000000000000000ffffffffffffffffffffffff55555555a888a888a888a888a888a888a888a888
  | 1, 10 => 0xcc88cc88cc88cc880000000000000000c0c0c0c0c0c0c0c00000000000000000ffffffffccccccccffff0000cccc000077007700770077007700770077007700f0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222
  | 1, 11 => 0xff00ff0fff00ff0fff00ff0fff00ff0fbbbbbbbbbbbbbbbb0000000000000000f500f500f500f500f500f500f500f500ffccffccffccffccffccffccffccffccffffffffffffffff3300330033003300ffffaaaaffffaaaaffff0000ffff00000000ffff0000ffff0000000000000000fafafafafafafafafafafafafafafafa
  | 1, 12 => 0x88888888888888888888000088880000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffaaaaffffaaaaffffaaaaffffaaaa0000000000000000ccccccccccccccccffff0000ffff0000ffffccccffffccccffffff00ffffff00ffffff00ffffff00aaaaaaaaaaaaaaaa2222222222222222
  | 1, 13 => 0xdddddddddddddddd5555555555555555ffaaffaaffaaffaaffaaffaaffaaffaaf0f0f0f0a0a0a0a000000000000000000000000000000000fffffffff0f0f0f0ffffffffffffffff3030303030303030ffffffffffffffff333333333333333300ff0fff00ff0fff00ff0fff00ff0fff00000000000000000000ffff0000ffff
  | 1, 14 => 0xffccffccffccffccf5f5f5f5f5f5f5f55555555555555555fff0f0f0fff0f0f0ff000000ff000000aaaaaaaaaa88aa88aaaaaaaaaa88aa88ffffffffffff0000ffffffffffff0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffffffffffff3333ffff3333f3f3f3f3f3f3f3f30000000000000000
  | 1, 15 => 0xfafaaaaafafaaaaaf0f00000f0f000005555444455554444555544445555444400000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505ffff0000ffff0000fffff0f0fffff0f00000000000000000aaaaaaaaaaaaaaaaf0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0aaaaa0a0aaaaa0a00000000000000000
  | 2, 0 => 0xf5f0f5f0f5f0f5f0f5f0f5f0f5f0f5fffffffffffffffffffffffffffff0000ccffccffccffccff0000000000000000cfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f00000000000000000ffff5050ffff5050ffff5050ffff5050ffffffffffffffffffff5555ffff5555000000000000000000000000ffffffff
  | 2, 1 => 0xffffffffffffffffccccccccccccccccffff5555ffff5555ffff5555ffff555555550000555500005555000055550000a0a0a0a0a0a0a0a0a0a00000a0a0000033ff33ff33ff33ff33ff33ff33ff33ffccccccccddddddddccccccccdddddddd33333030333330303333303033333030f0f0f0f0e0e0e0e0f0f0f0f0e0e0e0e0
  | 2, 2 => 0xccccccc0ccccccc0ccccccc0ccccccc00f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f11111111111111111111111111111111ffffffffffffffffffffffffaaaaaaaaaa88aa88aa88aa88000000000000000000ff00ff00ffffff00ff00ff00ffffffffffffffffffaaaaffffffffffff0000fe00fe00fe00fe00fe00fe00fe00fe00
  | 2, 3 => 0xfafafafafafafafafafa0000fafa0000ffffffff00000000ffffffffaaaaaaaa00005555000055550000555500005555f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f330303030303030303030303030303030f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffff11111111111111110000000000000000fcfcfcfcfcfcfcfc
  | 2, 4 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdc0000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaa0aaaaaaa0aaaaaaa0aaaaaaa0fffffffffffffffffffffffff0f00000aaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0af0fff0fff0fff0ff0000000000000000f0f0a0a0f0f0a0a0f0f00000f0f00000
  | 2, 5 => 0xf0f0f0f00000000ffffffffaaffaaffaaffaaff000000000000000000ff00f000ff00f000ff00f000ff00f0ecececececececececececececececec0303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ffff00fa00ff00fa00ff00fa00ff00fa00ffffffffffffffffff000000ff000000
  | 2, 6 => 0xeeeecccceeeeccccaaaa0000aaaa0000f0f0f0f0f000f000f0f0f0f0f000f000ffffffffffffffff0033003300330033ff88ff88ff88ff88000000000000000000ff00ff0fff0fff00ff00ff0fff0ffffafaf0f0fafaf0f0aaaa0000aaaa0000ffffffffaaaaaaaa0000000000000000ff00ff00ff00ffffff00ff00ff00ffff
  | 2, 7 => 0xcccccccccccccccc44444444444444440000fcfc0000fcfc0000fcfc0000fcfcaaaaaa88aaaaaa88aaaaaa88aaaaaa88ccccccccccccc0c0ccccccccccccc0c0ffffffffffffffff0c0c0c0c0c0c0c0cfffffffff0f0f0f00000000000000000000000000000000000000000aaaaaaaaa0a0a0a0a0a0a0a00000000000000000
  | 2, 8 => 0xffffffffffffffff0f000f000f000f0000000f0f00000f0f0000ffff0000ffffffffffffffffffff3333000033330000fffff0f0fffff0f00000000000000000cccccfcfcccccfcfcccccfcfcccccfcfffffffffffffffffffffffff333333330000000000000000f0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0
  | 2, 9 => 0xffffa0a0ffffa0a0ffffa0a0ffffa0a0ff0aff0aff0aff0aff0aff0aff0aff0affffffffffffffff000f000f000f000f00003333000033330000333300003333ffff1111ffff1111ffff1111ffff1111cccccccccccccccc0c0c0c0c0c0c0c0cf0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f0f0f0f0f0f0f0c0c00000c0c00000
  | 2, 10 => 0xffffffff00ff00ffffffffff00ff00ffffffffffffffffffcccccccccccc0000cccccccccccccccccccccccc88888888ffff8888ffff8888ffff8888ffff8888cccccccccccccccccc88cc88cc88cc88dddddddddddddddd0000000000000000ff00ff00ff00f000ff00ff00ff00f000fffffffffffffffff0f0f0f0f0f0f0f0
  | 2, 11 => 0xcccccccccccccccc8888000088880000aaaaafafaaaaafafaaaaafafaaaaafaff5f5f5f5f5f5f5f5000000000000000000fc00fc00fc00fc00fc00fc00fc00fcffffffffffffffff4444444444444444aaaaaaaaa0a0a0a0aaaaaaaa00000000ff00ff00fc00fc00ff00ff00fc00fc00ffffffff00000000ffffffffcccccccc
  | 2, 12 => 0xffffaaaaffffaaaafafaf0f0fafaf0f0fafaf0f0fafaf0f0ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300ffffffffffffffffff00ff00ff00ff00ffffffff000f000fffffffff000f000f00000000000000003333ffff3333ffff00003333000033330000ffff0000ffff
  | 2, 13 => 0xffffffff03030303ffffffff0303030355775577557755775577557755775577cccccccccccccccccc000000cc000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000ffffffffcccccccc00000000000000000fff0fff0fff0fff0fff0fff0fff0fffff00ff00ff00ff00ff00ff00aa00aa00ffff0055ffff0055ffff0055ffff0055
  | 2, 14 => 0xf0f0f0f0f0f0f0f050505050505050508c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cff55ff55ff55ff55ff55ff55ff55ff5555005500550055005500550055005500f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e000000000000000000000cccc0000ccccffff3333ffff3333ffff3333ffff333333330000333300003333000033330000
  | 2, 15 => 0xf0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c000000000fff0fff000000000fff0fff0fffff000fffff000fffff000fffff00000000000000000000000aaaa0000aaaaf0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0affffffff00000000fffffffff0f0f0f0333333333333333333333333ffffffff
  | 3, 0 => 0x33333333333333333333ffff3333ffff0000000000000000ffaaffaaffaaffaafcfcf0f0fcfcf0f0cccc0000cccc0000cfcfcfcfcfcfcfcf00000000000000000f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffff0f0f0f0ffffffff00000000ff00ff0033003300ff00ff00330033000000000000000000ffffffffaaaaaaaa
  | 3, 1 => 0x333322223333222233332222333322220f0f0f0f0f0f0f0f0f0fffff0f0fffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fffffffffffffffff0a0a0a0a0a0a0a0a0000000000000000ffffccccffffcccca0a0a0a0a0a0a0a0a0a0a0a000000000ffccffccffccffccffcc0000ffcc000000000f0f00000f0f00000f0f00000f0f
  | 3, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ffffffffffffffff3f3f3f3f3f3f3f3fffff0303ffff0303ffff0303ffff03030000000000000000c0c0c0c0c0c0c0c000000000000000008888888888888888fcfcfcfcfcfcfcfcfcfc0000fcfc0000ff00ff00ff00ff00fc00fc00fc00fc00ffffffffffffffff0505050505050505
  | 3, 3 => 0xccccc8c8ccccc8c8ccccc8c8ccccc8c8ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffffffffccccffffcccc55555555555555555555ffff5555ffff0000ffff0000aaaa0000ffff0000aaaaeeeeeeeeeeeeeeeeeeeeeeee0000000088888888888888888888888800000000
  | 3, 4 => 0xeecceecceecceecceecceecceecceeccfff0fff0fff0fff0fff00000fff00000ff00ff00ff55ff55ff00ff00ff55ff5533223322332233223322332233223322aaa8aaa8aaa8aaa8aaa8aaa8aaa8aaa8ffffffffffffffffffffffffccccccccafafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
  | 3, 5 => 0xcccccccc00ff00ff00aa00aa00ff00ff00aa00aaffffffffffffffff2222222222222222eeeecccceeeecccceeeecccceeeeccccff80ff80ff80ff80ff80ff80ff80ff80f3f3f3f3f3f3f3f33333333333333333ff00ff00ee00ee00ff00ff00ee00ee00ccccccccc0c0c0c0cccccccc00000000
  | 3, 6 => 0xffccccccffccccccff000000ff000000ffffffffffffffff5050505050505050ffffffffffffffffffffaaaaffffaaaaafafafafafafafaf0f0f0f0f0f0f0f0faaaa8888aaaa8888aaaa0000aaaa0000ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0
  | 3, 7 => 0xa8a88888a8a88888a8a88888a8a88888aaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8ffffffffffffffffffffffff0f0f0f0fcccccccccccc0000cccccccccccc00000000000000000000ffffffffcccccccc03030f0f03030f0f03030f0f03030f0fffffffffffffffff000000000f0f0f0fffffffffffffffff0000000033333333
  | 3, 8 => 0xcccccc88cccccc88cccccc88cccccc8800ff00ff00f000f000ff00ff00f000f03377337733773377337733773377337755555f5f55555f5f55555f5f55555f5f00330033003300330033003300330033000000000000000000000000f0f0f0f00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cff00ff00ff00ff00ff00f000ff00f000
  | 3, 9 => 0xccccccccccccccccccccc0c0ccccc0c00f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000ffff0033ffff0033ffff0033ffff0033ffffffffffffffff777777777777777733333333777777773333333377777777f5f5f5f500000000f5f5f5f500000000
  | 3, 10 => 0xf0f0f0f0a0a0a0a0f0f0f0f00000000000770077007700770077007700770077000000ff000000ff000000ff000000ffccccccccc8c8c8c8ccccccccc8c8c8c855ff55ff55ff55ff55ff55ff55ff55ff555555555555555555555555ffffffffccccccccccccccccc0c00000c0c000000000eeee0000eeee0000eeee0000eeee
  | 3, 11 => 0xf0c0f0c0f0c0f0c00000000000000000ffff0000ffff0000ffff0000ffffffffafafafafafafafaf000000000000000000000000ffaaffaa00000000ffaaffaaeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa55445544554455445544554455445544ccccddddccccddddccccddddccccdddd0000000000000000fff0fff0fff0fff0
  | 3, 12 => 0xffffffffccccccccffffffffcccc0000cccccccc888888880000000000000000ffccffccffccffccffccffcc00000000cccccccccc88cc88cccccccccc88cc88000000005555ffff000000005555ffffffffccccffffccccffffcccc00000000ffaaaaaaffaaaaaaff000000ff0000000000f0f00000f0f00000000000000000
  | 3, 13 => 0xffffffffffffffff00ff000000ff0000000000005555555500000000ffffffffcccc8888cccc8888cccc0000cccc0000ffaaffaaffaaffaaffaaffaa00000000f0f0f0f0f0f0f0f0a0a00000a0a00000aaaaaaaaaaaaaaaaaa88aa88aa88aa88cfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f
  | 3, 14 => 0xf0a0f0a0f0a0f0a00000000000000000fffffffffffff0f0ffffffffffff0000000f000f000f000f000f000f000f000fffffffffffffffffffffffffcccc0000ccccc0c0ccccc0c00000000000000000fffff0f0fffff0f0fffff0f000000000ffffffffffffffff0055005500550055ffffffffaaaaaaaaffff0000aaaa0000
  | 3, 15 => 0x5555000055550000ffff0000ffff000000000000000000ffffff00fffffffffffffffffffffffffffffff0f0f0f00000000000000000fafafafafafafafaf0f0f0f0f0f0f0f0f0000000f00000000000ffcc0000ffcc0000ffcc0000ffccffffffffffffffff5f5f5f5f5f5f5f5fff00ff00a000a000ff00ff00a000a000
  | 4, 0 => 0xffffffffffffffff0000555500005555ff00ff00ff00aa00ff00ff00ff00aa00ff0fff0fff0fff0fff0fff0fff0fff0f0f000f000f000f000f000f000f000f00ffffffff00000f0fffffffff00000f0fffffffffffffffff00000f0f00000f0f0000000000000000a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaa000000aa000000
  | 4, 1 => 0xfcfcfcfcfcfcfcfcfcfcfcfc0000000033333333222222223333333322222222ffffffffffffffff5555000055550000ccddccddccddccddccddccddccddccddffffffffffffffffffffffffff00ff00aabbaabbaabbaabbaabbaabbaabbaabbf5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f550505050505050505050505050505050
  | 4, 2 => 0xffaaffaaffaaffaaffaa0000ffaa0000ffffffffffffffff0000000055555555ffffffff00ff0000ffffffff00ff000000ff00ff00ff000000ff00ff00ff0000afaf0000afaf0000afaf0000afaf000033333f3f33333f3f33333f3f33333f3f00000000000000005555ffff5555fffff0fff0f0f0fff0f0f0fff0f0f0fff0f0
  | 4, 3 => 0xaa888888aa888888aa888888aa888888ff00ff00ff00cc00ff00ff00ff00cc00ee00ee00ee00ee00ee00ee00ee00ee0000000000000000000000f0f00000f0f055555050555550505555505055555050fffffffff0f0f0f0fffffffff0f0000054545454545454545454545454545454ff00ff00ff00ff00ff000000ff000000
  | 4, 4 => 0xc0c0c0c0c0c0c0c0c0c00000c0c000000000000000000000000000000000ffffffffffffffffccccffffffffffff0000ababababababababababababababababf0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ffffffffffffffffff00ff00ff000000ffff0000ffff5555ffff0000ffff5555
  | 4, 5 => 0xffffffffffffffffffffffffff000000aaaaaaaaaaaaa0a0aaaaaaaaaaaaa0a0fff0f0f0fff0f0f0fff0f0f0fff0f0f0eeeeaaaaeeeeaaaacccc0000cccc00000f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5fff00ff00fa00fa00ff00ff00fa00fa00ffffffff00550055ffffffff00550055ff00ff00f0000000ff00ff00f0000000
  | 4, 6 => 0xaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a80055005500550055005500550055005503ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc000000000000000000f0fffff0f0ffffffffffffffffffffff0f0f0f0f0f00000ffffffffffffffff0303030303030303
  | 4, 7 => 0xff03ff03ff03ff03ff03ff03ff03ff03aaaaaaaaaaaaaaaaa0a00000a0a00000faaafaaafaaafaaafaaafaaafaaafaaaffffffffffffffff0000333300003333f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f50000000000000000eeeeeeeeeeeeeeeeffff0000ffff0000ffffaaaaffffaaaa
  | 4, 8 => 0xc0c0c0c0c0c0c0c0c0c0c0c0000000000000000000000000fffff0f0fffff0f0fffffffffffffffffffff0f0fffff0f0f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0aaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaff00ff00ff0fff0fff00ff00ff0fff0f57575757575757575757575757575757
  | 4, 9 => 0xffffffffffffffffaaaaaaaaaaaa0000aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffffffffffffffffff00ffffff00aaaabbbbaaaabbbbaaaabbbbaaaabbbbf0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f500000000fffff0f000000000fffff0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 4, 10 => 0xe0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0f0f0f0f0f0f0f0f000f000f000f000aaaaaaaaaaaaaaaa8888888888888888ffaaaaaaffaaaaaaffaaaaaaffaaaaaaa000a000a000a000a000a000a000a000ffffaa00ffffaa00ffffaa00ffffaa00aaaaaaaaaaaaaaaa8888000088880000ffffffffaaaaaaaaffffffffaaaa0000
  | 4, 11 => 0xf0f0f0f000000000f0f0f0f00000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaafffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00fffffffff0f0f0f0fffffffff0f0f0f0
  | 4, 12 => 0xaaaaaaaa88888888aaaaaaaa88888888ffffffffffffffff00ff00ff00ff00ffffffffffff000000ffffffffff000000ffffffff0f0f0f0fffffffff0f0f0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0ffffffffff00ff00ffffffffff00ff0000000000555555550000000055555555ccccccccc0c0c0c0ccccccccc0c0c0c0
  | 4, 13 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa00000000333333330000000033333333ffffffffffffffffeeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffffffffffc0c0c0c0c0c0c0c0
  | 4, 14 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ff00ff00ff00ff00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0f
  | 4, 15 => 0xffffffffffffaaaaffffffffffffaaaa000000000000000033333333333333330000f0f00000f0f00000f0f00000f0f0fefefefefefefefefefefefefefefefe000000000000ffff000000000000ffffffffffffaa00aa00ffffffffaa00aa00fffffffffffffffffafafafafafafafaf0f0f000f0f0f000f0f0f000f0f0f000
  | 5, 0 => 0xffffffffffffffffffaaffaaffaaffaafcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffccccffffffffffffcccc
  | 5, 1 => 0xffffffffcc00cc00ffffffffcc00cc00ffffffff55555555ffffffff55555555ff00aa00ff00aa00ff00aa00ff00aa000000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafacccccc00cccccc00cccccc00cccccc00
  | 5, 2 => 0xfffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff0080808080808080808080808080808080fffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fffffffafafffffafafffffafafffffafa
  | 5, 3 => 0xff00ff00ff00ffffffffffffffffff8888888888888888ffffffffffffffffcc00cc00cc00cc00fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00fa00fa00fa00fa00fa00fa00fa00fa00ffffffff33333333ffffffff33333333ccccccccccccccccc0c0c0c0c0c0c0c0
  | 5, 4 => 0x88008800880088008800880088008800fffffffffffffffffff0fff0fff0fff0aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffeeeeffffeeeeffffeeeeffffeeeeffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000c000c000c000c000c000c000c000c000ffffffffffffffffaa00aa00aa00aa00
  | 5, 5 => 0xffffffffa0a0a0a0ffffffffa0a0a0a0ffffffffffffffffa0a0a0a0a0a0a0a0fffffffffffffffff000f000f000f000ffaaff00ffaaff00ffaaff00ffaaff00ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfaf0faf0faf0faf0faf0faf0faf0faf0cccccccccccccccc8888888888888888
  | 5, 6 => 0xcccccccccccccccccc00cc00cc00cc00ff00cc00ff00cc00ff00cc00ff00cc00fffffffffffff0f0fffffffffffff0f0aaaaaaaaaa00aa00aaaaaaaaaa00aa00fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffa
  | 5, 7 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x10030081304541200c0203c115020070080c04140400c0203c0e5020070340c01540b00c02028095020070080601540400c02004005
  | 6, 0, 0 => 0x100800c020402d601008030050b0146010030082b0280960a80800c020a40560a00801c02030056020270080c098146010030080f0442560900801c020300560102300c22030056010030840c01420607c0800c1e030056010080081d014146010080701b0300560100800c02068196010080600205c1460100805815014146
  | 6, 0, 1 => 0x100030080c0141460103f00c02054056010080080c0f81460f43c00c02030056010030080a0243b6010030083a024146010030080a0243960100800c020e0056010080dc020d805602c080080c014306010030080a0d4146010340cc32014146010030082f00031602c0800c020142d6010080080c040306010030082f0002e6
  | 6, 0, 2 => 0x10081340203010601003008001301460104b00c4a0c80560100812448098146010030080f0442e60100811c1701414602c0800c020a40560f40800c0d030056020460080c098146010030080f0444560a8080600203005601002028090c0146010080080c1101460100800c430300560100800c0c1081460100300841000146
  | 6, 0, 3 => 0x10020bc000c0146010030082f000586010080580c15c14602056008480981460100800c020d8106010080dc210300560105500c020300060103c0dc020300560105400c0203c05614c0400c0202809602c08144020300560100800c02148056010080cc150141460100814402030506010030082f00039613c0800c02138056
  | 6, 0, 4 => 0x100800c020d86360100800c620300560100800c020306160100800c0d0300561800800c020305f6010030080f0443960900400c020280960100800c0200405601008178171741460204611c0c014146010081700c0141461185b0080c014146010510080a0241460100800c21030056010080cc321681460100816402030146
  | 6, 0, 5 => 0x100300873014146020031c80c15c146010030080c0402060107100c70030056010031bc150141460100800c021b80560100203c110c0146010081b46c0300560106b124480141460100800c0c0406a61a40800c021a005614c0400c020bc0060100800c6703005602027008171741461980800c020300560100819464030056
  | 6, 0, 6 => 0x104b0080c014306010031ec0c01414607c031c01501414614c0400c0203c11600c7a0d03201414601003028091a81460100800c5e0305060107900c020300560100800c020307860900400c020bc006010771780c1741460100800c021d85060100800c021d40560100800c2103010601008008360143060100300874024146
  | 6, 0, 7 => 0x10030080920c1460108200c020300060900400c0203c1160100800c0203081601008134020d8056010030080f2001460100800c490680560f40800c020301060107f1c0150141460100800c020300e60100800c0205c5060100800c210306360100800c020147e60202700c020305060100800c051f41460207c1b00c014396
  | 6, 0, 8 => 0x100800c8c0300560100800c620142d60107f1c00c210146010030088b0241460100800c0c2281460205600c020680560100800c890141460108800c0206805600c020280921c1460100800c02030866010080840c014306010030bc001a81460100800c210142d60480800c0203011602c0800c0221409607c031c00c210146
  | 6, 0, 9 => 0x100303c111a8146010030080f2501460103c00c020301160207c1b00c014936010030080a0249260f40800c020180560103c00c6f0300560109100c020280960104b00c020540560100800c020bc5060100800c02240146010080dc0203010623c0800c020308e60100800c02234146020031e832168146010030d064030056
  | 6, 0, 10 => 0x2680800c020300560f403008150141460100300836014206010080cc640300560102300c990300560103f00c980300560100800c020681160100800c360146a6010030080f044976010081342103005600c020bc0021c1460100800805258146010030080a0242560100800c020682660100800c022540960100800c02030106
  | 6, 0, 11 => 0x100800c02018056010a100c020309b6010030082f000256010a000c0203005600c0203c1121c1460109f0080c0141460100800c0c0149e60100800c9d0300562700800c1e0300560100812417014146010030080a02414623c080dc02030056020271240c0141460100800c210d80560f40800c020309b60100814402068056
  | 6, 0, 12 => 0x10030080c290146010a300c0204c0560105b11c0c014146010030080a0242e60100800c640305a6010a200c02030106
  | 7, 0, 0 => 0x20031e80203063051c04020030bc051a81470100800c022b405051c1f020030080c18c147020030080c014ac21dc042440800c5e0300570100800c02030052adc240100800c1b030057010aa0080c014a9051c04020030080c18ca8709004020030080c169c040200329c02030057010030080c01420299c04020030080c29414718004020510080c051c8f010080080c014307
  | 7, 0, 1 => 0x100800c4903026051c0402033030051a81470100800c022d8b5051c0400c0203005080b470100800c022cc05051c3c020030080c0148770100800c02030052c9c042c40800c020300570100800c0203019051c04020b000c020300570205600c020142d051c040f0032bc02030057010080dc0c0146a051c0402003008150142e701054020030080c015c0402002030ae014307
  | 7, 0, 2 => 0x20030088502487051c0402003008630b42e7020031e802030050e5c0800c02030052e8877010030082f01420051c04020032e4020142e7020560080c01430051cb8010030080c01420707c0800c02030050e5c0400c0a030051a81470100806002030050b9c04020030080c21014701008008050b430051c530100800c490300570100800c020300517dc04020b71b0050b4147
  | 7, 0, 3 => 0x10330080c01420051c04020330080c014c470100800c5e03005095c04020030080c014c3730804020030080c015c0402003030051a8c170100800c02300050b5c0402003008bf18c2d70100800c020a463051c0400c050b46a080147010370080c01420051c041dc031780c0141470100800c64030052f9c0402003008bd0241472f00800c0203005051c04244082ec02030057
  | 7, 0, 4 => 0x102300c7005405051c04020030080c0983970100800c020a4050e5c0800c020780c01487732404020030080c18dc04020023000c014307010080080c2fc630c1c04030051a83008014709004020030080c041c910202700c020300570100800c02030c8051c0402003008c7014147010080080c18c300b9c240102300c70030057020030080c014c6051c04020030080c18cc57
  | 7, 0, 5 => 0xc340080c01487051c0402003008ce03005714c04334030080c015c04020031780c014b47010cd00c020a405051c04020031bc0c0143973300800c0c0146a051c04020bb0080c014257010031283201420051c530207c00c02030057010081fc0203063051c040200312832014c470100332c0c01420051c04020030080c168ca70100800c020149b0b5c042440800c0205c057
  | 7, 0, 6 => 0xa80402003030051a9c0800c7a008050b41470100800c0205c0535dc04020031b0150141470100800c4a0c805359c271dc030080c01414707c0800c020142d051c04020d500c02030057010080080c0149b0c1c0402002030053501470100834c0c014d2051c040f00300870030057010a300c0203c05095c0402003260320141470100800c02344d0051c04020030080c014cf7
  | 7, 0, 7 => 0x100800c020142d381c04020030080c18c9370107700c0205c05051c04020df0080c0141470100800c020142d379c04020030080c044397010081fc02030050e5c04020dd0080c18c147010dc1ac0212005051c0402003008050b4db7010da020030080c18dc0402003008760141470202700c0203005095c0400c0203063080d9701091020033600c2f9c0800c0c18c6a21c147
  | 7, 0, 8 => 0x10080080c014e9051c0800c02030053a08770100800c020300539dc081e802030050c01470100800ce6014e5051c0402003008170142570100800c0203050025c0439003030001a814709004020032600c015c04020030840c014147010080580203005051c0800c02030e301487707c080080c01430051c043880800c02030057010e12bc0c0146a051c0400c020302f000147
  | 7, 0, 9 => 0x10083b84903005051c08158030080c0981470202700c02030052d1c040200332c0c014ed73b004020030080c015c0402003260150141470100800c020982d051c04020dc120051a81470100800c020142d3adc030080c18c2021c1470a80400c0203005081c7700c020300521c14702003030051a8870e5c0800c02014ea0b4877010081440203063051c0b020030080c014097
  | 7, 0, 10 => 0x10083c86c03005051c53010082dc6c030057010910200300885025c043c40800c020142d70100800c020142d3c1c0800c020300521ca670100800c02030840b9c04020033600c2f825701008008050b4300b9c041ac030080c0142e70000400c0203c1105180402003008050b4c570100800c5e03005051c3d020070080c0141470100800c02030053bdc530205600c02030057
  | 7, 0, 11 => 0x10083dc030080c015c3d020030080c01425707c030080c01400051c0402003030632e86a70100800c02030f618dc030080c0142021c3970100800cf50080c015c04020030080c3d01470100814402030050e5c0402002030260c014709004020031240c015c04020020a4050c01470100800c0205c052d1cf301003008150141470207c00c020300524dc0402003030051a8457
  | 7, 0, 12 => 0x20030080c014fd051c0402003030be3f0147010fb020030080c015c0402003008110b4147010081fc020142d051c0402003030053e86a7020030080c014872d1c04020031900c0146a70100800cf903005051c5301003030051a82070100800c0221409249c04020030080c210f87010080080c01430315c04020030301a0146a7010dc0084801420051c04020ee0080c174397
  | 7, 0, 13 => 0x10030080c06805081d060100800c02030107010080080c01430415c000100800c020d80560100800c0205c5d051c0402003030054106a70100800c980300540dc0800c020bc0521c1470110200c0203063051c044040800c020306370100800c0c0146a401c0402003008ff0300570100800c02030fe051c04020030305a1a81470100800c0c014bf1a9c0400c0203005080457
  | 7, 0, 14 => 0x20330080c01487051c04020030090a0141470100800c0c014501a9c040200300805424147010030080c014fa081c04020030080c2382570100800c0c0146a0c5c0400c021900c014207010da02003008050b5c04020034200c01414701003008050b420365c040200300885024257020030142d1a887051c04020030300541c1470100800c0205463051c0402002030110c0147
  | 7, 0, 15 => 0x44404020030080c015c0408c031c00c210147010080600203063051c030080a0300521c147010084400203005051c0400c020300508100741804288030080c015c0400c020305a080147010030080c014bf081c04020030090f0680570103f02003030051a9c04438030080c4341470100800c0203005431c04020dc0080542c1470100800c020305a311c0402003008050b4937
  | 7, 1, 0 => 0x10080080c0143024dc5307c0800c0203005700c020142d08087051c04020b71b00c0149370100800c0c01516051c0402003008150143970100800c0202515051c0402051008050b414745004020030080c26dc04020030080c099137010da02002030050c1c042440800c0c18c6a70100800c0205c05051c040080c01430080d97010080080c01512051c08030051a83021c147
  | 7, 1, 1 => 0x100800c0203005465c02030050c02021c147010030d00203005095c043900800c020305070100806002030050e5c04020031b00c2101470103f00c0203005081c04020030084e03c0570107f0080c01400051c0800c4a0c80521c1470100800d180080c015c040200300917014147010030080c01450081c53020031e802030057010030080c014200c5c04020ee0085d0b4147
  | 7, 1, 2 => 0x100800c0203005489c530100800c020a4057010080080c01430485c040200300920030057010da00c0203005001c0402003030631a82570100800d1f0080c015d1e0100800c02030057010030080c0011d051c04334180080c0141470100800c050b4ba1a9c04020034700546c1470100800c0218c2d0e5c04020034680c0141470100800cd8030be051c04244030080c18c207
  | 7, 1, 3 => 0x100800d28030051a9c04020030092718c14709004020b71b00c015c04020030084e01409701071020030080c015c0400c02030054981470100800c0203125141c0400c020300f04414701008030052e86a0c1c0400c022140a024147010080080c18c300e5c04020031780c0142e70100800c0203124051d230100800c0203005714c04020030080c099c1f0207f0080c014147
  | 7, 1, 4 => 0x10080080c014304b9c0402002030054b41470100800c024b009051c04020030080c18cea70100800c0221409051c3d08c030080c0141470100800c320152b051c04020030080c014ba7010080080c0152a051c04021290080c014147010030080c18c20095c041dc030080c014257010a300c0203c05115c04020030080c15c14713c24020030080c015c04020b900848014147
  | 7, 1, 5 => 0x3cc040200300836015c042440800c050b46a701091020370080c015c04021300080c014147010080081501430051c0402018008050b414741804020030080c18dc04020ee0600203014714c04020030080c045c53010081fc020300570900400c0c0146a081c042440800c020bc057010082ec02030050b9ce400c020300021c147384af0080c01487051c04020030080c0152f7
  | 7, 1, 6 => 0x100800c020304e18dc04020034d80c01439701091020330080c015c04020030080c015357020dc0084801487051c04020030080c0d8057010cd00c0203009051c04020510080c015347010080080c01533051cf3020180080c01414701008370030081a015c041ac031240c014147010a300c0203c050b9c040d0330080c0141470100800c02030054c9c040200332c0c015317
  | 7, 1, 7 => 0x10030080c0153e051c04020030080c4f4147020030080c01487115c040200218c2d0c01470106b00c0203063051c04020030093c0141470100800c02030054edc0424408030051a83070100800c02030634e9c04020030080c0153970100800c020780c015c041dc030080c014b4714c0800c0c0146a21dc04020033600c2f93870202700c02030050b9c04020030080c015377
  | 7, 1, 8 => 0x100800c020142d515c5301008144020300570102300c7003005511c04020510080c0981471a48f020030080c015c040200300943014147020030080c0680521dc04020030082f0142575080402003008050b5c042440800ccb0300570100800c025040c18dc042440800c0203140701003128340c805051c04020030080c0153f70109100c020142d081c0402003008170142e7
  | 7, 1, 9 => 0x1008008050b4300e5c04020035240c0141470100800c0c18c6a051c041ac030080c0143970100800c0203148015c0424402030050c02070100800c020309b001c53010083b8020305d7020030080c014fa21dc04020030142d1a8257010080dc0203005095c5300c02030050808770100800c020300551dc0400c02054050001470100800c0203005519c042440800c4a0c8057
  | 7, 1, 10 => 0x7c0800c0205405051c040214e030051a81470100800c0203005535c0400c0203c0553014701008030051a830095c0400c020280c0142570114b00c0203005051c040200300895030057010031240c01420051c04020033600c2f82e7010082601603005051c0402003030051a94a7020030080c16887051c0800c02030052fc877010080cc0203005095c04020030080c210397
  | 7, 1, 11 => 0x180040200300817051c040200300953014147010030080c18c20051c0402003008053a82d70100800c0203063311c0800c02030051408770100800c0203063549c0400c020142d080257020030080c014870c5c04020ee0080c098147010085440203005051c04020030080c014e870f40800c02030050b9c04020035401e0300570114f00c0203000051c04020070080c014147
  | 7, 1, 12 => 0x56004020030080c015d570900800c0203005701002030050c020095c0402003008052ac2d70100800c0203156015c040200300955014147010cd00c0c0146a051c91020030080c18c8774180402003008050b5c081f003030051a81470115400c0203000051c240100800c020302670100800c4a0c805095c3f020030080c0148771800800c020308e051c040200332c0c014257
  | 7, 1, 13 => 0x100800c020300557dc04020030080c578147010080cc0c0c805051d06010080080c01430723c0402003030051a9c530100800c020540570100800c02214090b9c04020030080c2001470100800c0203063575c04020030084e0142d7010080080c0155c051c04020030080c0155b70100800c0203005569c04021590080c0141470100800c0c0146a0edc0402002030053a8307
  | 7, 1, 14 => 0x14c04020180080c015c240100800c02030117090040207f0080c015c0402018008290141470100800c0c2b8051a9c04020020304e01430701091020dc00848015c561ac030080c0141470100800c022102d051c7c00c02030050801470106b00c020142d051c0809c020300517414700004020030840c01580402003008050b53a708c031c00c01487051c04020030080c015607
  | 7, 1, 15 => 0x100800c02030ef18dc0459c0800c020300570100800d66030be051c8f010030080c014207010080080c21030051c0402165008055901470100800c020bc05051c0800c020306321c2570106b0080c01430051c530100800c0218c2d70100858c1c0080c015c0402002030050c13a70100800c02504050b5d62020030080c0141470100800c0203005585c0400c02030050803b7
  | 7, 2, 0 => 0x90040204d0080c015c0400c340080c0142e70100800c02030635adc53010080080c18c30701008128330c805051c04020330080c014147010082dc0c0156a051c04390030080c0002570100800941030050c1c0815803030051a8147010e12bc0203005095c040207f0081501414709004021690080c015c04020030142d1a81470100800c5e03063051c045a0030080c014147
  | 7, 2, 1 => 0x100800c020142d33dc0800c980300521c14701003008050b420051c2401008144020300570100800c0c18c6a0b9c04020030080c5b814701091020030080c169c04020031780c0143970100800c020142d311c04020030080c5b40570100800c02030055b1c04020dc00848014257010030d0020305a051c040200c0146a0c01470100800c0203063511c0800d280080c014877
  | 7, 2, 2 => 0x10a300c0203c63051c042dc6c03005080147010085d40203174051c04020035cc0c0141470100800c02030055c9c0402003128320141472440800c020142d21dc045c403008055c01475bc0800c0203005051c04020033000c0146a70100800c0c2fc631a9c04020dc00848014a6709004020ee0080c175c5600c0203005080147010082ec0203063051c04020030080c500147
  | 7, 2, 3 => 0x10080080c01430359c1f020030080c2101470100800c0c0157a051d790100800c020300570100800c0203063365c04020bb0080c0143970100800c02030055e1c04020030080c015777244080080c0143021dc0400c02030630802e7010e400c020bc00051c0809c030080c18c1470107700c02030050b9c0402003015761a814701002030050c020051c0402002030050c0c47
  | 7, 2, 4 => 0x10086040203005051c0809c030080c01439760004020030080c015c0400c025fc0f014147020030080c0157e051c045f4af0080c0141470100800c02030055f1c04020035ec0c0141470105116c0203005051c04020030080c168257010a300c0203c050e5c04020030081718c147020031240c01487051ccc020030080c0141470100800c0c0149b1a9c0400c02030bf18c207
  | 7, 2, 5 => 0x10030080c0149b081c0809c021b00c014147090040200300815015c0800c7a030051a81470100800c5e0142d051d820100800c02030637090040200300836015cf30100800c2103005701091020030080c041c1f02003030051a81473cc040f0030080c015c040205111c0c0141470100800c4a05405051c04020032600c15c14702003008050b487095c040200300899030057
  | 7, 2, 6 => 0xf40800c0203063051c040205e030050c014709004020650080c015c04020030080c614057010080086c05c05051c0402003008050b54470100800c0c0146a611c080080c0143021c25714c04020030080c211c0402003008050b56b714c04020020142d0c1c0800c981c80c01414714c041ac030080c015c041ac030080c0981470100800c020300560dc040200300817014397
  | 7, 2, 7 => 0x10082ec020142d051c04020030080c0158a701008624030080c015c0402002030050c16b700c7a0080c01420051c240100800c0218c2d7010083700212005051c04020030142d1a82e7010080dc02030050b9c0800c7a0080c014c4707c030080c01420051c0400c70030056201470100800c020300561dc040218600c020300570100800c020bc050b9c04020030080c2b0637
  | 7, 2, 8 => 0x1008030051a8300b9c3d020030080c0143970100800c020bc050c5c04020330080c168147010030080a030050b9c0402003030051a8c57020030080c014870edc0402003030051a98c70118b020030080c015c04020330080c0142e7010080080c01430511c040f00800c020306370100800cd8030be0e5c0408c031c00c0142570100800c0c0986a051c04020030a4051a8147
  | 7, 2, 9 => 0x10030082901420051c0402003008050b4d970100800c020301a015c04020036480203005701003008050b4200b9c0809c03008050b4147010086440203005051c04020030080c0159070100800c020158f051c04020030080c18cba7418040204d0080c015c04020030080c4949b70100800c0203005639c040207f0080c2101470900402002030630c1c040200312805634147
  | 7, 2, 10 => 0x100800c02030052fdc0402003008850d41470100800c0c0446a051c04654030080c0141470100800c02030634c5c040207f030051a8147010030080c01420315c04020030080c250147020030080c2b80521dc0402003128320142e70100800c0203194015c04020030080c0159370100800ccb030050b9c0400c3400805024147010030080c09820051c0428c0203c050c0147
  | 7, 2, 11 => 0x1802a020030080c015c042440800c49030057010080081701430051c04020030080c04c0570100800c020780c18dc04020030080c015047090040200365c0c015c04020030080c0159670100800c02214090e5c0402002030050c0d970100800c0203005041c040200306c0c0141470100800c4a0c85a051c04020030080c16814701002030050c0200b9c0809c02030050c0147
  | 7, 2, 12 => 0x119c020030081a015c0400c02030110801470100800c02214090edc0400c340080c18c1470107f0080c01420051c04020030080c0159b70100800c02030634fdc0402003360be0b4147010da02003030051a9c04020032600c014257010030080c0159a051c0400c0c0146a080d970100800c0203005141c0402003009990300570100800c0203005661d820100800c020142d7
  | 7, 2, 13 => 0x10086940203005051d82010080080c01430701091020030080c18dc0402003008056901470100800c0210405051c04020030080c68c14768804020030084e015c0402003008480981470100800c020301125dc0402003030051a893707c0800c0203005511c0402003031a16801470100800c0267c05051c040200267805674147020dc09c0203005051c082dc6c0300521c147
  | 7, 2, 14 => 0x10083b80c1746a051c0800c02030bf18c8770100800c02031a8015c03030051a82021c147010080600203009051c0402051030051a8147010083600c2f830051c04020dc008170141470100800d501900c015c0800c020306321c2e70100800c0269c09051c04334030080c01531727091020030080c015c0402003008052b02d701008698030080c015c3d02003008050b4147
  | 7, 2, 15 => 0x100800c4903005095c0400c0203005080937010086ac0203005051c04020030080c38c6370100800c02030056a9c0402002030052b03070f4080080c01430051c04390030080c0002e7010086a40203005051c04384af0080c0142e7010030d002030050e5d060100800c020d80570103c02003008050b5c530100800c5e03005702003008c00300521dc04368030080c014207
  | 7, 3, 0 => 0x1023020030780c015c041dc030080c18c1470103c02002030050c1c0402003030631a83970100800c0218cea0b5c04020031240c014a670100800c020142d2e9c0402002030056b81470100800c02030056b5c0402003009ac0241470100800c02030633a1c240100800c0203084709004020020142d0c1c240106b00c020300570100800c0203010051c0408c3f00c02030057
  | 7, 3, 1 => 0x100800c0203063299c0402002214090c01470100800c020142d4c5c0402002030052e830714c04020bb0080c015c04020030080c015b370100800c0205484051c04021b21b00c014147010e400c02030000c5c04021b10080c0141470100800db003005051c043b8020305d0801470100800c02030056bdc04020dc008480142e7244081f0030080c015c041440203005080147
  | 7, 3, 2 => 0x100800c02030056e5c530202700c02030057010080cc0201409051c040207f0080c01544701088244030080c015c0400c0c014ba1a82070100800c02078050b5c04020030080c015b87010030080c18c200e5c04020036dc020300570107700c02030050e5c04020030080c015b670100800c020306356dc046d40800c0203050714c0428c030080f015c0402003030056d06a7
  | 7, 3, 3 => 0x14c040200300817015c04020030080c1682e76f40402003030051a9c04334030080c014257010030d0020142d051c081f0030080c014257010030080a01409051c0402051008480141470103c00c0203005001c04020030080c18cb470100800c026f0050b9dbb0100800c020300570100800c0c015ba051c041dc021b00c0141470100800c150146a051c0402002030050c1317
  | 7, 3, 4 => 0x20030080c09887051c0402003190700300570100800c02031bf051c0400c0205405080147010340080c01430051c040200318c2d1a8147010080dc0203063051c0428c030080f0441470100800c020144c051c0800c020142d21c2e724408158030080c015c04020030082f18c147010080600c0146a051c04020030080c6f81470109102003008050b5c04020020780c014307
  | 7, 3, 5 => 0x100800c020bc050e5c04020031240c01414701008030631a830051c240100800c210300570100800c0c015c1051c0400c020280c18c14702002030050c0870b9c530100800cd8030be7020030080c01487315c0402003008e30142d701091021c00080c015c04244080080c014307010080cc0203063051c0402003008050b4927010083b85e0305d051c04244082dc6c030057
  | 7, 3, 6 => 0x10080cc02030050e5c0402002030e30143070100800c02015c5051c0400c0218c2d08014714c3d020030080c015c041dc03008050b41470100800c050b46a0e5c04020370080c014397010080080c01430249c04020033600c2f8c570100800c02031c4051c0424403030051a82070100800848015c3051c04020030080c015c270100800c020142d3a1c040600203005080147
  | 7, 3, 7 => 0x100800c020142d299c240100800c5e0300570100800c0203005529c040200300805724147010030080a030050e5c0800dc80080c18c147020030080c04487051c081fc020300521c147010080080c014303a1c08158030080c0142570102300c70030050b9c04020031283218c1470100800c0271c05051c040200332c0c18c1470100800c020880c015c040200203005718147
  | 7, 3, 8 => 0x100800c02031d1015c04020030080c18d777010030080c015d0051c042440800c0273c05701003008050b4200e5c040214e0080c0141470100800c0c015ce051c047340303005730147011cb00c0203005051c08158030080c014a670100800c0203005729c04020b71b00c01425701002030630c020051c041dc02030050c014701008030051a8300e5c0402002014ea0b4307
  | 7, 3, 9 => 0x100800c0c014ea1a9c040205100817014147010230203303005051c0402003008050b4b4701003030051a820095c0402003128320143973680800c020300521dc0402002030050c0a67010030080a030050edc030080c0142021cd970100800ccb030050e5c04020031906c0300570100800c0203005749d57090080080c014307020ee09c020305d051c530100800c02214097
  | 7, 3, 10 => 0x900428c030080f015c0402002030050c0b470a804020030080c18dc08144020300521c1474180402003030051a9c91020031e8020300570100800c0205405511c04020030082901531707c91020030080c015c041540800c02030057010cd00ccb03005051c04020ee00817174147010083b802031d3051c0800c020300521c93700c7a0d00203005051c040080c01430080397
  | 7, 3, 11 => 0x100800c0275c0c015c0402003030051a93a7010080082f01430051c04020032600c0142e7010e12bc0203063051c0402033008050b4147010083704912005051c0400c02030053a8207010b102003030051a9c04020030304e0146a7010080080c015d6051c042bc0203005754147020ee0080c17487051c04020030082f0145870100800c0275005051c0402037008050b4147
  | 7, 3, 12 => 0x10910200300829015c04020030080c18d387090040200300817015c0800c020306321c397020030080c015dc051c0402003009db0241474180400c0203005081c04020030081a0140970100800c02031da051c0402003030841a8147010080142d1a830051c0402003009d901414714c0400c340080c015c0400c02028050b41470106b00c0c0146a051c04021d800c02030057
  | 7, 3, 13 => 0x10e400c02030000e5c04384af0080c0143970100800ccb0142d051c040080a030050c014714c0402003030631a9c0400c020304e014207020031e80203005095c0400c0203005081e070100800c490300577dc04020035040c0146a707c0800c0203005095c047780800c02030057010083700212063051c0800c0c014ba1a88770100800c0c0146a775c042440800c02030267
  | 7, 3, 14 => 0x10082dc6c03005051c04020510088502414709004020033600c2f9c040200300829015e670100800c0243c4e015c04021e500c020300570100800c0279005051c0800c020300578c147010030080c21020051c04008050b4300801470100800c49030050b9c047880800c020300570100800c0203063115c0400c02030050813a70100800c020142d051c040200378402030057
  | 7, 3, 15 => 0x14c041dc030080c015c04020030080c015eb7020030081501487051c0400c025040c014207010081283201430051c04021c00080c014147010080080c01430051c04020030080c0686370100800c02031ea051c04020037a40c0141470100800cd8031e8051de70100800c020300570100832c0c01430051d060100800c210300570100837002120050e5c0400c020bc05000147
  | 7, 4, 0 => 0x100800c0203063401c04020030080c2fc63701003030051a820051c04020030080c015ee70100800c0c0146a311c04020030080c0982570100800c020a405095c04020030080c7b4057010030080c0142030dc04020030080c3e86370f424020030080c015c040200300864030637010087b0030080c015c53010030080c18c20701091020030080c045c04244081fc02030057
  | 7, 4, 1 => 0x90040200300885025c04020030080c015f17010030080c01420311c04021f000c02030057010370080c03c05051c0424408134020300570100800c020305018dc04020030080c18c3170a03d020030080c015c0402003008055d814702003008630b487051c2a0100800c020142d72440800c0c0146a21dc0402181008050b41470100800c0203026299c0402002030050c1ef7
  | 7, 4, 2 => 0x100800c0203011095c080080c18c3021c1470a80402002030050c1c040207f0080c014257010cd00c02030050b9c0402003009cf0141477d004020030080c015c081f0030080c0142e70100800c02054057cdc047c80800c020300570100800c0202809051c040fc0800c020306370100800c020305a0e5c0439003008000b4147010e12bc020142d051c081e8330080c014147
  | 7, 4, 3 => 0x14c04020370080c015c083705600848014147010081440203005249c04021f80080c0141470100800c02030052a1c0439002030000c0147010030d0020c805051c530100800c020bc057010030080c01420359c0800c020142d21c39701091020ee0080c175c04020031780c015f777d804020030080c015c9100c0203005080877010081b00c015f5051c042440814402030057
  | 7, 4, 4 => 0x100800c020142d115c000100800c020301060100800c020300536ddfd0100800c6403005714c04020330080c015c0400c021c01501414702002030050c0870e5c04020037f002030057020031287a0c805051c0408c031c00c18c1470100800c027ec0c015c0400c02030057e814702003030051a887095c04020030080c015f970100800c0203084511c530100800c050b46a7
  | 7, 4, 5 => 0x14c0400c020142d081c08144460080c0141473cc0400c9803005051c0402003030051a9447010081440203005095c043b8770080c1741470100800c02068050b5c24010030d0020300570100800c0c0146a5adc04020030080c01600714c040200c0146a0c1c04020030080c014e070100800c02030057fdc53010030080a0300570100800c02030057f9c04020bb0080c0153a7
  | 7, 4, 6 => 0x10031780c01420051c530100800ccb0300570100800ccb0a405051c04020030080c014eb70100800c0203005809c0800c02030053a8877010083b8020305d095c24010a100c020300570102300c70030050e5c0402003008053e82d70100806002030054c5c04020030080c01601700c020300508087095c0402002030050c04570100800c02190050b5c040200326005024147
  | 7, 4, 7 => 0x10910200300836015c04020bb030051a81470100800c020300581dc0402003008050b5007010080080c068050c1c04022060080c0141470100800c021682d051c0402205030058101470100800c02014bf0b5c530100800c4a0c8057010081b4030080c015c3d020030080c0241470100800c0203026051c240100800c0c18c6a70205600c02030050b9e03020030080c014147
  | 7, 4, 8 => 0x100800c020142d0c5c0400c02030050814470100800c020320a051c0428c0303c051a8147010f1020030080c015c0428c3c00c02030057010080080c014fa0c1c04020034a0020306370100800864030050c1c0400c02030050816b714c040080c01430081c042440800c02054057010082dc6c030050b9c04020030080c18db670100800c0203005631c04020038240c820147
  | 7, 4, 9 => 0x82c040201c0080c015c040fc0800c020142d7010083b8020305d2d1c24010030080c18c20701091020180080c015c04020032600c18c14701003030051a8200b9c240107700c020300570202700c0c0146a051cc90100800c02030057010080080c01430401c0412c030080c0c8057010080080c16830051c0402003008051402d7010080080c014bf0c1c04020ee00c02030507
  | 7, 4, 10 => 0x2003009410300521dc0408c031bc0c014147010030080f01411051c040200305c051a8147090040200300955015c0402002030051403070100800c0203011051c0402002030050c0317010081fc0203005051c040200300a0c0141470109102003008630b5c0800c020308421c147020020142d0c087051c042ec02030050801471ac030080c01487051c0402003030051a8d97
  | 7, 4, 11 => 0x10085a40203005051c0408c031c0050b414701008144020305d051c2700c02030050801470100800c98030050e5c04244080080c18c3070100800c0205405095c0400c0c84c051a81470100800c0201612051c04020030080c016117010088400c01430051c040200383c0203005714c0800c020306321dc040fc080080c0143070100800c020160e051c04020030080c18e0d7
  | 7, 4, 12 => 0x100858e180080c015c040221700c02030057010080600203005095c04020030080c016167010081340203005051e1502002030050c01470100800c020142d6b5c0400c0205c05080147010a3020030081a015c0402002030058501470100800c4903063051c04020dd0080c01414714c04390030080c001c53010e12bc020300576080402003030051a9c0402003008056a82d7
  | 7, 4, 13 => 0x20030080c01487311c04020510080c01414709004020030082f015c04020030080c0161c70100800c0c014ac1a9c3d02003030051a81470000400c020280905181f020030080c0142e714c04020dc00848015c04020dc008480981470100800c020321b051c0402003008630b425786804020030080c015c0408c70030050c01470108800c0203c05051c04020030080c864147
  | 7, 4, 14 => 0x9004020330080c015c04880030080c0141470100800c020321f051c0402002030630c0257010033600c2f820051c040f00800c0c0146a7020031e8020305a051c040221e0080c0141470100800c49030050e5c040200300a1d02414709004020030142d1a9c04020ee0080c1741473cc04020030080c041d82010030080c0142070100800c0c0146a489c0800c7a0080c0142e7
  | 7, 4, 15 => 0x100800c0203227015c0402003260050b41470100800c020a4050b9c0809c031780c0141470100800c850246a051c04020030080c0162670100800c0c014ba1a9c04020030080c014f6789404020030080c015c04020030080c890147090040200c0146a0c1c24010030080a0300570100800e2303005051c04020034a0020142d7010081b00c88805051c04022210dc02030057
  | 7, 5, 0 => 0x100800cb90c805051c0402003178170141470100800c02030630edc040204903048014147090040200312832015c530100800c020305a70103f00c020300f015c040f0030080c014207010088a80203005051c04334030080c18c1470207c00c0203063051e29020030080c014147010084a002030050c1c04022280080c0141470900400c020142d081c04020030080c0982e7
  | 7, 5, 1 => 0x8c1f00c7003005051c0400c0221409080147010030080c014ba081c8f0100800c020306370100800c020322c015c5302003008050b48770110200c0203005051c04020038840203005701101020030080c015c2401002030050c0207010082600c01430051c04020030080c0444570100800c0c0146a4c5c042440800c020301970100800c02030056d1c0402003030058ac147
  | 7, 5, 2 => 0x10081fc02030050b9c04020030080c2b86370100800c490142d051c280100800c020300578bc04020030080c015c0402003030051a93b7010cd00c02030050e5c0800c5e0300521c1470207c00c02030050e5c0402003008150141470100800c020322e051c04020030780c0146a7010088b46c03005051c042440800c0203084701091020020142d0c1c040200300836014147
  | 7, 5, 3 => 0x109102003030051a9c0800c020300521d447010088cc6c03005051c04020030080c01632701008060cb03005051c04020030080c1a0057010081940203005051c0400c34030051a8147010030080c014204c5c040200300a310300570205600c4903005051c081f0021b00c01414714c080080c0143021dc04020030080c0163076f404020030080c015c04020030080c0442e7
  | 7, 5, 4 => 0x100800c02030058f1c04020038ec0c2f814714c0408c031c00c015c04020038e80c0141470205600c0203063051c040200300a3903005702003030051a8870b9c048e00800c02030057010030081e03005081c04020030080c8dc1470100800c0218c2d051c0402049030050c0147010080080c17636051c0402003030051a9477010080080c01635051c0402002030058d0147
  | 7, 5, 5 => 0x100800c0c38c051a9c0402002030630c014728c030080f01487051c04020030080c90014709004390030080c001c24010e12bc02030057010088fc0203005051c04020030080c0163e7010082dc6c03063051c04020030080c21025701008008050b430095c0400c340080c014c470100800c4703005051c041ac030080c0142570100800e3d030be051c0809c0300817014147
  | 7, 5, 6 => 0x107700c0c0146a051c08158030080c01439701246020030080c015c0402003014ea0b46a750804020030080c015c0400c020280c02414700c0203005080870b9c049140800c1e0300570100800e4403005051c0402003008210300570100814402030050b9c0402003030051a8e870115400c0203c05051c041ac030080c014a67010080080c90e42051c04022410080c014147
  | 7, 5, 7 => 0x100800c020142d0edc0408c7f1c00c0141470100800e4803005051c0800c0205c0521c14741804020370080c015c04020b71b00c014397010cd00c020142d051c04020030081a0c80570100800c02030502f9c04020030080c91c0570207c00c020142d051c0402003008c0030637020030080c01487365c24010083700212005701003030631a820051c04020ee0080c1742e7
  | 7, 5, 8 => 0x10cd0080c01430051c8f0100800c020142d70124d022180080c015c04020030080c9301470207c0080c01430051c0400c0203005080e87020031e80201409051c040200392c0c014147020b71f06c03005051c040200365c0c0141470100800e4a03005051c0402003030051a8a670100800ccb03009051c042440800c021d8057020030080c01649051c0400c02030e3014207
  | 7, 5, 9 => 0x400c020bc00051804020030080c0165170100800c02030053a9c530100800c9803005794004020030080c015c04020030080c26c637010080080c014300edc04020030080c0164f73cc8f020030080c015c042080800c020300570100800c0249c05051c04020031286403005701003030051a8200e5c0400c02014ea0b42070100800c020324e051c042440800c21030057
  | 7, 5, 10 => 0x402003030051a8b47020033600c2f887051c0402003008ae0142d7
  | 8, 0, 0 => 0x4020030080c1380570100800c4a008320141480100800c0232c0c01414801008950030080c0141480100800c02030055301480100800c02014090b41481a404020030080c18c1480100800c0203005174258001060100800c02030057020030080c1200521c1480100800c020300594c1480100800c02030059081480100800c0c014631a814801252020030080c0141480100800c022140c014398010080080c0146a0c0148
  | 8, 0, 1 => 0x100859403008050b41481a404020030080c01439809004020030080c0149b80100800c029580c0141480100800c0269c0c0141480100800c02030d101414800004020030080c21014700004020020142d0c0147000041ac030080c014147010030080c01463080148010080080c014090c01480100800c020780c0141480100800c02030059541480100800c022140c0143b80100800c02030150141480100800cd8030051a8148
  | 8, 0, 2 => 0x14c04020030080c01400801008968030080c0141480000402003030051a81470100800c020325901414801023020030080c015448450240100800c02030058010033600203005080148000530100800c020306370100800c02030630b4148020030080c0143021c14896004020030080c0142e80100800cb90080c0141480100800c0295c0c014148000040200300941030057090040200312802030058010e4020030080c18c148
  | 8, 0, 3 => 0x100800885030050c01480100800c02030053a0148020dc00c020300521c14897004020030080c0141480100800c02030056341480100800c020312518c1480100800c02030050b4398010030080c0142096c1480100800c021c00c014258010e4020030080c014398011b52440800c02030058010e12440800c020300580100800c02214050b41480100800c02031a10141480100800c026b00c0141480100800c02030050802e8
  | 8, 0, 4 => 0x100800c020300517414809004020030080c014be81a40402003008050b41480100800c020300597c14800091020030080c0148770100800c02030320142e80100800c020300597814814c04020030080c03c058010083b803030051a814801091020030090f0300580100858c030080c18c14801091020030086c0300580000400c02030050801470125d020030080c0141480100800c02014ea0b4148010082dc030080c014148
  | 8, 0, 5 => 0x100800c0298c0c014148010a3020030080c18c14808c0800c020300521c148988042440800c0203005818004020030080c0153180100800c02030002f8148418f30100800c020300580100800c02030059841480100800cd30080c0141481a40402002030050c0148010ee00c020300508014801091020030080c1200580100800c0203260014148010e1020030080c0142580100800c02030057a014814c04020030080c0146a8
  | 8, 0, 6 => 0x1091020030080c0143080100800c0203048014258010080080c0142d0c0148010a3020030080c014398010e402002030050c014800004020031780c0141479900402003030051a81480000800c020300521c2570100800c02030057d4148000530100800c020142d70100800e3d0080c01414814c04020030080c0140980100800e3b0080c014148010e402003008050b414801008814030080c0141480100800c021b00c014258
  | 8, 0, 7 => 0x10083b8031780c014148020030080c0146321c1480100858c03008050b41480100800c020300599c148000240100800c020306370000402003030051a82e73cc0402003030051a81480100800c020300599814898804020030080c0142580117102003008050b41480100800c025fc0c0141480100800c02494050b4148180042440800c0203005899404020030080c01414801091020030080c06805800053010080080c014307
  | 8, 0, 8 => 0x100800c02030059a41480102300c021c00c01414802003360020300521c1480100858c02030050c01480100800c0203c3201414801091020030080c014508010e400c02030050001480000428c030080f01414714c04020030088503005801091020dc00c0203005809004020030080c0140080100800c6c030320141480117d020030080c014148010080080c494050c01480100800c020326801414800004020bb0080c014147
  | 8, 0, 9 => 0x10081440203005024148000040200300817014147010089b8030080c0141480126d020030080c0141480100800c02030059b0148011b5020030080c0141480100800caf0080c0142e8010e1020030080c01414818004020030080c0142580000400c02030050802e70100800c029ac0c014148010082dc030080c0142e83cc0400c02030050801480100800c02030be0241480100800c02030050c02580100800c029a80c014148
  | 8, 0, 10 => 0x10a302002030050c01480100800c1c0080c014148001820100800c02030057010232440800c02030058020ee09c030080c01414809004020030080c0146a801008370030080c01425896004020030080c18c14814c690100800c020300580100800c021b00c0141480100800c4a030051a81480100800c02030632d41480100800c02030051742e80100800e090080c18c14809004020030080c03c058010a302003008050b4148
  | 8, 0, 11 => 0x100800c980080c01414800004020030080c014ac70100800c02030059bc1480003d020030080c0141470100800c020300516814814c043900800c0203005896004020030080c0143980100800c0203048014148010031280203005080148010083b803008170141480100800c4a0080c014c4800004020033600c2f81470100800c020306308014801008370030080c014a680100800c02030056801480100800c0276c0c014148
  | 8, 0, 12 => 0x10089d0030080c0141480100800c021c00c0142e80100800c0c014be1a81480100800c020327301414801023020030080c0142580100800c02030059c81480100800c020303218c148000040f00800c020300570100800c02030056201480100800c0203005080398020ee00c020300521c1480100800c02030059c41480100800c02030059c0148000240100800c020142d709004020030080c01409814c04020030080c0142d8
  | 8, 0, 13 => 0x100800c020142d5c01480109102003360020300580100800c021900c0141480100800c0203032014398180040200332c0c0141480100800c021240c0141480100800c020301a0141480100800c02030050c01480100800c0203222014148010082dc031b00c0141480000402003008850241470100800c020300581014800004020030080c014ba701091020030080c01463800024010080080c0143070100800c0203000024148
  | 8, 0, 14 => 0x100800c020300518c2580100800c02030051401480100800c020142d08014801008370030080c01414800004020030081e030057010e1020030080c0142e89d804020030080c0141480900402003008850300589600402003008050b41480100800c0203005400148010a300c020300f0141480100800c02030053401480100800ce6030051a81480100800c02030052fc1489d404020030080c014148010030080c014be080148
  | 8, 0, 15 => 0x10080080c01430080148418240100800c0203005801091020030080c18c148000042440800c020300570100800c02030059ec14814c0428c0800c020300580100800c0c0146a3941480100800c021b00c0142e80100800c02030170141489e804020030080c014148010088b4030080c0141480100800e790080c0141480000400c340080c0141470100800c029e00c0141489600402002030050c01480100800c02030059dc148
  | 8, 1, 0 => 0x1091020ee00c0203005800004020030080c014e8701023020030080c014148010030080c014209f41480100800c02030480142e800004020030080c38c0570100800e7c0080c0141480100800d500080c18c1480100800c0c014001a81480100800c020c8050b414809004020030080c138058010088cc030080c0141480100800c022d80c0141480000402003030631a81470000800c020300521c2e70100800cd80080c014258
  | 8, 1, 1 => 0x2003128020300521c1480100800c0c03c051a814809004020030080c0142d87f404020030080c0141480100800caf0080c18c148090043900800c02030058010080080c0c8050c01480000400c0203063080147010082dc030080c18c148000041dc030080c0141470000402003030051a839798804020030080c0142e882c04020030080c0141480000402003008053a82d7010a3020030080c0441480100800c02030053f0148
  | 8, 1, 2 => 0x100800c02344050b4148010082dc021b00c014148020b71f0030080c01414809004020030080c49405818004020030080c0142e8010ee1dc030080c0141480100800c022140c0241480100800c02030050c02e80100800d280080c0141480100800caf0080c0143980000400c0203005080397010082dc030080c014398010080080c014309081480100800c020305d18c1480900402003030051a8148010080099e030050c0148
  | 8, 1, 3 => 0x100800cd80080c01414800004020030142d1a814700004020370080c0141470100800c0c014091a814801008370030080c0142e814e580100800c02030058010030080c0146a0801480100800c7f0080c01414800004020030082f0141470109102003008050b4148090040216300c020300580900400c02030050801480100800c02030051743980100800c020300518c148010082bc021b00c014148010083b8030080c014258
  | 8, 1, 4 => 0x10030080c014090801480100800c020300596c148a0004020030080c014148000040200c0146a0c01470100800c021c00c18c1480000400c020280c0141473cc042440800c02030058020030080c014be21c1489fc04020030080c0141480100800d50008050b4148010083b8030080c014b4814c04020030080c0142080109102002030050c01480100800c02030054ac14800004020330080c0141470100800c02030059f8148
  | 8, 1, 5 => 0x40080c014300801470100800c020145d0b4148010082dc02030050c0148010aa020030080c014148010083b8030080c1741480100800c021c00c01439814c04020030080c0c805800004020031283201414701008144030080c014148000040200332c0c0141470100854002030050c01480100800caf008050b41480000400c020142d080147010082dc03008050b41480900428c0800c020300580100800c028740c014148
  | 8, 1, 6 => 0x100800c0212005024148010030080c01420a10148010910200312802030058010080080c0145d0c01483cc04020030080c014258011cd02003030051a81480100800c02030053a82d80100800c02a0c0c01414801003128340080c014148010e1020030080c18c1480100800c02030057541480100800c85030051a81480100800c0203005a08148010082bc02030050c014801023020030080c0142e80100800c0203281014148
  | 8, 1, 7 => 0x10085d4030080c014148020030080c0140021c1480100800c021bc0c0141480000800c020306321c1470002a0100800c020300571a40402003030051a8148010e1020030080c0143980100834c02030050c01480100800c020300570c1480100800e860080c0141480100300885030050801480100800c0243c0c18c1480100800c021b00c18c14801285020030080c014148010083b8030080c0141480119c2440800c02030058
  | 8, 1, 8 => 0x10e402003030051a81480100800c020302f01414898804020030080c18c1483cc04020370080c0141480100800c0c0146a7301481a40400c02030050801480000800c020300521c3970100800c02030ae0141480100800c4a0080c0142580100800c02030052fc6380100800c021c0050b41480100800c020304818c1480100800c021b00c01439800004390030080c0001470100800c020300518c2e800004384af0080c014147
  | 8, 1, 9 => 0x1023020031b00c014148010080080c016660c0148a2404020030080c014148020030080c03c0521c1480100800c02030480143980100800c02032880141480100800870030050c014801091020030080c014be8000530100800c0c0146a701008a1c030080c01414899004020030080c0141480100800c0c0142d1a81480100800c180080c0141480110e020030080c0141480100800cd80080c0142e800004020dc00848014147
  | 8, 1, 10 => 0x4020030086403005700053010030080c0142070100800cf20080c01414814c04020b700c02030058010030080c0142d08014818004020030080c18c1480100800c0c494051a81480100800c02030630c0148010e102003008050b414800004020030080c068057010e400c0203005080148a2804020030080c014148020030080c0146a21c14898804020030080c014398010080086c0304801414809004020030080c014208
  | 8, 1, 11 => 0x100800c0243c050b41480100800c02030052f82580100800c021b0050b41480100800e8b0080c014148010e102002030050c01480100800c023000c01414800004020030080c0150070100800c02030bf18c14800004020030080c16814700004020030080c014bf70100858c03030051a81480100800c4a0303201414801008370031240c01414800004020030080c014fa714c04020032bc020300580100800c02030058d8148
  | 8, 1, 12 => 0x1a404020030080c0156b8010080086c030050c014800004020030080c0145070100800e8d0080c014148010030080c01420a30148010030080c49405080148688240100800c0203005818004020030080c0143980000800c020142d21c14701008370030080c18c1480100800c02030050c039801008128330080c014148020030080c0140921c14809004020030080c0c805814c04020030080c0145d813c04020030080c014148
  | 8, 1, 13 => 0x1008370030080c014398a3804020030080c0141480100800c02030053481480100800c02030052e86a8000042440800c020306370100800d660080c0141480100800c0203005098148000080080c0143021c1470100800c020300526c1480100800c02120050b41480116300c0203005080148000040fc0800c0203005718004334030080c014148010083b8030080c0142e83cc0408c030080c014148010080090f030050c0148
  | 8, 1, 14 => 0x100800c022f40c01414802003008850300521c14801023020030080c18c1489880402002030050c0148010082dc030080c01493801290020030080c0141480000408c031c00c014147a3c04020030080c014148010080080c120050c014845004020030080c0141480100800c02030056741480100800c022d80c18c1480119c020030080c0141489880402003008050b4148010a302003030051a81480100800c4a0080c014148
  | 8, 1, 15 => 0x1023020030080c01439801091020030080c0146a80100800c0203005a44148000240100800c0c0146a70100800c02030050002580100800c02030054741483cc60020030080c014148090042440800c0203005801008370020304801414800004020030080c18c2571800402003008050b414818004020ee00c020301480100800c020142d0c01480100800c0203005044148010a300c020300508014814c040200300870030058
  | 8, 2, 0 => 0x4020032600c01414709004020b700c020300580100800c02032430141483cc04020030080c0142e8020dc158030080c01414896004020030080c0153a814c043840800c020300580100800c0203005a4c1480100837003008050b414801088020030080c01414809004020035400203005800004020034a0020300570100800c02030052f81481800402002030050c01480100800c020142d340148a4804020030080c014148
  | 8, 2, 1 => 0x100800c02030051a82583900800c020300521c1480100800c023980c01414814c04020030086c030058000042440800c020142d7a5004020030080c014148010910200386002030058010083b802030051741480100837002030050c01480100800c020300f01425801091020030080c01409809004020032bc0203005855c04020030080c0141480100800c02030055d014800024010030080c0142070100800c02031bc014148
  | 8, 2, 2 => 0x102302003008050b414800004020031240c0141470100800c0203298014148012452440800c020300580100800c020300518c39800004244080080c014307a5c04020030080c0141480100800e960080c0141489600402003030051a814800053020030080c01487701008a54030080c014148020030080c0142d21c1480100800c02030050249280100800c02030058201480100800cd80080c18c14809004020030080c0145d8
  | 8, 2, 3 => 0x1008a6c030080c0141480100800e9a0080c0141480000402003008050b425714e620100800c020300580100800c4a0080c1681489600400c02030050801480100800c0203005024258020030080c4940521c1480100800c024d80c0141480100800cd80080c0143980100800c02030053941480100800c02030059f41480100800c4a0080c0142e814c04020030080c120058a6404020030080c0141480100800c0c0146a080148
  | 8, 2, 4 => 0x100800c0c014ba1a814814c600100800c0203005818004020030082901414814c04020030080c0143080900402003008700300580100800c020329d0141480100800c02030055901480100800c0c0c8051a81480000402002030050c02570100800d1c0080c0141480129c020030080c0141480216300c020300521c1480100800c02030052f93880109102003008850300580102302002030050c014800004020030080c18c147
  | 8, 2, 5 => 0x1154020030080c014148010080080c014630c01480100800c0203005a7c1480100800cbb0080c0141480100800c0203005a7814828c0800c020300521c1480100800c022140c0142580100800c02030052f82e80102300c0203005000148010030080c0c80508014800004334030080c0141471a4042440800c02030058418042440800c020300580114f020030080c0141480100800c02014630b4148010083b8030080c18c148
  | 8, 2, 6 => 0x100800c0203005454148010083b8021b00c014148010e42440800c0203005808c1f020030080c014148090043840800c020300580100800c020300546c1480100800c020305d024148010083b8030080c0143980100800c0203005a80148010085d4030080c18c1480100800c0203032014d680008f0100800c020300570100800c02030051a814814c04020dc00c0203005801008370030080c0981480100800cd8008050b4148
  | 8, 2, 7 => 0x4020b71b00c01414701091020030080c4940580100800c0c684051a81480900402003070020300580000402003008050b414796004020bb0080c0141480100800e180080c0141480100800c02030050241480109102003030051a814809004020030090f03005809004020030086c0300581a404020030080c0142580110e020030080c18c14801091020030080c0142d800004020030080c2b80570100836002030050c0148
  | 8, 2, 8 => 0x10083b803008050b414801003008850280c0141480100800c02030050b425800004020030080c18c2e73cc04020030080c18c148010aa02002030050c0148010910216300c020300580100800c02032a10141480109100c020300508014801008594030080c014148010e4020030080c01425801245020030080c01414809004020030080c1200580000402002030050c01470100800d50030051a814814c0408c0800c02030058
  | 8, 2, 9 => 0x10083b802030050c01480100800c024b00c0141480100800c022140c014148012a3020030080c0141480100354002030050801480100800c6c030052f8148010080080c014302a41480100800c4a008050241480100800c0203005a101480100800c02030050002e80000402003008c00300570100800caf030051a814800004020030080c2fc6370100800c02a880c0141480000400c0c0146a080147010082dc03030051a8148
  | 8, 2, 10 => 0x10e4020030082f0141480100800c020300f0142e80100800c02030053a814809004020030086403005814c04020030080c014638020030080c0142021c148010a32440800c0203005800004020030080c0149b709004020030080c014308010b700c0203005080148011cd020030080c0141480100800c021780c0141480100800c02030052101483cc04020030080c014398010230207f0080c0141480100800c0c0145d1a8148
  | 8, 2, 11 => 0x100800c4a0080c014398020030080c0c80521c1480100800c020304e0141480100800cd80080c014c5809004020dc00c020300580100800c0203005a9414814c0402003360020300580100800c02030051a82e809004020030080c01500841804020030080c01414801008370ee0080c014148010030080c0145d0801480100881403030051a8148012a4020030080c0141480100800c4a0080c18c148a3804020030080c18c148
  | 8, 2, 12 => 0x3cc0402002030050c014801023020031280c0141480100800c02030be18c14800004020030080c0981470000402003008290141470100800c02030050b41480100800c0203005aa01480000402003008050b42e7010e4020030080c0141483cc0402003008050b41480100800c02030050242e80100800c70030051a81480100800c0203005a9c14801008a98030080c014148010a3020030080c01425818004020180080c014148
  | 8, 2, 13 => 0x960042440800c0203005801023020030081501414800004020030080c044147000040207f0080c0141470100800c02030052f839814c04020ee00c0203005801171020030080c0141487f4240100800c020300580100800cd80080c2f8148010e102003030051a81480100800c02030635d01480100800c0203005a3014882c240100800c020300580900408c0800c020300580100800ea90080c0141480000402002030050c02e7
  | 8, 2, 14 => 0x43680800c020300570100812802030050c01480000400c0203005080d970124d2440800c020300580000800c0c0146a21c147010e100c0203005080148010080080c014303481480100800d0f030051a81482440800c020300521c148aa804020030080c0141480100800c6c030051a81480100800c02030638201480100800c022140c0142e80100800c4a008050b414818004020030080c0241480100800c02030055a8148
  | 8, 2, 15 => 0x30080c0142021c147020b700c020300521c14896004020030080c01425800004020510080c014147010a3020030080c0141481a404020030080c0142e80100800c02ab40c014148010030090f03005080148010030086c030050801480100800c0c120051a814809004020030080c01463802003540020300521c148010080080c0143067414801008ab0030080c014148aac04020030080c0141480100800c0c0146a680148
  | 8, 3, 0 => 0x100800c330080c014148020030080c0145d21c148010030080c120050801480100800c02014be0b41480100800c370080c0141480100800c02030050802580100800c0203005ab81480100800c020300018c1480900402003360020300580100800c0203c0502414800004020ee0080c174147020032bc020300521c14801091020030080c0c80583cc0400c020300f0141489880402003030051a81480100800c020300574c148
  | 8, 3, 1 => 0xabc04020030080c01414809004020030080c18c1480100800c020300f18c1480100800c02030290141481800402003030051a8148010dc1ac030080c0141480100800c0203005000398010080080c014be0c01480100800c0c0146a0c014814cf30100800c020300580100800c02030050b42e89880400c02030050801480100800c0c0146a8101480000402003030052e86a7010e4020030080c0142e800004020030080c18c397
  | 8, 3, 2 => 0x100800c020300f0143981800400c02030050801480100837003030051a81480100800c020300542c148010030080c014300801480000402003008150141470100800cd8030052f81480100800c02030631a814855c0402002030050c0148010086c8030080c01414801091020030081e03005801008ac0030080c014148010e4020030080c014318010080080c90c050c0148020031287a0080c0141480100800c0203032014258
  | 8, 3, 3 => 0x100800c02030052d41480100800c0203005ad01480100800eb30080c01414801023020030080c2101480000402003008630b41470100800e090080c0141480100800c020300918c148000042440800c0c0146a7ac804020030080c01414802003008700300521c14814c04020031280203005800004020180080c0141470100800c02030051a839801008ac4030080c01414809004020ee00c02030058a640402003008050b4148
  | 8, 3, 4 => 0x100800c020300502439801091020b700c020300580100800c020142d5901480100800c020300523814809004020a200c020300580000402002030630c014701091020030080c014e880100800c02030050d41480100800c02214050241480100800d1c008050b4148ad404020030080c0141480100800c02014000b41480100800c0203063434148010910200354002030058010a3020030080c014458010dc00c0203005080148
  | 8, 3, 5 => 0x900402003008050b41480000402002030050c03970100837003008480141480100800c0203c050b414801091020030080c0145d80100800eb60080c0141480000402003030051a82570100800c02030052b01483840800c020300521c148010080080c014000c0148010e100caf0080c0141480000402003008050b4397010a3020030080c0142e80102302003030051a81480124d020030080c01414800004244030080c014207
  | 8, 3, 6 => 0x400c0203005080257010082dc030080c0142580900402002030050c01480100800c020142d46c148010080080c03c050c014868804020030080c0141480f404020030080c0141480100800c020142d1a8148020030090f0300521c1480102300c02030050801480100800c0203032014148020030086c0300521c14814c04020030080c014be80100800c022140c18c1480100800c02032b80141480100800c02032b7014148
  | 8, 3, 7 => 0x100800c026780c01414800004020030080c014ea70100800c02030052e81480100800caf0080c014258
  | 9, 0, 0 => 0x18004020030080c0141480100800c02030050c014898804020030080c0141480100800c02030480141480000800c020300521c1470100800c0243c0c0141480100800c021b00c014148010e1020030080c0141480100800c021c00c0141480100800c02030051741480100800caf0080c0141480000400c0203005080147010082dc030080c0141480100800d500080c0141480000402003030051a814701091020030080c014148
  | 9, 0, 1 => 0x100800c020300f01414800004020030080c0143970100800c020300500014800004020030080c18c1470100800c02030052f81480100800c4a0080c01414800004020030080c0142e73cc04020030080c014148010083b8030080c01414800004020030080c0141470100800cd80080c0141480100800c020300518c14800004020030080c01425701023020030080c014148000042440800c0203005701008370030080c014148
  | 9, 0, 2 => 0x100800c020300508014896004020030080c014148000240100800c02030057010a3020030080c0141480100858c030080c0141480100800c0203125014148000530100800c020300570100800c02030050b4148010e4020030080c0141481a404020030080c0141480100800c022140c0141480000402002030050c01470000402003008050b41470100800c02030050241480100800c02030051a814809004020030080c014148
  | 9, 0, 3 => 0x100800c0203032014148
  | 10, 0, 0 => 0x4020030080c014147
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 54
  | 6 => 64
  | 7 => 74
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
  | 0, 0 => 0xfacfea7fa2d83eb3fa9fe87f05d7f35e6df2fd75fcd79b7f1fc73c9dabfdeff1cf276affedfffffffd402903ffffff5005a4facfea7fa3fc3eb3fa9fe8ff0af85fef973f76be17fbe5cfee5d7e15e6dd2fd75f8579b7e1fc738012bfc48b1ce004aff253
  | 0, 1 => 0x5d7a0166dc08975e8059b7213c73c15abfd6ff1cf056affe5faf85fef973f76be17fbe5cfee5d7f35e6df2fd75fcd79b7f1ffffffff6dfbffffffff500dacdf7a016ffc48b7de805bff253453c15a2dd2fd14f0568b7e1ffffa017ffc48bffe805fff253
  | 0, 2 => 0x5d7f35e6df2fd75fcd79b7f1ffacfea7fa3fc3eb3fa9fe8ff05d7f35e6df2fd75fcd79b7f1fffffffffffffc0000000008085d7f35e6df2fd75e8059b7a1bfffffffffffffffffff500dacc73c15abfd6ff1cf056affe5fc73c9dabfdeff1cf276affedf
  | 0, 3 => 0xffffffd402903ffffff5005a4af85fef973f76be0001e5ca4a584f2066832c1613c819a0f10facfea7fa3fc3eb3fa9500da0af85fef973f76be17fbe48fec5d7f35e6df2fd75e8059b7a1bc73c9dabfdeff1cf056affe5ffacfea7fa3fc3eb3fa9fe8ff0
  | 0, 4 => 0xffffffd402903ffffff5005a4c73c9dabfdeff1cf276affedfc73c9dabfdefc000000000808fffffffffffffffffff500dacfffffffffffffffffffffffffffff35ffff6febe0001e5ca4aaf85fef973f76be17fbe5cfee0005fe8003b740017fa000dac
  | 0, 5 => 0x5d7e15e6dd2fd75f8579b7e1f5d7f35e6df2fc000000000808a280ca1920d028a03286480e0554a1486d00b55528521b401efffffffffffff7de805bffa5bfffffff6dfbffffffff500dac5d7f35e6df2fd75fcd79b7f1ffffffffffffffffffffffffff
  | 0, 6 => 0xfacfea7fa2d83eb3fa9fe87f05d7f35e6df2fd75fcd79b7f1fbac3ea5d22d02eb0fa97481e0fffa017ffc48bffe805fff253facfea7fa3fc3eb3fa9fe8ff00d0534e0532743414d3814f0efffe9dfffdefc000000000808053015805c03c14c05601700f
  | 0, 7 => 0xffff35ffff6ffffe805fffa5b3df377d45e13cf7cddf51712ffffffffffed8bfffffffff7f7fffffffffffffffe805fffa5bdf7fbdefffefc000000000808df7a016ffc48b7de805bff253af85fef973f740000000008085d7f35e6df2fd75fcd79b7f1f
  | 0, 8 => 0xaf85fef973f76be17fbe5cfeeffffffd402903ffffff5005a4ffff35ffff6fc000000000808c20c882ba1ec3083220ae8ed0af85fef973f76be17fbe5cfee97469cad71e765d1a72b5cece5d7e15e6dd2fd75f8579b7e1ffffffffffed8bfffffffff7f7
  | 0, 9 => 0xfffffff6dfbffffffffdb7fbf5d7f35e6df2fd75fcd7100d0cfacfea7fa3fc3eb3fa9fe8ff0a281ea1922d028a07a86481e0ffff35ffff6ffffe805fffa5bfffffffffffffffffffffffffaf85fef973f76be17fbe5cfee584f2066832c1613c819a0f10
  | 0, 10 => 0xc73c9dabfdeff1cf276affedfffffffd402903ffffff5005a4fffe9dfffdefffffa77500c8cffff35ffff6fffffcd7ffff5f0000000000003fffffffff7f75d7f35e6df2fd75fcd79b7f1ffffffffffffffffffffffffffc73c9dabfdeff1ce004affa5b
  | 0, 11 => 0xc73c9da2ddaff1cf276000c8caf85fef973f76be17fbe5cfeec20c882ba1ec3083220ae8ed0aab5eb792ff4aaad7ade4bfe1fffa017ffc48bffe805fff253c73c9dabfdeff1cf276affedffffffffffffffffffffffffff5d7e15e6dd2fc000000000808
  | 0, 12 => 0xaf85fef973f76be17fbe5cfeeffffffffffffffffffffffffffacfea7fa3fc3eb3fa9f48fe0af85fef973f76be17fb400dac38c3625402100e30d89500120af85fef973f76be17fb648dec38c3625402100e30d89500120fffffffffffffffffffffffff
  | 0, 13 => 0xaf85fef972d02be17fbe5c7e65d7f35e6df2fd75fcd79b7f1fffcffefff3ff7ff3ffb500dacaa85ea7923f42aa17a9e48fe0fffa017ffc48bffe805fff253507a01068c08941e8041a3011fffffff6dfbffffffffdb7fbf5d7f35e6df2fd75fcd7100d0c
  | 0, 14 => 0xfffa017ffc48bffe805fff2535d7f35e6df2fd75f8579b7e1f5d7f35e6df2fd75fcd79b7f1fdf7a016ffc48b7de805bff2535d7acb66dc98975eb2d9b72b3ffffffd402903ffffff5005a4fffffffffffffffffffffffffaf80007970402be0001e5c242
  | 0, 15 => 0xfacfea7fa3fc3eb3fa9fe8ff0a280ca1920d028a03286480e0f2facb1facd8bcbeb2c7eb0f1ffcffed402903ff3ffb5005a4af80007970402be0001e5c242ffffffd402903ffffff5005a4fffffffffffffffffffffffffc73c9dabfdeff1cf276affedf
  | 1, 0 => 0x2bfd6fc000000affa5bc73c9dabfdeff1cf276affedfdf7fbdefffeff7dfef7bfffdfc73c9dabfdeff1cf276affedf2085fe9003b748217fa400dacfffe9dfffdefffffa77fffedfc73c9dabfdeff1cf276affedf38c3ea5402900e30fa95001a0
  | 1, 1 => 0xfffffffffffffffffff500dacc73c9dabfcc8b1cf276aff6d79a43a84d22c02690ea13481c0af85fef973f76be17fbe48fecdf7a016ffc48b7de805bff25368b963528e189a2e58d4a31310d0534e0532743414d3814f0effff35ffff6fffffcd7ffff5f
  | 1, 2 => 0xc73c15abfd6fc000000000808a7b0df997cd3e9ec37e65f0efdf7fbdefffeff7de805bffa5bc73c15abfd6ff1cf056affe5fffcffefff3ff4000000000808453c15a2dd2fc000000000808fffffffffffffffe805fffa5b65bc57b2dd3fd96f15ecb7e3f
  | 1, 3 => 0xfaca14ffa04b7eb2853fe825c507a01068c08941e8041a3011af85fef973f76be17fbe5cfeeffffffd402903ffffff5005a4c73c9dabfdeff1cf276000c8cfffffff6dfbffffffffdb7fbfaf8534f973676be0001e5ca4afffffffffffffffffffffffff
  | 1, 4 => 0xefbdfffbfffffbef7ff400dacffffffffffffc000000000808c73c9dabfdeff1cf276affedfc739632bfe58b1ce58caff373ffff35ffff6fffffcd7ffff5ffffa017ffc48bffe805500000fffa017ffc48bffe805fff253ffff35ffff6fffffcd7ffff5f
  | 1, 5 => 0xfaca007fa0483eb2801fe8250ffffffffffffd75e8059b7a1b5d7f35e6df2fd75fcd79b7f1ffffffffffffff1ce004affa5be7bcdfbbfdffe8a03286488e8fffa15fffc4bfffe857fff25f053001005c00814c004017003ffffffffffffce30d89500928
  | 1, 6 => 0xffcffefff3ff7ff3ffbffcffe7dff77f6df3fdf7fddfdb7f3f1843204402000610c81100100ffffffffffffc0000000008085d7f35e6df2fd75fcd79b7f1f0000000920400000000aff253fffffffffffffffe805fffa5bfffffffd73f77ffe805f5ca4a
  | 1, 7 => 0xffffffffffffce30d8950092887049ca971e761c1272a5cecedf7fbdefffeff7dfef7bfffdfffffffd402903ffffff5005a4facfea7d23f43eb3fa9f48fe0ffffffffffffd41e8041a3819fffffffffffffffffffffffffffffffd403b77ffffff500dac
  | 1, 8 => 0x5d7e15e6dd2fd75f8579b7e1f0000002bfd6fc000000affa5befbdfffbffffc000000000808ffffffffffffc0000000008080005fe8003b740017fa000dacffffffd402903ffffff5005a4ffffffffffffd41e8041a3819ffffffffffffebe0001e5ca4a
  | 1, 9 => 0xaf85fef973f768a03286488e8af85fef053b76be17fb400dacfffa017ffc48bffe805fff253ffffffd68e98bffffff5a35b5af85fef973f76be17fbe5cfeec73c9dabfdefc000000000808fffffffffffffffffff500dacc73c9dabfdeff1cf276affedf
  | 1, 10 => 0x5d7f35e6df2fc0000000008080d0534e053274000000000808fffffff6dfbffffe805db7a1bbac3ea5d22d02eb0fa97481e0afb5fff97ff7ebed7ffe5ffef050014805003414005201400ee7bcdfbbfdfff9ef37eeffeff8200880920c020802202480c0
  | 1, 11 => 0xfacfea7fa3fc3eb3fa9fe8ff0e7bcdfbbfdffc000000000808bac7ea7d23f42eb1fa9f48fe0fffffffffffffffffffffffffffffffffffffe8a03286488e8fffe9dfffdeffffe805fffa5b0005fe8003b74000000000808efbdfffbfffffbef7ffefffff
  | 1, 12 => 0x453c15a2dd2fd14e0048b7a1b5d7f35e6df2fd75fcd79b7f1f507a01068c08941e8041a3011fffe9dfffdefffffa77fffedf000000000000175fcd79b7717fffa017ffc48bfffcd7fff757ffffeb7ffffcbffffadfffff3c73c9dabfdefe0802202488c8
  | 1, 13 => 0x7dff77f6df3fce30d89500928fffffffffffffffffffffffffaf85fef973f740000000008080000000000003fffffff5c7e6ffffffffffffe8a03286488e8ffffffffffffe8a03286488e8053015805c03c14c05601700f00000000000000017fa0005a4
  | 1, 14 => 0x3fffffffff7f7bfc7fefd73f74e30d89500928ffcffefff3ff7eb2801fe8a58c73c9dabfdeff1cf276affedffffffffffed8bfffffffff7f7ffcffefff3ff7ff3ffbffcffefffffffffffffffeb2dfffafbaf85fef973f74000000000808
  | 1, 15 => 0xefbc9dfbfdefebe0001e5ca4a38c3205402000e30c815001000000002bfd6fc000000affa5b1042000400000410800100000fffa017ffc48bfffffffff7f700000000000031cf276aff6d7af85fef973f76be17fbe5cfeec73c9dabfdefc000000000808
  | 2, 0 => 0x507a01068c08941e8041a3011fffffffffffffffffffffffff5d7f35e6df2fc0000000008085d7f35e6df2fd41e8041a3819ffffffffffffc000000000808fffb637ffe58bffed8dfff373fffffffffffffffed8dfffb7b0000000000000000000aff253
  | 2, 1 => 0xffffffffffffd75fcd79b7f1ffffb637ffe58bffed8dfff37338c2005400000e3080150000087049ca971e761c0000a5ca4aa7b0df997cd3e9ec37e65f0ef5d7f35e6df2fd75fcd79b7f1fa280ca1920d028a03286480e0af85fef973f76be17fbe5cfee
  | 2, 2 => 0x5d7f35e6df2fd75fcd79b7f1f507a01068c08941e8041a30112080421000100820108400020fffffffffffffffffffffffffc73c9dabfdefc000000000808053015805d27c14c05601780fffffffffffffffffffffffffffacfea7fa3fc3eb3fa9fe8ff0
  | 2, 3 => 0xefbdfffbfffffbee005effa5bffffffd402903fffffffff7f70001620002100000588000120af85fef973f76be17fbe5cfeea280ca1920d028a03286480e0af85fef973f76be17fbe5cfeeffffffffffffc8201084008280000000000003fffffffff7f7
  | 2, 4 => 0x7dff77f6df3fdf7fddfdb7f3f0005fe8003b740017fa000dacfffffffffffff1cf276affedfc73c9dabfdeff1cf276affedfffffffffffffffffffff5cfeec73c9dabfdefd00e0040a3819afb5fff97ff7c000000000808af849cf971e76be0001e5ca4a
  | 2, 5 => 0x28c088000000aff253c73c9dabfdefc000000000808053015805c03c14c05601700fdf7fbdefffeff7dfef7bfffdf0000000000000000000000000053015805c03c14c05601700ffacfea7fa3fc3eb3fa9fe8ff0fffffffffffffeb2801fe8a58
  | 2, 6 => 0xdf7f35efff6ff1ce004affa5baf85fef923f42be17fbe48fe4ffffffffffffc000000000808ffffffffffffc00000000080805301582dc0bc14c0560b701fefbdfffbfffff1ce004affa5bffffffffffffc000000000808facfea7fa3ff7eb3fa9fe8ff8
  | 2, 7 => 0x5d7f35e6df2fc610c811009080005fe8003b740017fa000dacc73c9dabfdeff1cf276affedf5d7f35e6df2fd75fcd79b7f1fffffffffffffd41e8041a3819fffffffd73f740000000008080000000000000000000aff25387049ca971e74000000000808
  | 2, 8 => 0xffffffffffffd4128001a081800000000000000017fa0005a4ffffffffffffe8a0000648848ffffffffffffc0000000008085d7f35e6df2fd75fcd79b7f1ffffffffffffffffffff748dec0000000000002be17fbe5c7e6c73c9dabfdeff1cf276affedf
  | 2, 9 => 0xfffe9dfffdefffffa77fffedffaffeb7faffcbebffadfebff1ffffffffffffc00c0040038090000ca00009000003280000a0fffa437ffc58bffe90dfff2735d7f35e6df2fd41e8041a3819af85fef973f76be17fbe5cfeeaf85fef973f74340001814a0a
  | 2, 10 => 0xffffffd45e93fffffff5175afffffffffffffd75fcd79b7f1f5d7f35e6df2fd75fcd79b7f1ffffe15fffd6fffff857fffe5f5d7f35e6df2fd75fcd79b7f1f7dff77f6df3fc000000000808facfea7fa3fc3eb3fa9fe8ff0ffffffffffffebe17fbe5cfee
  | 2, 11 => 0x5d7f35e6df2fd14e0048b7a1bc73c9dabfdeff1cf276affedfbfc7fefd73f74000000000808053015805c03c14c05601700fffffffffffffc610c81100908c73c9da971e771cf276000c8cfacfea7fa3fc3eb3fa9fe8ff0ffffffd402903ffffffdb77b7
  | 2, 12 => 0x3fffa77fff6d7efbdfffbfffffbef7ffeffffffacfea7fa3fc3eb3fa9fe8ff0a280ca1920d028a03286480e0fffffffffffffeb3fa9fe8ff8ffffffd40e90bffffff5035a500000000000028a17fa6485e40000ca00009000017fa0005a4
  | 2, 13 => 0xffffffd402903ffffff5005a438c3625402100e30d895001205d7f35e6df2fd6128019a0a18c73c9dabfdeff1ce004affa5bfffffff6dfbfc000000000808557a1586dc0bd55e8561b701ffacfea7fa3fc3eb3fa9fe8ff0fffa017ffc48bffe805fff253
  | 2, 14 => 0xaf85fef973f74a20589400928557e15a6dd2fd55f8569b7e1ffacfea7fa3fc3eb3fa9fe8ff038c3625402100e30d89500120af85fef973f76be17fbe5cfee00000000000000014d2000504fffacb7ffcd8bffeb2dfff2f3a2800019204028a0000648040
  | 2, 15 => 0xaf8534f973676be14d3e5cf4e0000002bf16f4000000afca5affffeb7ffffcbffffadfffff30000000000000001272000484af85fef973f76be17fbe5cfee507a01068c08941e8041a3011ffffffd402903fffffff5c7e6a280ca1920d028a0328eff2f3
  | 3, 0 => 0xa280ca1920d028a17fa6485e40000000000003fffffffff7f7ffffffffffffd75e8059b7a1b5d7f35e6df2fc000000000808507a01068c08941e804bff253fffffffd73f77ffffff500dacfacfea5d22d03eb3fa97485e00000000000003fffffffff7f7
  | 3, 1 => 0xa280881920c028a02206480c0507a01068c08941fffe1a35b5f2facb1facd8bcbeb2c7eb0f1ffffffffffffd00e0040a38190000000000003fffcd7fff75787049ca971e761c1272000c8cfffffffffffffffe805fffa5b0000000000000000000000000
  | 3, 2 => 0xaf85fef973f76be17fbe5cfeefffffffffffffcbeb2c7eb8f9fffa017ffc48bffe805fff25300000000000003414d3814706000000000000114f0568b7617fffffffffffffffe805fffa5bfacfea7fa3fc3eb3fa9fe8ff0ffffffffffffc410800100808
  | 3, 3 => 0x5d7f35e6df2fd75fcd79b7f1f5d7f35e6df2fd75fcd79b7f1f053015805c03c14c05601700fffffffffffffffffcd7ffff5f38c3625402100e31ffb5005a40005fe8003b740017fa000dacdf7fbdefffeff7dfef7100d8c453c15a2dd2fd14f056000c0c
  | 3, 4 => 0xdf7fbdefffeff7dfef7bfffdfffcffefff3ff7ff2801ffca5afacfea7fa3fc3eb3fa9fe8ff0a280ca1920d028a03286480e0c73c9dabfdeff1cf276affedffffffffffffffffffffdb7fbfd77e9daffdeff5dfa76bffedf403801028c08900e0040a3011
  | 3, 5 => 0x8b7213053015805c03c14c05601700fffffffffffffe0802202488c8df7f35efff6ff7dfcd7bfff5fffcffefff3ff7ff3ffbffcffeaf85fef973f768a03286488e8facfea7fa3fc3eb3fa9fe8ff05d7f35e45327575fcd7100d0c
  | 3, 6 => 0xffff35ffff6ffeb2801fe8a58ffffffffffffca20589400928ffffffffffffffffa77fffedfd77e9daffdefd41e8041a3819c73c15abfd6ff1ce004affa5bffcffefff3ff7ff3ffbffcffefacfea7fa3fc3eb3fa9fe8ff0af85fef973f76be17fbe5cfee
  | 3, 7 => 0xc73c15abfd6ff1cf056affe5fc73c9dabfdeff1cf276affedffffffffffffffffffff5a3dbd5d7f35e6de08975fcd79b77170000000000003ffffffdb77b70000000000000000000000000ffffffffffffc0000000a3819ffffffffffffc000000248848
  | 3, 8 => 0x5d7f35e6df2fd75fcd79b7f1f053015805003414c05601400ea280ca1920d028a03286480e038c3625402100e30d8950012000000000000000000000000000000000000000000000a5c242507a01068c08941e8041a3011facfea7fa3fc3eb3fa9fe8ff0
  | 3, 9 => 0x5d7f35e6df2fd75fcd79b7f1f507a01068c08941e8041a3011fffa017ffc48bffe805fff253507a01068c08941e8041a3011fffa017ffc48bffe805fff253ffffffffffffeeb0fa97489e8a280ca1920d028a03286480e0bfc7fed402902ff1ffb5005a4
  | 3, 10 => 0xaf85fef973f76be17fb400dac0000000000000000000000000000014800003400005200000c5d7f35e6df2fd75fcd79b7f1f3df377d45e13cf7cddf51712f38c3625402100e30d89fff3735d7f35e6df2fc340001814a0a0005bc8003a740016f2000d8c
  | 3, 11 => 0xaf85fef973f74000000000808fffa017ffc48bffe805fff253d77e9daffdefc0000000008080000002bfd6fc000000affa5bdf7e9deffdeff7dfa77bffedf38c3625402100e30d895001205d7f77e6df3fd75fddf9b7f3f0000000000003ff3ffbffc7f6
  | 3, 12 => 0xfffffff6dfbffffffffdb7fbf5d7f35e6df2fc000000000808fffffffffffffffffff500dac5d7f35e6df2fd75fcd79b7f1f0000000001274000000000808ffff35ffff6fffffcd7500d0cfffe9dfffdeffeb2801fe8a580005fe8003b74000000000808
  | 3, 13 => 0xffffffffffffc14c00401780b0000000000000000000aff2535d7e15e6dd2fd75e8059b7a1bfffffffffffffffffff500dacaf85fef973f761c0000a5ca4ac73c9dabfdeff1cf276affedf5d7a0166dc08975e8059b721378fb63568e189e3ed8d5a3131
  | 3, 14 => 0xaf85fef973f74000000000808fffffffffffffffffffffffff003001000c00800c004003001fffffffffffffffffffdb7fbf5d7f35e6df2fc000000000808fffffffffffffffffff500dacffffffffffffc000000000808fffffffffffffffe805fffa5b
  | 3, 15 => 0x16200021000017fa0005a4000000000000014d7fe0175a7ffffffffffffffffffff5cfee0000000000003bef7ffeff7f7af85fef973f76aa0001e48a480005fe8003b740017fa000dacffffffffffffde3ed8d5a3939facfea7d23f43eb3fa9f48fe0
  | 4, 0 => 0xffffffffffffc000588000928facfea7fa3fc3eb3fa9fe8ff0faffeb7faffcbebffadfebff1504a0006800814128001a0010ffffffd402903ffffff5005a4ffffffffffffc00000000080800000000000021c1272a5c6c6c73c9dabfdeff082000ae8a58
  | 4, 1 => 0xfffffffffffffffffff500daca280ca1920d028a03286480e0ffffffffffffce308015008085d7f35e6df2fd75fcd79b7f1fffffffffffffffffffffe8ffcc73c9dabfdeff1cf276affedfbfc7fefd73f76ff1ffbf5cfee2881625002100a20589400120
  | 4, 2 => 0xfffffffffffffffe805fffa5bffffffffffffc000000000808ffffffd45e90bffffff5175a7053015805c00814c056017007d77a012ffc48b5de804bff253a280ca1920d028a03286480e00000000000000e31ffb5005a4afb5fff97ff7ebed7ffe5ffef
  | 4, 3 => 0xc73c15abfd6ff1cf056affe5ffacfea7fa3fc3eb3fa9fe8ff0da4fa86fa3ec3693ea1be8fd000000000000000017fa0005a438c3625402100e30d89500120fffffffd73f77fffffff5cfee38c3625402100e30d89500120facfea7fa3fc3eb2801fe8a50
  | 4, 4 => 0xd0534e053274340001814a0a0000000000000000000000000fffffffffffffffffffffffffc73c9dabfdeff1cf276affedfaf85fef973f76be17fbe5cfee5d4f34e6d32f5753cd39b4f1efffffffffffffeb3fa9fe8ff8fffa017ffc48bffe805fff253
  | 4, 5 => 0xffffffffffffffffffffe8ffcc73c9dabfdeff1cf276affedfffcffefff3ff7ff3ffbffcffedf7e9deffdefd75e8059b7a1b507a01068c08941e8041a3011facfea7fa3fc3eb3fa9fe8ff0ffffffd402903ffffff5005a4facfea7d22d03eb3fa9f487e0
  | 4, 6 => 0xc73c9dabfdeff1cf276affedf0000000000000000000000000053015805c03c14c05601700f453c15a2dd2fd14f0568b7e1fffcffefff3ff7ff3ffbffcffe000000000000141fffe1a35b5ffffffffffffebe17fbe5cfeeffffffffffffc000000000808
  | 4, 7 => 0xfacfea7fa3fc3eb3fa9fe8ff0c73c9dabfdefe1c0000a5ca4aefbdfffbfffffbef7ffefffffffffffffffffc0003280008a8efbdfffbfffffbef7ffefffffaf85fef973f76be17fbe5cfee00000000000037dfef7bff7d7fffa017ffc48bfffa77fff6d7
  | 4, 8 => 0xd0534e0532743414d3000d0c0000000000003fffffffff7f7fffffffffffffffffffffffffaf85fef973f76be17fbe5cfeec73c9dabfdeff1cf276affedf053015805c03c14c05601700ffacfea7faffcbeb3fa9febff138c3625402100e30d89500120
  | 4, 9 => 0xfffffffffffff1cf276affedfc73c9dabfdeff1cf276affedffffffffffffffffffadfffffbc73cdfabfdfff1cf37eaffeffaf85fef973f76be17fbe5cfeeaf85fef973f76be17fbe5cfee0000002bfd6fc000000affa5baf85fef973f76be17fbe5cfee
  | 4, 10 => 0x8f05bce973e763c16f3a5cfceaf85fef973f76aa17a9e48fe8c73c9dabfdefd14f0568b7e1ffffe9dfffdefffffa77fffedf8204882921e42081220a48ec0fffe897ffdecbfffa25fffed3c73c9dabfdefd14e0048b7a1bfffffffffffffffffffffffff
  | 4, 11 => 0x28c0880000000a30110000000000000e30d89500120ffffffffffffffffffffffffffffffffffffffffffffffffff00049c8001a74001272000c8cfffffffffffffffffffffffff5d7f35e6832c175fcd79a0f14fffffffd73f77fffffff5cfee
  | 4, 12 => 0xc73c9da2ddaff1cf2768b7e9fffffffffffffc14c05601780fffffffffa2d83fffffffe87f4ffffffd68e98bffffff5a35b5af85fef053b76be17fbc14faeffffffffa3fc3fffffffe8ff400000000000000000000000005d7f35e45327575fcd7914f0e
  | 4, 13 => 0xc73c892bfdecb1cf224affed3ffff35ffff6fffffcd7ffff5ffffffffffffffffffffffffff0000000920400000000248040fffffffffffff7dfef7bfffdfcf3dbdebffeff3cf6f7afffdfc70c9cabf1ef71c3272afcedeffffffffffffc3414d3814f0e
  | 4, 14 => 0xaf85fef973f761c1272a5ceceffffffffffffffffffffffffffffffffff3ff7ffffffffcffefffffffffffffffffffffffffaf85fef973f743414d3814f0efacfea7fa3fc3083220ae8ed0c73c9dabfdeff083220ae8ed8000000000000141e8041a3011
  | 4, 15 => 0xfffffffffffffffffffffffff00000000000028a03286480e00005fe8003b740017fa000dacfffffffffffffffffffffffff0000000001274000000000808ffffffffa3fc3fffffffe8ff4fffffffffffffbef7ffefffffaf85ea7973f42be17a9e5cfe2
  | 5, 0 => 0xfffffffffffffffffffffffffffff35ffff6fffffcd7ffff5ffffffffffffffffffffffffff0005ea0003b400017a8000da0af849cf971e76be1273e5cecec73c9da971e771cf276a5cecefacfea7fa3fc1613c819a0f10fffffffffffffffffffffffff
  | 5, 1 => 0xfffffff683bc3ffffffda0fb4ffffffd402903ffffff5005a4face887fa1ec3eb3a21fe8ed000053480032740014d2000d0cfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5d7f2166df2c975fc859b7f13
  | 5, 2 => 0xfffffffd72d03fffffff5c7e6facfea7683bc3eb3fa9da0fb0ffffffffffffffffffffffffffffffffffffcbfffffffffff7050414a051274141052814e0efffffffd23f43fffffff48fe4000000005c03c00000001700bfffffffffffffffffffffffff
  | 5, 3 => 0x14c056017007ffffffffffffd14f0568b7e1fffffffffffffd613c819a0f18fffffffffffffffffffffffffffffeb7ffffcbffffadfffff3ea8dea7ba3fc3aa37a9ee8ff0ffffffdd22d03ffffff7485e45d7f35e6df2fc3414d3814f0e
  | 5, 4 => 0x400c0022812c10030008a0e10fffffffffffffff3ffbffcffec73c9dabfdefe1c1272a5ceceffffbdffffefffffef7ffffdfffff217fff6cbfffc85ffff53facfea7fa3fc2aa17a9e48fe00805206003240201481800f00fffffffffffff083220ae8ed8
  | 5, 5 => 0xfffffffd73f77fffffff5cfeeffffffffffffe1c1272a5ceceffffffffffffeaa17a9e48fe8ffffeb7ffffcbffffadfffff3fffffff6de98bffffffdb77b7fffffffffffffffffffffffffef8dfefbf3ff7be37fbefcffe5d7f35e6df2fd14f0568b7e1f
  | 5, 6 => 0x5d7f35e6df2fd613c819a0f18facf207fa36c3eb3c81fe8f50fffffffffffffffffffffffffc73c9daba1ec31cf276ae8ed4efbc9dfbfdeffbef277effedffffffff453b77ffffffd14faeffcfea7ff3fc3ff3fa9ffcff2fffffffffffffffffffffffff
  | 5, 7 => 0x4d3d35e2df2fd34f4d78b7f1f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00fc00180003c03f000600000c6f31e64b0ec31bcc6000000c31c8d81b4edf0c723606dedfffffff8000003fffffe000000f00fc07f83fc3c03f01fe0ff00f803e7873f303e00f9e1cfee0c6c01e6480cc31b007992000c3100001b40030c400006d000
  | 0, 1 => 0xc60006648000318001992000c31c0181b40cf0c700606d0000f803e7873f303e00f800c0000c6f31e64b0ec31bcc7992f1fffffff80000cffffffe000000cf700067fc0033dc0019ff000000c0180000cc003006000e1ffff0007ffc003ffc001fff000
  | 0, 2 => 0xf01e6030cc003c07980f1f0000007e03f00000001f80fe00c6030664b0203180c1992f0effffffffffffc0000000000000c6030664b020318001992000ffffff81b40cffffffe000000c31c0181b40cf0c700606de1fc31c8d81b4edf0c723606d000
  | 0, 3 => 0xfff03e0000003ffc0f80000000f803e7873f303e0001e1c000039f0e66370d00e7c3998df10f00fc07f83fc3c03f000000000f803e7873f303e00f9e00fe00c6f31e64b0ec318001992000c31c8d81b4edf0c700606de1ff00fc00180ec3c03f00060ed0
  | 0, 4 => 0xf31fcd8000003cc7f36000000c00c818180ecf003206060edfc31c8d81b4edc000000000000ffffffffffffffffffe000000fff03e7ffff33ffc0f9ffffee0fef31fe7b0ec3e0001e1c0000f803e7873f303e00f9e1c000000fff8003ffc003ffe000fff
  | 0, 5 => 0xc6c01e6480cc31b007992e1f0c6f31e64b0ec000000000000f390ce19b4f13ce433866d0e0ff8ffe07f00f3fe3ff81fc01efffffffffffff3dc0019ff000ffffffe64b0effffffe0000000c6f3180000cc31bcc6000e1fffffffffffffffffffe06d000
  | 0, 6 => 0xf00fc07f80003c03f01fe00000c6f31e64b0ec31bcc7992000fff3fe7ffff33ffcff9fff1e00fe0007e780003f8001f9e000000f007e03fc0003c01f80ff00c003060430203000c1810f0efffc8dfffcedc0000000000000ff03f807c03c3fc0fe01f00f
  | 0, 7 => 0xffff31ffff0efffc001fff00033134dfe3711ccc4d37f8d12fffffff81b4003fffffe06d000fff03e7ffff33ffc001fff000cf7fbde7ffefc000000000000cc600067c80033180019f20000f803e7873f300000000000000c6f3180000cc31bcc6000000
  | 0, 8 => 0x7803f00000001e00feef00fc18000003c03f06000000ffff31ffff0ec000000000000ccecb201c8ee333b2c8072ed00f803e7870e103e00f9e1c00033634c0638e10cd8d3018eece0c60006648000318001992e0efff03e01b4003ffc0f806d000
  | 0, 9 => 0xffffff80000cffffffe000e1f0c6f31e64b0ec31bcc6000000f00fc07f83fc3c03f01fe0000f393fe19b7f33ce4ff866d1e0fff0307fff023ffc001fff0000fef3ffe7bffc3fbcfff9efff0c00307843f203000c1e10fee000f0066030c0003c01980f10
  | 0, 10 => 0x3000c0030e100c003000cecefc6ff18000003f1bfc6000000fffc8dfffcedffff236000000ffff31ffff0effffcc7fff0000000000000003ffffffffffff0c6f31e6480cc31bcc7992000f00fc1ff83fcfc03f07fe0fffc31c8d81b4edf0c400006d000
  | 0, 11 => 0xc31c8d80000cf0c723600000003000c7833f100c0031e0cfeec00c800180ec3003200060ed0007001f80ff0c01c007e03fe1f000007f80003c00001fe0000030c0d8030edc0c303600cedff00fc18180ecfc03f06060edf0c6c01e6480cc000000000000
  | 0, 12 => 0xf803e0030e103e00f800c000ffffff81b40cffffffe06d000f00fc07f83fc3c03f01e00fe00f803e7873f303e00f80000003ce3727e4b120f38dc9f921200f803e7873f303e00f860c0e03ce3727e4b120f38dc9f92fffffffff81b4edffffffe06dedf
  | 0, 13 => 0xf803e78700003e00f9e1c0000c6f31e64b02031bcc7992000ff8ffe7ff3ff3fe3ff80000000000007803f00000001e00fe0fc60007fc8003f18001ff2000f07fc1878c0cfc1ff061e3011ffffffe64b0efffffff992f1f0c6f3180000cc31bcc6000000
  | 0, 14 => 0xf310007fb4003cc4001fed0000c6f31e64b0ec31b007992e1f0c6030664b0203180c19920000f600066780003d800199e0000c60ce6648f103183399920e00fe03e00000003f80f8000000fff03e7ffff33ffc0f9fff0000f800078700003e0001e1c000
  | 0, 15 => 0xf000007f83f03c00001fe0fe0f390ce19b4f13ce433866dfff03ef0f9e38fdc0fbc3e78e0f1ff8ffe0000003fe3ff80000000f8fc1f8700cc3e3f07e1c0110fef3f80000003fbcfe000000fff03e7fff023ffc0f9fff000c3100c01b4e130c403006d000
  | 1, 0 => 0x7fffffc000001ffffffc31c8d81b4e130c723606d000cf7fbde7ffeff3dfef79fffdfc3100c01b4e130c403006dece308fff9803ffcc23ffe600ffffffc8dfffcedffff237fff000c31c8d81b40cf0c723606d0003ce3fe7e4bf30f38ff9f921e0
  | 1, 1 => 0xffffff81b4edffffffe000000c31c8d81b40030c723606d000cf73bc67ffe333dcef19ff1c00f803e7873f303e00f9e00000c3100067b40030c40019ed000cc9cb3f9c71ef3272cfe71131fc10f061c7023f043c1871f0efff0307fff023ffc0c1ffff0e
  | 1, 2 => 0xc31c0181b40cc000000000000fc60f199c8f2ff183c66720efcf7fbde7ffeff3dc0019ff000c3100001b40030c400006de0eff8ffe7ff3ff0000000000000000c0180000cc000000000000fffffffffffffffc001fff000308c4398001ccc2310e600e3f
  | 1, 3 => 0xf0003fff8003fc000fffe000ff07fc1878c0cfc1ff061e3fff0f803e78730203e00f9e1c000ffffff8000003ffc0f8000000c31c8d81b4edf0c7236000000ffffff80000cffffffe0000000f803078730203e0001e1c0000fe03e7e7bf303f80f9f9efee
  | 1, 4 => 0xcf9cbff9f7fff3e72fe000000fc6ff1ffcbfec000000000000c31c8d81b40cf0c723606de1fc3137201b71230c4dc806d120ffff31ffff0effffcc7ffff1ffff0007ffc003ffc000000000fff0007ffc003ffc00006d000fff0307fff023ffc0c1fff000
  | 1, 5 => 0xf000007f80003c00001fe0000ffffffffffffc3180019920000c6f31e6480cc31bcc7992e1ffffffffffffff0c400006d000f39ccf99b4fdfce433866d0e0fff03ffffc03fffc0fffff00f0ff000007c0003fc00001f000ffffffffffffcc00d01f80120
  | 1, 6 => 0xff8ffe7ff3ff3fe3ff9ffcffe3cef73fe4b1ecf3bdcff92f3f0c6330664b020318cc1992100f31fcdffb7fdc0000000000000c0f31e6430ec303cc7990f1f00000019b4f10000001fffffffffffffffffffffff07fff011fffffff873f33ffc001e1c000
  | 1, 7 => 0xffffffffffffcf38dc9f9212003000c0030e100c003000cecec31f8de7b7edf0c7e379edfdfffffff8034013fffffe00d000f00fc07803f03c03f01e00fe0fffffffffffffc1ff061e30110c6f31fe4bfec31bcc7f92fffffffff8003ffffffffe000000
  | 1, 8 => 0xc01e6000cc003007980e1f0000007fcbfec000001ff2fffcf9cbff9f7ffc0000000000000fef3ffe7bffc000000000000000fff8003ffc003ffe000000ffffff8000003fffffe000ffffffffffffffffc1c0001e3000ffffffffffffc3e0001e1c000
  | 1, 9 => 0xf803e7873f300e003860c0e00f803e60430203e00f8000000fff00001b4003ffc00006d000ffffff81840cffffffe0610110f803e0030e103e00f800cece030c0d8030edc000000000000ffffffffffffffffffff92120000c018000ecc003006000edf
  | 1, 10 => 0xf01e6030cc0000000000000c00306043020000000000000ffffffe64b0efffc001992000f003c07f83f03c00f01fe01e00ff03ff87ff3c3fc0ffe1ffef0f803e00700303e00f801c00ef39ccf99b4fdfce733e66deffc3108c01b4e130c423006d0c0
  | 1, 11 => 0xf00fc1ff83fcfc03f07fe0ff1f39ccf99b4fdc0000000000003003407e03f00c00d01f80fe0fc6ff1ffcbfeff1bfc7ff2ffffffffffffffffc003006600e0fffc8dfffcedfffc001fff000000fff8003ffc000000000000cf9cbff9f7fff3e72ffe7dfff
  | 1, 12 => 0xc0180000cc000000000000fc7ff1e7cf0eff1ffc79f3f1f006f0186080cc01bc06182011fffc8dfffcedffff237fffedf000000000000031bcc7992f1ffff0007ffc003fffcc7ffff1fffffc07ffffc3ffff01fffff0c31c8d81b4edf0c423006d0c0
  | 1, 13 => 0x3cef73fe4b1ecf38dc9f92120f31fcdffb7fdfcc7f37fedfff0f803e0030e100000000000000000000000003ffffffe1cfeeffffffffffffc0e003860c0e0fffffffffffffce433866d0e00fffff807c0fc3ffffe01f01f0000000000000003ffe000fff
  | 1, 14 => 0x3f1bfc7ff2fff3fe37e7e7bf30f38dc9f92120ff803e7ff3f33c00001fe0000c31c8d8180ecf0c7236060edffffffffffc003fffffffff0000f8f3e7e73ff03e3cf9f9cffefffffffffffffffc339fff0e0ff90fe79f7f30000000000000
  | 1, 15 => 0xcf9c8df9f4edc3e0001e1c0003ce3307e4b020f38cc1f921000000007e7bffc000001f9efff3063400608000c18d00182000fff0007ffc003ffc0f9ffffee00000000000030c723606dedf0f803e78730203e00f9e1cf0ec3100c01b4e10000000000000
  | 2, 0 => 0xfcfff387cc0eff3ffce1f3011ffffffffffffffffffffff0000fff3fe67f0fc000000000000fc7ff1e7cf0efc1ff061e30110fe03e7e7bf30000000000000fff0327fff123ffc0c9fff120fffffffffffffffcdc9fff1200000000000000000001ffffff
  | 2, 1 => 0xffffffffffffc31bcc7992f1ffff3727fff123ffcdc9fff1203ce0007e48000f38001f9200003000c0030e100c000000c000fff0ff99fcf3fffc3fe67f0ef0c6f31fe4b1ec31bcc7f92f3ff3900e19b4f13ce403866d0e00f803e6073e303e00f981cfce
  | 2, 2 => 0xc6f30664b0e031bcc1992f1ef3ffcf87bc0dfcfff3e1ef0113080421800100c20108600020ffffffffffffffffffe06dedfc00c818180ecc0000000000000ff03f807fffc3fc0fe01fffffffffffffcedffffffffff000c00f807f83fc3003e01fe0ff0
  | 2, 3 => 0xcf9cbff9f7fff3e4001e7d000ffffff8000003fffffe06dedf0003720003120000dc8000120ff90fe79f7f33fe43f9e7dfee03800e1830f100e003860c0e00f800c7873f103e0031e1cfeeffffffffffffcc2010860002000000000000003fbcfff9efff
  | 2, 4 => 0xcef33fe4b1ec33bccff92f3f000fcd8003fdc003f36000ffffffffffffffff0c723606dedfc31c8c01b4ed30c723006dedefffffffffffffffffffe1c000c31c8d81b4edf0072060610110ff03ff87ff3c0000000000000f800c7870e103e0001e1c000
  | 2, 5 => 0x78c0cc000001ffffffcffcbf81fcefc0000000000000ff03e007c0303fc0f801f00e0f6f3de67befc3dbcf799efdff010c00184003c043000610000ff03ffe7f13c3fc0fff9f12ff00c807f83fc3c03201fe0ff0fffffffffffffc00001fe0000
  | 2, 6 => 0xcf7f31e7ff0ef0c400006d0000f803e7803f003e00f9e00fe0ffffffffffffc0e403800d000f00fc1ff83fcc0000000000000ff03f87fc0fc3fc0fe1ff01fcf903e79f7f330c400006d000ffffff81b4edc000000000000f00fc07f83fffc03f01fe0fff
  | 2, 7 => 0xc6f31e64b0ec318cc1992100000f3f8003ffc003cfe000fffc31c8181b4ecf0c720606dedf0c6f31e64b02031bcc7992f0effffffffffffc01bc06182011fffffff873f30000000000000000000000000000000006dedf03000c0030e10000000000000
  | 2, 8 => 0xfffffffffffffc03f001e0010000fc180000cc003ffe000ffffffffffffffffce400066d000fff03e7ffff300000000000000c6ff1e64b0ec31bfc7992f1fffffffffffffffffffe66d0e000000000000003e00f9e1cfeec31c8d81b4edf0c403006dece
  | 2, 9 => 0xfff00c7ffce13ffc031fffecef01fc1ff87fcfc07f07fe1ff1ffffffffffffc01c0060030010000ce0000f100003380000e0fff0427ffc103ffc109fff0200c6f31e64b0ec01bc061820110f903e7877f303e40f9e1dfee0f803e7873f30300001810000
  | 2, 10 => 0xffffff807c03ffffffe01f00fffffffffffffc31bcc79920000c6f31e64b0ec31bcc6000e1ffffc01fffc0cffff007fffe1f0c6f31e64b0ec003c07980f1f3cef73fe4b1ec000000000000f00fc07f83f03c03f01fe0fe0ffffffffffffc3e00f9e1cfee
  | 2, 11 => 0xc6f31e64b0ec000000000000c31fcd81b4edf0c7f3606dedf3fe37e7e7bf300000000000000fe03f807803c3f80fe01e00fffffffffffffc318cc1992100c31c8d8030e130c7236000000f00fc07e03fc3c03f01f80ff0ffffff8000003ffffff992f1f
  | 2, 12 => 0x3fff237fffedfcf903e79f7f333e40f9e7dfeef39fce7fb7fd3ce7f39fedff0f000c01980f03c003006600e0fffffffffffffc03f01fe0ff0ffffff800c00ffffffe0030010000000000003ce7ffe66dfff0000ce0000f10003ffe000fff
  | 2, 13 => 0xffffff8184003fffffe0610003ff37e7e7f130ffcdf9f9f1200c6f31e64b0ec000001980000c3100c01b4e130c400006d000ffffffe64b0ec000000000000ffffff87fc0fffffffe1ff01ff00fc07f83fc3c03f00060ed0fff0327ffc023ffc0c9fff000
  | 2, 14 => 0xf803e7873f303200c9e10120006f0186080cc01bc06182e1ffceff27fcbfe3f3bfc9ff2ff03003407e03100c00d01f801200f003c7873f303c00f1e1cfee0000000000000003cc6000f1ffff0ce7ffcf13ffc339fff0e0f3900019b4003ce400066d000
  | 2, 15 => 0xf803078730203e00c1e1cf0e0000007ff3ff0000001ffcffefff0007ffff03ffc001ffffe00000000000000003236000edf0f803e7833f103e00f9e0cfeef01fc187840cfc07f061e1011ffffff8000003ffffffe1cfeef390ce19b4f13ce4339ffffff
  | 3, 0 => 0xf390ce19b4f13ce7ffe66dfff0000000000003cc7f37fedfff0fe03e7e7bf30318001992000fc7ff1e7cf0ec000000000000f07fc1878c0cfc1ff07fffffffffffff873f33fffffe000000f00fc01980f03c03f006600e00000000000003fffffe06dedf
  | 3, 1 => 0xf3908c19b4e13ce423066d0c0f07fc1878c0cfc1fffe1e3ffff3ffcf9fbcfdfcfff3e7ef0f1fffffffffffff0072060610110000000000003fffcc7ffff1f03000c0030e100c0030000000fc6ff1ffcbfeff18001ff2000000fc180000cc003f06000011
  | 3, 2 => 0xf803e7873f303e00f800cecefffffffffffffcfff3e7ef0f1fff0c07ffc003ffc301fff00000000000000003000c1810f0e0000000000000003006000e1f0fef3ffe7bffc3f8001f9e000f00fc07f83fc0003c01f80ff0ffffffffffffcc18d00182000
  | 3, 3 => 0xc6c31e64b0ec31b0c7992f1f0fff3fe67f0fc3ffcff99ff1f0c6031804802c3180c601200fffffffffffffffffcc7ffff1f3ce3727e4b120f3bffff92fff000fff8000edc003ffe000edfcf7fbde7ffeff3dfef6000000000c0180000cc003006000000
  | 3, 4 => 0xcc6fb1e7cbeef31bec79f2fdfff8ffe7ff3ff3fe0001ffc000f00fc07fcbfe3c03f01ff2ff0f310cc19b4f13cc433066d0e0c30c8d81b0edf0c323606cedffffffffffffffffffff992f1ff37fcd87bcedfcdff361efedfc01c8181840cf007206061011
  | 3, 5 => 0x1992f1f0ff03f803401c3fc0fe00d00ffffffffffffff0c423006d0c0cf7f31e7ff0ef3dfcc79fff1ff00fc07f83fc3c03f01fe0ffeff90fe79f7f33ce433866d0e0f00fc06783ec3c03f019e0fd00c6f31e04302031bcc6000000
  | 3, 6 => 0xfc6f31ffcb0efc00001fe0000ffffffffffffc3200c9e10120ffffffffffffffff237fffedff37fcd87bcedfc1ff061e3011c31c0181b40cf0c400006d000f30fcc7fb3fd3cc3f31fecffef00f007f83fc3c03c01fe0ff00f80307873f203e00c1e1cfee
  | 3, 7 => 0x30c0180300cc0c300600ce1fc31c0d81b4edf0c703606dedfffffffffffffffffffe1e30110c6f31e64800031bcc79920000000000000003ffffff992f1ff01fc181840cfc07f06061011ffffffffffffc0000001e3011ffffffffffffc00000066d0e0
  | 3, 8 => 0xc6f01e64b0cc31bc07992f1f0ff03f80700303fc0fe01c00efff0fe19fcf33ffc3f867f0e03ceff3fe4b1ecf3bfcff9213103900e00340100e403800d0000000000000000000001e1cfeef06fc187880cfc1bf061e2011f00fc07f83fc3c00001fe0fe0
  | 3, 9 => 0xc6f31e64b0ec3180c1992f0ef07fc181840cfc1ff06061011ffffc1fffc0cfffff07fff011f07000078c003c1c0001e3000fff00e7ffc013ffc039fff000fffffffffffffffcff9fff1e0f390ce7ffff33ce4339fff1e03fe37e0000000ff8df8000000
  | 3, 10 => 0xf803e0030e103e00f80000000ff03e007c0303fc0f801f00000003f800003c0000fe00000f0c6f31e0430ec31bcc7810f1f3ff37ffe7f13cffcdfff9f12f3ce3727e4b120f38dc9ffffff0c6f31e64b0ec300001810000000fbd8003efc003ef6000fdf
  | 3, 11 => 0xc00307843f20000000000000fff0007ffc003ffc001fffffff37fcd87bcedc0000000000000000007fb7fdc000001fedfffcf7c8de7fcedf3df2379ffedf3c63707e4b120f18dc1f921200c6f73e64b1ec31bdcf992f3f0000000000003fe3ff9ffcffe
  | 3, 12 => 0xffffffe64b0efffffff9920000c6f3180000cc000000000000fc6ff1ffcbfeff1bfc60000000c6f31e6030cc31bcc7980f1f0000007e4bffc000001f92fffffff31ffff0effffcc6000000f31c8dffb4edfc00001fe000000003e0003f30000000000000
  | 3, 13 => 0xffffffffffffc3fc00001f0000000007e4b120000001ffffff0c6c01e6480cc318001992000f31fcdffb7fdfcc7f360000000f803e7873f300c000000c000c31c8d81b4edf003206060edffc7fc1e7cc0cff1ff079f3011fcfff3ffcf1eff3ffcfff3131
  | 3, 14 => 0x3000c7833f10000000000000fffffffffff33fffffffff000007001800c00c01c006003001fffffffffffffffffff9920000c6030664b020000000000000fff03e7ffff33ffc0f8000000ffffffffffffc3380c8012000ffffff81b4edfffc00006d000
  | 3, 15 => 0x3720003120003ffe000fff00000000000003ffffe01fffffffffffffffffffffffe1cfee00000000000033e72ffe7dfff0f803e7873f30000001e00000000ff18003fec003fc6000fffffffffffffffff3ffcfff3131f00fc00000e03c03f00000ec0
  | 4, 0 => 0xffffffffffffc000dc8000120f00fc07f80ec3c03f01fe0ed0f07fc1ff8ffcfc1ff07fe3ff1f00fc007800c3c03f001e0010ffffff80000cffffffe000011ffffffffffffc003f0600001100000000000000c003000cecec31c8d81b4edf000000060000
  | 4, 1 => 0xfef3ffe7bffc3fbcfe000000f390ce01b4e13ce433806d0c0ffffffffffffcf38001f920000cef33e64b0ec33bccf992f1fffffffffffffffffffffe0ff0c39c8f81b4edf0e723e06dedf3fe37e7e7bf30ff8df9f9efee0c803278431203200c9e10120
  | 4, 2 => 0xf31fcdffb7fdfcc4001fed000ffffffffffffc000001f92120ffffff807c003fffffe01f0000ff03f807c0003fc0fe01f000f3700007bc003cdc0001ef000f39fcf99b4fdfce7f3e66d0f10000000000000f3bffff92fff0ff03e787ff303fc0f9e1ffee
  | 4, 3 => 0xc00c0181800cf003006060e1ff00fc07f830c3c03f01fe0f10c00f806783ec3003e019e0fd000000000000000000f8000fee3ce0327e4b120f380c9f92120fffffff873f33ffffffe1c0000ce3327e4b120338cc9f92120f00fc07f83fc3c00001fe0000
  | 4, 4 => 0xc003060430203000018100000000000000000000000000fffffffffffff0effffffffff000f31ccd81b4edfcc733606dedf0f803e7843f203e00f9e10fee0c0f3066430e0303cc1990f1efffffffffffffc03f01fe0000fff0007fff123ffc001fff120
  | 4, 5 => 0xffffffffffffffffffffe0000c31c8d81b4e130c723606deceff803e7ff3f33fe00f9ffcfeecf7c8de7fcedc318001992000f07fc1ffcf1efc1ff07ff3131f00fc07983fc3c03f01e60ff0ffffff8048023fffffe012000f00fc07800003c03f01e00000
  | 4, 6 => 0xc31c8d8030edf0c723600cedf0ce03200480203380c8012000fff0ff81fc03fffc3fe07f00f0ffc3f807c0fc3ff0fe01fe1ffc0ff07fc3fe3f03fc1ff0ffe0000000000003c1fffe1e3fffffffffffffffc3e00f9e1c000fffffffffffffc04300061000
  | 4, 7 => 0xf01fc07f87fc3c07f01fe1ff0c31c8d81b4edc0c000000c000c31c8df9b7fdf0c7237e6dfffffffffffffffc0003380000e00f8c3ff873ffc3e30ffe1cfff0f803e7e7bf303e00f9f9efee00000000000033dfef79fffdffff0007ffc003fff237fffedf
  | 4, 8 => 0xc003060430203000c00000000000000000003ffc0f9ffffeefffffffffffffffc0f9ffffee0f803e7873f303000c1e10feecffcbf81fceff3ff2fe07fedf03100d803401c0c403600d00ff00fc07f8ffcfc03f01fe3ff1fcf3f27fcf123f3cfc9ff3120
  | 4, 9 => 0xfffffffffffff0c723606d000c31c8d81b4edc0c303600cedffffffffffffffffff01fffff0c31ccf81b4fdf0c733e06deff0f803e7873f300c0031e0cfee0fe03e787bf303f80f9e1efee0000007ffff30000001ffffee0f803e7870e103e00f9e1cece
  | 4, 10 => 0xf003c6073e303c00f181cfce0f803e7873f30000001e00fe0c31c8d81b4edc003006000e1ff31c8dffb4edfcc7237fededf0000000000e00000000000ec0fffc807ffcec3fff201fffed0c31c8d81b4edc000000000000ffffff81b4edffffffe06d000
  | 4, 11 => 0x78c0cc0000001e30110000000000000f38dc9f92120fffff1fffffefffffc7ffffffffffffe7ffeffffffff9fffdf000c8d8000edc003236000edfffeffffffbfffffbfffffefff0c6f31e6030c031bcc7980f10fffffff873f33ffffffe1cfee
  | 4, 12 => 0xc31c8d80000cf0c7236000e1fffffffffffffc3fc0fe01f00fffffffff80003fffffffe0000ffffff878c0cffffffe1e30110f803e60430203e00f9810f0effffffff83fc3fffffffe0ff00000007e4b120000001f921200c6f31e04302031bcc7810f0e
  | 4, 13 => 0xc31c8001b4ec30c720006ded0fc6f31ffcb0eff1bcc7ff2f1fffffcdfffffdfffff37ffffff00000019b4f1000000066d0e0fffffffffffff3dfef79fffdfcf1cbde1f7eff3c72f787dfdfc30c8c01b0ed30c323006cedeffffffffffffc3000c1810f0e
  | 4, 14 => 0xf803e7873f300c003000ceceffffffffcbfefffffffff2ffffffffffff3ff3ffffffffcffeff7ffdffffffffdfff7ffffff0f803e7873f303000c1810f0ef00fc07f83fc3003200060ed0c31c8d81b4edf003200060ed00000000000003c1ff061e3011
  | 4, 15 => 0xfffffffffcedffffffffffedf0000000000003ce433866d0e000003e0003f300000f8000feecfffbffffffff3ffeffffffff0000000003ffc000000000fffffffff8180ec3fffffe060ed0fffffffffffff3e72ffe7dfff0f80007873f003e0001e1cfe0
  | 5, 0 => 0xfffffffffffffcc7f37fedfff0fef31fe7b0ec3fbcc7f9ef1fffff3fffffffffffcffffffff000fc00003fc0003f00000ff00f800c7870e103e0031e1cecec31c8d8030e130c723600cecef00fc07f83fc0003c01980f10ffffffffff0efffffffffff1f
  | 5, 1 => 0xffffffe6030c3ffffff980f10fffffffe4b123fffffff92120f00c807f80ec3c03201fe0ed0000f3180030ec003cc6000f1fffffffffffffc3fbcfff9efffffffffffb7fdffffffffedffffffffff9f7fffffffffe7dfff0c6f00664b0c031bc01992f10
  | 5, 2 => 0xfffffff870003ffffffe1c000f00fc066030c3c03f01980f10ffffffffffffff1bfc7ff2ffffffffffffffc3fffffffffff00000000000000000000000e0efffffff803f03ffffffe00fe0000000007c03c00000001f00ffffcbfffffffffff2ffffffff
  | 5, 3 => 0x3fc0fe01f00fffffffffffffc003006000e1fffffffffffffc003c01980f10fffffe7fffff3fffff9fffffefc6fc07fcbfc3f1bf01ff2ff0c00c807983fc3003201e60ff0ffffff99b4f13fffffe66d0e00c6f31e64b0ec3000c1810f0e
  | 5, 4 => 0xc0000000c0003000000e10ffffffffffffffe3ff9ffcffec31c8d81b4edc0c003000ceceffffbdffffefffffef7ffffdfffff007fff0c3fffc01ffff10f00fc07f83fc0000001e00fe00000006003000000001800f00fffffffffffff003200060ed0
  | 5, 5 => 0xffffff8030e13fffffe00ceceffffffffffffc0c003000ceceffffffffffffc000001e00fe0f31fc07fb7fc3cc7f01fedff0ffffffe648003ffffff992000fffffffe7bffffffffff9efffcf8cbe79f3ff33e32f9e7cffe0c6f31e64b0ec003006000e1f
  | 5, 6 => 0xc6f31e64b0ec003c01980f10f00f007f830c3c03c01fe0f10fffffffffff33ffffffffffeec31c8d8180ec30c7236060ed0cf9c8df9f4edf3e7237e7dedfffffffe043023ffffff810f0eff8fc07ff3fc3fe3f01ffcff0ff9ffffff7ffffe7fffffdfff
  | 5, 7 => 0xc0c31e0430ec3030c7810f1f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 100 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 100 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 697 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 697 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 697 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 697 then wireAt i else 0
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
  | 6 => 42
  | 7 => 548
  | 8 => 444
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xff873e38fa8da83cf4c91d2af48ed8f7f19eeec4e4798838e3d21c8be31910c0dede9340dca3fa1cd1260c97d1136148cc01aa01b25b4aecb200cf03a52cf723a19ec06898213cbc9641cfab947d12a49442ce718389762880a926b57527abc3703bd50b6c25d66d6aed2dba65dbb60559187ad2509be469441ee50341e9ba9a39cee6c1306389f42b25f38227b150652341dc30230797fd1ee4a5a6170d96910276782e01eacaee
  | 7, 0 => 0x1ebb6f221e107f421de7cc691d85e8be1cf51ab41caf01861c463f541bf5e1041bde84e51bbc7f2a1b33c7981a8af6b419f6988819b0e46b1907633c18fed03b17e67a6017ab9634175861371720c066165ad6cc15579fc7154cfadb148a79f0145035bd137d159a134c44e712f0a6e2127e3685120d0f3e118dea88116dcb7a11662e461155d4ae1019c3b40c51f0e90b90d24c0b6d0bd10b48effc0b30cb8d0afc95d40a6e173a09d1cbb009a77f170983d0930891d3ec084799070821f78a07f108e40754c31706d3b6a906b9eed70653c13a05b2248e0587632c04c274a204ab97a3047df74f0411d98302d6b59702ca036001c1d4af01bc876f00e34541
  | 7, 1 => 0x3e02b9c43dab0aa53c9cfe8a3c669fa13c2ee0bc3b1380523ac574b739781cf5395d73d2389f56f03868cd53383f350d377d4003373450f1357fa902356cfdb3352f18a334a481ec3416970033a2557d331534613299656d3133914830c1874830be6335305d900f3056d5992fa1bc442f817f762f3605002cbcab8f2c6e6e9a2b3cd3fb2a9d14172a4594b82a2fc90329e34875297ddec929018c1128c747de28a985ec289256b127b71d742763fe5f274327e326bde4b62604191425b8ea7e25018efc24ad4d7724a340dd24a1ae6b248a7663244f18fe23981680231151c222ee6797226b6c7c224177ba2199a33a21944118211c5a1e20d44a151ecc9940
  | 7, 2 => 0x55c8336054b7c9be549072755455dc545421da3b5379397452c2d72052951397528857185281be2b52052695515b7ef15158d78250c39b6d50aea6fa506e1bf94f0792e54efcab694eb5e4364d87ddce4d2550e94d0f6d064cdd8def4cc975b84cc95ad54c3883bc4c30b8a94bd606374b9db92d4b004a094ace0da24aa6d88649e376e449432ed849312ce24913b5a648eba98648a6f855486c4169485aadf0482166ae4772ad2b47544eb145ec0c41457ff40043c44e01432185c142c2f6f7427382b74262d82b42502cdc421dfd19420d3704420c42fc40f555e2407d2a90406ff8b64062af31404af73140383abf402224163ffabab13fc828593ea76fab
  | 7, 3 => 0x71e38252715367b170c409cc709007b36fe2454a6ec311bf6eb8f5a86e295eb96e21c6c16e1219f96df680d76def1a866de7ec256d80e6b96cf2899a6c9a43636bc0c0fd6b7def1f6af397156adb2ea16a5d6d8d6a2726f5694e861569233e176881a0636834ef7c6810395f670a92a76676947a65e238a9650f5a9264db244e64b7501c6494b5b0642b931f63e0daa363d7187c63794d07628653536261d50e61c56d4a613ae8b16075211c601628c45f8fb3395f57bf115f2df20a5e1597525e0f23d95ccb34fe5be9bf4c5bcfa0de5bc1c96e5b5bdba75acaf7bb5a7504915a56edbf59b50b98596e5c37585c3c005783654a577cac46571c0e965660ed8c
  | 7, 4 => 0x913362cd90faa9728fedac6c8f58542e8eaf71d78e27c3208d9ed34a8d44168d8cb2c2948c5bedf6890870db8836722087fec4f387ef607b87198461861630e4860231e385ad787d85325e8684bb531e848f9194847892e484554d61840328a083c2f0508376031f81ae02be815d8ac98159c9f080fba28a80b0623380761e00800a23d07f962de77f7740317ebd748f7e0913087d91a5347cfd474b7c19601d7bf0e1537b8eb8d77b6994847afae88b7aad131c79f6d08479bd926a7929ebee78fe9bf5786f453977be808d77b1e1af77a34b04771bb92a75fe789e75f9ddf475f169c575ae762f758df98c73f94fba73bfa58873a361e8736d6e9f72d84149
  | 7, 5 => 0xb57f72bdb4cd11d0b4c678f3b437547eb3540f91b2de4f3db2998481b1a7239cb0f637fbb0b58761b07466e9b03607c1afe962b7aee6cad0ae7c3ac0adcb8486ad2a5e06ace009d8ac5bd2c7ab3b19a6aafa63baaaaa1b96aa1d5a1ca954a601a920f00ca8d2b317a81cbdcfa80d0559a80be5f2a76f3fb1a68b9523a610798ba5797caba4050625a3d0fcc8a369c4b1a20951b7a1bba7cca18251f9a11191f4a025d6c49f0023059ee3386b9ce06c6b9b83b5179adddd159a9628919a552cae99f0740999a96ef698c68b8098053683979656a297332a1495f34f3595a8cac19598196695099b7f9425c31e93b6f3a1939dfe359334d6a192b5d6cb9250f5f5
  | 7, 6 => 0xd1892035d130158dcff60aedcfd514a5cfb04a49cfa78bf2cf3fe83dcf1ff9efced45434ce9a1001ce860bb7ce143b7dcddbf9b7cd886acdcd3d5fe9cd12eb77cbdbb1fdcbd11ae8ca351ed0c952a32ec94815a8c934565ec90f67b6c861f688c81bdad2c70458cbc653f241c647bb61c5786091c577fa23c5753c92c55a2346c5321e52c4529e39c3936b41c325296ac2fecc44c2b9eebec2931cfdc25b0dedc1b610afc1609695c14a3a8ec10650aabf96f89dbf2e94b3be7218cdbdc8b60dbd816734bd280bd1bc1a0e58bb22517aba97fc73ba92e96cb94a176eb8b484ffb84a5fdfb7ae08a2b710088cb678c9cab6595b28b6038571b5f12616b5a4d64f
  | 7, 7 => 0xef3eaf65ef3c85c6eef8994eee9af336ee5c41c7ee587d50ede06fb8edbd5e8cecb0f16cea907b87ea658931ea557739e96737fde918d9f8e8b9d05fe80056d4e7c71a9ae77c9626e715088ae6cb2dc4e6377d56e5d3c32de52a800ee48d0c5be485ba91e3e3e743e3d9d697e3bc4c74e3abdd9de399324ee38016cee2b1e16ee2ad2a9ae2646d41e2352859e20eab91e05d5a38e049e7b2e02ea024df857acfdeea97d0dee5122cdcd3cf97dc13efbcdbf601f8dbef145fdb78bcafdae8fa02d9c529f5d9c165f0d969bdaed9690896d92f797bd91e700dd72631afd6aa6eaed69e9c4fd633f60ad59032fad5669d3bd4a27a0dd44340ccd2863bcad1d9204f
  | 7, 8 => 0xfefe296bfee6c800fe9a5094fe3e28e3fe1119dafd6bac6bfc5978d2fb52b4dffaa106b5faa06856fa87ee04fa227f4ff9fe96e8f905cab7f8fa423df8df323ff7335d8ef72cb833f6c38d13f6769268f6434feef5bee625f59ee1c6f48dc47df44186f1f3d57e77f3bf6d37f33f23e8f2e45db2f2967310f2801299f27a2297f209b1aff1f4c9faf18ad609f1584bc4
  | 8, 0 => 0x227957f7224177ba20e76f1520e0c9551f54e0291f1de2f31d7b6f651d6cc1251cca14431bfa5e071b87837d1b097c1b1aea0a4d1a8a871e19d9378519cec221191da05117f80b7217beeb92179e925317876dcb168f19c1165c071915c9f8f4155c76d315579fc7153db50e13e03d4013d5d67113753dcd12afea6012859ef01203cd3d11c0a858118dea881133706110fb98ac101f7d6e0ebf39420ebc67fb0e0815b50dd52f760bfe0a830b0609310ab35a530a944c7d0a7c280e0a79ceff09b19a3509362f25090539cd087bdfb407c4f17b0674480d0630f1ee060b2a7f05a2ea150542e9eb039fa6b50335e21d02ca036002364b0c01dbcf080028e6e6
  | 8, 1 => 0x4273a13c426ce24241bedf3841a5e61041579f7d40f5ba42402ec0493ff68f7c3f3c68383f2081f13ea9d6383e8e344a3e70b6583e5133443dd5d1c13c32dd5e3bef7fd43b7a38d33ab903833a91b274394fb8b438b59803378e462f36e56d9c36c21e2336b8da2f3674907336703f89360b26313517af4534f24128340a2dc333eafd3e3380ffa73375fbca326090e231e4c1ee31caa44b316d48f430f8a76830be63352f2a78582efa42272e8161812e1d54c32dc2dfc42c54b4db2b6edaf12b61d0852b3cd3fb2aef8e702a709c152a2fc90329dfd53629c14690299e18fb28c93b4a2763fe5f26f7bebc260db4f02603f20d2406283b2301d1c922b25479
  | 8, 2 => 0x6990f250698745fb6905f1de68cac9576822534b670c27f96633c4bb64fe0ced63e0daa3632cf89862e4a82462656239621093cc619d587e61437d3a5f9641625f26e47d5ec0a0d45eb5aa6d5e9808fb5d220a4f5cd9d4965ccd19515c746d025a659f515a2a1e4758d9d4175843cc145783654a5709eed656cab36256bc14ea562090c755eec6f45509264154faa4b653af9a6d53a138d5536d36bc52c2d7205259d3f651e8ca485169f3c25146eedb50a5f51e506e1bf94d654bd94d24897f4d1f0d0a4b7de2204ace0da24a46c813493fdda949279373490a413548c49ed047eda46b479eb2bf475dbbe84732c7a14693eb18451890474464ac9d43007ac4
  | 8, 3 => 0x8a0876688955c91a88dea56e887fc317873abcfc86ac8cc885d2e5c485ab354485618e7784bd3283848e73398216ab9881825f16815d8ac9805cdfa17f4e6f717d23de617c5139427c19601d7bf5a68f7be7163e7ba151157b9511f57b82b3777b71e4607a915ed17a7d51517a73dcc57a22dfb979bacece791f4af378bbf1df789c2ad6781bbe8877b1e1af7761408c7656ba3b75df2cbd75835276754f84b27546e97a74b9889f74a6dd507432ac4a73d65445736d6e9f71a4fca7712eded371246430709f29e06ffb47d66fdeeb236efb5b9c6ee24f846ecbe70b6e9f6f316dc9ac696db13d6a6d7021b16be59fe46ba28d866b6945db6adb2ea16992b6f7
  | 8, 4 => 0xb4cd11d0b45a1eb8b3a73663b36f1e86b1b9b89cb1835a13b12b8a76b0ba412eaf8570ebaec60e88adb40031ace824dbaba72f48aaaa1b96aa83b7faaa179779a9167427a8d2b317a854886da7b45779a7451c10a6c36e48a68b9523a68a021da6132c8fa3bc95ada32ca2e7a31aba40a2856c09a1f93924a0580e3a9ee3386b9e7fde839e2ebeaa9d7dd3be9d74f3089cdd70839c702a6a9af4a6149953801d9856c76d973ed5bb971576b39710f95095cf9faa95152c9b93ed392e93cd976f92b76c1d924c0e4492271bc392251e76904481bd8ed83cbc8e6174548da96a018d7050208cf5db518ca08ee28bfe1f158b313f378acae67e8a80765f8a31c075
  | 8, 5 => 0xda3bba91d9ce1a0cd8a178c2d87c10cfd85ec19bd7cba5ecd70629ebd6f86189d64c5e49d56e1b5dd5615f69d54d50f2d4950c5cd292fa8ed170931fd12c9509d0a58c92cf2bfc21cf1ff9efcee4c0d7cdfdc547cd75390ecd3d5fe9cb56f0a8cb4cccc0caf9776bcacc134fc93813c2c8056c20c78ef939c74fc98cc749d4ecc65b5b62c647bb61c577fa23c56e85b2c4fea445c397ce49c2f82f95c2bc3d74c28895cfc25b793ec24a4dcbc1da9248c1b610afc1a17268c1718d44c1162fb5c0b1d38bbf932072bf203be4be9151c1be3fcc75bd29a123bc46379fbbec2fc5bbe65413ba5dd9a6b94a71c2b8c5c946b6c6f64cb5665fceb54ee1f2b5416367
  | 8, 6 => 0xff82d1c1ff4ee851ff30cd78fefe296bfef3f0d1fea82cddfd6b0a0dfb4c7a98faea3f8cfa6270ccf98822def8213c27f7e6f7f4f7071055f6201f8df6177178f589f083f586e753f4ea3e47f3f7ad9df1d02b41f1b3c92ff1585dc2f0cb414af0ca0198f0974715f09436ceefced22eee43f5cfed85d66ced4cb68ced2e727aec49cb77eacb8008e9b0e5b2e8ec87bde8d4bc73e7919837e77c9626e6156434e548998ee4f1973be474394ae3e7eb29e3db6be9e086faa7e052c65fe02ff8c6dffc3c88dff6d8e6df995cf2df7e4a35dec9a6b6de2301cddd19f566dbed6b78dbced63cdb78ca7cdb78bcafdb30b50f
  | 9, 0 => 0xf98822def7e6f7f4dec9a6b6c2f82f95904481bd7b9511f56992b6f7475dbbe83f2081f131caa44b19d9378513753dcd0542e9eb
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x8202000104040000001000041010000820380314803008a900601152004a19040180454803008a900000401014c22a401883148000020080e11152000008020208010803108a9000004010146128400080408000000001621152000008020384454803108a9006211520000080202001004040020080e1115200
  | 6, 1 => 0x20080d20c8200c222a4018445480008061002508c2000008020200010406306290062115200
  | 7, 0 => 0x22a20000000008004a0800000a1000001820000250400000000080000001000000040000840800000010000000200000002000484080000001000000020001c200000000000000000800c8100000000000000000800000010000e102000a82000000000800030800000a1020000000400100404008a88000006102
  | 7, 1 => 0x2000000000000001000141000000c2040000840800080800001210000014204000000040062880000000020000000200250400000908100000001000000000005840800000010000000000000002000000080007080001151000022a200000084000005081000000020000000400048408000000100006100
  | 7, 2 => 0x4000384000009081000000000001c2000000000400860800010c10000024200000000080000000800000020002c204000184000003080000c81000000000400008400000000000000002000142040000000400000008000000100014201183148000000001000121020000000400000004000708100000002
  | 7, 3 => 0x1000541000000420400038400002a080000000020002420000000008000000000000002000a820000018400000000080000001000000000000000400200800000a1000001c2040000000400a40800000e102000000000000000800040800008c1000000000200018408000808000000000
  | 7, 4 => 0x8002a08000000000000042040000000800a408000000001000a8200000000080005081000000010018020000000004000000080000001000000020000000400000008000210200118200000000040000001000000010000000200058400000b081000041000001820000008408000608000000000
  | 7, 5 => 0x29020000048408000000080000001000000020000000400000010000e102000042040001840800000008011510000024200000000000002080000141000000000200028408000308100094100000000040004840800000010000000000288200000000080000000000000010001420000058400000000100000000
  | 7, 6 => 0x8408004008000000000000000000020040000090800000c100000000040000000800000000000000200000002000484080000001000000010022a200000284000086080000000010000c204000384080000000000000020002820000008400000000080016100000000040001840800000008000e102
  | 7, 7 => 0x2000000040000000800000010002420000454400004a0800000210000000004000000000000000000021000028820000000008000b080000000010002c204000000040001081000161000000000200028400000000080148100000a8200000000080000000800141000002420400000008000308100000002
  | 7, 8 => 0x800050800000a1000002c20400000004000000100000002000000040025040000090810000e1020000000200018400000a080000000010000000400000008000a0800000000200000002000184080008080000021020000000200028408008608000000001000000020025040000000010000c100
  | 7, 9 => 0x200028400000508000000001000000000050040000010810000000100000002000000040000000801151000000420400028408000a08062115200000a8200000000080009080000401010001c2000004840000070800000000200000000000000080000000000000020001c20400058408000308000006100
  | 7, 10 => 0x40003840800000008005410000000002000000000005081000021000000c204000000040000001000000000028020000300400000000000016100000082000000000800000008000000200004204000000040009081000121000000000200000008000a080000000020000000200000004002a08000000001
  | 7, 11 => 0x40000000000000000000000200028200000084000000001001001000002420400000008004a0800000a10200000002000000080000001000000000002420400500400000b0810000a102000042000000000800030810008c10000200200000000000000001000000010000420400028408000000100000000
  | 7, 12 => 0x8000a0800000610200000004000000080000000000000020000000000038400000a08000006102000000000000000400070810000a1020000c200002504000006080000000010022a200000184080001081620c52000000000400008400000000100000001000000020000000400090810000e102
  | 7, 13 => 0x2882000000000800000010000a1020001c204000584080000001000000020022a2000045440000000008000e10000128200000000080000001000401000002c2040001840800000010000a100000000040005040000090810000210000000004000384080000001000000000000000000000000000808000000000
  | 7, 14 => 0x400010404000b08160115200000042000000000400030800010c10000024200005104000000001000021020022a2000004840800000010000610000014204000000080005080000121020001420000000008000b0800000000100010200000284080009081000000020002c20400000008000000100000001
  | 7, 15 => 0xa82000030040000000010000610200004204000384000060080000000020000000400430400000000080000002000082000000000b006290000000002000000040000000000040800000000100000004000484080064080000000000001c20000500400000b080000021020000000200000004000000100000000
  | 7, 16 => 0x12820000050400000908000000002000000000005840800000008000e102000000020002840800090810000a10200000004000184080007080611152000000c204000000080000000800161000002c2040032040000000010000a1020000c2000023040000000008000e1020000000000000004000108000000001
  | 7, 17 => 0x400008400000908100000002
  | 8, 0 => 0x142040015040000000010000000000000000001504000000001000000010000000000000008000b0810001210000000000000000040000000800000020000000000000000000000000000002000000040000000400000010000000100128200000000000000000000000020000000400000000000000080002100
  | 8, 1 => 0x2000000080000000000000020020020000000000002a08000000002000042040000840800000010000000200000000000000080000000000000010000000200000008000908100000002000000040003840000000000000000200000004000000080000001000000020000000000000008000308000000001
  | 8, 2 => 0x282000000000800000010000e102000000020000000800600800000000000000000001004000000001000061020021820000000008000b080000000020000000400000008008a88000000000000000000000000800090800000000100000002000000080000001000000020002c20000028400000000100000002
  | 8, 3 => 0x4200000000040000000800000000000000200000004000000100000000000000020000000800000010000000200024204000000080000000000941000000000400000004000000100094100000000000002840800000008000000200000000000084000000001000161020000000400008400000000000000002
  | 8, 4 => 0x4000a080000061000000000200000004000000080000002000000000000000400000010000000100004204000000080000000000000020001c200000384000000001000c81000000c2000000000800000000000000000128200000184000000000000000020000000000000004000000100000002
  | 8, 5 => 0xc2000002840800000000000000100028200000384080000000000000010000000000018408000b080000000020000000400000000000b080000541000022a200003144000000001000000020002c2040000000000070800000000200000004000000000007080000000010000000400008400000000080000002
  | 8, 6 => 0x4000000080000001000000000000000400000004000000100000000000000040000000400000008000000200000004000000080000001000000010002420000018400000000000000000000042040000000400000000001610000000000000000080007080000000010000000200028400000000100000002
  | 8, 7 => 0x1282000000000800000000000000200014204000000040000000800000020001c204000000000001080000000020000c204000000080000000000000000000000000008408000000100000000000000000000000400000000000000000000002000000080000000000000010000000400000004000000100000000
  | 8, 8 => 0x4000000000000000000000000000000400048408000708000000000000000040000000800030800000000200000000004544000000000000541000001c2040000000000000010000e102000000040001840800000000000000100000000000484080000000000000010000000000000008000000080000002
  | 8, 9 => 0x12100000000040000000000000010001610000028200000000000005080000000020002c204000000080000000000000010000000200000000000000100012100000000000000840800000010011510000024200000000040000000000000010000000400028400000508000000002
  | 8, 10 => 0x4000000000000000000000000000c20400000000000000000000002000000000000000800050800000000200000000000484080000000000000020000000200000008000000100000000001282000003840800000008000000100014204000000000003081000021000000000000000008000000080000001
  | 8, 11 => 0x1420400000008000000080000001000000040000000800000000000000200000000000000000040080000000020000000400000008000000080000001000000020003840000000010000000000000000000084080000001000000010000c200000000000000001000000020002420000028400000000000000001
  | 8, 12 => 0x40000000800090810000000200000000000000080000000800000020022a200000284080000000000141000000000400058400000a080000000020001c20400000008000b081000000020000c204000484080000001000000020000000400000000008a880000000020000000200454400000000100054100
  | 8, 13 => 0x80000000000000020012820000058408008a880000000020000000200000008000000000000000000000000000000800000008000000100024200001504000000000800021000002820000000000000000000000002000000040000000800000008000a100
  | 9, 0 => 0x800000000000000200000000000000080000000000000020000000400000000000000100000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 8 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
private theorem z6_192 : ∀ i, 192 ≤ i → i < 198 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 192 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 198 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split (range_split z6_144 z6_160) (range_split z6_176 z6_192))))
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
private theorem z7_1440 : ∀ i, 1440 ≤ i → i < 1443 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 1440 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1443 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440)))))))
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
private theorem z8_880 : ∀ i, 880 ≤ i → i < 884 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 880 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 884 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432))))) (range_split (range_split (range_split (range_split z8_448 (range_split z8_464 z8_480)) (range_split (range_split z8_496 z8_512) (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split (range_split z8_608 z8_624) (range_split z8_640 z8_656)))) (range_split (range_split (range_split z8_672 (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768))) (range_split (range_split z8_784 (range_split z8_800 z8_816)) (range_split (range_split z8_832 z8_848) (range_split z8_864 z8_880))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 49 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 49 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (4605881638710746303654452833715486719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 2]⟩, ⟨.or, [4, 11]⟩, ⟨.and, [8, 12]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95919__k11_aux

theorem PEqualNP.Outside.V_meta_95919__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4605881638710746303654452833715486719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4605881638710746303654452833715486719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95919__k11_aux.upper, PEqualNP.Outside.V_meta_95919__k11_aux.lower⟩
