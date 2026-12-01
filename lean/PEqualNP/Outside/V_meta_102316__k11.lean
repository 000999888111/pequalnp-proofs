import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102316__k11_aux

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

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff0f0f00000000000000000000000fffff0f0f00000000000000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffcc00880000008800000088000000ffffcc00880000008800000088000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffcf0f00000000000000000000000fffffcf0f00000000000000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffcf0f80000008800000088000000fffffcf0f80000008800000088000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_124
def pairsG : List (Nat × Nat) := [(28, 92), (36, 100), (44, 108), (48, 112), (52, 116), (56, 120), (60, 124), (68, 100), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 100), (96, 112), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 36, 44, 48, 52, 56, 60, 68, 76, 76, 80, 84, 84, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [92, 100, 108, 112, 116, 120, 124, 100, 92, 108, 112, 92, 116, 92, 120, 100, 112, 108, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [114677109256292, 114711267665008]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x1111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7807e0f8f398d940debfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf39ad955debfffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 19 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 19 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_124 goal_124 := by
    have h0 : isConstB dom_124 goal_124 = false := by decide +kernel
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

end S_124

theorem low_124 : Lower dom_124 roots_124 goal_124 6 := S_124.noCircuit

namespace S_123
def pairsG : List (Nat × Nat) := [(11, 27), (19, 27), (25, 27), (26, 27), (42, 106), (43, 59), (43, 107), (48, 112), (49, 113), (50, 114), (51, 59), (51, 115), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (74, 106), (75, 91), (75, 107), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (88, 120), (89, 91), (89, 121), (90, 91), (90, 122), (96, 112), (97, 113), (98, 106), (98, 114), (99, 107), (99, 115), (104, 106), (104, 120), (105, 107), (105, 121)]
def r1sG : List Nat := [11, 19, 25, 26, 42, 43, 43, 48, 49, 50, 51, 51, 56, 57, 57, 58, 58, 74, 75, 75, 80, 81, 82, 83, 83, 88, 89, 89, 90, 90, 96, 97, 98, 98, 99, 99, 104, 104, 105, 105]
def r2sG : List Nat := [27, 27, 27, 27, 106, 59, 107, 112, 113, 114, 59, 115, 120, 59, 121, 59, 122, 106, 91, 107, 112, 113, 114, 91, 115, 120, 91, 121, 91, 122, 112, 113, 106, 114, 107, 115, 106, 120, 107, 121]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [109071422856048, 109037192179818, 109209398680432]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 1
  | 5 => 2
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x8d975aef
  | 5, 0 => 0x89904c8f64dc3748
  | 6, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f0f0f0f0f0f0f0000000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cf0f00000f0f00000f0f00000f0f0000c000c000c000c000c000c000c000c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b472bb085
  | 6, 0, 0 => 0x3bb0e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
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
  | 0, 0 => 0xffc001fff0fffffe0000f03e0ff07d0f31cf8e7b003ff1ff8e00300f8079cc8dac6d67ffc0000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffeb7bfff0ffffff5bd0f53e8ff47f5f35cfae7faafff5ffaf55348fa47fcc9daced6fffeb7b5bd0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_123 == dom_123) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
def pairsG : List (Nat × Nat) := [(28, 92), (30, 94), (36, 100), (38, 102), (42, 106), (44, 108), (46, 110), (48, 112), (50, 114), (52, 116), (54, 118), (56, 120), (58, 122), (60, 124), (62, 126), (68, 100), (70, 102), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 112), (82, 114), (84, 92), (84, 116), (86, 94), (86, 118), (88, 92), (88, 120), (90, 94), (90, 122), (96, 100), (96, 112), (98, 102), (98, 106), (98, 114), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [28, 30, 36, 38, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 68, 70, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 88, 88, 90, 90, 96, 96, 98, 98, 98, 104, 104, 104]
def r2sG : List Nat := [92, 94, 100, 102, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 100, 102, 106, 92, 108, 94, 110, 112, 114, 92, 116, 94, 118, 92, 120, 94, 122, 100, 112, 102, 106, 114, 106, 108, 120]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [99292705481820, 108088595866730, 114677142940260, 108122822302832, 108123023629412]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x510853e913fc92240592019a
  | 6, 0 => 0xfb022fcec9dcc0d177c76deb5cca1e8f4900c2cb47cb63083960d27e01993be9
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaaaaaaaaaa000000000000000154015401540154015401540154015402828282828282828000000000000000055550000555500005555000055550000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a111111111111111111111111111111112aaaaaaa80000000000000000000000055005500550055000000000000000000
  | 0, 1 => 0x15401540154015401540154015401542828282828282828282828282828282800000005555555500000000555555550000000000000000aaaaaaaaaaaaaaab55551111555511115555111155551112aaaaaaa800000002aaaaaaa8000000054005400540054005400540054005400
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x948375462155432105
  | 6, 0, 0 => 0x9432e769462d764632c764632716b946326946275694327069a46376
  | 7, 0, 0 => 0x9463276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffff8000e0f03e7873000f3d800000ffc07f83000f3de66f1cccb3555aff00000000e0f03e0000
  | 0, 1 => 0x1f0fc1878cfff0c2199000ffff80030000007fff1cfff37fdbff00007ffc00c03e7073
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffffe8f53e7873455f3de66f92ffd47f83455f3de66f3cccb3555affaaebfffce8f53e7873
  | 0, 1 => 0x170ac1878cbaa0c2199000551400030000000000befff77fdbffaaebfffc68d53e7073
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xd37497c9a2731a4ea17fd5a883f0f7ea14e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 3 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 8 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 0 = true)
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 8 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 8 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(11, 27), (15, 31), (19, 27), (23, 31), (25, 27), (26, 27), (28, 92), (29, 31), (29, 93), (30, 31), (30, 94), (36, 100), (37, 101), (38, 102), (39, 103), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 110), (47, 63), (47, 111), (48, 112), (49, 113), (50, 114), (51, 59), (51, 115), (52, 116), (53, 117), (54, 118), (55, 63), (55, 119), (56, 120), (57, 59), (57, 121), (58, 59), (58, 122), (60, 124), (61, 63), (61, 125), (62, 63), (62, 126), (68, 100), (69, 101), (70, 102), (71, 103), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 112), (81, 113), (82, 114), (83, 91), (83, 115), (84, 92), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (90, 91), (90, 94), (90, 122), (96, 100), (96, 112), (97, 101), (97, 113), (98, 102), (98, 106), (98, 114), (99, 103), (99, 107), (99, 115), (104, 106), (104, 108), (104, 120), (105, 107), (105, 109), (105, 121)]
def r1sG : List Nat := [11, 15, 19, 23, 25, 26, 28, 29, 29, 30, 30, 36, 37, 38, 39, 42, 43, 43, 44, 45, 46, 47, 47, 48, 49, 50, 51, 51, 52, 53, 54, 55, 55, 56, 57, 57, 58, 58, 60, 61, 61, 62, 62, 68, 69, 70, 71, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 84, 84, 85, 85, 86, 86, 87, 87, 88, 88, 89, 89, 89, 90, 90, 90, 96, 96, 97, 97, 98, 98, 98, 99, 99, 99, 104, 104, 104, 105, 105, 105]
def r2sG : List Nat := [27, 31, 27, 31, 27, 27, 92, 31, 93, 31, 94, 100, 101, 102, 103, 106, 59, 107, 108, 109, 110, 63, 111, 112, 113, 114, 59, 115, 116, 117, 118, 63, 119, 120, 59, 121, 59, 122, 124, 63, 125, 63, 126, 100, 101, 102, 103, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 112, 113, 114, 91, 115, 92, 116, 93, 117, 94, 118, 95, 119, 92, 120, 91, 93, 121, 91, 94, 122, 100, 112, 101, 113, 102, 106, 114, 103, 107, 115, 106, 108, 120, 107, 109, 121]
def mpG : Nat := 0x7fffffffffffffffffffffff
def pool6G : List Nat := [115780932628580, 109054439157866, 108122838735728, 98231864943708, 115651609587818, 115836762943594, 109192470486117, 67273841340443, 87124207082332, 109192414979178, 107019201174628, 60676670976283, 98197606261852, 109209464890480, 95998481952860, 115711509404528, 115651609584746, 109226814430564, 95920429163612, 98120195794012, 114677126099300, 115815125293936, 86028990094172]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 7
  | 5 => 54
  | 6 => 512
  | 7 => 2045
  | 8 => 1063
  | 9 => 56
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xef63b0f6edfc029abcad3c5aa14a54417e22407156c6543206bdc749
  | 5, 0 => 0xf79c0042f5124708e7d6954ee70d1a7fe3329b47e09d80a3dadaf78cd5531bcec9b917aac39b0aa7c2335c4bbae347a9b983b850b53e6b4cb3a8359ba21abf0ca18548599a6401ef999ac53296d13759925f4d5b9144d4e990e4960b8a897d7f88e5e254889d50d882e9255c7b2beceb787dbde77598ad96750b4a8673adb9487270a0a76d5510ed6a27f556629842ed5d961441540ade5153d1154053739f75404e6a943afbc6a9350666ac2afdade32a5274de281638ad23fb188720df33f81ebd974b1b45c70417ea650a0c70e4040a098a60057c0100
  | 6, 0 => 0x19fdc81619d7d279188ce9531887e579184d8cb017f6bf5a1714585616942493165b1cf41635d0fb1560132815375ec51525a9a11507263814b5133d14b4371f1405b83b140494ed12d21a181182fb25116df43c113d7d55113be4671114886c1070c5c6104972ae10459ded1041dfb60f78d38b0f565b280f1ba7d90d72157c0d26d29b0c583ac40a380ef10a256a5c09918cac093dc05d090b4746084800710820230a077fe6a6077c270e0752ae670750ceff065b056c061ee6bc05e860f205951e020587491d055acda604a21a4b0453b61d0412015e03eb20ac036b33b7032a9d5c02fb65140207ef2c01cc210a01b1e652012b31fd00de61ae0085cbe8
  | 6, 1 => 0x4308efc842b1ca5f41f8eb4d418c6a9e411d703b40c64a133f6e1cda3e855f253e5f4f073e5102f43d4adaa13d1cf1893ce1c3fa3c7d34743b427a393b0b2bbe3b001b833a5c00f1393373623905b091384d5c8537d5d242378bffc2377a83083726a5a5370f3a653701c37136cf9c9e35f2943a35dbe84e358f7bcc350666ac33e8276831cd6df230f788cc30e7eb26307309c32e5e59982e4ed0c62d90695b2c73cf7c2c5aabf92b27bdc92b103b572ae3a6f12a4aaae328c8976828479ef928351231270efaa7266c824d253870e222f7f65622aed07b226c1c44221a1a0521fe232b21728c371f1a00ff1e9daf6a1db701da1d84e1f81d14c9521cb0fdef
  | 6, 2 => 0x61a186656084072e601e514f5ec0473e5e5e33e35e4f04ce5e4e5a3f5e2e15895d1d3c055ca5c0405c8e2ac95bd961fa5bcdf7e05bb5377a5ba505c95b6c5fc85b09914b5a5f06865a35c6cf5a0d6399594311d4591270ca58af67635804c97657bc2c5757207f0d56e3dfc0566d6e1f550318485318f85b52d928f252bd80df51feace251f681f051db44065135d96c4febebbc4ea3a6594e764e894e4b8ba14cb5cd0f4c3b639b4c1573b74bf4d04c4a7bbfb74a722e714a219f004998d62e490631db48b3de2647e512f9473dd5be46a7fa58460badf845757cdc44d79c8d44d4aec544ca60d544a0c94b442f1a904417027743c4d45b43c08522434d4c3b
  | 6, 3 => 0x8448795483d96242838f856d837bed8f837288608205661681f239c6810cb5e880f48f6b808e93d580226b167f54d1e87ea4bdbc7de191a77d70602f7ce0433d7cbf41307c8533f47c5146177c2d56747bce8ffc7ad375807aa02e467a11cc4479efe77478b9f6ab789afcba7873318a784c4c49770f230176fb46b976e08272765218bd760306707472ab70741a191f73036c7672b4e4087260e38c72571b1d711ba53670f87a4770a7d5e77009635a6f9f79246f56464c6ee381486d7af02d6d484e216cfcd7956bf18c3069c0f394693f5bcd68079255668802846680516a6637190d65650de964879d6963adcc40635fb0cd63562bd4630fafcc61d70a9c
  | 6, 4 => 0xa3b1baf9a3492895a1f67768a1e24278a1131d029fd940a09f10b2649e628a4e9de296aa9dc0cf8d9d8706d59d7cbd4c9d766deb9d0b7e099cbc493a9c3180db9b1d5a119aabe5bb9a1e224b99d6ba6d99a6be22988f7575988b6adb986b98f19780e876956cdf16944f498e929a1578922df47891b4c06d918796dd9152a2f3915045da90f6843290c63f8b9077ff1f8f2232558f1aa15a8ed964658eb58f5f8e8c19888e427e658e10ff898dec4b308dbb12018d817df48cf978fa8cdb9e198c98cfbe8bdb09aa8bc8a18a8afa35048a452c318a09adad894efd74890e09fe8859c605881aec0987df8f4c878170d586ae4bb385e495778555aae1848a0ddc
  | 6, 5 => 0xc8d13379c8012bcac7d6d1d5c789a822c76f959ac648226ac5784167c5310a63c4d737dbc4bfaa27c4b985c3c4b162d8c472bd48c41afd89c405e489c3d4a63cc3210f6dc2ed3078c294fbe9c237861ec18e893ec18e6182bf778c79bf70a5f0becbbd6ebe8a9497be57dd98be3d3e9abdf8c20abd559667bd52def2bbf215b6bbdc210dbae8e633b96108cfb8f336cbb8db125cb828ce10b7c8a984b6470af5b5128558b4c9367ab4b8f8ccb3a6fffeb359fb36b2da19a8b1c02771b19e8d1db164c40cb06b4fc2afb23699ae9c7d30adf4fb33ad5f648fad477782ac099234a98a757fa8f68028a7e5354da6a30049a4f24c63a4ecc3c0a433b70ca3e2fba3
  | 6, 6 => 0xe74f12ace704dad0e630ffa4e4c8b4e3e4c3986fe34217c4e3157cc8e2bd823fe2719ff1e24d7603e1348750e130305be0a272b6e07cd428e079dfe6e06ad114dfe5ac71df4548b4df1948eade7c5e6ade766d77dd9c6cefdcc25eefdc8ba1b3dc89b11cdc18f796dbbc9df6dab9adb9d9b35ab1d958920ed939f76bd8ebdbffd8bf9bb7d880e2bbd5ddbf54d544cff8d4e3fd0cd4db159ed49807e1d3b98657d2f96d27d26286f6d1fe8ff3d1ef4e40d15c2996d12d4ba0d092735acfda56f6cf54733ccebbeb35ceb60a15cd77f19fccb343f9cc8792eccbe646b0cbd359f3cafd711ecaf1a1dacae8bfb9cadd328acaca242fcab23545caa60d2dc9439cb4
  | 6, 7 => 0xffa07c60ff8796d2ff4b6dfbfecc8af0feaaaf92fe95b60efe89ce8ffe12e1b7fd27c16efd0d445bfc4d925efc2efb6bfbf69abefa9a7e07f9207c3ff883adecf80d8880f7f7b0bbf7a9c8fdf7644e26f7613781f6e012c1f6de033af5d78a13f5b9396ff51cf3faf4a47e8bf4299596f4290267f3fd783df3e97a80f3cdb32df37dade0f36319bbf300e360f2f4f0fcf22f1873f1ad0c05f163e770f02cf6c9eff2fc27efb689cbef7d20b5ef49a4d6ef0e05dcee5e6b52ed9b5286ed509beced25d8a3ecd18641ec61b115ec21bebbeb1249ffeb0d498eea83aa0cea593d4be96eaed4e93a4985e9125525e8dffbfae81c9c59e7ac0757e7aaaf5ae7a05775
  | 7, 0 => 0x81f811907dbd09907b3f6a5072f7f9a06eb86ba06e6a5af06cb4f90069ee0590693111506702c4b06477c68064302cb0630f1ee062a64c9061fa530061b55f7060460e005d95f5205b0d54a0593684105809f5705494b4d0534e27e052bbb1a052a474c051f44d704d04f7504c274a2048598db045ad5920436af150409a9b203d1490503ab2eb5037b898703652a72034829b803460249032b7c5c0313303702d6b59702c3a51a02862a770280728c026b0ef8023627df0232ae4b0230888001c8edaf01c7c30c01c765d801c0a2e70176aa6f016d22d9014b17eb0145ee08010daddf010d376b00e3454100dcd76100ca6003006f4674005db2ab0026efe0
  | 7, 1 => 0x10c2f50510856c471055792e1019c3b40ff63e310fdc72e50fa78e8c0fa5401f0fa412380f7b6c2c0f6cca9a0f5e5ebb0f3775340f2ad1fc0e18e35e0e150fb00dfd8ba00d65691d0d631a600d4d055b0d46f84d0d3d0a420d232f950cd582ae0cd3c1610c52c6710c4aed7e0c3a54940c33e2950c0d2bf30c0893570bfe21200bfd43840bda75390bc4e2d70bbf7f350bbafffa0bb75b310b840eb90b802fe30b5dff560b5aefaf0b4e86960b4694160b4468b70b1cf3e20af567840a924d050a91bd830a61ec200a5779500a40b7300a35e04f0a15f3e709c6d57d099d4100098f4acd098c97f20908571508ff05a50891d3ec087567170854b3340846faa1
  | 7, 2 => 0x17fc2e0c17f7ded3178e88c91784a5ec177fd67d175e0d311727759e1725d4051706d02816d5794f16d543571686e597166ec128166030cc165ad6cc163044fe161db57d16109783160187df15efc27f15e7beba15e1007b15c9631715a871a1158ea45c15670eae14e5f05114be8abf147fe8d4146ac20b1462840b144725c413db80c413cca60e13b7452f13b0aa6913a5768b138e48961384daeb137d159a134d365e134bd76913208772130fd46b13093ac912dfbd1b12d65d8612a6342412a578e812a19c3012885ca5124ca798123adc0e12373fbc120d0f3e119b4df5118f859a1181961911523d8b1129b4bb11191dab11113fdd10fe772e10e7060f
  | 7, 3 => 0x2052589320404435202c29fd201b7f3d2014f6c6200418632003596b1fcdfbc71f5c86281f3a81811ec9a6f71ebb6f221e89ccb61e106b711dffd69e1da659f01d6063d91d3c2d0e1d39f27a1d1043301cf51ab41ceb37d71ceaccc41cd19f961cbc460c1caf01861c92a7e71c9097a41c8e841f1c8d0fad1c71e4881c5f6c3a1c234b381c1b4f211c0c404f1bf5e1041be5404a1be0f1111bd7173a1bd0ed661bbca6341baa94c31b93884a1b71347e1b6db82a1aefe2661ae187861ad32a771abab8251aa030a61a8af6b41a4307a91a35a33b19f6988819edad7f19796659190c08761901ba8619011df918c30b6f1883f6f618769169184dc4d1182d10ee
  | 7, 4 => 0x279ef905278b7ca5277ca5ed2757fe68274327e327240e7a271082a326c41248268b58172688cd3c267a268c267858ab265d76572650a4c82636069326089d152604191425fb628a25c4919625ba81a2259602d1256d331d24dbb8c024b64aa324a7126b2465667b24115f1d23fd98f423daaaca23ad2b28238fa2e9233bb589231151c22303c0fb22ee679722e8322522db000a227764612271615e226c1c44225358f32238671a22296db4221f1fc4221de1df21fd997521f97daf21e5623521af3d442192358f21809b142174f91121377e6e2119934a20d7c66920d44a1520bf63c920b904b820b4be3920a9d5a32086e9f02080df44207ba2a3205b4efb
  | 7, 5 => 0x2f9746aa2f96fda92f4f3ae72f3605002f18597e2efc0c8a2ec3067e2ea2529b2e6d20802e30869a2e2d98992e2622262e25c9652e1b1a982df55b692de8c92b2dd1e7c02d920e5c2d8fa4172d4a41062d1250342cd3970b2cc663a72caedf972c9b14692c76e7bc2c5edd722c4f9a012c49b8e12c46766c2c3c23272c0bc31d2b92157d2b895bc02b7c66cd2b6be6042b57f9062ae907422aafe87f2aaf75172a994cca2a6230c02a5c92ff2a529f2e2a46f2c529ffda8d29e3487529984ed2293cc1c1293a71f929018c1128fb3b4428f20b2728e7344628c747de28a985ec2891e9e228911fea288550a628727a442839bbf92829122c27f85c1027dc8a7c
  | 7, 6 => 0x390150a3386169bc3852705d37ffac0337ed4d1737e525f137a11a7237970a7e3783701d377de694373c43c536ae2358367e9fd2366f70bd365c1b03364a8554361da6be360e644d35d2ac593589b4043582d567352a871634c1eb7a34bb60df34b1ebf23497b879347ab70e3449c641340361eb33f4f10c33c571b833a2557d337549813352c3963315346132b0d2f132988ce532958d9432865e7f328181fc327dfa053277abd8325632be324dab4b3233e70f322bb6ad32226dfb31fa49f931d5f72f31d1db6931b1172130f8a76830e893b330c1874830be6335308d1bf3307f41a03065364c305d900f304a38dc3043c9653037f1332fdc5f7a2fca71a2
  | 7, 7 => 0x41473f4b4128b85840b572d7406ff8b6406732c940615e6b404389864002ab023ff50f153f66c3a93f0ca2f23ec3df273e9e3d9f3e9706b43e80882b3e5784fc3e4151ca3e0d8eb23dfe7fe03df1af803dbcd7213db910c83dab0aa53d8a41553d76b57e3d6d90453ce114f33cacf7b63c763adf3c7613233c58ab683c338dad3c26095c3c1464d73c100d363bf4fdf73bdc04213bce382f3bcb78113bbfd1513b8dcaae3b8a2cb03b801cbc3b53b0d03b427a393b41eb9b3b30234f3b0067963af7f12a3ab7ab1b3a6e72be3a6dfa2b3a1f507f3a1d5fe83a12801f3a04e49639ab11f4399419c33976a0a93971f2543969f3d6395d73d239504cc2390a1faa
  | 7, 8 => 0x496638ed494dc8ea494a500e493c112549356774491384b748e27d6448b3de2648a6f85548a5f8cb48a0f85a485aadf0484b38dc48471d16483e998a481ce81547f4ffc147ecec1747c3045647bfe5134776b23b474b30ea47025da046ec3db946cdf851468e74ce46532d6d46343317462bb23745c7f0564598f8e745553f884552fee7454df6fc452b2d0c44f1bd3d44e646a044d4aec544c5664a44acb681446036eb445e0ad844241ded43ebbd4043d6d2d543a7e3b5438d9ffd438791e1436738a24361a93f434e2aa44329bdff430dda2242e5da05428bfec14286ca78427d6d00425cbab84257473b421ddd7141e127b141dca50e41ba6c9041929f43
  | 7, 9 => 0x510786b550f6c88750d842ac50b7d34450a895735094922c4fdb08bc4fd24aa64fce385c4fc2c73f4f9d39db4f919e404f56601e4f4f95884f30de944f2f8ef04f0acf314edfaee24eb8a3384ea11f284e6f646e4deb8f024dd8066a4d9dd3c94d745a754d4a38974d4045134d2bcbe84d1e74774cdeec904cd092494cbf4ce24cafc42b4ca1b4a84ca055284c83a5fa4c574a4d4c47fb804c30b8a94bf21a1e4bd606374b8e6f574b8645984b526d134b4d97c54b467cb24b2f01524b1d24574af7ca634aebe4204ae44ab84ad973d74abd17144ab9876f4aa191504a80849f4a77870c4a7565e54a65350d49f55fe149dd75b749ba20b9497d9462496f69e7
  | 7, 10 => 0x57f4d63057d5f08357c7afeb578360915744d1d65737814057105f8756f8a74456cf2e8f56b5173b56b42b0b56aa9f0956a319c956832d61567627c1566cf69f56522feb563cbfc756175cb855eca32755e8acb955e5f96d55de241e5596417f556ef3b35561a41a55440f9954ff352254ff0d6654c5ed865497707f5476faa35473c18d547039965462dc16543448ec5428944e53fc7ba753e2c52953d97e9e53c41afa53b93c0053b74a9a5340ee3e533c509852e892b352dc176d52dad34452bede4352b4673a52b0a2c652ab4345529265b752411d3d52382d575235187251bcb13351a7b9e0517d032a516161f9515b62375149e0dc512a4ed8510ba27b
  | 7, 11 => 0x600c5bfc5fe8db155fbf91bb5f5fcfd65f57bf115f13bdfb5e7a70745e4496a25e2af37d5e2937315e21f32a5e087dba5e0501665dfd2e695dfc1d035ddd22a35dd1ec855d934a9a5d8657255d342b2c5d2a089a5d2039a05cfebcf85cd237385ca815a85ca43d9c5c911fb65c8b7c2c5c6039bc5c5f392f5c5e381e5c480e295c09abb45bff5dc45bf9ce315be9bf4c5bc1c96e5bb8ca865ba8fc525b1d13735af9d14a5af582115ae63bb05ac05dc05a82492a5a742d195a6ac51a5a659f515a4a07d05a3f1ea55a25d2055a1bef285a0c3c9e5a04736659c7dc1a59c2aa3759aaf6c4598bd1275913de8958b6388d586b5a9a5843081a582cb8af5810bbf3
  | 7, 12 => 0x68631a7e681828b067f3e59467e462e867dfa94067cd33ea67be211367626fc1675cdf69675bbe4b6747949567429e446706b16a66fc8cd366c92d0466b9bbb666b227d966a7d9e9669ef61266896a496681a9d26667be1c66504a6966028f3c65f834e665d8a34865a3f96a65a24d6f64e4a61b64cfb056647e3e52640ea7736401096263d7187c63cf13e5637b8abd6368653463598c06631af7e962ed7c3f62ece91062c37339627dd0fd6279d81662707a826248593a6236c44d62369c916235c91762270064620cfb8261e3510b61c4ca0961ba7c19615329cb610e0eaf6105ed1760fee28360b4ef9f60b0a06660927ba86062c174603d677f6039df88
  | 7, 13 => 0x6fb0790f6f8996a36f669a066f10b4086f0d31046f0990db6ed9ebf36ed12c216e93a4626e8a7b306e7d7d3d6e6c0d696e6463096e295eb96e0474926e0351376dff6f096dee6d9f6debdad26ddd217a6dd475796db19ede6da50fba6d8d4b056cf2dada6cf2899a6cec92016cea09f46cc2c48c6caf56a56ca2f2a26c895a616c30ddd46c15587f6bdcf7d26ba464f66b99a8e66b93c19d6b7f01cc6b5c883c6b34f9f16b2975c86b12ba756b05c4486ac05b686a9942516a91573a6a7ae5b86a7750716a71bd546a5e80fa6a5d6d8d6a395ca76a09992e69fb154c69e49a5869d17f0b69a438c76989a0f6698375266931d89668fdd11e6884795d687ffb5a
  | 7, 14 => 0x77967ecd77919002778082467777657a776d562d7756b3d077353d237713c9a176f2570576bc47ef76a42ad476a18abe769aab27768628ac7671f94a765476527620981f761b00327603029975e5f45875b65fd375ae762f759330d2758df98c758401bd75517b82754a76b374ffc07c746eb095743fe7a9743ee0ce7415c8647377417d736600f4733c206d7332ee94733226f37321822a7318b35072f9c64672da02b872cc7d5d72bce2ca729ad50472395a887219f05b71d1ec5d71be60867199e6aa716ac3be713c407e7118804b70e66c6970abd6ca709007b3708f8134708c04e0706a167b705eacfd7047e444703d20ac702d52ec7005c00d6fe18a42
  | 7, 15 => 0x80b0623380980f6f8096d1e380761e00806bd0108059dc058056f254804fcc11804e435680427f478040ebe580229c2b7f6643967f61f45d7f0d5c5f7f05c65f7eeebb767ec36c387ebd748f7e4275977e3cba347e1cc0b37e0913087dd0fff87da3ab0a7d89fc987d7f39fa7d6c15fc7d475ee27d0d2faf7cfb892e7c6de0167c315e367b92d5907b7562417b7057057b6994847b4e4f277b4e07a07b3f20127b35e3317b303ff87b0f8c157ae2c92f7ada59fa7aa8781e7a9ebdb07a9af9cf7a94adbc79f31e1879a807f879945916797f781b7929a61479241d7178a679a97895210d7887574277fcaf7477f6ef0277ebec5c77e914aa77d838fe77d0a064
  | 7, 16 => 0x88252de2880cee8687ef607b87de59af879154e7875bae168706894b8702df3686e9adc286d476138698f62586916997868b433b8676cf7186721e10866db57286543c5d8647bd1d8645f2558626579e861c2e0f85fcbcd385caad4c85c8c0fd85ad787d858b45548576cc7384a2a9738496e31e848f9194847892e48469c0f98466bb7884554d6184518e928429fe2384219e82841b593183e9904a83bdb7d783b3d10983af9dc383a1def08395fa128378f9e6836fb2f68327345183004e4082f8a7a782efe28682d3d6e18284bb3982688dbc82649a208246d528823ec0d78211b84281aa4a178196be408168d1ec816145a28159c9f0810d294c80d89b06
  | 7, 17 => 0x9110daea90fb7e4b90faa97290f0952e90cb4452901c17b58ff4cb5b8fee5acd8f7be49c8f4736618f212ce38f203fe48f0e14ce8eef412e8eb58f5f8e7b99f28e4e612b8e441ff08e112fb38e0f87228e0bc07a8de4625f8d817df48d5841f38d4c72af8d44168d8d38fc838d32f1478d2a907c8d2739828d1a424e8d126c0d8ce2921b8cd964bb8cd3e6e88c8f94688c4661908c3351a28c0003358bd8affb8bd3b9018bbf66068b313f378b2418278ac96ee18ac43c358a98c17e8a4515948a344baf89f3052f89d827e989c6a16e898c180c895e5123895177728949df098923114b891a45a488f0527d88eecc6488dc4f8288bb6c958850a225884a06e7
  | 7, 18 => 0x99ed0e1c99a96ef699a7df6a998ff080998af3f999686414995eda82993a6305991a769d98f0df7498d629059893ca4f9886f9ef9852573a981f8bc4980bffed97b87b5b979656a29746750497248a2996ec295d96dee70596cc2a19967f0342966c1a70966ae86f965daa899631d63d95d7360a957fab2195738f3a9569810e954ffe07950e31d49508a4849506cb2f94e3145094e1a58794b8725694b4569094b35c5a93ff3e4593c53f1393b4f316938c263b936f971a93455bfa933652cc9334d6a19303171f92d8abfa92cbdb9a929a15789274984b9270e2399248a43491c827d091bbdcff91945fd9917bd6349172b7249148ac6d913362cd9113a2ba
  | 7, 19 => 0xa2d128c4a2c6791ca2685d91a25e0fa1a2493ff3a23c6f93a21f608aa1d88848a1d49452a1bba7cca1af4b50a17419bfa1588327a15433eea147638ea13492f3a0ea9daaa0e0fb07a0dff563a0c97d86a0677c75a02cd5eda01da0619ffb52999f73db939f4f3b7b9f34cacf9f2e7a269f2dd7079f28fb8b9f017de09f0120089ef5815a9ee672889edd66de9e176ecb9dede79d9de7e4dc9dbfc3e49d833d0d9d1992669d12b76f9d020e569d01cba69cf785229cbc98229ca0039b9c8253ef9c5450049bb5e8569bab27c59b8fb2109b7673659b0e5f319b0d9c679b02a3d69ac401eb9a8db0ae9a74c3bf9a552cae9a383f6a9a1ae87b99ffa31e99f07409
  | 7, 20 => 0xab951a5aab40e85fab3fa912ab392a54aafa63baaaf7b587aaf188d2aa9420a4aa5056b2aa4ecee6aa1d5a1ca9c19100a94deda7a93de178a93d9ef2a92d2baba92d13a9a92cf8e1a91b56bda8f88e46a8b65b9da8b2df49a82e5aaba825773ca816a15ca7f0e008a7c9973aa7501816a72c84faa71a47eba6f165d1a6d67604a699e0a7a6572f44a6478cf2a638dc61a626a7f1a5d3210ea5a23351a58839a3a5151a39a4ecc3c0a4d55030a4d3afe8a4cde5cda4c9cd0ba4536275a44f2b4aa411b0a7a3f43a8ba3ea7307a3ca4d55a3c1b847a3b8d0d9a39daa41a38c8de9a38b0130a3492895a32f15fba328886ca31ddd0da3120dc9a2ed63c6a2d4b0bb
  | 7, 21 => 0xb4011cebb3dd09e5b3a34628b35d48eab350a29bb30c7f63b303634bb2df2d80b2cbb00fb2bd83e3b2b0923cb2754e97b25f9167b25cfa5ab2115aa0b20e5746b2050e1db1aff503b1935d20b151df95b12b313eb12a34c6b0f9b8a0b0c2fb64b0b93c27b0aca727b096b845b0512fabb044a1abaff6235baff3f7a7afdf39f1afc067caafab6cc1afa095e0af93b330af7d8e39af24759caef1076aaea20834ae322b3fae0157b3adf88a58adc0bf04ad89a750ad71511cad5428b2ad4b0565ad0468fbacbd1471aca1dc05ac9d4b7eac942925ac65e7a8ac5bd2c7ac375525ac2ccb35ac16f3faac124d99ac09fd55ac099234abdf3a6dabc4f88baba17a17
  | 7, 22 => 0xbc0d280cbbf1e2afbbe8989fbbe2b39abbe2090bbbcee53bbbc864ccbbc40b66bbc1c455bb3418a8bb144307bb0557aabace1b3bba97ccefba8f6825ba7e2584ba621ccbba50a5e2ba0ae387b96d10c6b9509c4ab94cd0e8b948e646b938b495b9375b9fb9000e94b8d73c9cb8be81a0b89a4bd5b88eb957b88b3d03b85cbcd7b84bc6d0b8328c42b82415ceb7c9759bb7ad1ebbb7a1f54db78e6097b777c4cfb754e947b739b4d9b710088cb6def6ceb6d0dfbbb6bd53e4b6a69621b6717681b643162fb62bb33ab6149251b5a4d64fb57b861fb56e394bb5678a0cb55bb435b5582c3eb5179399b4d2b738b4b13997b4ac0da2b4a22ac5b45d2689b4098ec8
  | 7, 23 => 0xc4c43004c490a242c41bf71ac4198dc8c3ede37cc3cac7d9c3931b8dc3455f8dc3418c63c33e8f23c33e592bc3376a2fc3246cf4c31dbbbfc313fc70c306bda2c295c503c1ef4465c1dda3bfc1dcdf04c1d2ac37c19d0f9bc187f59dc18604b2c17eeb3fc1609695c15d3254c15ab574c148890ac1417b0cc138de42c1322c55c1275bc5c0f35f99c0b3447cc0ad224fc05b6139c047c27ec0365b7ebfe2099ebfd91259bfb78c9abf9f4a40bf96f89dbf7ad17dbf6b8354bf55ebf3bf16cc31bf0ab204be749380be3316a8bdefc212bdd7fd38bdc78934bdb67b22bda6d551bd816734bd71a336bd49aed6bd2c47f6bd1d9028bc53f60abc4588b9bc21c0af
  | 7, 24 => 0xcd3d5fe9cd3327f0cd2dcdf1ccf1fc32cce9f518ccc7157fcc496e56cc478247cc2d2ebecc057ca9cbedf5bbcb8678e9cb66181bcb48f4f9cb214f4fcb176c72cac3a190caafaf11ca9d48a3ca67c5dfca4884d2ca3e3972ca2017aec9dbe0cfc9bb3a42c945605bc92ddc4bc909674cc8f9ad78c8af9a56c861f688c860ef47c8605c18c820d431c813aa97c7fe377ac7d6f5bac7adb006c7a59af4c7383d11c72e71cbc7185bc7c6db6c58c6ca3cd4c67ed741c639282cc61e73d1c5c6048cc5bbbe75c59b4121c5797a11c57107dbc56630fac5602b4ec55a2346c5469705c5464492c537b917c5321e52c53154c8c526a1a9c51ee278c506b13dc4d737db
  | 7, 25 => 0xd40d082cd3d7d611d3c8e790d3bef083d39c51fed3984e2ad382c7acd3628d8ed30e7a80d303e4a1d2cd0fbfd2c617f7d28c1497d275bea4d2625f3ad24a3b68d240b5b8d22da76ad229cd8fd202a09cd1d9204fd1b12bfdd1a91410d17678aed1516c83d140e82ed130158dd124ce39d120e6c4d10e4e51d0f9b3c2d0e5cc5ed0e5aa67d0a80a6fd088a228d06336b0d05c9b48d0563805d04e8caed02833bad01640fcd0100f4bcfeac9e9cfcce651cfc44362cf47edd7cf407144cf11eb18cf03fb04cf007eb0cefcf6b9ceaf5402ce860bb7ce7e379bce4e1258ce143b7dcde70b48cdd53e1bcdc71827cdb60cafcda6858acd886acdcd679067cd57d5f0
  | 7, 26 => 0xdb5ed6a3db57c61adb2d59dedae8fa02daa84752da78f9f4da706628da222d67da17b84ad9ec8cf9d9c766add9c529f5d9bea2ced9baf25ad99397fcd98405e5d969bdaed92f797bd8d973fcd8c49050d8c31f4cd8c02ba6d8af9375d8495b0fd839d49cd823e535d8034276d7c464a3d7c0e84fd7b888aed7a57b10d7a28d68d79fc674d761f70dd74fbb92d74b9fccd739dc77d72631afd71006a7d7081d77d6ecf6dfd6e6c563d659e249d6586272d64c5e49d633f60ad63069a2d627f433d606e056d6037abbd600ba5dd5c560ccd582a74bd5723b89d52267b9d515bb5fd4fca1f7d4c61c2dd4a2d1cdd46da0e1d4650458d43ee6d4d42dbc0fd42cda16
  | 7, 27 => 0xe3784443e36cade1e353018ae2dbfd61e2a5312be2446f84e2443485e2326e0de2279065e2269ec9e1db0a1ce1a96f2de19c86b9e16d110ee13de105e12bb335e1233439e106372ce0f8803fe0dd078ce08e32fbe06c77bfe02ea024e0277a65e01c9ac7dff0c459dfdf8bdfdfdd4bbcdfc005fcdf9914e2df7e4a35df6f9a27df565032deea97d0dec7a533de8b973fde471fb8de1a2cf5ddb64af7dda7b50cdd8a017bdd7ee344dd749ccbdd455094dd42a0f7dd2554b7dd191330dcd10660dcc2863adca588b8dc9f5b07dc7f5a22dc7605b3dc3e8f5edc3a1f75dc18f796dbef145fdbbbd8b2dbb49797dbb380bfdba99926db8b9fa6db8828b0db80e385
  | 7, 28 => 0xe9d2a346e9c8c069e9a35f3de99d712be96eb876e95de944e95d0352e93e7fe9e8f425c6e8f24772e8ec6ceee8eb90d0e8e546cfe8d9930de89db55be88de3d0e878840de83f33b2e7f9ecdfe7ed8c62e7e545a2e7e1bd1ee7d186bee7cf96f2e7c77049e7bf7392e7afec39e7ab016fe7962871e7889a4fe776c717e74bdd42e73c13c8e6c04563e69c1567e668c321e65905a8e5eb0704e5e99108e5d3c32de5d309aae5b081b9e5a54dede592816be574d706e571dfcee53031e4e5131811e4f43369e4d7559fe48cc53ee485ba91e4802607e47c4251e4793967e44b8c35e44924d3e43dce63e3fe676ce3e840e8e3d9d697e3c85480e3b02d3ce38db4d9
  | 7, 29 => 0xf19ff405f180fe26f14c2303f13ad71bf11a2739f0ec4dbef0e6f45bf0ca90eaf0b3f493f0a4b23ff09c7637f05a6807f008d9a9efeb3a30efc2f81cefb6620fef7bc3b0ef48a8e2eec41471ee9850eaee8a32feee5c41c7ee587d50ee0f2c2aee0badebedf7bc3aedc8dd90edb5ee6dedb54efbedb4ffc6edb1d2a7edaa811fed8b6665ed8889f2ed853575ed828e9eed7f06a7ed784389ed4a3ecaed279227ed0e748aed0991efeccc383cecb5e121ecb0f16cec8630b2ec6d1331ec4e636dec1a5c24ec18f9fbec0c0acfebea2dceebcdba36eba62559eb50b2f4eb1ba777eb135492eacb7e44eab6c049ea5ac554ea4dbb54ea2c7e8ae9f35729e9d6bf0c
  | 7, 30 => 0xf8652d4af85763bff8534844f84907b6f7bb82e7f7aedcd5f7a652a3f79fce03f78849f3f78595cbf72f5007f6be1b59f6b5523af65173b6f64e45d9f642f83df6316362f61f19a7f5ff47bdf5ed20b0f5bb2721f5a8419df588df73f554cd1ff54a3d88f5353541f523895df51cf3faf50b5f9ef500ba11f4ba130ef4b52652f4a16f80f494a606f48dc47df47c8197f47418e3f469caf3f417d57ff4162c1df3f424f1f3e928d1f3c09ea2f3a0b23af39be306f38df48bf3667e36f3643e79f343574af342bbfbf3127b3bf3008de2f2f19ae5f2d5091bf2cf0fadf270447af264f621f2536c16f2366f09f21c923ff1ee5b8bf1e2f85af1d41850f1ad0c05
  | 7, 31 => 0xffe836c7ffba6adbff9b55d6ff8e5b83ff5f177aff54216aff3f7254feff169ffeb054cefea3eab2fe8e9fb3fe8323fafe70aea4fe499c0dfe3e28e3fe21d7a1fe204b9ffd9c6aa0fd903369fd8d0b63fd5aec58fd576461fd0886c5fcb48e90fc792c06fc6db308fc67ec09fc5978d2fc09642efbe22eb8fb9fd784fb764576fb449628fb228e94fb21b90cfb0a1cb7fb0291e7fafe024efaa3dbfefaa06856fa72eb9afa6d2ca9fa4ff806f9edf692f9deadd5f9c52fa7f9c1622cf9a04097f99d1572f992519bf97bbcf7f976400af9573119f93ddf5df928661ef926833ff8e4b3acf8d869e2f8c94348f877473af86e9ce7
  | 8, 0 => 0x1149201a1134d98b10fb98ac10cf47f7100673930ff72b020fd78a7a0f8b0a810f43a3cf0ebf39420dc84fe20dadfa5a0d1f0d050ca67d530c96cc030c8c6ab90c5d09e50c51f0e90c3965cf0bfe0a830bb540450b0609310ab35a530a944c7d0a924d050a7c280e0a7b81a90a79ceff0a6e173a0a1fa6d609de22d1099d41000958a75709362f25090539cd072f7f9a06eb5efe068504fc0630f1ee0542e9eb05133d1404c0635404782a160430c5bf03c5ab72039fa6b50383e8be034fb32f0335e21d030b9f2e02c61e3b029f3d030280728c0207384501dbcf08015567130149a9e5012c952501203cb5011ae94c00dcd76100c2c4c70028e6e600274461
  | 8, 1 => 0x207f55312073dbac20413c611f6c42e51f598dcd1f233dd11f1de2f31dca0a4a1da0ad9c1d7eda631d6cc1251d29cf891d12c60c1cf51ab41ceb37d71cb620801bfa5e071b7a5e6c1afe2ed51acd78dd1ac0a6871a8a871e1a69146e19d9378519cec22119adf7131962940719532120194af0fa191da051190c087619056fde18f6971718d249fc182316f117beeb92179e925316fa6d0e168f19c115ecdf7b15c9f8f41566e6f21526407d14e4c6381472a59a143b447a13e03d4013d5d67113b9b29913b0aa6913a62290139e092c13741cbf136e7e03133beb4813172ba712afea6012859ef0127e0843120d0f3e12034bf411f2fca411aa665d11a74fbc
  | 8, 2 => 0x2e1d54c32df04a142de250752dc2dfc42d8fa4172d85324f2d5db3a82d0125432ca599e42c6412602c54b4db2c11e6672c07c3d52b7606152b6edaf12b61d0852b57d14a2b1fd4852ae1f8ba2adb030f2a92cbe42a4383fa2a23fcd82a134ad929cf964b299e18fb2993b03c29488055292cd5a028e43b1e28d33cda28c93b4a286ba29d27fb74ab27b71d74279ef90527700177263c19f42629e4ba2617efd52603f20d2592bbe82591e646252c39f925050bbd24bbdf5924582c8423d66c0123d4433c23c8f7f12386ef39237cdf75230d28dd224ab559224067692192b39b213adaef211ed87820e76f1520d7c66920d53b2f20d44a15209f6777209a6c6e
  | 8, 3 => 0x3cd658e83c82caf53c5b53ff3c1a0eb13bef7fd43b772aa23b6409d33b20111c3acd677c3ac240543ac0c3fa3ab9038339c157c73969f3d63958a0f3394fb8b4392c4c5d38b5980338066d9637db8c59379bce5137933a5537839df33758d8c136c21e2336703f8936650291362d840b360b263135d682b2351f28e73517af4534f24128346eef693415ef49340a2dc333fa8a6f33ec113e33c660013380ffa732d3b47832b0d2f1327bf05332624d2e326090e23242a89b321af59831f8b32431e4c1ee31caa44b31b11721316461b0315b8c3831579351313616a930f8a76830ef0df930be63352f407caf2efa42272ee480802ecb0af82e8161812e5ad0f4
  | 8, 4 => 0x4d654bd94d4d1ae64d4a10db4d1f0d0a4c976bcf4c197ce34beff0934b7de2204b4f885c4b1f15314ad6c4c94a80849f4a3e12424982a83a48c49ed048812873485d335648262bfc4824f9f147aa8650479eb2bf4747e7a847311ff74729fcca4719203d467d24f3462e36a1460f732745c7f0564553225e454ab35b451c491b44cc331244a1f9124464ac9d44474d23443d19be43a7e3b54340ea8c4328eb01431145a44273a13c423aaae8422334834210a9cf41f729fd41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4123d2d440bb7374404bf1993f6bf1183f565a033f3c68383f236fb03ea9d6383e8e344a3e70b6583dc259163d421e44
  | 8, 5 => 0x5d2be6265d2578a05d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c83f2055c5f392f5c1482955c09abb45be9bf4c5b104e755abc8ed05ab1743c5aaf22835aa50f235a659f515a5db14f5a3189ca59ae26245975dd8458d9d41758afec9558627f1a5843cc1457fe302e57273c375709eed656cab36256bc14ea55802c59555817c9551bf51d54faa4b65497707f5459f5dc53af9a6d536d36bc52f4ce4052d9dbb352c7434052b0a2c65288adbf528778155259d3f651e8ca4851b693ab5132e2df4ff417044fd860234fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974ece85e74ea4dd984d8b8bdc
  | 8, 6 => 0x6be59fe46bdfc9916ba28d866b6945db6ab6de616ab65cf36aad1ab569a020e96990f250698745fb6905f1de68cac95767e462e867c38335679d2e7c66b9bbb666a83bea66a00faf66963696668492776633c4bb661c891c65ac0cb865a9e55465a3f96a65a071736589e6d0657e3cb165386bc5650d018564f452d7648b31c7642c250c640b0b21637cf86f62ece91062e4a8246256236e623d59bb61c4ca0961aab76f619d587e6170563461437d3a6119ebcc610b409960de9ed75ffebdc45fe8db155fd157055faa0f485f42f66a5efb95e65ed814615ec4e5225e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d934a9a5d5a6afc
  | 8, 7 => 0x79925e63796de2c779413ee278bbf1df789c2ad678684b4e781bbe88781b5a2d77f911f877cf2def7780824677666fac7761408c775fe21d7703944876f5200b768099a4768084537656ba3b76104223760a403575ae762f75a3384475846a72757993917546e97a7506df3b74b982d1749a9120744b2fc67433b9e77432ac4a73f2d57473effae773d6544573c806ee739aba4d736600f472f0848b723112c2712eded371246430709f29e0709007b36ffb47d66fed42076efb5b9c6ecbe70b6e9f6f316e6463096def1a866ddf9bf86ddf391b6dc9ac696d7021b16d0443e06ce1db266ccba2d86c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c
  | 8, 8 => 0x873abcfc873a7812869920c38679d8ee863e8dca85e9baae85ac8cf985618e7784a4eb09848e7339846c584a84554d618429fe2383cb0ce18379858d8335bccb82af41db82912c538245fc6c81a96b4a81825f1681544ac580f8674380bf2f298096d1e3808328c380761e00805cdfa18059a2528040ebe57fdacc907fc58d287f4e6f717f4caa8d7f1449e07eb1fcf27e66cd0b7e439ce07e29b6107e29734e7dbe67387cc8d37b7cacc4a47c5cd0ed7c5b23ec7c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47a915ed17a7d51517a72d5957a4a86af79eed83c79eac4a479e4cdcf
  | 8, 9 => 0x971b78fa971576b396bfd52d969dce769631d63d95f6170295b644f09575775e955b5d4694ba15be946db52f943c37c09430861d9403e07a93ef512a93b4f316936e5d7d931d62d092e0a5cc92b76c1d925f47ca92586433924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090bb5efa904481bd9016997d90063eec8fe15a178fd5b8278f9deae28f7e85b78ebfc4d98d8d8c8c8d7050208d217f1f8cf9d90f8cf5db518ca131358ca08ee28c39ef2c8bfe1f158bf9ac1f8bd8affb8bd5dd3d8b313f378af104c38addefd28abc432d8a80765f8a59084f8a31c075897f98c8896abc1d891d8b73890870db887fc3178836d17687d44ae6878f7c00
  | 8, 10 => 0xa54897d8a51d260fa4df6420a4df4548a4bc5e18a493f4f9a408e3d7a3bc95ada34944c9a2dc573ea2b5914ca2ac0e11a2856c09a2685d91a230c1eda22ad984a1f93924a1b7ccb9a1227608a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fabd1cf9f7083209e7fde839e57715f9ddc40279d99e6009d7dd3be9d74f3089d5b548d9d4346a79cf9dcd99c702a6a9c5450049c35912b9b6022589b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a6434249a24df759a1f04419a1ae87b99f3538199eba47299e605dd99d191d899b0d3c2995f26dd99563c299953801d98e75f9c98d6290598a02c339856c76d980b9786973ed5bb973e1753
  | 8, 11 => 0xb398956eb38e477eb36f1e86b359fd8cb3491b5db3294770b2fefee4b2eae545b2b08fa7b288bb04b2846bcbb2716118b270e6dfb21132e4b1c7f7b8b1b9b89cb1935d20b1902a73b1835a13b12b8a76b0ba412eafe6373aaed3962eae320383adeac070adb40031acfa78fdace34454ac857047ac6a2aeaac0707d9abd6dc81aba938e9aba72f48ab8343f3ab5143c1ab18fe74aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa57ed2baa3c91dea9dcb0daa9c4022ca9a9ef92a9167427a8a06769a89c5e09a87d0737a7b45779a7451c10a7325707a729c84aa707e295a6c36e48a69ea38aa699b8eba6762c30a6478cf2a641cd3da6132c8fa5979a20
  | 8, 12 => 0xc41d1915c3edbbc0c397ce49c35c2706c33e8f23c31a71ffc2f82f95c25b793ec24a4dcbc249bed2c2054b3fc1c7c6d9c1c2c016c1666d39c162c2b1c1162fb5c0b1d38bc01f313fc007f3c7c004294ebf344d4bbea0b357be9151c1be3cff8dbdadf2e6bd919daabd678d02bd29a123bceb6dddbca76cc7bc61b383bc4588b9bc2f8825bc0d280cbbec2fc5bbd8456ebb73ec4ebaf6b536bac7e909ba926bc4ba7e2584ba6412eaba5dd02cba304ae5b9dbbcf5b9a9397fb94a71c2b917cd8fb91526ddb8a6039ab89cf869b82415ceb7f3667ab77b7096b777c4cfb7304f88b6e81122b6d8d75bb6b87180b6ad522db68da774b54ee1f2b43e4dd5b3a73663
  | 8, 13 => 0xd2239776d220727dd2093797d1bae1c4d18f0176d170931fd134612bd0c5d5bfd0a58c92d0198869d01640fccfeaf2a6cfe6e6c3cfe6bf07cfa4cb5dcf7e006acf3c511ccf1e1ca8cee4c0d7ceac2f17ce88a557ce791111cdfdc547cd996ed9cd75390ecd3d5fe9cd12eb77cc9d3fa7cc1e29fccb9ed109cb56f0a8cb0bf4d2cb078035caada87dcaa8a944ca6f605dca68ec72ca247a61c9a9074bc9819739c9723d2ac95ae30ec9544dabc93813c2c8f9ad78c8df9adec88e04d1c87dfbd2c8755623c8056c20c7d6cdfec78ef939c74fc98cc749d4ecc6b13515c666052ec665ab70c5abd77cc5abd254c57e8c6bc56e85b2c520b378c4fea445c4c3a943
  | 8, 14 => 0xe3db6be9e3ba066ae39c45fae2699555e1b418c1e17f6a1ee15a8946e11b01c6e0839152e02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4df7e4a35df632782df333469df3041e7df14aed6deea97d0ded08536dec9a6b6de635fcdde2301cdde1a2cf5ddcd7784dd836026dd2676c2dcdb46dbdcae7700db9cc1d4db22e5a3db1011a3dadfddefda8f37fada67937eda3bba91d980a4dad965f631d96314cbd92f797bd909a4cbd8bf007fd8a058a1d866e599d76b586dd7575791d744e4e4d64c5e49d5a17579d56e1b5dd56a2110d54d50f2d4f91132d4950c5cd46d5c29d4289873d4029aa7d3261dd9d303e22ad2ef3c3dd2e7ae7fd271b2e9d22da76a
  | 8, 15 => 0xf42ebc7ef412b20ef2d80fa1f2b86089f29d48ebf2806609f1b3c92ff1714c2bf16dda4df1585dc2f1551f9cf0fd7c3cf0fa02bdf0ca0198f0c94cbff09436ceef8f5aa1ef83ac5cef56e089ef463ff4eee682d4ee9ef714ee43f5cfedaebc5ded529dd5ed4cb68cec4d3744ec49cb77ec02065ceb9a0147eb6e52dfeb5d2db6ea804462ea6795b4ea5ac554e9f35729e9dfcb52e9c11186e9b0e5b2e98d012ee955a311e90c618ae8b74285e857eb01e7b46f4be7ab06f8e7ab016fe7a23e5ee7919837e6c9add1e6b6c017e646e807e60659a2e5e6e061e5d309aae5b3348ae59bb07ae548998ee5439b84e5427ecae4fa4eb6e4ee52bee48b24f7e3e7eb29
  | 8, 16 => 0xffdc5800ff42f187ff27f417fea82cddfe4a5a22fe1aa226fe02d276fde618fefdcbb131fdae81a5fd8f0165fcfd74c7fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb21b90cfaea3f8cfa3b72c5fa15893bf9499722f9305a69f8213c27f7e6f7f4f7705476f6ba45b7f65a6128f5fca222f5d284e5f5b7f4c5f589f083f52ca743f51cf3faf50052a3f4ea3e47f4c26ffbf4a87c20f43ab31c
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35e7a48b85c4f4d0e52b0a2c64d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f71acd78dd19d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00fcf0fcf0f8f0f8f08800880088008800fc00fc00fc00fc00cc00cc00cc00cc00f8f0f8f0f8f0f8f08800880088008800ffff0000ffff0000ffff0000ffff0000fc00fc00f800f8008800880088008800ffffffff000000000000000000000000f0f0f0f0f0f0f0f00000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0f0f0f0f000000000cccccccc8888888888888888888888888888cccc8888cccc8888cccc8888ccccfaf0faf0faf0faf0aa00aa00aa00aa00fcf0fcf0fcf0fcf0cc00cc00cc00cc00fa00fa00fa00fa00aa00aa00aa00aa00fafaf0f0fafaf0f0aaaa0000aaaa0000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 2 => 0xfffffffff0f0f0f0000000000000000000000000ffffffffffffffffffffffffffff0000ff000000ffff0000ff000000cc00cc00cc00cc00cc00cc00cc00cc00aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa03ff03ff03ff03ff33ff33ff33ff33ff55555555555555555555555555555555ccccccccc8c8c8c88888888888888888
  | 0, 3 => 0xffffffff888888888888888888888888cccccccc000000000000000000000000ffffffff00000000ffffffff00000000ffffffffffffffff0000000000000000fcfcfcfcfcfcfcfcccccccccccccccccf0f0f0f000000000f0f0f0f000000000ccccccccccccccccccccccccccccccccff00ff00fa00fa00aa00aa00aa00aa00
  | 0, 4 => 0xfc00fc00fc00fc00fc00fc00fc00fc0088888888888888888888888888888888aaaa0000aaaa0000aaaa0000aaaa0000f0f0f0f0f000f000000000000000000033333333777777777777777777777777ffff0000ff000000ff000000ff000000ffff0000fafa0000aaaa0000aaaa0000fcfcfcfcf8f8f8f88888888888888888
  | 0, 5 => 0xffff0000ffff0000ffff0000ffff00ff00ff00ff00ff00ff00ff00ff00ffff00cc00ff00cc00ff00cc00ff00cc00fcfcfcfca8a8a8a88888888888888888ffff0000ffff00008888000088880000cc00cc00880088008800880088008800ff00ff00ff00ff000000000000000000a8a8a8a8a8a8a8a88888888888888888
  | 0, 6 => 0xfafafafafafafafaaaaaaaaaaaaaaaaaa800a800a800a8008800880088008800cccccccc888800008888000088880000f0f0f0f0f000f000f0f0f0f000000000ff00ff00ff00ff008800880088008800cc88cc888888888888888888888888880f0f0f0f0f0f0f0fffffffffffffffffffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 7 => 0xff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000f0f0f0f0f0f0f0f000f000f000f000f0fc00cc00fc00cc00fc00cc00fc00cc00f0f0f0f0f0f0f0f08080808080808080ffff0000ffff00000000000000000000aa00aa00aa00aa00aa00aa00aa00aa00cccccccc880088008800880088008800
  | 0, 8 => 0xc8c8c8c8c8c8c8c88888888888888888cc33cc33cc33cc33cc33cc33cc33cc33aaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffff0000ffcc0000ffff0000ffcc0000ffffffffff00ff000000000000000000ffffff00ffffff00ffffff00ffffff00ff000000ff000000ff000000ff000000ffff000000000000ffff000000000000
  | 0, 9 => 0xffffffffff000000ffffffffff000000f0f0f0f0f0f000000000000000000000f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaa00aa00aaaaaaaaaa00aa00f000f0f0f000f0f0f000f0f0f000f0f0ffccffccffccffccffccffccffccffccff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000
  | 0, 10 => 0xffffffffffffffffff00fc00ff00fc00ff00fc00ff00fc00f0f0f0f0f0f0f0f0f0f000000000000088008800880088008800880088008800cccccccc00000000cccccccc00000000ffff0000ffff0000cccc0000cccc00008888ffff8888ffff8888ffff8888ffff0000cccc0000cccc0000cccc0000cccc
  | 0, 11 => 0xaaaaaaaaaaaaaaaaaa00aa00aa00aa00ffff0000aaaa0000aaaa0000aaaa0000cccccccccccc0000cccc0000cccc0000ffffffffffff0000ffff0000ffff0000ffff0000000000000000000000000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8cccccccccccc0000cccccccccccc0000
  | 0, 12 => 0xffffffffffffffffffffffff00000000cccccccccccccccc0000000000000000f8f8f8f8f8f8f8f88888888888888888f0f0f0f0f0f0f0f00000f0f00000f0f00f0f0f0f0fff0fff0f0f0f0f0fff0ffff0f0f0f0f0c0f0c0f0f0f0f0f0c0f0c0f0f0f0f0f0f0f0f0c0c0c0c000000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00
  | 0, 13 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000330033003300330033003300330033000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f33333333333333333333333333333333eeeeeeeeaaaaaaaaaaaaaaaaaaaaaaaaff00ff0000ff00ffff00ff0000ff00ffffffffffffffffff888888888888888800000000ffffffff00000000ffffffff
  | 0, 14 => 0xffffffff00000000cccccccc00000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffff000000000000000000000000000000ffffffff0f0f0f0fffffffffcccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000050505050505050555555555555555558888cccc8888cccc8888888888888888
  | 0, 15 => 0xfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf08800cc008800cc008800cc008800cc00ffffffff00000000f0f0f0f000000000ffff0000ffff00000000ffff0000ffffaaaaaaaaaa00aa00aa00aa00aa00aa00bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaa8888888888888888aaaaffffaaaaffffaaaaffffaaaaffff
  | 1, 0 => 0xff00ff00ff00ff00aa00aa00aa00aa00ffffffff00000000ff00ff0000000000cccccccccccccccccc00cc00cc00cc00cccccccccccccccc8888888888888888fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000ffff0000ffff000000000000ffffffff00000000cc00cc0000000000fffffffff000f0000000000000000000
  | 1, 1 => 0xffff00ffffff0000ffff00ffffffff00ff0000000000ff00ff000000000000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffff00ff00ff00ff00ff00ff00ffff0000ffff0000ff000000ff000000ffffffff00000000ffff00000000000033ff33ff33ff33ff33ff33ff33ff33ff
  | 1, 2 => 0xf0f0f0f0f0f0f0f0f000f0000000000000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fff00ff00000000000000000000000000ffffffff00000000aaaaaaaa00000000ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aaaa0000fffffffffafafafaaaaaaaaaaaaaaaaa
  | 1, 3 => 0xffff0000ffff0000aaaa0000aaaa0000ffffff00ffffff000000000000000000aa88aa88aa88aa88aa88aa88aa88aa88cccccccc88888888cccccccc88888888cccccccccccccccccccc0000cccc0000ffffffffaaaa0000aaaa0000aaaa0000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0ffffffffcccccccccccccccccccccccc
  | 1, 4 => 0xffffffff00000000ffffffff000055005500550055005500550055005500aaffaaffaaffaaffaaffaaffaaffaaff03ff03ff03ff03ff03ff03ff03ff03ff000000000f0f0f0fffffffffffffffff00ff33ff00ff33ff00ff33ff00ff33ff8888cccc888888888888cccc88888888aaaa8888aaaa8888aaaa8888aaaa8888
  | 1, 5 => 0xfffffcfcfffffcfc0000000000000000ff00cc00ff000000ff00cc00ff000000cccc3333cccc3333cccc3333cccc3333ccffccffccffccffccffccffccffccffff00ff00aa00aa00aa00aa00aa00aa00cccccccccc00cc00cccccccccc00cc00ffccffccffccffcc0000000000000000f0f0f0f0f0000000f0f0f0f0f0000000
  | 1, 6 => 0xff00cc00ff00cc00cc00cc00cc00cc00ffffff00ff00ff00ff00ff00ff00ff00ffffcc00ffffcc00ffffcc00ffffcc000000000000ff00ffffffffffffffffffffffffffaa00aa00aa00aa00aa00aa00fcfcfcfcfcfcfcfc0000000000000000aaa0aaa0aaa0aaa0aa00aa00aa00aa00f0f0f0f0f0f00000f0f0f0f0f0f00000
  | 1, 7 => 0x55550000555500005555000055550000ff00ff00ff00ff00ff00ff0000000000ff00cc00ff00cc00ff000000ff000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff000000ff0000000000000000000000fffff0f0f0f0f0f0ffff000000000000ffffcccccccccccccccccccccccccccc
  | 1, 8 => 0xffff0000fffffffffffffffffffff000f000f000f000f000f000f000f000ff00ff00ff000000ff000000ff000000aaaa0000aa000000aaaa0000aa000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffff000000000fffffff000000000cc00cc00ff00ff00cc00cc00ff00ff00
  | 1, 9 => 0xffffccccffffccccffffccccffffccccfffff0f0f0f0f0f00000000000000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc003030303030303033333333333333333cccccccccccccccc3333333333333333c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c300000000aaaaaaaaaaaaaaaaaaaaaaaafffff0f0000000000000000000000000
  | 1, 10 => 0xf3f3f3f3f3f3f3f33333333333333333cccccccc33333333cccccccc333333330f0f0f0f0f0f0f0f0f0f0f0fffffffffcc88cc88cc88cc88cc88cc88cc88cc8877773333777733337777333377773333fffffcfc00000000fffffcfc0000000000ff00ff00ff00ffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff
  | 1, 11 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa00008800cccc8800cccc8800cccc8800cccc44444444444444444444444444444444ffffffffff00ff00ffffffff0000000000ffff0000ffff0000ffff0000ffff00fffff0f000000000fffff0f000000000cccccccccc00cc00cc00cc00cc00cc00fafa0000fafa0000aaaa0000aaaa0000
  | 1, 12 => 0xff0000ffff0000ffff0000ffff0000fff0f0f0f0f000f000f000f000f000f000ffffffff0000000000000000ffffffff000000005555555555555555555555558888cc888888cc888888cc888888cc88ffffffffaaaaaaaa0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0faaaaaaaa888888888888888888888888
  | 1, 13 => 0xffffffffff00ff00ffffffffff00ff000000ffff0000ffffffff0000ffff0000ffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa88ff88ff88ff88ff88ff88ff88ff88ffcccccc00cccccc00cccccc00cccccc00f0f0f0f0f0f00000f0f0f0f00000000000ff00ffff00ff0000ff00ffff00ff00f0f0f0f0f0f0f0f0f000f000f000f000
  | 1, 14 => 0xffff0000ffff0000ffff5555ffff5555aa000000aa000000aa000000aa000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaaaaaa88888888aaaaaaaa88888888ffffffffffccffcc0000000000000000aaaaa0a0aaaaa0a0aaaa0000aaaa0000fffffff0fffffff00000000000000000
  | 1, 15 => 0xfff0fff0fff0fff0fff0fff0fff0fff033333333333333332222222222222222fffffffff0f0f0f0fffffffff0f0f0f00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0affffffffffffffffff00ff00ff00ff00aa00aa00aa000000aa00aa00aa000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 2, 0 => 0xffffffffffff0000ffffffffffff00008888aaaa8888aaaa8888aaaa8888aaaa33333333333300003333333333330000fffff0f0ffff0000fffff0f0ffff0000ffffffffffffffffffff0000ffff0000f0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000ffffffff0000ffff000000000000ffffffffffffffffffff
  | 2, 1 => 0xffffffffffffffffccccccccccccccccf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffff0000000000ffffff0000000000ffffffff00000000ffffffffffffffffbbbb0000bbbb0000bbbb0000bbbb000055505550555055505550555055505550fcfcfcfc00000000fcfcfcfc0000000000000000ffffffff0000000000000000
  | 2, 2 => 0xff00ff00ff00ff00aa00aa00aa00aafafafafafafafafafafafafafafafafac0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff000000000000fffffffff0f0fffff0f00000000000000000fffff0f0fffff0f0fffff0f0fffff0f0f0f00000f0f00000f0f00000f0f000000f0f0f0f0f0f0f0f0000000000000000
  | 2, 3 => 0xccccffffccccffffccccffffccccffffaa00ffffaa00ffffaa00ffffaa00ffff00ff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaaf0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0ffffffff00000000ffffffffffff0000
  | 2, 4 => 0xaaffaaffaaffaaffaaaaaaaaaaaaaaaabbbbaaaabbbbaaaabbbbaaaabbbbaaaaffcc0000ffcc0000ffcc0000ffcc0000fffffffffffff0f00000000000000000ffffffff00000000ffffffff5555555500ffffff00ffffff00ffffff00ffffffaa00ff00aa00ff00aa00ff00aa00ff0088aa88aa88aa88aa88aa88aa88aa88aa
  | 2, 5 => 0xff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ff00ff00f000f000ff00ff00f000f000ffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffff0000fafa0000ffff0000fafa00000000000000000000fffffffff0f0f0f0ffff0000ffff00ffffff0000ffff00ff
  | 2, 6 => 0x555544445555444455554444555544440000000000000000f0f0f0f0f0f0f0f000ff00ff00ff00ff55ff55ff55ff55ff00000000ffffffff00000000ccccccccffffffff000000000000ffff00000000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffffffccccccccffffffffcccccccc
  | 2, 7 => 0xccccccccddddddddccccccccddddddddffffffffffffffffff000000ff000000ffffccccffff0000ffffccccffff0000aa00aa00aa00aa00aaaaaaaaaaaaaaaaffffff00ff00ff00ffffff00ff00ff0000000000ff00ff0000000000ff00ff000000ffff0000ff000000ffff0000ff00ff00ff00ff00ff00ffffffffffffffff
  | 2, 8 => 0xff00ff00ff00ff00f000f000f000f000ddddccccddddccccddddccccddddcccc00ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe000f0f0f0f0f0f0f0f0f0f00000f0f0000fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00
  | 2, 9 => 0xfffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000000000000000000ffffffff0000ffffffffffffaaffaaaaaaffaaaaaaffaaaaaaffaaaaf0f0f0f0f0f0f0f0c000c000c000c000000000000000000000ff00ff00ff00fffffffffffafafafa0000000000000000aaaa0000aaaa00008888000088880000
  | 2, 10 => 0xccccccccccccccccccccffffccccffffffffffffaaaaaaaaffffffffaaaaaaaaffffffffffffffffcccccccc00000000ffff0000f0f00000ffff0000f0f00000aaaa0000aaaa0000aa000000aa00000055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500
  | 2, 11 => 0xffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00ffff550000005500000055000000550000000f0f0f0f0f0f00000f0f0f0f0f0f0000babababababababababababababababa0303030303030303030303030303030300000000ffffffff55555555fffffffffcccfcccfcccfcccfcccfcccfcccfccc
  | 2, 12 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffffffffff0000ffff0000ffffaaaaaaaaaaaaaaaaaaffaaffaaffaaffbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffffffff00000000f000f0000000000088cc88cc88cc88cc88cc88cc88cc88ccffff0000ffaa0000ffff0000ffaa0000
  | 2, 13 => 0xffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccffffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc0000ffaaffaaffaaffaa0000000000000000
  | 2, 14 => 0xff00ff00ff00f000ff00ff00ff00f000ccccccccffffffffccccccccffffffffffffffff0000000000ff00ff0000000000003333000033330000333300003333ffff0000ffff0000fcfc0000fcfc0000f0f0f0f0f0f00000f0f00000f0f00000ccffccffccffccffcccccccccccccccc0000000000000000ff00ff00ff00ff00
  | 2, 15 => 0xaaffffffaaffffffaaffffffaafffffffcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f000000f0f0f0f0f0f00000f0f0f0f0f0f0000ffff0000ffff3333ffff3333ffffaaaa00aaaaaa00aaaaaa00aaaaaa00aaffffffffffffffff00ff00ff00ff00ffff00ff00ff00ff00ff55ff55ff55ff55eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee
  | 3, 0 => 0xffffffffffff0000ffffffff00000000ccffccffccccccccccffccffccccccccaaaaafafaaaaafafaaaaafafaaaaafafaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffffffffff00ff00ffffffffff3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00
  | 3, 1 => 0xfffff0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000003333333333333333ff00ffffff00ffffff00ffffff00ffff00000000ffffffff00000000aaaaaaaa0000ffff0000ffff0000aaaa0000aaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ccccfcfcccccfcfcccccfcfcccccfcfc
  | 3, 2 => 0xffffffffffffffffaaaaaaaaaaaaaaaacc00cc00cc000000cc00cc00cc000000cc00cccccc00cccccc00cccccc00cccc0000000000000000ffffffff00000000ffccccccffccccccffccccccffccccccffffaaaaffffaaaaffffaaaaffffaaaafcfcfcfcccccccccccccccccccccccccff00ff00ff00ff00ee00ee00ee00ee00
  | 3, 3 => 0xaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaee0000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00ccccccccf0f0f0f0f0f0f0f0fffffffff0f0f0f0ffff0000ffff0000ffffffffffffffffffffffff00000000ffffffffff00ff0055555555555555554444444444444444ffffffff00000000ffccffcc00000000
  | 3, 4 => 0xf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ccccccffccccccffccccccffccccccffff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffff0000ffff0000ffff0000ff000000ff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccff
  | 3, 5 => 0xaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f000f000f000f00ffffaaaaffffaaaa000000000000000000ff00ff00ff00ff00000000000000000000ffff0000ffff0000ff000000ff00ffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 6 => 0xffffffff00000000ffffaaaa0000000055555555555500005555555555550000aa00aa00aa00aa00aa000000aa000000ffffffffffccffccffffffffffccffccccfcccfcccfcccfcccfcccfcccfcccfc00000f0f00000f0f00000f0f00000f0fff00fff0ff00fff0ff00fff0ff00fff0ffffccccffffcccccccccccccccccccc
  | 3, 7 => 0xf0f0f0f0f0fff0fff0f0f0f0f0fff0fffff0f0f0f0f0f0f0fff0f0f0f0f0f0f00000ffff0000ffff5555ffff5555ffffffffffffffffffff0000000000ff00ff33333333333333333333000033330000ffff0000ffff0000cc000000cc0000008888888888888888aaaaaaaaaaaaaaaaffff00f0ffff00f0ffff00f0ffff00f0
  | 3, 8 => 0xcc00cc00cc00cc00cc00cc00cc00cc0000000000000000ffff0000ffff0000ffffff00ffff0000ffffff00ffff0000ff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000ff00ee00ff00ee00ff00ee00ff00ee0033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00
  | 3, 9 => 0xf0f0f0f0f0f0f0f0f0fff0fff0fff0fffafafafafafafafa0000000000000000ffffffffcccccccc0000000000000000ffffffffffffaaaa000000000000000033223322332233223322332233223322fff0fff0ff00ff00ff00ff00ff00ff00cc00cc00cc00cc00cc000000cc000000f0fff0f0f0fff0f0f0fff0f0f0fff0f0
  | 3, 10 => 0xffff0000ffff0000ffaa0000ffaa00000f0f0f0f0f000f000f0f0f0f0f000f00fffff0f0fffff0f0ffff0000ffff0000ff00f000ff00f000ff00f000ff00f000ccffccccccffccccccffccccccffccccf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ffff0000ffff00ffffff00ffaaafaaafaaafaaafaaafaaafaaafaaaf
  | 3, 11 => 0xffff0000ffff0000000000000000ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000fcfc0000ffff0000fcfc0000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ccccccccccccccccffffffffffffffff
  | 3, 12 => 0xff00ff00ff00ff00ff00ff00cc00cc00aaff0000aaff0000aaff0000aaff000000000000ffffffff00000000ff00ff00aaaaffffaaaaffffaaaaaaaaaaaaaaaa33333333330033003333333333003300fffffffffff0fff00000000000000000f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0f
  | 3, 13 => 0xffffff00ffffff00ff00ff00ff00ff00aaaafafaaaaafafaaaaafafaaaaafafa0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000bb00bb00bb00bb00bb00bb00bb00bb003333333300000000333333330000000000000000ffffffff00000000f0f0f0f000330033003300330033003300330033
  | 3, 14 => 0xff00ff00ff00ff00cc000000cc00000055445544554455445544554455445544aa00aa00aa00aa008800880088008800000000ff000000ff000000ff000000ffa800a800a800a800a800a800a800a800aaaaffffaaaaaaaaaaaaffffaaaaaaaabbaabbaabbaabbaabbaabbaabbaabbaaffffccccccccccccffffcccccccccccc
  | 3, 15 => 0xff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffffffffff00000000ffffffffccccccccff00ff00ff00ff00ff00f000ff00f000ff00aa00ff00aa00ff00aa00ff00aa00ffffffff00000000eeeeeeee00000000ccccccccccccccccddddddddddddddddaaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee
  | 4, 0 => 0xfffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00ffcc00cc00cc00cc00cccccccccccccccc88888888aaaaaaaa88888888aaaaaaaaffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffffff00000000ffffcccc00000000
  | 4, 1 => 0xaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffffccccffffccccffff0000ffff0000ffccffccffccffccccccccccccccccccff00ff33ff00ff33ff00ff33ff00ff33aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffff000f000f000f000f000f000f000f000f
  | 4, 2 => 0xffffffff00000000fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffffffffff0fff0fff0fff00000000000000000ffffffff00ff00ffffffffff00ff00ffaaaa0000aaaaaaaaaaaa0000aaaaaaaa00000000cccccccc00000000cccccccc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cffffffff00000000fff0fff000000000
  | 4, 3 => 0xfa00fa00fa00fa00fa00fa00fa00fa00fffffffffcfcfcfc0000000000000000fff0fff0fff0fff0ff00ff00ff00ff00aabbaabbaabbaabbaabbaabbaabbaabbffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ffffffff00000000c0c0c0c000000000
  | 4, 4 => 0xffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ccddccddccddccddccddccddccddccddffffffffffffff0000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 4, 5 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffffaa00aaaaaa00aaaaaa00aaaaaa00aaaa54545454545454545454545454545454ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffffffff00000000f0f0000000000000ff00ff00ff00ff00ff00ff00aa00aa00
  | 4, 6 => 0xff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc000000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0fcfcfcfcccccccccfcfcfcfccccccccc55555050555550505555505055555050
  | 4, 7 => 0xffff0000ffff0000f0f00000f0f00000ff00ff00fa00fa00ff00ff00fa00fa000000ffffffffffff0000ffffffffffff00000000000000000000ffff0000ffffff00ff00ff00ff00fa00fa00fa00fa00aa008800aa008800aa008800aa008800abababababababababababababababab0000ffff0000ffff00ffffff00ffffff
  | 4, 8 => 0xffff0000ffff0000fafa0000fafa00000000000000000000ffffffffff00ff00cc00cc00cc00cc008800880088008800fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfcfafafafaaaaaaaaaaaaaaaaaaaaaaaaafffffff0fffffff0fffffff0fffffff0f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfc
  | 4, 9 => 0xffffffff00000000ff00000000000000fffff0f0ffff0000ffff0000ffff000000ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000cccc33303330333033303330333033303330ffffffff00000000ffffffff33333333aa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffcccc0000000000000000
  | 4, 10 => 0xaaaa0000aaaa0000aaaaaaaaaaaaaaaaffffffff00000000cccc000000000000fffffffffffffffff0f0f0f00000000000000000ffffffff00ff00ffffffffffff03ff03ff03ff03ff03ff03ff03ff03333333333333333300000000000000000000000000000000ffffffffffff0000cccfcccfcccfcccfcccfcccfcccfcccf
  | 4, 11 => 0xaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffffffaaffaaffaaffaaffaaffaaffaaffaa5555555555555555555500005555000055555500555555005555550055555500aafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff
  | 4, 12 => 0xffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcffaaaaaaffaaaaaaffaaaaaaffaaaaaafafafafaaaaaaaaafafafafaaaaaaaaa00ff00ff00ff00ff33ff33ff33ff33ffffffcccc00000000ffffcccc00000000fffffffff0f000000000000000000000
  | 4, 13 => 0xfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0aaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000faaafaaafaaafaaafaaafaaafaaafaaaffccffccff00ff00ffccffccff00ff000000000055555555000000005555555500000000000000005555555555555555
  | 4, 14 => 0xfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0aaaaaaaaaaaaaaaaffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ffffffffccccccccffffffff00000000ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeefcfc0000fcfc0000fcfc0000fcfc0000
  | 4, 15 => 0xfff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffffffffffffafafafafafafafafffffffffff0fff0fffffffffff0fff033330000333300003333000033330000ffffffffcc00cc00ffffffffcc00cc000f000f000f000f000f000f000f000f00ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 5, 0 => 0xffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0
  | 5, 1 => 0xff00ff00aa00aa00ff00ff00aa00aa000f0f00000f0f00000f0f00000f0f0000fff0fff000000000fff0fff000000000fafafafa00000000fafafafa00000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffaaaa00000000ffffaaaa00000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 5, 2 => 0xfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000ffccffcc00000000ffccffcc0000000000550055005500550055005500550055fafa0000fafa0000fafa0000fafa0000ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 5, 3 => 0xffffc0c0ffffc0c0ffffc0c0ffffc0c000005555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000fff00000fff00000fff00000fff00000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccffccffccffccffccff00ff00ff00ff00
  | 5, 4 => 0xffffeeeeffffeeeeffffeeeeffffeeeefffffffffffffffffffff0f0fffff0f0fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffccff00ffccff00ffccff00ffccff00fffffffff0f00000fffffffff0f00000ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00
  | 5, 5 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0ffccffccccccccccffccffccccccccccfffffffffffffffff000f000f000f000ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcffaaffaaffaaffaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000
  | 5, 6 => 0xffffffffffffffffffffffffccccccccffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0ffaaffaa00000000ffaaffaa00000000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0fff0ff00fff0ff00fff0ff00fff0ff00fffafffafffafffafffafffafffafffa
  | 5, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaa30303030303030303030303030303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc0503001400c0b02801400c0502401400c0800801400c0701801400c0501001400c02004004
  | 5, 0, 0 => 0x881404c010014070642100400500c070800100140301c1f0001e500c070380100141d00c050101c500c0706c0c00540301c1401001500c1a0641805d41600c0504c0050541404c0100140304c1200400500c050440100140301c1000400500c0703c0e00540301c0d004005
  | 5, 0, 1 => 0x74030140907140301430004005014130bc010014030382e00400500c2d0980100141600c0703800500c070b0010014070200e0ac01500c080a8010a54030142800400500c050980100140309c2600400500c14028010014030142500400500c1404c0109140301c23004005
  | 5, 0, 2 => 0xc07020200054030143900400500c080e0010a541d00c050301c50740302c0a07140301c0b0dc01500c050d80100140301c3500400501c0d0bc010014030d01404c01500c080383300540301c3200400500c070681005d4030641800400500c070a80100143100c07038015
  | 5, 0, 3 => 0xc0706c0900540301c0e0ec01501c080d4010e940301c3800400501c0e0bc0100140706819084175
  | 6, 0, 0 => 0x1d00c080641807180000c4a05013004006000220201904c010a580000c2d064130040060001d12448064130e980000c07064470040060001d00c081181307180000c070644500400600008064250b8010e9800074440201404c1c60001d00c080501110d8001084106413004006000400fc08064130f98000c40301c190c001600003064130b83d005800074030f0080981c6
  | 6, 0, 1 => 0x570740301c0803980007403158080981c60000301c550641300580000c07068190941760001d00c2d020540718000740301c0e0700060000301c53098010018000c40301c1404c0160001d09c081481307180007407020511401c6000410201404c010e980013c400201404c1c60000301c0f0641100580000c07064130044e60001d00c4d0504c0718000744b050130bc1c6
  | 6, 0, 2 => 0x1d00c1404c63071800074031881404c1c60000301c080d41c00580000c070646104c0160000301c6004c0100180000c070645f004006000070200d0bc1c00580001c080645e0043a60000301c5d04c01001800170070641316c0060001600c0703c1904d80000c0706c390040060000301c190300100180000c070645a0040060000301c191640100180000c0716013004006
  | 6, 0, 3 => 0x301c1a0642605d80000c0703c131b00160000301c191ac0100180005803020190e429600057074030141300180000c6a0201904c1c60000301c081a40e00580000c0805025004296000030200504c6807180019c0301c080380160001d054080502507180001c08148130046660000301c191940100180001c19094010e80060000306c0504c0100180001c1904c2f190016
  | 6, 0, 4 => 0x301c1904c74001800074071cc131c80060000302014098010a580007415020140981c60000301c191c40100180001c22064130040060001d01c080342f07180000c080e46c0042960004001c08160130f980007407020700bc1c6000031341404c1c00580000c070646f0040060000303c1904c2e0058000740301c080401760000301c131b8010018000740301c0d1b41c6
  | 6, 0, 5 => 0x301c1409401001800074030501307024600003020191ec010a580000c071e86c004006000070681904c2f05d8000740309c081e41c600007064370bc0100180000c07064780040060000301c1904c0109180000c081dc7604c66600007064250bc01001800074030201404c7560001d00c4d05039071800074030501310c0060001d0544d0501307180007403020050d81c6
  | 6, 0, 6 => 0x7064260bc0100181d00c411fc081501c70000301c1a0501305d80000c070640a004006000030200504c1c00580000c190e4010a40060001d01c081f82f07180000c071f4190e400600003050131b4010a580000c07050370040060001d01c08064131f180007403014250700060001d0541404c6d0718000580301c190e40060000301c0b04c010018000000301c0e004005
  | 6, 0, 7 => 0x70205d04c010e9800074831041404c1c60008201c08064250058000740309c260700060000301c080346807180001c080382f0700160000301c391b00100180000c08050300042960001d00c140281c00180000c08050540042960000302014204130a580007415020141501c600008050130bc010a5800074030201404c8060001600c070641300180000c070386d070016
  | 6, 0, 8 => 0x1d2281904c2900180000c1904c2e0040060001d00c050a01c00180022407020190943a60001d00c050981c00180000c0804c88004296000570740309c0809980007415020132201c60000301c131b00100180000c1904c870040060000301c080e01c00580000c860208504c2960001d00c080143907180000c0704c840040060000301c140980100180000c190e42e004006
  | 6, 0, 9 => 0x301c0f06425005800074070200e0bc1c60000301c1a0649005d80001c080646f0043a60001d0201404c8f07180000c07098010006660000301c190380100180000c070647b0040060001d00c080502510d8000740301c0e1b41c6000152384d064130718000c40301c190e40160000301c08038010e980007403234080641360000301c8c0641307180000c8b05013004006
  | 6, 0, 10 => 0x57074030b40809980005408050131a01c600007050130bc0100180000c0725c1904c0160009600c070201904d800074032541904c1c60000322c1904c9400180001c190946d0043a60001d00c4b05013071800074030b4260700060000301c0824c0e07180000c0706492004006000030208504c010a580001c190c02f0040060000301c1b0440100180000c0706491004006
  | 6, 0, 11 => 0x1d00c1404c4309180000c07014130040060001d00c4d0501310d80007441064132780060000301c192740100180000c07270130040060001d01c9b04c3a00180000c070649a0040060001d014130bc1c001800074071489904c6660001d00c080502610d80000c07050300040060001600c0706c1300180000c07260130001e60000301c14150010018000740301c261c8006
  | 6, 0, 12 => 0x1d00c1404c6d10d80028c0301c1a0641360001d00c08098a207180007407020a10bc1c60000306c130b80100180007449064130e80060000301c1904c6400580001c08050250043a60000301c1928001001800074030209c21c1c60001d01c080642105d80001c1904c9f0040060000301c132200100180007415020141301c60000301c080341c00580000c0703c19098016
  | 6, 0, 13 => 0x1d00c3405013071800074080342e0bc1c60001d00c080505410d80001c081dc5204c6660001d0201404c2f10d80000c0805013004a960001d00ca80501307180000c0721413004006000030647604c0100180000c070d01904c0160000301c080386807180001c080641329c1c60000301c192980100180000c07064a50040060001d00c08098a407180007403134140441c6
  | 6, 0, 14 => 0x400fcb0064130718000740301c08098af6000150201404c1c005800074030201322043600003014131a01c00180000c190e46d0042960001d00c272641307180000c071f4190440060000301c0f06430005800074032b8080981c60001d01c082b4130718000580301c190440060000703c1904c2f00580000c072b01300400600003020192ac010a580000c8e020aa04c436
  | 6, 0, 15 => 0x1d01c082709f07180000c072a8130040060000301cb804c0100180007403020b70981c6000032d81904c0100180000c070446c0040060001d2d4410202607180000c0703c1404c016000b4074030201404d800020190e42f00429600003020192cc010a5800224070209b04c3a60000301c08098012c980000c860201404c2960000301c192c40100180000c07068190e4176
  | 6, 1, 0 => 0x301c7d04c6c001800074071481300066600057074070200d0bd8000580301c131b00060001d09c080982f07180007403020130481c600003020140e4010a5800224490201904c3a6000030201404c012e980007415020140e41c60001d01c0d0bc1c00180000cb901c1904c0160001d00c080141107180000c190442e0040060000702019244010e98000740309c261b41c6
  | 6, 1, 1 => 0x3020c00986807180000c070641f0040060000702019268010e980000c7d064130b80060000301c192fc010018000740301c0b0dc1c60001600c1904c2e00180000c08050130042960003100c070641100580000cbe0201404c0160000301c190a001001800074032f4080981c60001d00c050d81c001800074150201404c1c60001d01cbc064130718002ec070201904c1c6
  | 6, 1, 2 => 0x1d05408050c407180007403020141304360001d00c2d0986d071800074b5104081501c600057074031341404d80000c070201f0701e60000301c1930c0100180000c131b02e004006000310580301c1904d80000c07308260040060000301c192ac0100180000c070200e070016000c1104080641307180000c08050131a04360004001c08064250f980007403020192cc296
  | 6, 1, 3 => 0xc701c080642500580001c1904c2f0040060001d01c080649a0e980007403014130040060003100c0704c6c0058000742d020260bc1c600003238080501310d800074031fcc60981c600007064390bc0100180000c0504c1c0040060000301c1b0940100180000c070200e0042960000301c192cc01001800100072c05804c1c6000033141904c0100180000c070c00e004006
  | 6, 1, 4 => 0x220201404c1c00580001c081cc130047260000301c080646500580000c0706c280040060001d00c073281307180000c0706c260040060000301c1904c3d00580000c07050130040060001d00c050e41c00180000c27020261a01c60001d00c080641805d80000c07050390040060003100c1904c2e00580000c07064300040060000301c193240100180301c1904c01320007
  | 6, 1, 5 => 0x1d01c08148132c9800344030201404c0160001d00c080641334180033c071cc13004006000070645204c0100180007403134140941c60000301c1904c01339800074031fcc61501c60000301c9b04c0100180000c070205307c1c60000301ccd04c0100180000c080501310c0160000301c133300100180015c1d00c080141360001d00c070201332d80000c0702023070016
  | 6, 1, 6 => 0x1600c070642500180000c192942e0040060001d088080501307180007407020190841c60008622808064130a580000c86020190e42960000301c1a0641105d80007403020140e4436000031241904c0100180000c2d020261a01c60000301c1904cd500580000c073501300400600003238080644c10d800074150201404c4360001d01c0834c2f0718003480301c080981c6
  | 6, 1, 7 => 0x301c082709307180007403134140981c60001d00c080342e0718003680301c1904c17600003020d904c010a58000580301c190dc0060000301c1b0c00100180000c07064d80040060001d00c080501310d80000c071f4190940060000301c0f0643900580000c07064900040060001d00c083002607180000c0704cd70040060000301c083581307180001c1b04c2f004006
  | 6, 1, 8 => 0xc50201904c010e980000c07064e00040060000301c1937c0100180000c081d8130046660000301c251b00100180007407020de0bc1c60000302014044010a58000740301c1b0241c60000301c193740100180000c070644c0040060000309c080981c005800074070346d0bc1c6000dc00c080501300580007415020140441c6000032b0130b801001800074080641336c1c6
  | 6, 1, 9 => 0x1600c070200e071800074030201921ce26000030681904c2e05d80000c070200e004006000031041404c01001800058030201404c2960000301c7d0642600180000c190dc2e0040060001600c070642600180022808064130042960000301c1a04c6c05d80000cbe020190e40160001d00c08014250718000740301c1904ce1600003064250b80100180000c070dc6c004006
  | 6, 1, 10 => 0x1d00c4d0505407180000c070201904ce560000301c191e40100180000c070645e0040060001d1341404c2f07180015c1d00c070200d60000301c190240100180000c070986c0040060000301c19390010018000740309c080981c600007064780bc0100180000003014130040050001d00c070341c00180007407020e30bc1c60003100c070642500580007403020140281c6
  | 6, 1, 11 => 0x1d228e8064130a5800074e70201904c1c6000030200e0b81c00580000c07020260047260000301cd904c01001800100070201937c3e600003218080645f0a580000c8e020190e44360001d00c080142807180000ce6050130700160001d00c080142607180000c070647a00400600015238080641310d80000c2d0202607001600007064110bc0100180000c190982e004006
  | 6, 1, 12 => 0x30fc1904c0100180000c07098010001e60000301c130380100180007403014110700060001600c070643000180001c7d064130bc0060000301cea064130058000580301c193240060001601c1904c2f00180000c07050110040060003100c070642600580022407020191bc3a6000410201904c0127980000c08064133a41c6000070209b04c010e980007403134132201c6
  | 6, 1, 13 => 0x1d00ce60501307180000c07064ed0040060000704c6c0bc0100180007415050130700060001600c0705013001800074030b4080981c6000490201904c010e980007403020143b01c60000301c080a81c00580001c8a064130040060001d00c130481c00180001c080342f1a01c60000309c1904c0100180000c073ac130040060001501c1904c0100180033c0301c26004006
  | 6, 1, 14 => 0x301c0e0700100180000c07020320700160001d0200504c2f071800074070201927ce260001d00c080382e071800064130b82f00400600057074150201404d800074ee01c080641360001601c08064250e980000c07064130040060000301c301b00100180000c19014130040060000305013004290018000740309c081501c6000030201917c010a580000c071f41404c006
  | 6, 1, 15 => 0x3050130b8010018000c407064130bc01600007020251b0010e980000c07064f30040060001d00c08050133c980034403020190e40160001d00c0706c0c07180000c07064f1004006000031341404c68071800074410201904cf060001d00c07050040718000740301c0e0040060005700c070200e005800074071209b04c3a6000ef00c1404c0100180000c190c02e004006
  | 7, 0, 0 => 0x1d00c080e46c0b81c70001d00c07064780700070000301c08064c90700170001d3e408064133e01c700c070201904c1c004c880001d01c08050780bc1c70000301c081dc131b01c70000301c080648104c1c70001d3dc070201904c1c70001d00c41020143d81c70001d00c073d4131b0007000070201904c2f0700170001d00c07020190e41770001d00c07050111b41c70000301c0806413004b270001d00cf401c1904c1c7
  | 7, 0, 1 => 0x5700c070207d0641370001d2d4410201904c1c7000570740301c192641370001d00c07064133f01c70005707407020190942f70001d00c0804c871b01c7000ef074031341404c1c70001d00c07020192ac1c70001d00cfb064131b42970001d01c08064130bc3e70001d01c190dc2f0700070000301c0806430070017000160740301c1904c0070001d00c0804c872101c70001615c0301c080641370001d00c3f020193e81c7
  | 7, 0, 2 => 0x301c1904c6d0042970001d00c07020133f81c7000570740301c080647870001d00c073ac131b41c7000fd00c07068190981c70001d00c070200d0bc1c70001d00c08064b704c1c70000301c08064390043a700003020191dc130b81c70001d00c071e86c0700070001d05407064131b41c70001d00cf5064130b80070001d33c0301c261b41c70001d00c3f064131b41c70000301c08050390700170001d00c071f41904c007
  | 7, 0, 3 => 0x1d00c07050250700070000301c131b01c004007000570740301c0f0641370001d00c0804c6c0b81c70001d01c8a064131b41c70010100c070201904c1c7001000740301c080641370000301c08064dd1a01c70000301c080644c1a01c70001d00cff318131b01c700003020ac04c2e1a01c70001d00c27064131b41c70001d00c070201904c1770001d01c08050110bc1c70001d00c0804c840b81c70001d00c08050260b81c7
  | 7, 0, 4 => 0x107100070201937c1c70001d01c08065060bc1c70000301c08064df1a01c70001d33c07020260bc1c70001d01c131b06d0bc1c70001d0fc08064130bc1c70001d00c0702c130700070000301c08050130700170001d00c07020134141c70001d41007020190941c7000570740301c081e86c70001d40c07020191bc3a70001d3ec08064130bc297001020740301c190941c70000301c080946c1a01c70001d10841020190981c7
  | 7, 0, 5 => 0x1d00c0704c6c0040070001d00c07020194281c70005700c07020131b0017000070201904c2f00429700003064130b81c0040070001d00c07424080981c70001d00c070201404c3e70001d00cc50201904c1c70001d00c1404c6d0702970001d00c070201904c8070001d01c083ac130bc1c70001d00c07050370700070001600c070201904d0870001d00c2d020190981c70001d00c07020300381c70000301c08064130043a7
  | 7, 0, 6 => 0x1d020c6050130bc1c7000570740301c190986d70000301c08064300042970001d434410201904c1c70010c15c0301c080641170001d00c070640a0700070010700c07064130040070001d00c072c0190441c70001d00c070201942c1c70001d00c8b0201904c2970001d00c070201b0941c70001d00c07020192cc1c700003020190942e1a01c70001d00c190e41c0a4007000570740301c080502570001d09c08064130bc1c7
  | 7, 0, 7 => 0x6700c0703c1904c0170000310408050131a01c7000ef07403050131b41c7000fd00c070681904c1770005707403020190e42970001d00c1904c2e0040070000301c1904c1c0051070001d00cbd0201904c1c70005700c08064130b80170001d00c270210f04c1c70001d00c08318141501c70000301c08064110710870001d01c190982f0700070010c00c07064131b41c7000570740301c1904d0e70001d064131b42e0bc1c7
  | 7, 0, 8 => 0x8300c07064131a01c70001d00c08064ec0b81c70001d00c08050540702970000301c08334130700170001d01c081e00d0bc1c70001d01cc2454130bc1c70001d01c08064130bc1c70001d01c08064521e41c70001d20c071041904c1c70001d00c071fc081501c70001d00cfb0201404c2970001d00c070201904d1470001d0201404c2f0702970000301c08064130051370001d00c080982e0706670001d44807444190941c7
  | 7, 0, 9 => 0x322407020191bc1c70001d01c48064130bc1c70001d00c07020251b81c70001d00c07020190c01c70001d00c070e46c0700070001d00c080641345c1c70001d01d160201927c1c70006700c07020190440170001d01c1904c9f4381c70001d054070201404c1c70005707407020190982f7000ef00c8e020190941c70000302019300131a01c70010720c4001c1904c1c70001d00c3f0201404c1c70000301c0826c13070017
  | 7, 0, 10 => 0x1d00c191d89904c1c7000ef07408050130bc1c70001d00c07064f31b41c70001d00c07020194781c70001d00c08064134741c70001d00c07064134701c70001d01ce8064130bc1c70000000c0706c130040060001d01c080651b0bc1c70001d01c8a0201404c1c70010c01c08064130bc1c70001d00c270201404c1c70000301c08050130042970001d00d1a064134641c70003100c07064130700170011800c070201904c1c7
  | 7, 0, 11 => 0x1d00c0704c840700070001d00c0705026070007000570740301c080e46c70001d00c190e42e070007000ef07403020141501c700007020191e02f1a01c70001d00c08318132201c70000301cc2064130040070000301c191dc130700070001d00c1404c6d0b81c70001d00c082b1200b81c7000cf01c081cc130700170000702019148130700170000301c190446d1a01c70001d01c0847c131401c70001d20807020190941c7
  | 7, 0, 12 => 0x301c08064791a01c70001d00c07064451b41c70001d00c070201904d2470001d00c0804c880702970012300c070201904c1c70001d10808064134881c7000ef00c8e020aa04c1c70001d00c07020194841c70001d00c0704c6c0700070001d00c1904c870700070001d10841064131b41c70001d00c0706413278007000310740301c1904c0170000322c0706413004007001020740301c190981c70000301c080986c1a01c7
  | 7, 0, 13 => 0x1d00c070201b0981c700007020190442f1a01c700003020190982e1a01c7000fd01c1a064130bc1c7000570740301c0804c847000570740301c080502670001d00c2d064131b41c70000301c08350130700170001d01c08064f30bc1c70001d00c08065270b81c70001d00c07020190944370001d00c07064390711070005707403020190e42e70005700c07020191dc1370001d00c07020194981c70001d00d250201404c1c7
  | 7, 0, 14 => 0x1d00c070201b0a01c7001290740301c080641370000301c08064250040070001d00c08064760441c7000570740301c0804c6c70001d00c1904c2e07000700057074030201904c8770000301c080647a1a01c70001d00c4a050131b41c70001d40c07020190443a70000301c0843c130046670001d0201404c2e0bc1c70001d4a0070201904c1c70001d00c071201404c1c70001619c0301c08064137000031240806413070017
  | 7, 0, 15 => 0x1d00d2d020190e41c70001d00c0714c261b41c7000310740301c190e41c70001d00c7f3181904c1c700057074033fcc60641370012c00c070201904c1c70012b00c070201904c0170010c15c0301c0804c6c70001d00c072c0131b01c7000ef07403020132201c70001d01c080641323c1c70001d4a8070201904c1c70001d00c073a01404c1c70000301c19094680700070001d00c08050540b81c70010c00c070201404c1c7
  | 7, 1, 0 => 0x107100070201904c3e70001d0b408064130bc1c70005700c07064130040070000301c08064131a03e70000301c190dc680700070001d01c0804c9f2101c70001d00c070641307110700057074030201904c2e70001d44807444190981c70001d00c080649d0b81c70001600c07020190941c70001d00c08270130b81c70001d00d2f0201904c1c700003020192942e0700170001d4b80301c1904c1c70001d01c08064450bc1c7
  | 7, 1, 1 => 0x1d01d32064134c41c70001d00c07020ac0441c70013000c0714c131b41c7000ef00c8e020190981c70001d00c070981c0006670001d12808050130bc1c70001d00c07020aa04c43700000074070200d0bc1c60000301c081f4190941c70001d01c08064520e41c70001d01c0804c9f1b01c70001d0201904c9f21c1c70001d00c07020133301c70001d00c07064990941c70005700c07020190946870000301c0804c6c071087
  | 7, 1, 2 => 0x6700c07020131b00170001d01c0814c260bc1c7000030201904c2e0710870001d00c0804c880b81c70001d00c071209b04c1c70001d01c080646f0703a70000301c08050111a01c7000fd00c070681404c1c70001d00c07160131b41c70001d00c08064134d41c70000301c08064134d01c70000301c08064134cc1c70005707407064131b42f70010c15c030201904c2e70001d00c07020261b81c70001d00cb0064130b81c7
  | 7, 1, 3 => 0x1d01c080645204c1c70000322407020190441c70001d108410201404c1c70001d01c08064134e41c7000033ec08064131a02970010215c1d00c070641170001d00c0706c11070007000570740301c080986670001d00c070645a1b41c70013815c1d00c080643970001d00c07020194dc1c7000ef00c8e1341904c1c7001020740301d360641370001d00c07064591b41c70001d00c0703c190941c70001d0201904c9f0b81c7
  | 7, 1, 4 => 0x1501c08064131a01c70001d00c0821413070297001071003f0201904c1c7000570740301c080653c7000cf00c07020261a01c70000301c131b06d1a01c7000030fc08064131a01c70013001c0814c130bc1c70001d00c08064a00b81c70000301c08064dd0700170000301c080644c0700170001d00c070645f1b41c700003020ac04c2e0700170001d00c49020190e41c70001d4ec03020190e41c70001d00c08050134e81c7
  | 7, 1, 5 => 0x10710007020190e41c70001d00c070641350c1c70001d00d42020190e41c70001d00c07020190984370000722808064131a01c70001d504070201904c1c70001d00c080654004c2970000309c08064131a01c70001d00c070213f04c1c70001d01c08160130bc1c70001d01d3e0201904c3a70001d00c2d0201404c1c70000301c080946c0700170000301c083ac131a01c70006700c08064130b80170001d4f40301c080981c7
  | 7, 1, 6 => 0x1d00c07020a51b01c700003020191dc7604c1c70001d00c490201904c1c7000570740301c190e40070000301c08064260040070001d00c08064135141c700003064131b42e1a01c700003020c6050131a01c7000570740301c1404c6d70001d448074441930c1c70001d00d440201904c1c70000301c08064e00700170000301c08064df0700170001d01c080645a0bc1c70001d01c190946d0703a70001d01c08064590bc1c7
  | 7, 1, 7 => 0x1d00c081d8131b01c70001d00c0851c190e41c70001d00c491201904c1c70001d40c07020131b03a70000301c1b064130040070001d00c071341904c4370010207407064130bc1c700007020131b02f1a01c70001d01c1404c2f0700070001d00c070201937c3e70001d01c080645f0bc1c700003020190942e0700170001d00c07021462fc1c70001d00c07020a61b01c70001d10841020193d81c70000301c1909868070007
  | 7, 1, 8 => 0x1d00c07064990981c70005700c07020190986870001d00c08064a50b81c700107100070201904c1c70000301cc2454131a01c70001d00c08064135282970000301c08064131a01c70001600c07020190981c70001d00c070641310c2470001d00c082b01404c1c70001d00c070201904d49700000074031341404c1c60001d01c08064525201c70001d01cc20205204c1c70001d00c0705054070007000030201404c68070297
  | 7, 1, 9 => 0x1d00c07020192401c70001d00c07020195301c70001d40c08064130b83a7000570740301c1904c0070001d01c0806c130bc1c70001d00c070649d0700070001d00c072701307000700008064130b82f1a01c70000301c48064131a01c700003104080501307001700057074070201404c2f70000000c07064110040060001d05407020191301c70000301c081f4190981c70001d00c070514b04c1c70001d00c08064a60b81c7
  | 7, 1, 10 => 0x301d4f064130714e70001d00c0703c190981c70001d00c070646f1b41c70010c15c0301c1904c0070001d00c3f0201937c1c70000301c08064135341c7000ef00c08050131a01c70001d00c07014130700070001d00c08214130b81c70008300c07064130700170000301ce8064131a01c70001d00c0704c6e1b41c70001d00c082b0390b81c70001d00c07020193601c7000570740301c08050547000ef00c8e064131b41c7
  | 7, 1, 11 => 0x570740301cb0064137000033ec860201904c2970000301c190446d0700170001d4495401c1904c1c70001d01c8a0201954c1c70001d01c1904c9f0700070000301c1904c1c0010870001d00c0704c88070007001020740301c1404c1c70000301c190dc130040070001d33c2d0207304c1c70001d00c07020195481c7000570740301c080649d7000570740301c082701370001d00c07020195441c70001d00c07020195401c7
  | 7, 1, 12 => 0x1d00c070215704c1c70001d01c08050250703a70001d00c07064a00700070000301c08064f31a01c70000301c080986c0700170000301c08064e40700170000322407020131b01c70001d01c0804c6e0bc1c70010215c1d00c0704c6c70015600c070201924c1c70000301c080655504c0170000301c08064770941c70001d00c082b0130b81c7000ef23808064130bc1c700007020191e02f0700170001d00c073d419094007
  | 7, 1, 13 => 0x1d00c07064131b44370001d00c07454135681c70000301c080645e0700170001d2d40301c080981c70001d01c080640d0bc1c700057074070201904c9f70000301c1904c0116c0070006700c07064130040070001d01c080646f0bc1c70005700c070201904d087000570740301c0804c8870000301c191cc13004007000000580301c1904c006000030201404c2e1a01c70000301c08064135641c70001d00d580201404c1c7
  | 7, 1, 14 => 0x1d00c41020140e41c700007020190442f07001700003020190982e0700170000322408064130b81c70001d00c07064135701c7000ef07403020141301c7000d200c070201904c1c70010215c1d00c1904c2e70001d00c1b04c2e0700070004210408064131a01c70000000c071f41904c0060000301c0806479070017000072188a0201904c1c70000301c86020190e41c70001d00c07134190441c70001d00c070215b1b01c7
  | 7, 1, 15 => 0x1600c07064131b41c70000312808050131a01c70001d00c08065610b81c70001d580070201904c1c70000301c080641357c1c70001d20c0301c190e41c7000030b408064131a01c70000301c190941c0040070001d448074441404c1c70001d00d5e0201904c1c70000301c08064451a01c70000301c080647a0700170001d00c07020371b01c70001d00cff318190941c70001d00c07020195741c7000570740301c08064a07
  | 7, 2, 0 => 0x301c08064130f80170001d00c07020190441770001d00c07020195901c70000301c190dc1c0040070001d01c08064510bc1c70000301c7d064131b41c70005700c07064131b46870001d00c07021631b01c70001d00c08064370b81c70001d01c190946d0bc1c70000301c0836413070017000ef00c8e0201404c1c70001d01c08064130bc4370000301c860201904c1c70000301c085881904c1c70000301c0806413004a97
  | 7, 2, 1 => 0x1d00c191d8130700070000301c1a064130701770000301c08064300040070001d40c07064130e80070000301c08064135940170000000c0704c6c0040060001d00c07064781b41c70000301c0814c261a01c70001d00c080446c0b81c700007064130bc680700070001d00c07064250040070005700c07020190940170001d00c07064a60700070001d00c410201404c1c70001d00c07064a5070007000070201904c2f004007
  | 7, 2, 2 => 0x1d01c080656904c3a70001600c07020193241c70000301c08064110043a7000570740301c08064a67000570740301c08064a570001d00c07064370040070001601c08064130bc1c70001d00c0805013070a970000301c08050110700170001d00c07214130700070000301c08064130056870001d00c082a8130b81c70001d00c08064c004c1c70001d20c0301c1904c1c70000301c863a01904c1c70016701c08064135981c7
  | 7, 2, 3 => 0x1d00c070216d04c1c700107100070205804c1c70000301c08064770981c70005707403020191d8137000033ec08064130042970000301c08160131a01c70001d00c073d4190980070000000c1904c2e0040060001d00c070201904d6c70001600c07020190c01c7000070207d064130bc1c70001d5ac070201904c1c70001d01c19264130bc1c70005701c08064130bc6870001d5a8070201904c1c70001d00c071e86c1b41c7
  | 7, 2, 4 => 0x301c080645a1a01c70000301d700201904c017000cf00c07020260700170000301c131b06d0700170000301c08064591a01c7000030fc08064130700170001d00c070201404c4370001d01c08064780bc1c7000570740301c082141370001d448410201404c1c70000301c080981c0041e70000301c0804c0e0700170016f01c08064135b81c70001d00c4d0641404c1c700000074030200504c1c60001d00c070681904c177
  | 7, 2, 5 => 0x1d01c081cc135d01c70000309c08064130700170001d00c3f0201904c3e70001d01c0f064130bc1c70001d00c41020cd04c1c70000301c0805013004007000c100c070201904c1c70000301c083ac130700170001d01d730201904c1c70000301d72064130700170001d00c07020190241c70001d00c085c4130b81c70001d00c07020193901c70001d00c072b0130700070001501c08064130700170001d00c07050251b41c7
  | 7, 2, 6 => 0x1d00c190e46d0702970001d00c07134131b01c700003064131b42e07001700003020c6050130700170001d00cff318190981c70001d00d770201904c1c70001d01c081e86c0bc1c70001d00c07020bf1b01c70010200c07064131a01c70000722808064130700170001d00c07020191781c70000301c085d8261a01c70000301c1404c680700070000301c080645f1a01c70000301c08064135d41c70000301c860201904c297
  | 7, 2, 7 => 0x5700c070201404c6870000301c08064ed0700170001d01c08050250bc1c70001600c070201904c3a70000702019094680703a700007020131b02f0700170000301c190981c004007000b40740301c080641370000322407064130700070001600c070201404c1c70001d4480301c1904c1770000301c08064135e80170001d00d790201904c1c70000301d78064130040070001d00c07020190e43e7000570740301c082b0137
  | 7, 2, 8 => 0x1d00c4d064130b81c70001d00c075f8080981c70000301c08064130700170001d00c07064135f41c70001d01c08064135f01c70004f074030201404c1c70000301c080c06c0700170001d01c190986d0bc1c7000030201404c1c0042970001d00c07064b10700070001d00c08064bf0b81c70000301c081f41404c1c7000000c40301c1904c0160000301c0806c131a01c70001d00c080657b0b81c70001d00c070509904c1c7
  | 7, 2, 9 => 0x8064130b82f0700170000301c48064130700170001d00c07020136081c70000310007064130040070001d00c08064136041c70001d00c07064260040070001d00d800201904c1c70001d2d40301c081501c70005700c07020190980170001d00c07020195fc1c70005700c8901c080641370001d00c07020141e01c7000570740301c1b04c0070001d01c1904d0e0bc1c70001d00c0702026070b270000301cc245413070017
  | 7, 2, 10 => 0x1d01c08620130bc1c70001d00c070446c07000700003020190c02e0700170018700c070201904c0170001d00c07020131b01770011201d11064131a01c70001d00c08050130042970001d00c070218604c1c70001d00c07020196141c70001d00c07020196101c70001d00c0703c1404c1c70001d3ec8a0201904c2970001d00cfb020190e42970001d020190e42f0702970001d00c070201904c3e7000ef00c080641360c1c7
  | 7, 2, 11 => 0x10c15c0301c080642570000301c1904c934381c70001d00cc2020260b81c70001d00c072c0190941c70001d01c080641362c1c70000301c0806413004ba70001d00c49020191bc1c70001d05407020190e41c70001d00c07020196281c70001d624070201904c1c7000ef00c08050130700170013000c07064130040070001d00c070e46c1b41c70001d00c3f020190e41c70001d00c07308081e41c70000301ce806413070017
  | 7, 2, 12 => 0x301c0804c6c0043a70000301c080646f1a01c7000570740301c080446c70001d00c190442e0700070000301c08064250710870000301c191dc131b41c70001d00c08064130b81770001d00c070200e0700170010c00c070201904c0170000301c08064136301c70001d01c8a020190e41c70000301c0804c6e1a01c70001d00c27020190e41c7000570740301c080643770000301c08064390042970001d00c072a813070007
  | 7, 2, 13 => 0x1d00c0704c6c1b41c70001d00c1904c871b41c7000570740301c082a81370001d00c3f0201904c1c70001d00c07020136386670001d00cb901c1904c1c70001d00c07050134381c7074031047f0201404c1c80001d00c0704c841b41c70001d00c07050261b41c70001d00c08064c30b81c70001d63408050130bc1c70001d00c190e46d0b81c70000301c1904c170040070001d00c08318140e41c70001d00cfb0201904c297
  | 7, 2, 14 => 0x1d00c270201904c1c70000301c08064130042970001d00c0805039070297000030201404c2e0700170001d00d930201404c1c70000301cbe0201904c0170019200c07064130040070000301c08644130700170001d00c086401904c1c70000301d8f064130700170001d00c0805013070ba70001d00c070210b1b01c70000301c08064f30700170001d054070201904c1c70001d01c080e46c0bc1c70000301c190c013004007
  | 7, 2, 15 => 0x1d00c07020ac2941c70001d00c1904c6d0b81c700007020191dc130bc1c70004210408064130700170001d01cf5064130bc0070001d6500301c1904c0070001d01c8a0201904c1c70000301c1904c6c0040070006700c0702019094017000030201904c2e0043a70001d00cfb3a01904c2970001d00c07064110711070005707403020190442e70000301c860201917c1c70001d00cc209d1504c1c70001d01c191489904c1c7
  | 7, 3, 0 => 0x30b408064130700170001d00c07020193b41c70001d01c08654130bc1c70001d00c0709c080981c70001d01c0804c6c0bc1c70001d0201904c870bc1c70010c00c07020190e41c70000301c190946d1a01c7000ef00c8e020191301c70000301c08064450700170001d01c0804c840bc1c70001d01c08050260bc1c70000301c08064131a0437000ef074150201404c1c70001d020190e42e0bc1c70001d00c07120190e41c7
  | 7, 3, 1 => 0x1d00c0743c9904c66700003660070201904c1c70000301c1965c130040070001d00c3f0219604c1c70001d00c07020301b01c70001d00c07064bf0700070000312808050130700170001d00c080640504c1c70001d00c0805013070297000310740301c190441c7000ef07403020140e41c70001d00cbe0201404c1c70005c00c07064130040070001d00c07064280700070001d01c8a3a01904c1c70001d00c073a0190e41c7
  | 7, 3, 2 => 0x301c0804c931b01c7000030201904c9321c1c70000301c0814c26070017000033ec07064130040070000301c08064130047270019a00c070201904c1c700007064130bc1c0040070001d00c07020196641c700103224070201904c3a70001d00c070986d0706670001d0201904c2e0bc1c70000301c0804c932101c70001d3fcc6064130bc1c70001d01c08064520441c70005700c07064131b40170001d00c07020780341c7
  | 7, 3, 3 => 0xfd00c07068190e41c70001d00c073d41404c0070000301c190c01c004007000ef074030201404c1c7000576701d00c070641370010c15c0301c080642670001d00c08064760941c70001d00c070201946c1c70001d40c07020190943a70001d00c072c0190981c70001d00c08064300b81c7000570740301c08064bf70019b07407020190941c70000301c19264131a01c700007020190942f1a01c70010c00c070201904c1c7
  | 7, 3, 4 => 0x1d00c080659f0b81c70001d01c1904c2f0040070000301c0803c1904c0170001d63408064136781c70005701c08064130bc0170000301c08674131a01c70001d05407020193101c70000301c08064260710870001d10841020eb04c1c70001d00c07308260700070001d00c070201913043700057074033d0070641370000301c08064781a01c70001d00c08050390b81c7000570740301c4d0641370000301c081dc1404c1c7
  | 7, 3, 5 => 0x1d00c070201968c1c70001d00c07064300040070005700c07020190c00170001d00c070641305c0070001d33c030b4080981c70001d01c080982f0706670001d688070201904c1c70001d00da10201904c1c70000301c0f064131a01c70001d10841020190e41c70001d00c07021a004c1c70000301c08160130700170001d00c49020190441c70001d00c07021261b01c7000030201904c930b81c70001d00c080501321c1c7
  | 7, 3, 6 => 0x1d00c2d020190e41c70000301c8e0201904c43700007020191cc130043a70005c01c08064130705b70001d00c0763c1904c1c70001d00c07020ac0941c70001d00cff3181404c1c7000570740301cc20202670001d00da50201904c1c70000301c08064136900170001d00c070205804c3e70000301c080645a0700170001d00c07064c30700070000301c08064590700170001d00c131b02e0700070000301c081e86c1a01c7
  | 7, 3, 7 => 0x1d00c0805013071ab70000301c08050251a01c70010200c07064130700170000301c1404c1c0040070001d01c08064136a81c7000cf00c0706413004007000036a4070201904c0170000301c080645f0700170001d00c07020196a01c70000301c1904c010001e70001d00c0869c1404c1c70001d00c07021a604c1c70001d00c08050130b81c70010710007020190441c70000301c08174130700170006700c0702019098017
  | 7, 3, 8 => 0x301c1904d0e1a01c70001d01c1404c6d0bc1c70001d00c07020196bc1c70000301c1904c012500070000301c190986d1a01c7000570740301c08064c370001d108410201904c1c70001d00c0704c6c0711070005707403020131b02e70000301c1904dae1a00070001d00c150201404c1c7000570740301c190e46d70001d00c07064136b41c70000301c0806413005ac70000301c1904c010e8007000570740301c19044007
  | 7, 3, 9 => 0x3020190e4680702970001d00c2d0201904c1c70000301c0806c13070017001b4074030201404c1c70001d00c07050130040070001d00c086cc130b81c70001d01d11064136c81c70005700c070201404c0170001d00c07050541b41c70001d6c408064130bc1c70001d01c086c07304c1c700007020190941c0043a70000322407020190941c70001d01c190e42f0700070010215c1d00c070642570001d00c0706c25070007
  | 7, 3, 10 => 0x301c080646b070017000570740301c08065b970005707407020190e42f70001d6e008064130b81c7001b700c070201904c1c7000570740301c1904c6d70001d00c070649d1b41c70004f00c8e0201904c1c70001d00c07270131b41c700007020191dc5204c1c7000310740301c131b01c70001d00c07020196d81c70001d00c1904c2e071107000000740301c080341c60001d00c3f0205804c1c70001d00c49020196d41c7
  | 7, 3, 11 => 0x1d00c08064760981c70001d00c070201904dbc70001d01c1904c2f0700070001d00c070b4080981c70001d00c0826c130b81c70001d01c08148131b01c70001d40c07020190983a70001d00c08334130b81c70001d00c07020136ec1c70001d01c08064250043a70001d01c08051ba04c1c700007020190982f1a01c70001d00c082b0110b81c70001d00cfb0201917c2970001d55007020190941c70001d00cff318cd04c1c7
  | 7, 3, 12 => 0x1d00c0704c881b41c70001d00c07020137041c70001d00dc00201904c1c70001d00c076fc1904c1c700138074030201404c1c70003107403064130b81c70001d00c07064300700070001d00dbe01c1904c1c70001d01c08050540bc1c70010c15c0301c1904c6d70001d01c08064136f41c70001d0548e0201904c1c70001d00c070207a1b81c7000c707407020190941c70011201d11064130700170001d00c27020191641c7
  | 7, 3, 13 => 0x301c080646f0700170001d00dc20201904c1c70000301c0843c7704c6673680301c080641307001800057074070201904c2f70001d01c080649d0bc1c70001d33c081cc130b81c70001d01c08270130bc1c70001d02019148130b81c7001020740301c190e41c70000301c080e46c1a01c70001d01c1904c9f1b41c70001d00c07050390700070000301c0804c6e0700170000301c1904c6d0710870001d01c8a0201917c1c7
  | 7, 3, 14 => 0x3020190e42e1a01c7000570740301c080503970006700c07064131b40170010c15c070201904c2f70001d00c07020190301c70001d00dc40201904c1c70000301cf5064131a00070001d01cb0064130bc1c7000574600301c080641370001d00c07020ac0981c70000301dc30201904c0170001d00c07064a01b41c70001d00c49020131b01c7000570740301c080643070000000c07064250040060000301c1904c93070007
  | 7, 3, 15 => 0x10710007020131b01c70001d00c08350130b81c7001020740301c1904c1c70000301c0804c6c1a01c7000030201904c871a01c7000070201904c2f0710870005700c070201904c9370001d01c0804c880bc1c70001d00c07021760981c70000708808064130700170001d00c07050130700070000000c07064370040060000301c0804c841a01c70000301c08050261a01c70000301c86020190441c70001d00c070201b0e41c7
  | 7, 4, 0 => 0x1d20c0301c190441c7000fd00c07064130040070001d00c0706c280700070000301c080641310c017000570740301c131b00070019b075c601c080641370000000c070681904c1760001d00c3c0201904c1c70000322407020190981c70010215c1d00c070642670001d00c0706c260700070001d00c082946c0b81c70001d714410201904c1c70001d00c0843c130b86670001d00c07020265d01c70001d00c41020140441c7
  | 7, 4, 1 => 0x37280806413070017000030201904c2e1a01c70001d00c49021c904c1c7000570740301c080501370001d00c077201904c1c70001d00c07064991e41c70001d00c07020191941c70001d00c073a01917c1c70001d00c082b01371c1c7000ef0548e0201904c1c70001d44807444190e41c7000033fcc6064131a01c70001d00c0806c0504c1c70010c4080301c1904c1c70001d01c08064a00bc1c70000301c190946d070017
  | 7, 4, 2 => 0x1d00c07064137340070005707403064130b80070005c100070201904c1c70000301c1904c2f0040070006700c07020190c00170001d00c41020eb04c1c7000ef00c8e020190e41c70000301c08064131d01c70001d00c070201904dcc7000070201904c9327c1c70012b00c07064130040070001d01c081cc130707270001d00c070201372c1c70010710008064130b81c70006701c08064130bc0170001d00c070209c65c1c7
  | 7, 4, 3 => 0x1d00c07560080981c70001d00c0773c1904c1c70001d40c07064131b43a70001d00c08050130704370001d00c0704ccc07000700007064131b42f1a01c70001d00c07134190941c70010c15c0301c080501370001d00c080654c0b81c70001d00c07064a61b41c7000d1074033ec080641370001d00c072c01404c1c70001d00c07064a51b41c70001d00c070201965dce70001d00c07020391b81c7000031040806413004297
  | 7, 4, 4 => 0x570740301c1904d1070001d00c08065510b81c7000570752e00c07064137000d100c070201904c0170001d00c07214131b41c70001d01c080501327c1c70001d00c077481904c1c70001d00c0726c130700070000301c1904c680040070000301c08050130710870001d00c07334130700070000301c19264130700170001d744070201904c1c700007020190942f0700170001d00c191d8131b41c70001d00c07020197401c7
  | 7, 4, 5 => 0x1d500c0706413004007000570740301c083341370000000c07064260040060001d01c08064a60bc1c70001d01c08064a50bc1c70001d054070201904c4370001d00c0706413070ce70001d00c07020131b81c70001d00dd40201404c1c70001d00c07021d304c1c7000ef00c8e0201904c1c70000301c08064780700170001d10841020191681c70000301c1914c130040070001d00c270207304c1c70000301c0809868070667
  | 7, 4, 6 => 0x1d00c07020190e44370001d00c072b0131b41c70001d00c560201904c1c70001d00c07020190941770001d020191d8130bc1c70001d00c07134aa04c1c700000074150201404c1c60001d00c08064dd0b81c70001d00c080644c0b81c70001d75c070201904c1c70006700c070201404c017000570740301c0826c1370001d33c071cc130700070000301c0f064130700170001d00c07064137581c70001d01c1914813070007
  | 7, 4, 7 => 0x1d00c08064df0b81c70005707407020191481370000301c1a0641376c1c70001d768070201904c1c70000301c190e4680700070000301c1404c6d1a01c70000301c08064390040070001d00c07764080981c7001d80740301c080981c70001d01c08214130bc1c70001d00c07120191bc1c7000d1074030201404c1c70001d00c080946c0b81c70003115c1d00c070641370000000c08050130042960000301c081e86c070017
  | 7, 4, 8 => 0x1d01c087781904c1c70001d00c49064130700070000301c190986d0700170000322407064131b41c70000000c070200e0700160001d00c07350130700070000301c08064250043a70001d00c077741904c1c70001d00c07020190443e70001d00c07020191c41c70000301c86020131b01c70000301c08050250700170001d01c220201904c1c70001d00c0703c1904c0170001d770070201904c1c700057074cf01c081cc137
  | 7, 4, 9 => 0x1d00c07020142981c70000301c081f4190e41c70005c01c08064130043a70001d00c07020142941c70001d00c08065200b81c70001d00c07020191441c70001d00c07064990e41c70005700c07020190e46870001d00c077841904c1c70001d01c082b0130bc1c70001d00c070201904de070001d00c070201904c4370000301c1904d0e0700170001600c07020190e41c70001d01c0806425071df70001d00c0743c13000667
  | 7, 4, 10 => 0xef074030201404c4370001d00cfb020190442970000301c08050541a01c70001d00c192942e0700070005707403124080641370001d00c07134190981c70001d00c081d81404c1c70000301c8e064130040070010710007064130700070001d40c070201404c3a7000570740301c083501370000301c1904c68070007000070201404c2f1a01c70001d20c0301c131b01c70000321808064130b81c700003020190e41c004297
  | 7, 4, 11 => 0x1d00c08050133e01c70001d00c070201904de27000dc00c070201904c0170001d05407020190441c70001d00c08064390042970001d00c07064d80700070001d20c03064130b81c70001d00c070446c1b41c70001d00c3f020190441c70001d00c0703c190e41c70001600c070201904c1c700007020190982f0700170008901c08064130bc1c70001d00c0704cd70700070010215c1d01c1904c2f70001d01c1b04c2f070007
  | 7, 4, 12 => 0x1d00c07020191e01c70010300c07064130040070001d01c8a020190441c70000301c08064771e41c70001d01c08065e40bc1c70001d00c072a8131b41c70005707403020192942e70001d00c27020190441c70000301c08064110042970001d00c070201378c1c70000301c081f41904c1c70005741c4001c080641370001d01c081e06c0bc1c70005700c070201904c6870000301c080649d1a01c70000301c08270131a01c7
  | 7, 4, 13 => 0x1d01c080446c0bc1c70001d00c080986c0b81c70001d00cac04c2e0700070001d020191e02e0bc1c70001d00c08050137a01c70001d00c07020190981770001d00de70201904c1c70001d00c07020197981c70001d00c190446d0b81c70001d01c08064370bc1c70001d00c08318140441c70000301c080e46c07001700003208070201904c01700107100072c01904c1c70000301c08064137941c70000301cb0064131a01c7
  | 7, 4, 14 => 0x1d00c070946c07000700003020190e42e0700170010215c1d00c070501370001d01c082a8130bc1c7000030201904c2e5d41c70001d00c2d0207304c1c70001d00c08050110702970000301cf5064130040070001d40c070209b04c3a7000070201904c9f1a01c70001d00c07064dd0700070001d00c07020267a81c70000301c08064137a41c70001d00c070644c070007000dc074030201404c1c70000301c0804c881a01c7
  | 7, 4, 15 => 0x1d00c07120190441c70005707403020ac04c2e70000301c0804c6c070017000030201904c870700170000301c08064260043a700003224070201904c3a70000301c08064130049e70000301c08064a01a01c70001d00c07064137b41c7001ec00c070201904c1c70001d00c081d8130706670001d00c08064790b81c70000301c0804c840700170000301c080502607001700003224070201404c1c70001d00c07020197ac1c7
  | 7, 5, 0 => 0x1d00c070dc6c0700070001d01c08065ee0bc1c70010c00c07020190441c7000000740301c080381c60000301c41064130040070001600c070201904c2970001d020191487604c1c70001d00c07064136b80070001d00c080647a0b81c70000001c1904c2f004006000033fc0706413004007000030201904d7a0b8017000570740301c08064dd7000570740301c080644c70001d00c07064df0700070001d020190442e0bc1c7
  | 7, 5, 1 => 0x1d22808064130702970001d00c07064bf1b41c7000030201904c2e0700170001d170070201904c3a70001d00cbe020190e41c70001d00c07020140dc1c70001d00c0706413388007000033fcc606413070017000ef07403020140441c70000000c07064300040060001d7bc410201904c1c7000570740301c080946c70001d00c073a0190441c70001d00c190942e0700070001d00c070200b04c1c70001d00c07020131b03e7
  | 7, 5, 2 => 0x1d40c490201904c3a70001d00c07020197c41c70001d00c41050130700070001d00c08065840b81c70001d00c07064250711070005707403020190942e70001d00c08064130b83e70000302019050130042970001d7c00301c080981c70001d00c190dc2e0700070001d00c07020190281c70000301c86064130700070000322c08050130700170001d00c07021b00981c70001d054080641404c1c7000570740301c08064df7
  | 7, 5, 3 => 0x1d00c08050110b81c70000301c08064a61a01c70001d00c27020197cc1c70005700c0721808064137000fd00c07068190441c70000301c08064a51a01c70000301c190c06d0700170001d01c08065f20bc1c700003224070209b04c1c70001d00d9301c080981c70001d00cfb020131b02970001d00c0843c7604c66700007064131b42f0700170001d00c072c01937c1c70001d448033181404c1c70001d00c08618130b81c7
  | 7, 5, 4 => 0x57074031040805013700003020191d8131a01c70001d00c07308261b41c70001d10408064137d01c70001d00d8d0201404c1c70000301c08064136b90870010301c08064131a03a70000301c080981c0046670000301c08064770e41c70001d05407020131b01c70001d01c08064bf0bc1c70000301c080640e0700170000000c07050130040060000301c080647b0700170001d00c073d4190e40070001d00c3f020131b01c7
  | 7, 5, 5 => 0x1d00c07064c31b41c70001d33c03020260b81c70001d00c131b06d0b81c70000001c08064250043a60001d01c08064520941c7000570748300c070641370000007403014130700060001d00c07064131b41770001d01c8a020131b01c70001d00c08064767d41c70000301c08214131a01c70001d10841020190441c70001d00c27020131b01c7000310740301c190941c70001d01c4d064130bc1c70000301c0804c6c004297
  | 7, 5, 6 => 0x1d01c08065f80bc1c70000301c98064130040070000301c080647704c1c70001d00cff318190e41c70000301ce606413070017000030201904c2e0042970001d00c07064090700070001d00c070986c0700070001d00c083ac130b81c700007020190c02f0700170001d00c2d020190441c70000301c08064910700170001d00c08065f704c1c70001d05408064130b81c70001d01c191e02f0700070001d00c07020197d81c7
  | 7, 5, 7 => 0x301c08064920700170005707407020191e02f70001d00c082b0a50b81c70001d00c0806439071ab70001d00c0706479070007000fd3680301c1904c1c70000301c1904c6d0043a7000570740301c190446d70001d00dfb0201404c1c70000301c190e41c0040070000301c082b0131a01c70000301c087e81904c1c70001d00c07021f904c1c70001d01cc2020260bc1c70001d22808064130b81c70000301c1404c6d070017
  | 7, 5, 8 => 0x322c08064130709470001d00c08050134641c70001d00c071341404c1c70001d00c08064135e9ab70001d01c08064c30bc1c70001d00c49020190941c70001d00c070647a0700070001d020131b02e0bc1c70001d00c07120131b01c70001d01c190e46d0bc1c70001d00c07020142fc1c70001d01c190442f070007000570740301c080986c70001d00c190982e0700070001d01c08064130bc17700003224490201904c1c7
  | 7, 5, 9 => 0x1fe00c070201904c1c70000301c080508104c1c70000301c1904c1c004007000070201404c2f070017000577f40301c080641370001d00cc2454130b81c70001d00dfc0201904c1c70001d00c08064130b81c70001d00c073a0131b01c7000570740301c080647970001d00c070201904cf070001d00c07064390040070010215c0301c1904c6870000301c1b04c680700070005700c07020190e40170010c00c07020131b01c7
  | 7, 5, 10 => 0x301c08064300043a70010c00c08064130b81c70001d00c07064130f80070000301c0805030070017000570740301c080647a70001d00dff0201904c1c70000301c08260130701e70000301c08050540700170001d00c48064130b81c70001d00c07020260707270010710007020190941c7000070201904c2f0043a70005707407020190442f70001d00c07064260711070005707403020190982e70001d00c8b0201404c1c7
  | 7, 5, 11 => 0x5700c070201904c0170000301c080649d0700170001d00c07021a31b01c70000301c08270130700170001d01c0826c130703a70004200c07064130040070020000c070201904c1c70000301c08064371a01c70000301c080649a0700170001d00ce8064130b81c70001d00da1020131b01c7000ef00c8e0201904c43700138074035c0080641370001d2d4410201404c1c7000570740301c190940070001d01c1904c6d0bc1c7
  | 7, 5, 12 => 0x1d00c07020193b01c70000301cb0064130700170000301c1904c688041c70000301c0806413005ce70001d00c07050391b41c7001020740301c190441c7000570740301c190dc0070000301c080446c1a01c7000fd00c07068131b01c70001d00c0705011070007000310740301c190981c70013807403020190e41c70001d00c070201404c1770001d10408064130709e70001d00c07064130040070001d00c07064301b41c7
  | 7, 5, 13 => 0x1d00c08064f30b81c70000301c0804c88070017000570740301c088141370000301c08066041a01c70001d00c072c01904c3e70001d10841020131b01c70000301d0f064130040070001d100410201404c1c70001d00cfb064130a40070001d01c08065ba04c1c70000301e030201904c1c700003808070201904c1c70000301c082a8131a01c70000301c1904c931b41c70001d01c08064520981c70000301c860208504c1c7
  | 7, 5, 14 => 0x1d00c073ac130700070001d00cc6064138201c700207074030201404c1c70001d01c08064300bc1c70001d05407064130700070001d00c070201b0441c70001d33c0301c2607000700003020190442e1a01c70000301c08050130043a7000fd00c1a064130b81c70001d00c3f06413070007000570740301c080501170001d00c082b0250b81c7000070201904c9f0700170001d00c08050138181c70000301d4f0681904c1c7
  | 7, 5, 15 => 0x1d8340301c080981c70001d00c088301404c1c70001d01c080651e0bc1c70001d00e0b0201904c1c70001d01c8a064130700070000301c08064a00700170001d01c08050390bc1c70001d00c2706413070007001020740301c1904c0070001d00c07050131b41c70001d00c07020ac4801c70001d00c070210f04cb270001d00c07020198281c70001d00c2d020131b01c70000301c08064138241c70000301c1904c010a4007
  | 7, 6, 0 => 0x570741501c080641370001d12408064130703a70000301c190501300400700057074cf00c07020267000570740301c131b06d70001d00c070986d8441c700003840070201904c1c70001d00c49020190981c700057074030fc080641370001d00c070201983c1c70000301e0e0201904c1c70001d00c07020192481c7000070201904c930bc1c70000301c08064130050870001d00cff318191141c700000074030201404c436
  | 7, 6, 1 => 0x1d00c1404c1c0a40070001d00c080645f0702970001d00c070201949c1c7000ef00c07064130040070005707407228080641370001d00c3f2c01904c1c70001d01c08065210bc1c70001d01c131b02f070007000570740309c0806413700214074030201404c1c70000301c08066131a01c70000301c080643024c1c7000570740301c083ac1370001d44807444190441c70000301c085d8138481c70001d00c08064450b81c7
  | 7, 6, 2 => 0x301c08064bf1a01c70010c15c0301c080643970001d00c07020140c01c7000570740301c190980070000301c08064130061570001d00c072c0190e41c70000000c0703c1904c0160001d00c08064761e41c70000301c86020190941c70005707403064131b42e70005707403020c60501370001d00c07020111b81c70001d01c08050130bc1c70010710007020190981c7000ef00c8e020190441c70001d00c1901413070007
  | 7, 6, 3 => 0x570740301c080641370000301c08064a60700170001d00c078581904c1c70001d00c07020192681c70000301c08064a50700170000301c080643907108700057074030201404c2970001d00c0726c131b41c70010c00c07064130700070000301c4d064131a01c70001d00c07334131b41c70001d00c41020140941c70001d00c0814c260b81c70001d00c07064130f84e70005707407020131b02f70001d064130b82f070007
  | 7, 6, 4 => 0x1d01c1904c2f0711070005707408064130b82f7000570740301c4806413700003020191d8130700170001d868070201904c1c70000301c1904c2e0040070010301c08064130043a70013000c0814c130b81c70000301c080501324c1c70001d00e190201904c1c70000301c080661804c1c70005785c0301c080641370001d20c0301c190941c70001d00c070201904cf27000570740301cc2454137000ef0740305013070007
  | 7, 6, 5 => 0x1d00c07020190444370000387407064130040070001d00c081341404c1c70019b15c1d01c080642570000301c1904c010006670001d00c07020198701c7001020740301c131b01c70001d33c071cc131b41c70010c15c0301c080641370001d01c19148131b41c70000301c08214130700170001d00c08160130b81c7000576680301c080641370001d00c070200504c1c70021b00c070201904c1c70015600c0706413004007
  | 7, 6, 6 => 0x1d00c070222004c1c70000301c0806413071087000070201904c2f4cc1c70001d01c0826c130bc1c70001d110070201904c1c70001d00c080645a0b81c70001d01c08334130bc1c70001d00c08064590b81c70001d00e1f0201404c1c7000573bc1d00c080501370001d00c070201904e1e70001d00c07021f11b81c70001d00c082b0260b81c70000301cc2020261a01c7000570740301ce80641370006700c07020190e4017
  | 7, 6, 7 => 0x3020131b02e1a01c70001d00c1404c2e0700070000301c190e46d1a01c70003107407064130bc1c7000c70750301c080641370001d00c080645f0b81c70001d01c080946c0703a70000301c19044680700070000301c08064131a01770001d00c07064f3070007000d107403020190e41c70001d00c07020198881c70000301c08064110040070001d00c08064138841c70000000c08064390042960001d00c07064f1070007
  | 7, 6, 8 => 0x1600c07020190441c70001d10841064130700070001d00c49064131b41c70001d00c07020192401770000301c082605304c1c70001d00c07350131b41c7001560740301c082101c70001d00c1904c2e0f41c70001d00c07134191301c70001d01c4b064130bc1c70000301c082b0130700170001d00c070222404c1c70000312807064130040070001d00c070201904e2370010207403064130b81c70000301c08064c31a01c7
  | 7, 6, 9 => 0x1d00cfb0208504c2970001d020190942e0703a70001d00c07064990441c70005700c07020190446870001d89c410201904c1c7000573f40301c1a0641370001d00c08064138981c70001d00c7f3181404c1c7000570740301c08064f370001d00c07020138941c70000710408064130043a70000301d4f064130040070006700c070201904c0170001d00c0743c131b46670004f100070201904c1c700156074030201921c1c7
  | 7, 6, 10 => 0x10710007064131b41c70000301c1904c6d1a01c70001d00c2d064130700070001d00e280201904c1c70010215c0301c1904c0170001d44807444131b01c70000301c1b04c1c0040070001d00c07064470700070740301c08064130051380001d1003f0201904c1c70001d00c0806c130b81c70001d00c070501307110700057074030201404c2e70001d00dc8064130b81c70000301c081f4190441c70001d00c0706445070007
  | 7, 6, 11 => 0x1d00c41020140981c70001d00e2c0201904c1c70001d01c08350130bc1c7000ef00c8e020131b01c70001d00c08064138ac1c70001d00c08064760e41c70001d00d3e0201904c2970001d00c192946d0b81c70001d40c07020190e43a70005707442104080641370001d01c0804c0d0bc1c70001d00c07064138a80070001d00c4a050130700070000301c088a41904c1c70000301c86020190981c700007020190e42f1a01c7
  | 7, 6, 12 => 0x57074030b4080641370001d00d2d0201404c1c70001d44911064130b81c7000310740301c1404c1c70001d00c07020190943e70001d00c07020198b41c70001d00c07020265681c7000000740309c080981c60001d01c0843c130bc6670001d12408064130bc1c70001d01c8a0208504c1c70001d10408050130703a70000322c8e0201904c1c7000570740301c080644570001d00c0703c190441c70001600c070201904c007
  | 7, 6, 13 => 0x1d00c0874c130b81c7000070201904c2f1a01c70011200c07064130040070001d01c081481404c1c70001d00c080641404c4370001d00c07020192941c70000301c08064370700170005707403128080501370001d00c078c4080981c70001d20c0301c190981c70001d00c07020198c01c70001d00c078bc1904c1c70001d00c0714c260700070001d00c07064131c80070001d01c080662e0bc1c70001d00c0706c13004007
  | 7, 6, 14 => 0x301c082e013070017000032d808064130700170001d00c080646f0b81c70005707407064130bc0070000301c08064301a01c70001d00c07020ac0e41c70000301c0814c138d81c70001d00e350201904c1c7001d80740301c088d01370013000c0714c130700070001d00c080647604c1c70001d020192942e0bc1c70000301e33064138c81c70000301c080446c0700170001d40c070201904c3a70001d00c0804c6e0b81c7
  | 7, 6, 15 => 0x3020190442e0700170001d00c07020131b04370001d00c07064590700070013815c1d00c080501370001d01c08064138e01c70000301c08050391a01c70001d00cfb020190942970001d00c07064dd1b41c70001d00c08064138dc1c70001d00c070644c1b41c70001d00cac04c6d0b81c70001d00c07160130700070001d00c085001404c2970000301c082a8130700170001d40c071201904c3a7000570740301c0814c267
  | 7, 7, 0 => 0x322407020190e41c70001d00c073a08504c1c70010215c1d00c070643970000323808064138181c70001d00c2d020192801c70001d00c490201404c1c70001d00c0706c390700070001d4ec030201404c1c70001d00c2d020198e81c70001d05407020190941c70001d00c07020198e41c70001d00c070946c1b41c7000574c00301c0814c1370001d00c3f020190941c70001d00c070640c0700070001d00c070645a070007
  | 7, 7, 1 => 0x570740301c080645970001d01c088fc190941c70001d00e3e0201904c1c70010701c08064138f41c70001d01c8a020190941c70001d00c07064df1b41c70000301c131b0680700070001d01c08064138f03a70001d00c07020ac04c1c70001d00c27020190941c70001d00c0718013070007000570740301c081601370001d00c070645f0700070000301c08064250042970001d00e3b0201904c1c70000301c0804c6c004007
  | 7, 7, 2 => 0x1d00cc20207604c1c7000570740301e400641370001d00c072c05804c1c70001d01c08064dd0bc1c700107100070201404c1c70001d01c080644c0bc1c70000301c191dc9904c1c70001d00d420201404c1c70001d00c190946d0b81c70000301cf51f41904c0070001d00c08318140941c70000301c08050131a01c70001d020ac04c2e0bc1c70001d00c0753c1904c007000570740301c080645a70001d00c08064130b8437
  | 7, 7, 3 => 0x5700c07020131b068700003064130b8680700070001d01c080946c0bc1c7000570740301c1404c0070001d01c0814813070667000570740301c080645f70001d00c07064650700070001d01c190941c0e80070001d90c0301c080981c7000030201904c2e0040070001d00c1b014130700070001d01c1904c2f1901c70000301c08066420700170001d904410201904c1c70001d00c08050a50b81c70001600c07020131b01c7
  | 7, 7, 4 => 0x3224071201904c1c70001d00c41050131b41c70001d00c07020781b01c70001d00c0851c1404c1c70001d01e470201904c1c70001d01c08064df0bc1c7002460740301c080641370001d05407020aa04c1c70001d00c0804c879141c70001d00c08050250702970001d00c07910080981c700003224070201904c1c70000301c86064131b41c70000301c081f4131b01c70010215c1d00c070641370001d00c07264131b01c7
  | 7, 7, 5 => 0x301d16064130040070001d00c070201392c1c70001d00c490209b04c1c70001d020190942e0bc1c70001d00c07120190941c70024a00c070201904c1c70001d00c07020197901c70005707407020190943a70001d00c08050134881c70000301c08066491a01c70010c4085700c070641370000301c08064bf0700170001d00c070201904e48700003100070201904c3e70001600c08064130b81c70001d00c07020190983e7
  | 7, 7, 6 => 0x1d00c073a0190941c70024e01c08064130700170000301c08064770441c70010c00c07020190941c70000301c080641f0700170001d00c073d4190440070021400c08064139341c70001d00c0703c131b01c7000030207d064130b81c70000301c4d06413070017000570740301c0806c1370001d00c19264130b81c70000301c1904c680711070001d01c08064139301c70005700c08064130b86870001d00c08064132881c7
  | 7, 7, 7 => 0x1d00c070225004c1c70001d01c0843c5204c6670001d00c0704c6e0700070001600c07064130040070001d00c08065e60b81c70001d00c07021eb1b01c7000a30740301c080641370000301e4f0201904c1c70000301c0826c131a01c7000ef00c8e064130700070001d00c08064132901c70000301c08334131a01c70000721808064130bc1c70001d00c08064780b81c7000ef07403020140941c70000000c0706439004006
  | 7, 7, 8 => 0x1d00c41020141501c70001d00c081e86c0b81c7000070201904d650bc0170000301cc2020260700170001d01c191e06d0bc1c70001d00c070646f0700070001d00c070201958c1c70003100c07064131a01c7000570751201d110641370001d00c07020b804c1c70001d00cb60201904c1c70001d00cfb020190982970001d00c0f064130b81c70000301c08064ab0700170001d10408050130bc1c700000074030b4080981c6
  | 7, 7, 9 => 0x1d00d160201921c1c7000cf01c081cc131a01c7000573bc03238080641370000702019148131a01c70001d00c0704d0e1b01c70001d00c1904c874381c70001d00e530201904c1c70001d05407020190981c70001d20c07064130bc1c70001d00cff318190441c70001d00c070986c1b41c70001d00c3f020190981c70001d00c07458082101c70001d00c0702026072527002510740301c080641370001d00c0704d0e2101c7
  | 7, 7, 10 => 0x1d01c8a020190981c70000301c08064c307001700003020131b02e07001700003718070201904c0170000301c190e46d070017000fd00c07068190941c70001d00c27020190981c70000301c190441c0040070000301c0806426004297000570740301c0804c6e70000301c089541904c0170000000c070641300400600156074070201927c1c70000301c080641305c017000030201404c684e81c70000301c08064139501c7
  | 7, 7, 11 => 0x1d00c070647a1b41c70000396008064134e81c70001d00c1904d0e0b81c7000570740301c080665770001d00c070217104c1c70001d01c190446d0bc1c70001d054071341904c1c70001d00c190986d0b81c70001d00c08318140981c70001d00c070201965ce270001d00c0706471070007000570740301c080646f70000301c080665604c1c70001d00c080e46c0702970001d00c07064791b41c70001d00c08050250b81c7
  | 7, 7, 12 => 0x301c080c00e0700170001d00c07134190e41c70740310408050130700180001d00c071fc080981c70001d00c080665a0b81c70001d01c080986c0bc1c70001d00c07064110040070001d00c07020199641c70005700c07020190440170001d00c070641310c0070001d4ec410201904c1c70001d00c07021f11b01c7001d815c1d00c070202670000301c860201404c1c70000301c084d81904c0170001d10841020190941c7
  | 7, 7, 13 => 0x397407064130040070001d00c07020199701c700007020190e42f0700170001d00c2d020190941c70000322c08064130042970000301c1904c6d0700170000301c08064b30700170001d00c070201996c1c70001d00c41020132201c70001d00c08050260702970000301c0843c131a06670001d00cae0201904c1c70000312408064131a01c70000331408064130700170001d00c070201904c7570000301c08350131a01c7
  | 7, 7, 14 => 0x1600c07064130700070001d00c070201904caf70001d00cc209c080981c70001d01c080647a0bc1c70001d01c0806413595df70001d00c070201904e607000570740301c190946d70001d020190982e0bc1c70001d00c07120190981c70001d00c07064131b43e70001d20c0301c1404c1c70010c6500301c080641370001d00c070201997c1c70001d00c07020197c81c70004001c08064139781c70001d01c08064790bc1c7
  | 7, 7, 15 => 0x301c7d064130700070001d00c070201907c1c7000ef07403020140981c70005700c07064131a00070001d01c190942f0700070001d00c073a0190981c70001d01c080982f1401c70001d00c08064139881c7000c700c070201904c0170001d9840301c080981c700003020192942e1a01c70019c0740301c1904c1c70010c00c07020190981c7
  | 8, 0, 0 => 0x1d00c070201904c1c38a00007403990070201904c1c80001d00c070201904d740720004c01d00c07020190441c80000000c07020190c01c005c000740301c085d81904c1c80001d01c080647804c2f07200000c0710408064130700180001d00c07020190981c0020000740301e630201904c1c80001d00c070201904dae07200000c0702019050131a01c80000001c08064130bc1c005c0000cff01c08064130700180001d00c4001c0806411072000074030201904c6d0b81c8
  | 8, 0, 1 => 0x1d00c073d408064390720000740301c08064139341c80001d00c0721808064130720000001d00c0804c6c0b81c7000000740301c190e46d071c000001d00c0706411070007000000740301c080641305dc000740301c8e0201904c1c80001d40c0301c08064390720000740301d16064131b41c80001d4480301c08050130720000001d00c07308080981c7001070740301c08064250720003bc0301c08064131a01c80751200c070201904c1c0064000740301c1b06413070008
  | 8, 0, 2 => 0x1d00e6501c08064130720000001d00c07064131b41c70001d40c0301c480641307200000c070201904c680706680001d00c070643704c1c002000074070201904c2f5b81c80015600c070201904c68072000074cf00c070207304c1c80000000c070201904c010e9c000740301c080645204c1c80001d01d160201904c2f0720000750300c070201904c1c80000015c1d00c0702019045c0000c070201904c2e1a01c80001d00c0756008064130720000000301c0805013070017
  | 8, 0, 3 => 0x301c084441904c1c0060007601d00c070201904c1c8000ef00c0723808064130720000740301c08064138f01c800003128070201904c6807200019c1d00c0706413070008002660740301c08064130720000740301c191cc130700080000301c082601904c1c0060000740301cf50201904c1c80001d00c0730808064250720000740301c080655504c1c80001d00c0710408064390720000001d01c08064390bc1c7000ef0740301c080644c072000074033fc07020190e41c8
  | 8, 0, 4 => 0x1d00c070201904e680720000001d00c07020190c01c70001d00c07458080659707200041c1d00c07020190981c8000570740301c080647304e0000740301c1965c134381c80001d00c0745808050130720000740397407064131b41c80001d00c4001c0804c6c0720000740301c410201904c1c80001d00cfb01c08064110720000001d01c08064130bc1c70001d99c0301c0806413072000074033fc070201904c1c80001d00c085e01904c2e0720000740301dd90201904c1c8
  | 8, 0, 5 => 0x1d00c070210f064790720000765d01c08064130bc1c8000570740301c0806425072000074070201904c2f0700080001d00c070201904c1c0fa0000000301c080641324c1c70001d00c400201904c2e07200015c1d00c070201904c6d80001d00c070201904c1c2a60000001d00c07020140e41c7001300740301c0804c6c0720000740301c080641376c1c80001d00c07020190e41c00600000c070201a064131a01c80005719c1d00c070201904e00041c03100070201904c1c8
  | 8, 0, 6 => 0x1d00c07020190441c0ea0000759200c07020131b01c80001d33c0301c08064110720000001d00c070201404c1c70001d00e6a01c08064130720000740301c08064130716880011200c070201904c680720000740301c08064130700180001d01d320201904c2f0720000740301c08064139a41c80004200c070201904c1c0060000751201c410201904c1c80001d00c0746808064130720000740301c08064135941c8000000740301c131b01c001c004c01d00c08064130b81c8
  | 8, 0, 7 => 0x1d00c070201404c1c0020000740301c082601904c1c80001d00cff01c08064450720000740301c080666d04c1c80001d648030201904c2e0720000740301d700201904c1c80001d00c070201904e6c07200000c070210f064130700180001d00c07308080642607200000c07020c6064130700180001d00cfb0201904c1c0a60000740301c08064138201c80001d00c070211106439072000000570740301c0804c6c70000007403064130b81c001c000740301e6b0201904c1c8
  | 8, 0, 8 => 0x1d1080301c083ac130720000740301c08064135e81c80001d00c075e01904c1c0020000001d00c07020cd04c1c70000301c080641404c1c0060000740301c0865c131b01c80001d00c080659704c8707200007403974070201404c1c80001d00c070219704c8407200013c1d00c070201904c1c80001d00c070201904dea0720000001d00c0706413071107001020740301c080641307200000057074030201904c2e70001d00c08064131b02e07200000c070201904c1c004298
  | 8, 0, 9 => 0x1d00c4001c1904c1c00200015c1d00c07020190981c800000074cf01c081cc13071c000001d01c080645204c1c7000570740301c085e01904e0000766f00c070201904c1c80001d00c080659704c2e0720000740301c080666e04c1c8000570759400c070201904e000000310740301c1904c1c7000ef00c070201904c1c0060000744200c07020190e41c80001d00cfb01c0804c6c0720000740301c0806413004298001070740301c1904c6d0720000001d00c070209b04c1c7
  | 8, 0, 10 => 0xc07020190e468071c000740301c08064138d81c8001300740301c1904c1c0020000767200c070201904c1c80001d1080301c08064130720000740301c089c41904c1c8001870740301c080641307200041c1d01c08064130bc1c80001d7c00301c08064130720000758d01c08064130bc1c80001d00c070210f064390720000740301c08318190e41c80000301d160201904c68072000074033ec08064130b81c80001d00c07021b0064130720000740301e700201904c1c8
  | 8, 0, 11 => 0x1d00c8e104080641307200000c070201904c1c0046680010c0740301c08064130720000001d00c070210f04c66700000074031240806413071c00074cf00c07020131b01c80001d00c07020191e02f0720000001d00c07020d404c1c70015600c070201904c1c0060000740301c08064390702980005707403100070201904e00000c070201904c2e0700180001d00d9301c08064130720000767300c070201904c1c80001d00c070201904c1c2ea00066c570740301c08064138
  | 8, 0, 12 => 0x1d00e7501c08064130720000740301c08064130702980000007403020192942e071c00074cf00c08064130b81c8000ef0740301c08064390720000740301cbe0201904c1c80001d6480301c1904c1c00200000107100070201904c1c7002740740301c08064130720000000301c08064131a01c7000ef0741501c08064130720000740301c0843c1904c1c8000fd0740301c080641107200015d300740301c080641380001d00c07020131b01c0ea0000740301cc2064131b41c8
  | 8, 0, 13 => 0xfd0740301c1a064130720000740301c08064251b41c80001d01cc20201904c2f0720009d8570740301c080641380001d40c0301c080646f07200000c0753c08064130700180001d00e5d01c083501307200015c1d00dc601c08064138001070740301c0805013072000000570740301c1904c0070001d00c07064131b01c00200019c1d00c07020190941c80001d00c08064130b81c0ea0000740301c7f0201404c1c80001d00c07020190442f07200000c4a01c0806413070018
  | 8, 0, 14 => 0x1d00e7801c080641307200015c1d00c07064131b41c80001d00c070659704c1c0020000740301c08064390b81c80001d00c070201904db20720000740301cc20210f04c1c800003974070201904c680720000740301c08064138a81c8000ef0740301c080641307200000c070201904c68070008000570740301c08064131b200000c070201a06413070018000570740301c084d81904e0000740301e770201904c1c8000570759200c070201904e0000740301c08064111a01c8
  | 8, 0, 15 => 0x1d00c073080805013072000074033fc073181904c1c80011200c070201904c1c0060000740301c08064139e81c8000570740301c080659704e0000001d00c07020251b01c70001d7140301c08064130720003f41d4480301c1904c1c80001d00cff1040806413072000074039e4070201904c1c80001d00cfb01c1904c1c0020000740301c0806413070728000000740301c08064dd071c000001d00c082b0130b81c70001d00c070201904c8707200000c070201904c685981c8
  | 8, 1, 0 => 0x1300740301c0814c130720003f41d00c07020131b01c80001d00c0722808064130720000740301c08064136901c80001d01c080659704c9f0720009f41d00c070201904c1c80001d00c07020131b27c07200007403874070201904c1c80000007403020190942e071c0007403054070201904c1c80027b0740301c080501307200015c1d00cfb01c080641380001d00c070201904c1c6ae00015c1d01c08064130bc1c80001d00c4a01c08064390720000740301c08064130b81c8
  | 8, 1, 1 => 0x1d1080301c080645a0720000740301c0804c6c0bc1c80001d00c070201904c1c6b20000740301c08064261b41c80001d00c07064130703a0020000001d00c410201404c1c70001d33c0301c1904c1c00200007403128070201904c1c80001d00da901c08064130720000740301c8e020190441c8000670740301c080642607200007407020191cc130703a8001b40740301c08064130720000740301c08068190e41c80000000c072180806413071c000740301c088fc1904c1c8
  | 8, 1, 2 => 0x1380740301c080641307200015c1d00c070201904c3a80001d4480301c08064390720000750300c07020190441c80001d00c07020131b0680720000740301c08064139781c8000570740301c080501307200015c1d33c0301c080641380001d00c07064131b6110720000760d00c070201904c1c80001d00e7f01c08064130720000740301e7e0201904c1c8000000748300c0706413071c0000c073d4081f41904c1c8000fd074030201904c2e0720000740301d4f0201904c1c8
  | 8, 1, 3 => 0x1d00c07a0808064130720004c01d00c07020190941c80000000c07020190e41c005c00074030201914c130b81c80001d01c08064130bd310720000740301e810201904c1c80001d00c073d40806411072000074030201904c2e1a01c8000000740301c080986c071c0000c0745808064130700180001d00c4001c08064250720000001d01c08064780bc1c70001d00e8001c08064130720000001d00c07064111b41c70010700c070201904c68072000074030201904c2e0bc1c8
  | 8, 1, 4 => 0xef074032380806413072000074070211f064130bc1c80001d00c0770c08064130720000001d00c0706425070007000000740301c080647a071c00a141d00c070201904c1c80001d00c0710408064110720000740302019454130b81c80000007407020190442f071c000001d00c08064260b81c70001d00cff01c0806411072000a101d00c070201904c1c80001d33c0301c08064a00720000580301c08064130700180001d00c070201904e830720000751200c070201904c1c8
  | 8, 1, 5 => 0x1d00e8601c08064130720000740301c0806413070438001070740301c08064df0720000740301d3e0201904c1c80000015c1d00c0702019095c000740301c8e020131b01c8000000740301c08064130f9c000001d00c07064370700070001d00c07020191e0130720000744200c410201904c1c8000670740301c1904c6d07200007403020ac064130b81c80000301cc20201904c680720000000301c08064130700170001d00c070647304c6d072000074033ec070208504c1c8
  | 8, 1, 6 => 0x1d01c08064131b42f0720000740301dd40201904c1c80001d00c4001c080642607200007403104080641307029800000074033ec08064130a5c000740301c1904c2f0700080001d40c0301c0804c6c0720004ac1d00c070641307000800003974070201904c1c0060000740323808064130b81c800067074070201904c2f07200000c070201904c1c0040080001d01c080647304c2f0720000001d00c07020140441c7000fd0740301c1904c1c0020000740301c0806411070018
  | 8, 1, 7 => 0x1d00cfb01c08064250720004c01d00c07020190981c8000000740301c083ac13071c0015c0301c08064131a01c80001d00c4102019050130720000740301c08064136381c80001d00c070201904d6e072000074030201904c2e9341c80001da1c0301c08064130720000740301c085001404c1c80001d00c070201904c010020000001d054070201904c1c700000074cf00c0702026071c000001d00c0704c6c1b41c700000074030fc0806413071c0015cfd0740301c08064138
  | 8, 1, 8 => 0x7403064131b42e071c000001d00c083181404c1c70001d00c0702111064110720000740301e310201904c1c80001d00c070645304c1c002000074037bc070201904c1c8002880740301c08064130720000001d01c8a0201904c1c70001d00c073d40804c6c07200015c1d00c070201904c2f80001d40c030201904c2e0720003441d00c070201904c1c80001d00c070201904d5a0720000001d00c270201904c1c70000000c070201904c010a5c000740301c1904c68070008
  | 8, 1, 9 => 0x1d00c07020190e41c0020000001d00c073091504c1c70001d00c070201404c6d0720000001d00c0805013070297000570740301c080645304e000074033d408064130b81c80001d00c071040804c6c0720000001d01c0804c6c0bc1c70001d00cff01c0804c6c0720000740301c081f41904c1c8000670740301c080501307200015c1d00c070201904c6880001d7540301c1904c1c0020000001d00c0706426070007002890740301c08064130720000581d00c070201904c1c8
  | 8, 1, 10 => 0x1d00c07020190941c0ea0000740301c08064137d01c8000ef0740301c080641310e0000740301d78064131b41c80000301c08064131a01c4220000740310408064130b81c80001d33c0301c08064250720000740301c080647604c1c80000007408064130b82f071c000001d00c071201904c1c70001d00cff0201904c2e072000074f900c070201904c1c80001d00c0743c192641307200015c1d00c07020194541380000015c1d00c0702019099c000750400c070201904c1c8
  | 8, 1, 11 => 0x1d4480301d11064130720000740301c08318190441c80001d00c074c808064130720000740310007064131b41c80010700c070201904c1c0060000740301c8e064130700080001d90c0301c0806413072000074070201904c2f6781c80001d00c07020131b01c0060000740301c1904c6d0711080001da280301c08064130720000740301c08064133e01c8000003bc1d00c0805013071c000744200c07020190441c8000000740301ce806413071c000010c00c070201904c1c7
  | 8, 1, 12 => 0x570740301c8e0201904e0000001d00c08050130b81c70000000c070201904468071c004c01d00c07064131b41c8000dc0740301c0806413072000000fd00c070681904c1c70001d00c08064130b81c006000074033ec07020190981c80001d00d1a0201904c2e0720000740301c08064137a01c8001070740301c08064130fa0000740301c08064135981c80001d00c0791008064130720000740702178064130bc1c80001d00c070210f0641107200007403a2c070201904c1c8
  | 8, 1, 13 => 0xef0740301c080641107200041c1d00c3f0201904c1c8000570750300c070201904e0000740301c1904c6da381c800130074070201904c2f0720000001d00c2d0201904c1c70001d00c07020195a4130720000740301c08444131b01c80001d00c8201c08064130720000744001c08064130bc1c80001d00c07020131b1ea0720000001d108410201904c1c70001d00e8d01c08064130720000750300c07064130700080001d00c07020190441c0a60000740301e8c0201904c1c8
  | 8, 1, 14 => 0x1d00c07020190981c0ea00041c1d00c07020190e41c80001d00c070201904c1c27a0000740302111064130b81c80000322c070201904c1c006000000570740301c1904c6d70001d00e9001c0806413072000074cf00c07020190981c80001d00c07064131b06d0720000740301c08064130725280001d00c07a3c080641307200000c0730808064130700180001d2d40301c08050130720000001d00c4a0201404c1c70001d6480301c1904c6d0720000740301cf506413070008
  | 8, 1, 15 => 0xfd0740301c080642507200000c070201904c6d1a01c80001d00c0831819050130720000740301c080647704c1c8000570740301c080663404e0000740301c08064138f41c8000570740301cf50201904e0000751200c073181904c1c80001d00c071041904c1c0020000001d00c07020530981c70000007407064130bc1c001c00074033fc07064130700080006700c070201904c68072000074030201904d7a0b81c8002910740301c080641307200000c07020191cc131a01c8
  | 8, 2, 0 => 0x570740301c410201904e0000740301c0806413a501c80001d00c07a4c080641307200007403634070201904c1c80000015c1d01c08064130bdc000740301c7f0201904c1c800057074033fc070201904e000074070201904c6c0bc1c80001d00c070659704c6d072000760570740301c08064138000004c00301c0814c13071c000740301c08064110b81c80001d1080301c0804c6c0720000759201c08064130bc1c8002920740301c080641307200007403100070201404c1c8
  | 8, 2, 1 => 0x3960070201904c680720000740301c1904c1c0040080005700c070201904c1c0060000740301c0843c131b01c80001d00c07020c604c6c0720000740301e970201904c1c80001d108030201904c2e0720000740301c08a581904c1c80001d00cfb01c1904c6d0720000740301c08064250bc1c80000301c0843c191dc13072000074030201905013070298001300740301c08050130720000001d00c070205804c1c70001d00e9501c080641307200041c1d00c070201904c1c8
  | 8, 2, 2 => 0x1d6480301c0805013072000074030210f064130b81c80001d00c083181904c2e0720000740301dfb0201904c1c80001d00c07020131b01c0a60003bc1d00c080641404c1c80001d01c08064130bc50072000074070201965c130bc1c8000004081d00c0706413071c000740301cc2020190e41c80000000c07020131b068071c000766100c070201904c1c80001d00c4a01c08064110720000001d00c07050130700070001d00cc209c08064130720000740301c08064251a01c8
  | 8, 2, 3 => 0x1d00c07064131b41c0ea0000740322c070201904c1c80001da640301c08064130720003bc1d00c07020131b01c80001d33c0301c1904c6d0720000740301cc20201904c1c80000301c080659704c93072000074030201904c2e0702980001d00e9801c08064130720000740301c08068190441c8000000740301c0806c13071c00000030201904c2e1a01c70000015c1d00c070201404dc000001d01c08064250703a70001d3ec070201904c2f07200015c1d00c070201904c018
  | 8, 2, 4 => 0x570740301c084441904e000000ef00c8e0201904c1c70000301c085e01904c6807200015c1d00c07020190e41c80001d4480301c080641107200007403a70070201904c1c8000ef074030201904c2e072000408570740301c080641380001d00c070201465c130720003f41d00c07020190981c80001da6c0301c08064130720000001d448074441904c1c7000570740301d700201904e0009ec1d00c070201904c1c80001d00c080641404c2e072000a681d00c070201904c1c8
  | 8, 2, 5 => 0xc07020190441c005c0000c4001c08064131a01c80001d00c0702019098680720000740301c0806413a781c80001d1000710408064130720005581d00c07020131b01c80001d00c0742408064130720000740301c8e020190941c80001d00c07020131b02e072000074070201904c2f0703a80001d00c07020190982f072000074da00c070201904c1c80001d00cfb01c080501307200007403a74070201904c1c80001d33c070201904c2f0720000001d00c07020131b81c7
  | 8, 2, 6 => 0x1d00c070220c064130720004305700c070201904c1c80001d00c4a01c0804c6c072000074030201904c2e0706680001da7c0301c08064130720000750300c07020190941c80013000c070201904c680720000740301c0806413071ce80001d00c08064130b81c6ae0005581d00c08064130b81c80001d89c0301c080641307200040c03224070201904c1c8002070740301c080641307200015c1d00c070201904c1c80001d00c070201904e060720000744200c0706413070008
  | 8, 2, 7 => 0x2a00740301c08064130720000740301c08068131b01c80001d00c4a0201904c2e0720000740301cf5020190941c80000000c07064131a01c001c008501d00c070201904c1c80001d00c070201404c1c0ea0000740301c08064a504c1c80000000c070201904c01001c00074cf00c070201404c1c80001d00c0743c1904c1c00200041c1d00c070205804c1c8000000740301c190946d071c003f41d00c070201904c178000570744200c070201904e0000001d00c070201904c437
  | 8, 2, 8 => 0x15c0301c08064131a1c0007403a84070201904c1c80000007407020190942f071c0000c070201904c6c1a01c80001d00cff01c08064250720000740301c19050130700080000301c08064130700116e0000740301c08064130710880006700c070201904c1c00600000c07020191cc13070018000000580301c0806413071c006480301c08064131a01c8000570740301c0843c1904e00015c1d00c07020c60641380010c15c1d00c070201904e0000740301c1904c1c0a4008
  | 8, 2, 9 => 0x670740301c08064130060000740301c1904c6d0bc1c80001d4480301c0804c6c0720000740301c8e020190981c80001d01c08064130bc1c77e0000001d00c07020191e01c7000ef0740301c1904c1c00200000c070201904c6d070018000570740301c08064130a6000074030201a064130b81c8002a30740301c08064130720000000301c081f41904c1c70001d00c07a8808064130720000740301c41020190941c8000fd0740301c1904c6d0720000001d00c070649904c1c7
  | 8, 2, 10 => 0x1d00c070645304c6d0720000740301c08064250700180001d448030201904c2e07200007403a90070201904c1c80001d00c07064131b4680720000740301e1f0201904c1c8000573bc1d00c070201904e0000740301cc2020191641c8000fd074070201904c2f0720000001d00c070207a1b01c70000301c080659704c680720000740301c0806413072158000000740301c0f06413071c000740301c0806c1904c1c8000570740301c080641404e00000c070201904c688c81c8
  | 8, 2, 11 => 0x1d00c070201904c6e07200019c1d00c07020190e41c80001d00e1d01c1904c1c0020000748300c4001c1904c1c8000000740301c1904d0e071c000740301c1904c1c000668000000740301c190986d071c000740301c0847c1904c1c8001560740301c1904c1c0020000764100c070201904c1c80001d00c07064130b81c0020000001d00c07020140941c70001d40c070201904c1c0ea0000000301c0804c6c0700170001d40c0301c080642607200000cfb01c08064131a01c8
  | 8, 2, 12 => 0xfd0740301c0805013072000074031280706413070008000570740301c080641319a000074070201914c130bc1c80000301e330201904c6807200015d560740301c080641380001d00c07020190e46d0720005581d00c070209c04c1c80001d00c07020190441c00200015c1d00c070201904c2e80000007403020190e41c0a5c000740301cf5020190981c80000000c08064130b81c005c000740301c080643704c1c80001d01c08064130bc680720000740301c080654004c1c8
  | 8, 2, 13 => 0x1d00c070201904d4a07200000c070201904c680703a80001d00c074b408064130720000753d00c070201904c1c80000301c08064130700153a000074030210f0647604c1c8000cf00c070201904c680720000740710408064130703a80001d00c070201904c1c16e00019c1d00c070201904c1c80001d00c0702111064250720000740301c41020190981c80001d01c080651504c2f0720000001d01c08064260bc1c70001d00cff01c08064260720005bc1d01c08064130bc1c8
  | 8, 2, 14 => 0xc07020191dc13071c000740301c08064260700180001d00c8901c08064130720000001d00c073d41904c007000570740301c080681904e0000740345808064130b81c80001d00c070201404c680720000001d00c07020391b01c70001d00c07a9408064130720000740301c8e064131b41c80010215c1d00c070641307200000c0702178064130700180005707403128070201904e0000740312807020192741c80001d00c074580804c6c0720000740301c08050130bc1c8
  | 8, 2, 15 => 0x740301c0804c6c071c000001d00c080641321c1c70001d01c8e0201904c2f0720000740301c490201904c1c8000033ec0721808064130720000753b00c070201904c1c80001d4480301c1904c1c0020000750300c07064131b41c80001d00c07308081cc130720000001d00c07020132101c7000000740301c0805026071c000744200c07020190941c80001d00e5801c08064130720000001d00c08064390b81c700003100070201904c1c0060004e0570740301c08064138
  | 8, 3, 0 => 0x1d3e4030201904c2e0720000750301c08064130bc1c80000000c070201909468071c000000301c1904c1c0040070001da980301c08064130720000740301c08064a50b81c800000074030201904c2e071c000740301cf5064131b41c8000570751200c070201904e0000740301c0843c190941c800000074033fcc606413071c0007403508070201904c1c80001d00c07020c6064250720000740301c080641327c1c80013000c070201904c1c00600059c0301c08064131a01c8
  | 8, 3, 1 => 0x1d00c0723808050130720000005700c070201904c0170001d00c070201904d2207200000c070201904c6c0700180001d00c070201904d9e0720000740301c41064131b41c80001d00c0702147064130720006480301c08064130700180000007407064131b42f071c00074033fc07064131b41c80001d00e5d01c0804c6c0720000740301c08444190981c80000301c080643004c1c0060000740301c08064250702980001d00c07020131b01c00200041c1d00c07020190441c8
  | 8, 3, 2 => 0x1d01c410201904c2f072000074ff01c08064130bc1c8001300740301c08064390720001700301c08064130700180001d00c07020ac04c2e0720003bc1d00c07020190941c8000fd00c070201904c680720000740397408064130b81c80001d2d40301c08064130720000740310007020190e41c8000000740301c080981c199c00074030201904c2e0700080001d01cf50201904c2f0720000759400c070201904c1c80001d00c08064130b8f80720000001d00c0706413004007
  | 8, 3, 3 => 0x33ec070201904c1c0060000001d00c07064390700070000301c08064131a13a072000076a700c070201904c1c8000000740301c1404c6d071c000740301cc2020190441c80001d00c4001c08064130720000750300c070201904c3a80001d00c07064131b41c0060000744200c07020190981c80019b0740301c080641307200000c070201904c2f1a01c80001d00c074581904c1c0020000750300c070201404c1c80000301c080659704c1c0060000740301c0806413071108
  | 8, 3, 4 => 0xc070201909868071c00074070201904c2f0700180000015c1d00c07020190e5c000740301c1904c6d9b01c80001d4340301c0806413072000074070201904d650bc1c80001d00c070210f064260720000740301c08318190981c80000301c080645304c680720000740301cf50201404c1c8000570740301d160201904e0003bc1d00c07020aa04c1c8001300740301c08064130720000740301c08064250b81c80001d00c07020131b01c94a000aa01d00c070201904c1c8
  | 8, 3, 5 => 0x1d00c4a01c08064250720009d81d00c070201904c1c80001d00ea901c08064130720000750300c070209b04c1c8000000740301c0805054071c0007403718070201904c1c80001d00c07020190c01c0060000740301c08064260702980001d00c0710408050130720000740301c089541904c1c8000000740301c1904c1c001c000740301c080641307017800000074070201404c2f071c00074033fc070201404c1c80000301c080651504c6807201d00c071040806413070019
  | 8, 3, 6 => 0x1d00c070201a064250720004c01d00c07020193cc1c80000301c085d81904c6807200000c070201904c1c0049480001d00c070201904d830720003bc1d00c07020190981c80000301c08064136b86807200000c070201904c1c0043a8000570740301c0806411072000000570740301c08064137000000740301c0827013071c0033c0301c08064130700180000301c08064130700107a00041c1d00c07020131b01c80001d00c070201904e8e0720000740301c080643004c1c8
  | 8, 3, 7 => 0x740301c0804c88071c0000c0723808064131a01c8000ef0740301c4d064130720000740301c08064130043a80001d00cff01c083341307200007403550070201904c1c80001d1700301c08064130720000740301c08050130700180001d01c084441904c2f072000074039740706413070008000004305700c070201904dc000740301c41020193d81c80001d3ec072280806413072000074033ec07020190e41c8000000740301cb006413071c0041c1d00c08064130b81c8
  | 8, 3, 8 => 0x19c0301c0806413005c000740301cc2020131b01c80000301c08064131a2120720000751200c07020190941c80001d00cfb01c08064130720000740301c08064260b81c80001d00c070201904c1c2ca0000740301d7e0201904c1c80001d40c03124080641307200015c1d00e5d01c080641380001d00c0702019aa8130720000744200c07064131b41c8000570740301c080641300200031c1d00c070201904c1c800000074070201904c9f071c000000301c0806413071087
  | 8, 3, 9 => 0x2ac0740301c08064130720000740312807020190981c80000000c07020190941c005c000740301e330201904c1c80001d00c07064131b41c0a60000740330808064130b81c80001d00c0702111050130720000740301c08064390703a80000000c07064131b468071c00074033ec073a01904c1c80001d108070201904c2f072000074030201904c2e4641c80001d33c0301c08064390720000740301d0f064131b41c80010300c070201904c68072000aac1d00c070201904c1c8
  | 8, 3, 10 => 0xef0740301c1904c6d07200007403ab8070201904c1c80001d00c070201a06426072000000070201904c2f1a01c7000033fc070201904c680720000740301c08064130703a8000000740301c08064a6071c000740301c080641324c1c8000000740301c08064a5071c00074cf00c070201904c1c80001d00c07022ad06413072000074070210f064130bc1c80001d01c083181904c2f0720000740301c19050131b41c80000301cf50201904c68072000074030201904c2e71c1c8
  | 8, 3, 11 => 0x57074030201904c2e07200000c070201904c2f0700180001d00c0709c08064130720000740702019050130bc1c80001d00c070fc08064130720000744200c070201404c1c8001070740301c1904c1c0020000001d00c070208504c1c7000fd00c070201904c1c006000074033ec070201904c298000570740301c0804c6c072000074070201904c2f0702980000007403020191d813071c000740301c0806413070948000000750301c08064130e9c0000c0710408064131a01c8
  | 8, 3, 12 => 0x1d00c07064131b41c19a0000756700c070201904c1c80000301c08064131a01c0060005581d00c07064131b41c80001d20c0301c08064130720000740301c0843c1404c1c8000000740301c082b013071c000740301c1904c6d0b81c80001d00c07020c6050130720000740301c08064130711380005741c1d00c070201904e0000751200c07020190981c8000670740301c0f064130720003bc1d01c08064130bc1c80001d00c07064131b67a0720000740301c0806413071cd8
  | 8, 3, 13 => 0x301c080651504c1c0060000000301c08064260700170000000c8901c0806413071c000010215c1d00c07064137000000740301c1b04c1c001c000740301c08064111b41c80001d00d2501c08064130720008501d00c08064130b81c80001d00eb001c08064130720000740302019294130b81c80001d00c070201404c1c0a600000c070201914c13070018000670740301c080641107200041c1d00c072c01904c1c80000000c070201404c68071c000740301eaf0201904c1c8
  | 8, 3, 14 => 0x2b20740301c08064130720000740301c08064390bc1c80000301c084441904c6807200015c1d00c0730808064138000000740301c0806437071c0007403ac4070201904c1c80001d00c070201904c1c77e0003bc1d00c070201404c1c80001d33c030b40806413072000074070201904c2f070668000fd0740301c080643907200000c07020199b4131a01c800156074070201904c2f0720000740312807064131b41c80001d01c08064130b82f0720000740301cc206413070008
  | 8, 3, 15 => 0x1d00c070201404c2e07200000c072380806413070018002b50740301c0806413072000074070210f0645204c1c8000000740301c082a813071c000740301c08064391a01c8000fd0740301c08064130720000740301c08064250700080001d00cfb01c080645f07200007403ad0070201904c1c80001d128070201904c2f0720000740301eb30201904c1c80001d4480301c08064c30720000740301c0843c13070668000000740301c080446c071c000740301c08064139f01c8
  | 8, 4, 0 => 0x1070744001c08064130720000740301c08064131a01c80004200c070201904c680720000740301c08064134e81c80001d1080710408064130720000751200c07064131b41c80001dad80301c080641307200015c1d00c07064130700080001d01c080681904c2f0720005581d00c070201965c1c8000000000301c1904c010018000740301c0804c6c1b81c80001d00c070201904c2f0720005581d00c070201404c1c80000007403020190442e071c004ac1d00c070201904c1c8
  | 8, 4, 1 => 0x740301c08064bf071c000740301c0804c6cae01c80001d00c080647304c2e07200000c073d40806413070018002b70740301c08064130720000740301c0804c6c1b41c80000301c0843c1904c680720000751201c08064130bc1c80001d7540301c080641307200000c07020c6064131a01c80000000c07064131b41c005c005bc1d00c070201904c1c8000670740301c0804c6c07200007403128070201404c1c80010300c070201904c1c0060000740301c2d0201904c1c8
  | 8, 4, 2 => 0x740301c8e020190e41c80001d00c07020ac064130720000001d00c071341904c1c70000301c08064131a01c0a60000740301c080681404c1c800067074030201904c2e0720000740301c08066b904c1c8
  | 9, 0, 0 => 0x740301c080641404c1c80740301c08064130702980000301c08064131a01c70740301c0843c1904c1c80740301c083181904c1c80744200c070201904c1c80740301c084441904c1c80001d00c070201404c1c70740301c08064130700180740301c410201904c1c80001d01c08064130bc1c7074033fc070201904c1c80740301cf50201904c1c80001d00c07064131b41c70750300c070201904c1c80740301c8e0201904c1c8
  | 9, 0, 1 => 0x15c1d00c070201904c1c80740301cc20201904c1c841c1d00c070201904c1c807403974070201904c1c80740301c08064130700080001d00c070201904c1c70001d00c07020190e41c70740301d160201904c1c80000301c08064130700170751200c070201904c1c80740301c080681904c1c807403128070201904c1c80740301c08064130706685581d00c070201904c1c80740301c08064130b81c83bc1d00c070201904c1c8
  | 9, 0, 2 => 0x74cf00c070201904c1c8074033ec070201904c1c80740301c080659704c1c8000570740301c080641370740301c08064131b01c80759200c070201904c1c80001d00c07064130700074c01d00c070201904c1c807403100070201904c1c80740301c085e01904c1c80001d00c08064130b81c70001d00c07020131b01c70740301c08064131b41c819c1d00c070201904c1c80740301c080647304c1c80001d00c07020190441c7
  | 9, 0, 3 => 0x740301c080651504c1c80001d00c07020190981c70740301c080645304c1c80740301c08064131a01c80740301c08064130bc1c83f41d00c070201904c1c80001d00c07020190941c70740301c08064130703a8
  | 10, 0, 0 => 0x1d00c070201904c1c7
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
  | 5 => 54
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
  | 0, 0 => 0xfc00ff0007ff0ffc00ff0fe6000001fe0ffde000018c000c000380001ffc3180039c3118000007f83ff7800006300030000fffff8000fffff000ff8000000000ffc0000018c000ffffc00000000000000000000000007f83fc780000000000
  | 0, 1 => 0xff07f8ff83e0f8f00007e001818c0d0006318d003c0fc003031e1f000c639f007f0000e7f83ff798c006b01930000e0ff07fffc6000e70c47c00038000ffc063001ac064c000073ff5fe3cc6d68000ce0000007f83fc7fc1f07c7fca
  | 0, 2 => 0xffff00ff07f8f000000000000001fffffffffffffffffffc0003fc0000003ffffc003f80000700003c3863000738623e38c1cccd666a31b5ad6a33ffffe3ffff001e73ffe31e77071cf8ccca665739294a573001f8007863c360018c63400f
  | 0, 3 => 0xffff00c0c606800318c6801e07e000000000000000000003fffc000000003fffffffc007ffffffffffff8000000000003f0e0ffe7fffc639ce7cc5e0000000000001f07c1f1e0000fc383c39e1f318e739f317fe000e0003ff018c006b0193
  | 0, 4 => 0xe00007ff0fe000ff0fc6070001818c0d0006318d003c0000733340000c6d68000ce0000000003fc000000000000fc0fff3f39f97ffce7397fe00001fe0000001ff800001fc0000073ff40000c6d68000ce01f8007fe3ff78018c63400f
  | 0, 5 => 0xffff000007fff00000fff00607fe01fff001e007fe01e0300003fc001e1c3ff0039c3f981f80066633350018c63400f0000fffff800000318000018000000000c0c0000018c000ff003fc001ffc0000000000001c00066633350018c63400f
  | 0, 6 => 0xe38c1cffd7fef31b5ad6a33e000000000ccc0000018c000c0fc003030000000c60000060000000003fc07c1f07c7800fc00ff0007ff000000c60006070001818c0d0006318d003ffffffc03e01c3ffffffffffffff8e666b33518dad6b519f
  | 0, 7 => 0xfc00ff0000000ffc00ff0fe1fffffffff000000000000000000003fc1fe3c00f8003c040000700003c387f0007387e3000000ff07f8f00300c080140001fffff0000000000000038000700019980c6003580c981f800000303000000630003
  | 0, 8 => 0x38000f0c786c00318c6801e001fc01e3f0e78c0c7ce788f80007330199a8c6d035a8cd80007ff8700007ffff8007fcffffff0007ff000000000001f801fffffffe1ffffffe1ffc0003fc0000003ff000003f800000000000007ffff800000
  | 0, 9 => 0xffffff0000000fffffffffe0000001fe0000000000000000000000001fe03e0f83e3fe171c60e000333018dad6b51930000000007f8ff8000f8ff85ffe1ffe1cfff9fff39ff9ffff003fc001ffc3ff000003f80000007f83fc7fc1f00007c8
  | 0, 10 => 0xffffffffffe0001fe000ffe1ff801fe1fcc000003fc1fe3fe0f800000000000000030300000063000303f0000000000c639ce7c0000001fffff00018c7380018b3fffc03031fffc00c63ffc0781f8000003c3e0000073e003
  | 0, 11 => 0xe38c1cccd666a31800d6032600003999a0000636b40006700fc383c38000318e70003167ffffffffc0007ffff8007fc000000000000000000000001c0003999accc0636b5ac067c0e000333199a8c0d635a8c781f8707870000631ce73e62c
  | 0, 12 => 0xfffffffffffffffffffff00007e1c1e1cf0f8000000000000e0003ff1ffbc00c631a0078000007f83fc7800007c7802fffffffff807f07c1f07007a000001e00ff19f07c1f1ff28000003fc1fe3f00e03830000000707803c3e63000738623
  | 0, 13 => 0xe38c1cccd666a31b5a000339f8003e0000f0073800300743fffffc03e01c01f07c1c01afe078f878c3c19ce318c19d0e3fc1cccd666a31b5ad6a33ff80001fff001fff801fe0033ffffffffffffc00c631a00780007ffffffff800000007ff
  | 0, 14 => 0xffff000000000c639ce7c001f801fe000ffe18c001ce188ffffffc0000000000000000000007ffffffff83e0f8387ff0000e0f0e0000c639c000c5807e1ffffff0f80000000000071cf8c00a004339294a573001f8006063c3e0018c63400f
  | 0, 15 => 0xe0ff07ffffe3e0ffffd6000000000f0e000001ce000ffffc000000003e0f83e3c0000007ffffc000000007ff803e38c1c000666031800d60327ff1e3f9fbcfd673ef7bd677f8e307333599a800c631a007ffff8e666bfff98dad7ff99f
  | 1, 0 => 0xfc00ff0007ff031800d60327fffe000000001ff801fe00000fc383c39e1f3180039c31181f8707873c3e0018c63400f000000ff07f8fffffff8ff940001fffff0001ffffe000003fffc000000003180039c0007fff800003fc000000000000
  | 1, 1 => 0xffff00fffffff00000fff01ff800000000001ff801fe00000ffc03ffe003fff003fc3f980007f807c0387c1f07c7835ffffff0007ff0ffc00ff0fe60001fffff0001ff800001fc3fffc000000003ffffc000007fff8ffffc3c79cfff8c79dc
  | 1, 2 => 0xff07f8ff8000f800000001ffffffffffffffffe0000ffc0003ffe03e007fe03e37e0000000000000000000000ffff00000000031b5ad6a001c7183999accd4636b5ad467f8e30733340000c6d68000ce7fff8e7febff798dad6b519f
  | 1, 3 => 0xfffff800031b5a000339f801fffffffe0000000000038e007303199a0c6c635a0cf81f8006063034631ce73e00f03f0e0f0e787cc639c000c59fffe3999a0000636b4000670000003fc1fe3f00e03833057ffff07873c3e631ce73e62f
  | 1, 4 => 0xfffffffff800000000fffff83801c600033219c8005219838ffc73fff99bcc6fff5bccfffff8ffffc00780fff80781c0000ff00f8070ffffffffffffffe01fff0f1e007fe31e0300fc00303181a000c639f00781c00e666b03418dad63419f
  | 1, 5 => 0x3f0fffffffff000000000000001fe0000001ff801ce1fc3f03f83c381e0f18e7060f1601fff07fffc3fe31fff3fe2ffc001c000666031800d6032607e1c0000f0e18c739cf988fffc3ffc39fff0000000000000000000000007c1f07c7fc0
  | 1, 6 => 0xff0007870c6000e70c47f801fe000ffe1ff801fe1fcc0003fffffe1c3fffff9c3ff8000007ffc007fffffffffffffff1c000666031800d6032607e1c1ffcfffe0000000000380007330199a8c6003580c98000007f800007c1f07c7fc8
  | 1, 7 => 0xe33328000ce4a5000cc1f801fe000ffe1ff801fe00000003fc001e1c3ff000003f87fff807f800387c1f00387c90000000007ffffffff0000060001fe000000000000000000000003fc1fe3fffffc0000001f8707873c3e631ce73e62f
  | 1, 8 => 0xffff000007fffffffffffffe000000000ff01f0001f01f0bf003fc0000003ff000003f800000e000000018dad00019000001cccd660a31b5ad0a33c07e1c1ffcfffffc7f9ffffbff000000000003fffffffc0000007f8003ff8630007387f3
  | 1, 9 => 0x3f0ffffff87cfffffe7cffe000001fe0ff1e00000000000000383c01e1f318e039f315fe078f800c0001ce318c19d003f0e0f0e787c39c631833a1f81e3fe03f01983f07c1986800007333599a8c6d6b5a8cf800000000000000000000000
  | 1, 10 => 0xfc0f1fff1ff8f39c631833a007e03e1e30f078c739cf8743fffffc03e01c01f07c1c3ff81c0706063c3c6318c73c62ffc0fff3f38783ffce7183fe007e0000000001fffffffe0000ffc03ffe003ffffffffffffe007f8003ff8001ff80780c
  | 1, 11 => 0xe38c1cccd000031b5ad6a33807e000000f0f800001cf800c01c380c08605318210853107fffff8003ff87fffffff800fc0000ffffff0003ffff001e0000000000001ffffff1e0000fc380001e1c3180039c31180000e7fe800018dad00019c
  | 1, 12 => 0x3ffff000000fffc0000ffe0000000000ff01f0001f01f0bfffc00000000000000003ff8000719994ccae725294ae60038000c0c787800318e7801ffffe3999accd400000000000000003fc1fe3c1f07c1c01af1c60060630340018c63400f
  | 1, 13 => 0xffffff0007ff0fffffffffe7fffe00000ffffffffe001ff3fe307333599a8c6d6b5a8cf81ff807fff037801ffe3780f0000e0f0e7870c639ce70c5e000001fe00001f07c1f1e0000ffffc001ffc000ffc03ff98000007f83fc7fc0007c07c2
  | 1, 14 => 0xfffff8000fffff295ff8000038000000063000000643fffffffffffffe0f83e3fe50000007f83fc7ffff07ffffbe38c00c0c606831b5ad6a01fffffffe1cfff8000000000000000733359828c6d68000ce7e007ffffffff80000000000
  | 1, 15 => 0xfc00ffff07ffffffe0fffff7f81e3e1e30f0663084204643fffc03fc1fe3fffffffffe57fffff807c03800c0d030015fffffffffffffffc00ff0fe7c00038000000063001ac06400fffffffe003fffffc03ffe0000007ffc000001ff80000c
  | 2, 0 => 0xfffffffff8000ffffffffff9c71801818ccd400631ad403ff03c7c3c60000e718c60ce800007ffffc0007fffffc7ffcffffffffffffffffff000ff8000001fe0ff1fffffffffffffffc000000003fffffffc018000000003ffffffffffffff
  | 2, 1 => 0xfffffffffffffc639ce7cc5e000001fe0ff1e60681a1462bf000000000003ffffffc0007fff8000000007ffffffffff00001fcfd800039f7b0003b83801c6660332b9c94052b9800fc0000000003f8ff3ffc0000007ffffffff80000000000
  | 2, 2 => 0x3ff00fff800f0035a00a019c71839ffaffdff37f5fdff7c000003c01e03300e03833057ffffffffffff800000000030000fffffff8f000000000000001fffffff1fffffff1fff8000003fc00003e0f80003e47fffff807c03800000000000
  | 2, 3 => 0xffffe0f0e7fffc639cfffc5ffffe38000fffe63001ffe64c0ffc03ffe003c00fffffc07ffffff807c03803e0f838000ff8c1cccd7ffa31b5affa33e07fe01fffff1ff07fff1ff38000003fc0003c00f8003c047fff8000000007fffffffffc
  | 2, 4 => 0xe3ff1cfffe66f31b5ad6a33fc7183f9fbccd473ef7ad477c0003ffc380003ffe70003fe7ffffffffffc780000000000ffff000000000ffffffffcc1fffe01ffffffe007ffffe03ff00070001ffc0c6003fc0c981c600666b035001ad63500f
  | 2, 5 => 0xfc00ff0007ff0ffc00e70fe6000001fe0ff1fffffff1fffbf00000001fe03ff003fc3e17fff8000000007ffffff8000ffff00ff07f8fffffffff000000039ffa0001ffffe001f700000000000003ffffffffe500007ffffc007fffff8007fc
  | 2, 6 => 0x70e33329814ce4a5214cc00000000000001f07c1f1ff280ffc03ffe003f39ffca7f3600007ffffffff8000000062fffff00000000000000fff001fffe01fe0fffff07c1ffff2c000000001fe3c00003e3c017ffff07873c3e7fffffffe2f
  | 2, 7 => 0x3f0e3f3ef9fdc639ce7ccdffffffffffffffff800001fc00fc3ffffe0003fffff9f3fe70000e000333018dad6b519ffc00ff0007ff0fffffff0fe60001fe000ffe000000001fcffffc00001ffc000003ffc01fe007f8003ff87ffffffffff
  | 2, 8 => 0xfc00ff0007ff0f8000f80f8407e1c7e7df0f99cf7bcf99bc0ffc03ffffffc00ffc03c07f0007e0003ff87fc007f87f3ffffff00f807007c1f000069f801fe000ffe1fffc1ffffcc0003ffffe0003fff80003fc7ffffffffffffe3000738623
  | 2, 9 => 0xffff00ff07f8ff83e0f8ff940000000000000000000000000003ffffffffc00003ffffff1c60e7fff33518dffeb519f000000ff07f8fc0000e00c040000000000000007fe01e033fffc73ff5ffbc000000000000000e66680000018c00000c
  | 2, 10 => 0x3f0e0f0e787cc639cfffc5ffffe3999accd5fffffffe67ffffffffffffff18e739f0000000007f800007ffff8007c800001cccd00003180000032038e7c6665332b9c8005219838ffc7333599a8c6fff5bccf8e39f18000cc86725294ae60
  | 2, 11 => 0xfffffffff00000000ff9f801fe000ffffff801fe1fcc00038c000000339000003307fffff807c00003e0f838034e38c1ccfd67eb39b7adeb3bff81e3e0030000038060000400003fffffffff39294a57ff81f8707873ffe7f1ce7fe7ef
  | 2, 12 => 0xffffffffffffff000ffe0001fffff000000000001ff3ffffffffffffc00003ffc01f1c60e666b33518dffeb799fff8f1fcfde7eb31b5ad6a33ffffe000000001f0001f000000fc003c3981b000e731b00780007fe6680007ffff8007fc
  | 2, 13 => 0xffff000007fffffffffff007fffe00000000000001ffe0000fc383fffe1ff18e739f317ffffffe66bffd000000000000000fffff8000fffff0003380001fffe00001ffffe001fe3fffffffffffff18e70003167fc67fe66bffd00000000000
  | 2, 14 => 0xfc00ff0007f80ffc00ff0fe407e1fffffffff8c739cf9ffffffc00000000000ffc03c007e078000003c1800000c18000000fffff8000fe3fc000fd8000001fe00001f07c0001f200fff83fffe1ff18e739f31780000000000007fe007f87f3
  | 2, 15 => 0xffff1cfffffff31bfffff33e07e001fe0ff1ffc7f9ffff2bfffffc03e01c0000001c01affff800003fff9ce31fff9d3038c1cccd000a31b5a00a339ffffffffffffe007fe01e033f003fc001ffc3ff297fd7f9f1fe7e7e7bf3f7bdef7bf7bf
  | 3, 0 => 0xfffffffff8000ffffffff00007ffc1e1cf0f98c7ffcff8bffffc7333599e8c6d6b5e8cf81ff8e7ffc00798dff80799c03fffffffffff003ff00fffff8003e1e30f00738c63007400fc003ff8003c00ff003c067e00700003ff87fe007f87e3
  | 3, 1 => 0xff07f8ff83e0f8ff940000000000000738c6306743fffffc001ffffff003ffff980007ffffffff8000000019fffff000007fff00000d6a007c7183f9fbcfd6636b5ad477c0003ffffe0003ffffc0031601f8707873fffe31ce7ffe2f
  | 3, 2 => 0xfffffffffffff31b5ad6a33e0001c000000018c001ce18800fc380001e1f3180039f31180000000000007fffffff80003f0fff0e787cfff9ce7cfffc719fffffccd5fffffad5ffc0fc383c39e1f318e739f317fe007f8003ff87bc007b87b3
  | 3, 3 => 0xe3fc1cfcf666e31bded6e33ff80000000ffe000001fe000c000383c39e1f3180039c3178000007f83fc7fffffffffca0000fffff8000ffffffffffffffe000000001fffffffffcc71cf8ccca665718210853107fff8000000007ffce7fe000
  | 3, 4 => 0xf007f8cf8380f8cf9407ffc1e1cf0ff8c739cff8bff003fc001ffc3ff003583f98000000000000000000007ffff8f1cccd666a39f7bdeb33e0001fffff0001ffffe001fc3f03ffc001ffc3ff18ffcff981f8707873c3e631fff3fe2f
  | 3, 5 => 0xe3ff1cccd666f31b5ad6f33fffffffffffffe00000001ffffffffc03e01c01f0001c018f1c67fffff3350000000000003ff00fff800f00000000001fffe00000fffe00001fe000ffffffffffffffffffc0000071c60e666b33518dad7ff99f
  | 3, 6 => 0xffff000000000fffffd6a00038e7c666500019c94a52b9838000700019980c6000000c87ffffff873ffe7ffffffffff03f0e0ffe787fc63fce7fc5ffffe0000000e0000000e0007f003fc001ffffff003ffff981f87fffffc3e631ce73e62f
  | 3, 7 => 0xfffff8ff83e0f8ff9c000001fe0ff1ffffc1f1ff2bfffc00001ffff39297fff31fffffffffffff8000000000cfc0f1f0f1878339c630003a00001fffff00018c0000018800e000303181a0c6d6b5a8cf80007ffffc007fffff807ffc
  | 3, 8 => 0x3f000f0e000c0039c00c0180000000000001ffffe001ff3f003ffffe0003ffffffc3fe7e007f8003ff87fe31ff9ff3fffffffffffffffc00ff0001c001fe000fce1ff801ee1fcff03c7c3c61e0ce7000600e87e007f8003ff87f0007f87e3
  | 3, 9 => 0xff07f8ff83fff8ff9dc71839ffaffde00000000003ffff83c39e1f000000000007fffffffff33500000000000fc0c1f0c1078239c421823a1f801fe000ffe1ff801fe1fcc000380001e1c318000003100000007ffffc7fc1fffc7fce
  | 3, 10 => 0xfffff8000fff5a000ff9fffffe00000e00f83e0e00c40003ffffffe3fffffc003fe00007f8003fc07fe007c07f203f0e0ffff87cc63ffe7cc5e000001fe0ff1ff3fc7f1ff680003ffffe0003ffffc03ffe71ff8e667f33518dafeb519f
  | 3, 11 => 0xffff000007fff000000000000001fffff0001ef7bc001ef0000003fc1ffffe0f83e3fe58000707ff00007ffff8007ec0000ff00f80700000000006a0001fffff0001ffffe307ff00fc383ff9ffffe0f83e3fe501f8707873c3e7ffffffffff
  | 3, 12 => 0xfc00ff0007ff0ffc00ff0c46000039fff0000637fe0006700003ffffffffc00000003f9ffff8e666bfff98dad6b519ffc0f1f000078039c631833a1fffffffe0fffe00000000000000003fc1fe3ff9f97e7ff57ffffffffffff80000000035
  | 3, 13 => 0xfc00ffffffff0ffc00ff0fe7c7183999affde636b5fde67ffffffc03e01c0180701c012ffff8000000007fffffc7800fc001f00067e039c00de03a7f81e000000000738c63060000003ffffffffc00000003e5000780078c00180031801800
  | 3, 14 => 0xfc00ff0007ff0c6000000c4038e1c660433299c9085299838000700019980000031800181ff80000000780000007800000000000666030000d60307fffe3999accd4636b5ffe67ffe307f3359fa8e7d6b7a8ef81f8707873c3e7fffff3e62f
  | 3, 15 => 0xfc00ff0007ff0ffc00ffffe7fffe000000001fffffffe033fffc000000003ffffffff17fe007f8003ff87fe007c07f2e000ff0006660ffc00d60fe7fffe000000001ef7bdefc0000fc383c39e1f339ef7bf737f1fe0e666bf3f18dad7bf19f
  | 4, 0 => 0xffff000007f80fffffffff84000001fff001e00000000030000380001e1c318e739f31781c00e666b3350018c63419fffff000000000f9bfafef001fffe000000001ffeb5ff4000000003fc1fe3c00000003e57fff8000000007fffff3e000
  | 4, 1 => 0xe38c1cccd7fff31b5ad6a33ffffe000000001fc7f9ffe0000fc3fffffe1f3ffffc003fe7ff87ff873ffe631ce73e62ffc0fff0007ff3ffc00ff3fe7c7183999accd473ef7bd677c0003ffffffffce718c60fff81ff80007c0000000f800004
  | 4, 2 => 0xffff000000000fffffffff94000001fe0ff1ff07c1f1fffff003fffc1fffc00000000007fff807ffc007ffffffff80c00001cccd666a31b5a00033e0001c1e1cf0f8000000018bc0fc38003801c0180701c012ffff8000000007fff07ff800
  | 4, 3 => 0xe0001c0007fe0f9800fe0fa7ffffc1ffcfffe00000000003f003fffc1ffffff003fc3f9f1c78e67ef33598dbdeb599fffff000000000ffffffff06a0001fffff0001fff38001ff3f003fc0019983ff003fc3f9ffff800000000601c0706000
  | 4, 4 => 0xfc00ffffffff0fffff000ff807fe01fff001e00738018033f03c703041808e718c60cc801f9f079f7c3ee31def3ee2fffffffffffff00000000000038e7c060430299c94a52b8800ffc03ffe003c00ffc0000601f8707873fffe31ce73e62f
  | 4, 5 => 0xff07f8ff83e0ffff97c71838000ccd463001ad464c01c380cc8665738290a57307e007f8003ff87fe007f87f003ff00fff8000003ff00f01800000000000000f83e0e00d7fffc000000003e0f80000007e007f8003ff87fe007f8193
  | 4, 6 => 0x3f000fff800c003ff00c01800003e1e30f0600000000743f003fc001e1c3ff003fc3f98000000000000631ce73e62f0000ffffffffff83e0f8fffe000001fe0ff1e00000001f280fc383c39e1f3f8ff3fff178000719994cc2e7252942e60
  | 4, 7 => 0xfffff8000f83e0000f91f80038000ffc1ff801fe1f4fffffffffffffc00003fffff8000000000000000007ff803fc00ff0007ff0f9800fe0fa6000038000c0c0630018c064ffe3c7f33799a8c7d6f5a8cfffff800003fff801fffff80f
  | 4, 8 => 0xfffff8000f9bfa000fb80000000000001fffffffffcc000380001e1c0000031800181f8707ff3c3e7f1fe73e7ef03f0ffffffffffffffffffffc7183999accd4636b5ad467ff003fffffffffffffffffff8000007f83fc7ff1fe7fffef
  | 4, 9 => 0xffff000000000ffc000000000001fffff0001ffffe001ff00ffc00000000000ffc03c007fff800003fff8000073e003fc001f0f0078339c601833a1fffe000000001fffffffe74380007333599a8c6003580cfffffffffffc3e00000000000
  | 4, 10 => 0x1cccd000031b5ad6a33ffffe0000000018c738000003fffffffffffffe0f83e3c0000007ffffffff801ff807ffffc0fff001fff0ffc03ff0fe7f81e3e1e30f06000000000000000000000003fffffffffe01fff0787fc3e631cff3e62f
  | 4, 11 => 0xff8f1cccd67eb31b5adeb33e000000000fffe0000000000ffe33ff335ffebffd6bfebff8e39f19994ccae72528006601c00e33329990ce4a5290cc1c71839ffaccde637f5ade67f8e3073fff99bcc6d6b5a8cffe007ffffffffffe007f87ff
  | 4, 12 => 0xfff0ffffffffcfffffffcffffffff9f9efcfdffffffffeffffc3ffff9ffffffff3ffffff1c67fe66b3357ffad6b57ffe38c1cccd666af9bfafef33e07fe01fff001e73ffe31e7700fc0000000003fffff9f0007fff807f8000000000000000
  | 4, 13 => 0xfffffff80ffffff80ffdfffffffffffff80701c1982b8e33ffffffffcc6d6b5abffffff80000000003e0f838000e38c1cccd7feaf9b5afeafbfffe1fe000ffe1fff39ff9fcc00038ccca6654000000033000000000000006725294ae60
  | 4, 14 => 0xe0ffe7f8ffe3fcf8ffddc7183999accd5ffffffffffc0003ff3340003ffd68003fe7ffff07873c3e7fffffff800ff8cffffffffafffffffafffffffffffffffffffffad5ffffffffffffffffdef7bdfbdf8000707ff00007f1fe0007ec
  | 4, 15 => 0xffff07f8ffffe0f8fff5ffffffffffffff37f5fdff7ffffffffc1fffffffffffffd80000f878c0001ce318001d0ffffe00007870ffffffffc47f801fe00000e00f8000e00c7fff3fff3dfffbfff7bffbfffe00007f83fc7ffff07fffca
  | 5, 0 => 0xe38c1cccd666afffffd6a33e0001c1e1c0001ffffe0018b3fffffffffffffffffffffe57ffffffffffffffffffffff31c73e30028010064050100400000000000001ff8000000038ff3f3ffdfffffeffbffffffe007ff803ffe7ffc07fe7fb
  | 5, 1 => 0xfc001c0006660ffc00ff03260001fe01f00000f83e0000d3f000000000003fff83ffc0071c60000000007cdfd7f7800ff8c1cccd666afff5affa33fc718000000001fffffad4003fffffffffe1f3ffffffffffffffffffff3357ffffffffff
  | 5, 2 => 0xffffffffffffffe3fcffffdfffffffffffffff07c0001f23ffc0000000003ffe73ff00000398019940028005280280000001cffd0000f9bfa000fb9ffffff99afff5ffffffffffffffc73ff5ffbfffffffffefffffffffffffffffad7fd7ff
  | 5, 3 => 0xffffff80cfffffe0cffc38e600000332a0000052a0000000733340003ffffc000ce00007fff800007fff00007f8e38cfffffffefffffffeffffffffffffffffffffffffe67fffffffffffffffffff9f3fffff87ff873ffe7fe007f87f3
  | 5, 4 => 0xe3fcffffffe7effffff7effffffffffffffffffffff1fffbf003fffc1ffffe0f83e3fe57e007ff873ff87ffce7f87ffffff00ff00000fffffffff91f801c0000f0e1ff801fe188ffffffffffffffffe73ff3ffffffffffffff87ffffffffff
  | 5, 5 => 0xfffffff8ff83e0f8ff95ffe1c1e1cf0f9fff39ff98bffffffffffffffe0003e03e17ffff078700007fffffffe2cffffe0ffe7ffffffffffffdfff19ff99afff4636b5ad467fffffffffffffffff83ffffdfffffffffffffffffffffffc
  | 5, 6 => 0xfffffffffffffffffffffc5ffffffffffffffffffffe1fffffffffffffe3fffffffffff7fc60000000007ffad7fd000e38c1cffd666af9bfad6afbffffe01e00f019ffffffff82bf003fffc1ffc3fff83fc3fdffc67fffebfffffffd7fffff
  | 5, 7 => 0x38e33fffff99a8c6d6b5a8cf80000007803c19c0300c19c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd20ff5547ff0ffd08ff0ffedb6bdbfe8fffffd7d1fffffdb483b5551ffc3fa423fc3ffb4cab6ffa3ff7fd5f47f7fff924afffffaaa0fffff420ffeda41daaa8ffe1fd211fe1ffffffe4aaaf557eb5bdef7c00244aa4ff83fc7d41705c7d40
  | 0, 1 => 0x489549ff07f8ff83e0f8fa804fe149c1ce0f9ad739cf8afc9ec093031c1f14ac639f15ff4cabeffa3ff7fddf47f7fff6db5edff47ffffebe8ffffffd200faaa8ffc1f7211fc1fff2a75f7ff5febfeefebebfffa44aa4ff83fc7fc1f07c7fca
  | 0, 2 => 0xffffdbffbffdfad6f7bdfa800000daaa85540a5210841ffe492bffffeaa83ffffd083ff9290722823c386b4847386bfe38c3cccd666a73b5ad6a77f25be25557001e02dee01e00071cf0ccca665631294a562013f8727873c3e6b5ce73e6bf
  | 0, 3 => 0xffffb6eaff57fffffffff57e4fe101414a0b9085294b8003fffe4aaaf557ffffffffc007ffffffffffffd6b7bdefd406ff5edffe7ffffebfcfffffe912a01540aa1ff07c1f1e0009fc393c39e1f35ae739f35ffe907faaa3ff87fe847f87ff
  | 0, 4 => 0x6d20ed5547ff0fe908ff0ffe470049818c0d0a56318d0afe0820f33348881ced69081dfa44aa4ff83fc7d41705c7d40d80f5b1f18f8329463183a812495fffff5541ffffe841ffe492bffffeaa83ffffd083ffb7faf6fff3fffff5fe7fffff
  | 0, 5 => 0x6db500000555f00000bdf00005be01557001e005ee01e002d483fd551ebc3ff4239c3ffb7fad67773bbfff5fe7ffbbf924afffffaaa0fffff420ffe4a4148808e0e1ad211ce0afff483fd551ffc2b5002f42a031c2166663335395ac6b53bf
  | 0, 6 => 0xeb9d7dffd7feffbbfafefffec20058888ccc0e5211ac0efc9fc293839c1f35ae739f15fa44aa4ff83fc7fc1f07c7d40fd20ff5547ff0ffd08ff0ffe4f4149818e0f1ad631cf0afeddaad803e01c15f47d1c15fffffdf777fbbfffffffffbbf
  | 0, 7 => 0xfd20ff5547ff0ffd08ff0ffffffffffffffff5adef7bf501225527fc1fe3ea0b82e3ea0129076aaa3d787f4847387ff489549ff07f8ff83e0f8ff952495fffff55415adee0015038400f11119981ce423581df93f852707383e6b5ce73e2bf
  | 0, 8 => 0x239064f0c786cd2b98e6cd7e4a5fc8b4bf0e7ad2d7ce7aff8610f331199a9ced235a9dfc9257ffffd5507ffffa107fffffffffffffffad6f7bdfa81fed5fffffffe1ffffffe1ffe4003fd550aa83ff421083ffc92549555c0007ffffa10000
  | 0, 9 => 0xfffffffffffffffffffffffe912a93fe0ff1f505c171f501225527fc1fe3fe0f83e3fe571c61e666b33539dad6b53bf4895495507f8ff8100f8ff95ffe1ffebcfff9fff39ff9ffff483fd551ffc3ff423fc3ffa44aa4ff83fc7fc1f07c7fca
  | 0, 10 => 0x5290842057ffa41feaa8ffe1ffa11fe1ffd225527fc1fe3fe0f83e3ea01080122023030294846302bf27f080a0a505cd6b9ce7c0012495fffff5541ffffe841ffdbed493031d5fd4ac63ffd5f92d800000282e0000052e000
  | 0, 11 => 0xe38c3cccd666a73b5ad6a77f24957dddf4441ffffe840efc9fc393c39e1f35ae739f35fffffffffffffffffffffffff924a92aab8000ad6f7000001c6107999accc0e76b5ac0efd8e10b333199a9cad635a9df93f8727873c3e6b5ce73e6bf
  | 0, 12 => 0xfffffffffffffffffffffa804fe1c9e1cf0f9085294b9001ae55b7ff1ffbfeafe3fbfffa44aa4ff83fc7d41705c7d40b76ab600f807007c1f07006a912a93fe0ff1ff07c1f1ff29225527fc1fe3fe0f83e3ea012d8727823c3e6b5c473e6bf
  | 0, 13 => 0xe38c3cccd666a73b5ad6a77fb000360a00f0052800300502ddaad803e01c01f07c1c01aec078d878c3c194a318c1940e7fcbcecf767ef7bdef7e77ffa4124000aaa1ffa11fe0003fffffffffffffffffffffff800036aaa1550000000007ff
  | 0, 14 => 0xffff92aabd55fffffffff001fa41feaa8ffe1ffa11fe1fffffffffffffffeb5bdef7ea0000036aaa1550014040107ff0240e4f0e2820d6b9c420d7f6ff5ffffff5f95adef4b9500518a0800a0040110140400013d812606383e2958c73e2bf
  | 0, 15 => 0x6db5edff47ffffebe8fffffe4a4048808e0e0a5211ce0afffffe4aaaf557ff5fdff7c0049257ffffd55056b7b800540e38c3cccd666a73b5ad6a77ff71e7f9fbcfd6f7ef7bd6fff8e30f333599a9ced6b5a9dff7de9e666bbbfb9dad7ffbbf
  | 1, 0 => 0xfd20ff5547ff0ffd08ff0fffffff25557aabffffffffe0009fc393c39e1f35ae739f35f93f8727873c3e6b5ce73e6bfdadfdbffbff8fffffffaff952495fffff5541ffffe841503fffe4aaaf557ffffffffc007fffedffdffefd6b7bdefd40
  | 1, 1 => 0x6db500000555f00000bdf001fa4124000aaa1ffa11fe00000b7c02aae003d4affd0bd5fa44a925522a97fc1f07c7835ffffffffffffffffffffffff2495fffff5541ffffe841ffffffe4aaaf557ffffffffc006d6f8dd7dc3c794b7b8c7940
  | 1, 2 => 0x489549ff07f8ff83e0f8fa800000daaa85540a521084150129292556ffe03e045fe03e57e90490002aa856a005e8000ffff92aabd55fffffffff001e79d7dddfccd5fffffad4eff8e30f333599a9ced6b5a9dfffffffffffffffffffffffff
  | 1, 3 => 0x924afffffaaa0fffff420ffffed5fffffffe15adef7a15038e00f313199a1cec635a1df93f852707383e6b5ce73e2bf27f0e4f0e787cd6b9ce7cd7fffff7dddfeefffffffffeefd225527fc1fe3fe0f83e3fe57ffffb7d7febfffffffffebf
  | 1, 4 => 0x6db56d5547fff00000bdfffe3841862203321188005211038f7cf3bbf99bdcefff5bddfc96f89555c00780b7b80780000002400400205290842057e95be015570a1e005ee31e0009ec093031c1f14ac639f15fd1c41e666b13439dad6343bf
  | 1, 5 => 0xfffffffffffffad6f7bdfa816a41feaa8f5e1ffa11ce1ffd291793c38b48f5ae7168f5f93fff27d7fc3feb5fff3febffd20be4447770ffd08ff077e4fe1c9e1cf0f9ad739cf9affffc3ffd79fff2b5a52f72a0244aa4ff83fc7fc1f07c7fca
  | 1, 6 => 0xb520ff5547af0ffd08e70ffffed5fffffffe1ffffffe1ffeddabfffffebc3fffff9c3ff8000000000000294842102bfffffbeeeff77fffffffff77edfebdbffcffff585e97bf5038610f331199a9ced235a9dfa44aa4ff83fc7fc1f07c7fca
  | 1, 7 => 0x1042c333288808c4a5000881fa41feaa8ffe1ffa11fe1502d483fd551ebc3ff4239c3ff929024ff815687c1f02287ca924a92aab8000fffff4200012001feaa855415a8000015036b7f6ffeffe3ffffffebea05bfd7b7d7fc3e7fffff3e6bf
  | 1, 8 => 0x6db500000555f52908fff57e900092aa0ff01f0201f01f2bf483fd551ffc3ff423fc3ffc1041e666911039dad2103bfc28c3cccd662a73b5ad2a77edfebdbffcfffffd7f9fffffffffe4aaaf557ffffffffc00129076aaa3d786b4847387ff
  | 1, 9 => 0xb7faffffffafcfffffe7cfffb5bfb7ff7ff1f5adef71f50096c393c11e1f35ae239f35fc80509000c00000a0180000027f0e4f0e787c84294a5c8012134a5e03f019a2f07c19a280000b111088814a421081dfed6fc9555ea87d6b7bdc7800
  | 1, 10 => 0xd89f5bff1ff8fa96e3b8fa804fe1134b4a5b9ad739cf8502ddaad803e01c01f07c1c15f93d0726863c3c6b58c73c6bfd84fdb3f38f83ad4e7183a81ffff25557aabffffffffe0000b7c02aae003d4affd0bd5ffe907faaa3ff856a005e8540
  | 1, 11 => 0xe38c3cccd666a73b5ad6a77e4b6048808e0f8a5211cf8afc11c300c08605210210852007ffffffffffffffffffffd406f6a00aabd550002f7bd0001b5bf25557aa1fffffff5e0009fc393c39e1f35ae739f35fc1043effe95507ddfd2107ff
  | 1, 12 => 0x9095ff5542aafffd0842fffe912a93fe0ff1ff07c1f1ff2bfffe4aaaf557eb5bdef7d5f80002088804400000000044027a024c0c707852b18e7857fffff7dddfeeff5adef7be401225527fc1fe3eaaba2ebebaf1c61a646b23539dad6b52bf
  | 1, 13 => 0xfffffffffffffffffffffffedb6a00000aabea5211ffeafffeb2fb335ddebffd6bfe9df91ef92757f037a95ffe37abf2760e4f0e7870d6b9ce70d7e912a93fe0ff1ff07c1f1f5000b7db7ffeaabc00bdc03fffa44aa4ff83fc7fc1f07c7fca
  | 1, 14 => 0x924afffffaaa0fffff420fff0000788884440e7210840effffffffffffffff5fdff7fe5244aa4ff83fc7fd5f47d7fffe38c34c8d646a73b5ad6a57ffffffffffffff5adef7bf5030a30f333598a9ced6b4a9dffffffffffffffd6b7bdefd40
  | 1, 15 => 0xfdb5ffff47ffffffe8ffffffb01e361e30f06528c6306503ffff6ffefff7fffffffffe55bb55b007c03803e0f838035ffffffffffffffffffffffffc20078888ccc0e7211ac0efe4b7fffffeaabfffffd0bfff812500555c0000017b800000
  | 2, 0 => 0xfffffffffffffffffffffffec70849818c8d4a5631ad4aff603c6c3c61e0ca518c60ca06d6ffffffffd7ffffffd7ffffffffffffffffffffffffffe912a93fe0ff1ff57d1f5fffffffe4aaaf557ffffffffc000000000000000294842102bf
  | 2, 1 => 0xfffffffffffffffffffffffe912a93fe0ff1ff07c1f1ff2bfdaa4aaaf5543ffffffc0007fffc9555eaafffffffffabf920a3fcfda2a07bf7b4207fe386386660332b1894052b101bfd602aa9557ffaff3ffc00000036aaa155000000000540
  | 2, 2 => 0x2df00aab800f002f700f001d73afbffaffdff77f5fdfffc024103c01e03340e03833457ffffffffffffd6b7bdefd40dadffffffffafad6f7b8fa81b5bffffffff5fffffff5fffc000127fc0aa03e0f81003e55bb55b007c03802a0b828000
  | 2, 3 => 0x6ff5e4f0e7d7fd6b9cfffd7fdb6a78888eefee7211ffeefc0b7c02aae003c00bdc03c005bb55b007c03803e0f838000efac3cccd777a73b5affa77e95be93ff7ff1ff07eff1ff28025402a80003c00b8003c007fffc9555eaafffffffffabf
  | 2, 4 => 0xe3df3ceefe66f73bffd6f77fe71c7f9fbcdd4f7ef7ad4ffe4903ffd78aa83ffe71083fffffffffffffffd6b7bdefd40ffff92aabd55fffffffff000dffe01557aabe005ef7be003b480f1111ddc1ce423fc1df91c612646b035295ad6352bf
  | 2, 5 => 0xfd20ff5547ff0ffd08ff0ffe912a93fe0ff1ff57d1f5fffff4836d541ff43ff423fc3e57fffc9555eaafffffffff800ffffdbffbffdfffffffffa812495fffff5541ffffe841ffc00000000000014a4210814549257ffffd5507ffffa107ff
  | 2, 6 => 0x1472c333298948c4a52148800000000000000a0200800a280b7c02aae003c00bdc03c00000036aaa1550000000007ffffff92aabd55fad6f7bdf000db6a93fe0ffbff07c1fbff29225400001543c00002e3c007ffffb7d7febfffffffffebf
  | 2, 7 => 0x27f0e5f1e78fcd6b9ce7cdfffffffffffffffffffffffffedfebfffffebf3fffff9f3fff0801e222333039c846b03bfff6affffffff0fffffff0ffe0000daaa8554000000001ffdb6d400001557c00002f7c007e907faaa3ff87fe847f87ff
  | 2, 8 => 0xfd20ff5547ff0fd500fd0f946fe5cfe7df1f9bdf7bcf9bfc0b7c02aae003c00bdc03c0076907eaaa3ff87fc847f87ffb76ab600f807007c1f07006bfb6bfffe8fffffffd1fffffe492bffffeaa83ffffd083ffffffffffffffffffffffffff
  | 2, 9 => 0xffffdbffbffdffd7f7fdff94912a01540aa1f505c171e0000001b5550aa8000000003fff1e71e777f33539dffeb53bf489549ff07f8ff83e0f8ff94000000000000000000000003ffffffffffffeb5bdef7ea041041e666911039dad2103bf
  | 2, 10 => 0x27f0e4f0e787cd6b9ce7cd7fffff7dddfeefffffffffeeffffffffffffffffffffffea049256dffdd5407ffffa107ca82083cccd222073b5a42077e38e786665332b1894a52b1038f7cf3bbf99bdcefff5bddf8e39e19994ccac625294ac40
  | 2, 11 => 0x6d5542aa000000000ffffa41feaa8ffe1ffa11fe1ffc40030c440220231000002205bb55b007c03803e0f838035eb8d3dcfd67eb7bb7adeb7ff2014240030000028060000000001b5550aa8000000003ffb7f876faf3ffe7f5ce7fe7ff
  | 2, 12 => 0x924afffffaaa0fffff420ffe0000daaa8554000000001fffffffffffffffeb5bdef7ea071c61e666b33539dad6b53bffb8f3fcfde7eb7bf7bdeb7ffffff25557aabffafeffbe0008f409383981b14ae731b15fc9257ffffd5507ffffa107ff
  | 2, 13 => 0xffff92aabd55fffffffff000db6a00000aabe000017be0009fc393c39e1f35ae739f35ffffffffffffffd6b7bdefd40924afffffaaa0fffff420fff2495fffff5541ffffe841ffffffffffffffffffffffffffffd67feeebffd56b295ed540
  | 2, 14 => 0xfd20ff5547ff0ffd08ff0ffe4fe1dbebcf5f9ad739cf9ffffffe4aaaf557eb5bdef7c002402800000281800000c1800924afffffaaa0fffff420ffe912a93fe0ff1ff07c1f1ff289fff93ebfe1ff5afff9ff5f8000000000000294842102bf
  | 2, 15 => 0xefff3ceeff77f73bfffff77edfeb93ff4ffbffd7f9ffff2894809001001c0000001401ab6da800002aaf800005ef800828c3cccd222a73b5a42a77ffffffffffffff5adef7bf503f483fd551ffc3ff423fc3fff3fe7e7e7bf3f7bdef7bf7bf
  | 3, 0 => 0xfffffffffffffffffffffa804fffc9f5ff0ffad7ffcffaff9eb0f333599e9ced6b5e9dfc16f9e777d117b9dffa17bbf02df6dfffaaaf002f700ffffb014361e30f00528c63005000b5402aa8003c00bd003c007e907faaa3ff87fe847f87ff
  | 3, 1 => 0xdadfdbffbff8ffd7f7f8ff94000000000000000000000003f6d7fd551ffffff423fffff800036aaa1550000000007ff6db500000555f00000bdf001c7187b9bacdd4e76b5ad4ffe492bffffeaa83ffffd083ffb7faf27873ebfeb5ce7ffebf
  | 3, 2 => 0xfffffffffffffffffffffffe4a41c8a08f0e1ad211ce1afc96c391411e1f35a4239f35f800000000000029484210000b7f0fff5e7afcfff9ce7cfffe79dfffffddd5fffffad5ffdbfd793eb9f5fffaff3fff5ffe907faaa3ff87fe847f87ff
  | 3, 3 => 0xe3dc3cecf666e73bded6e77eda4000000aaa0000017a0000948391411e1c35a4239c35fa44aa4ff83fc7fd5f47d7fca924afffffaaa0fffff420fffffff25557aabffffffffeafc71cf0ccca665631294a56207fffc9555eaafffffffff800
  | 3, 4 => 0x489049f507f8cf8380f8cf944febc9e1cf0ffad739cffafff483fd551ffc3ff423fc3ff8000000000000000000002bffb8f3ecede76b7bf7bdeb77f2495fffff5541ffffe841ffff4bffd7d7ffcfff5affcfff93f8727873c3e6b5ce73e6bf
  | 3, 5 => 0xe39d3cccd666f73b5ad6f77ffffffffffffff5adef7bfffeddaad803e01c01f07c1c01af9e77fffff77556b7bca554002df00aab800f002f700f000db6a00000aabe000017be003ffffffffffffffffffffea071c61e666b33539dad6b53bf
  | 3, 6 => 0xffff92aabd55fffffffff00038e786665332b1894a52b1038400f11119981ce423581dfffffffffffffffffffffffff27f5e4fae787fd6bfce7fd7e4a400000000a0000000a0003f6d7fd551ffffff423fffffdbfd7fffffd7e7fffff3e7ff
  | 3, 7 => 0x489549ff07f8ff83e0f8ff95b12bb7fe0ff1ffffd1f5ff29b6d400001557c00002f7c007ffffffffffffd6b7bdefd40d80f1b0f18783294631832812495fffff5541ffffe841ffc8e009303181a14ac631a15fc96ffffffd557fffffa17fff
  | 3, 8 => 0x2d000a0a000c0029400c0000000000000000a5210840afffdabfffffffc3ffffffc3fffe907faaa3ff87fe847f87fffffffffffffffffffffffa81ea41feaa8fde1ffa11ee1fff603c6c3c61e0ca518c60ca07e907faaa3ff87fe847f87ff
  | 3, 9 => 0x489549ff07f8ff83e0f8ff95d73afbffaffdf525e579f503ffffdbebff5feb5bdef7e007ffffffffffffd6b7bdefd40d80c1b0d1078229442182281fb6bfffe8fffffffd1fffffc948391411e1c35a4239c35fa56fa4ffdffc7fc1fbfc7fca
  | 3, 10 => 0x924afffffaaa0fffff420fff6ed56c01f00e00f83e0e00d76b7fffffffebffffffebfffec007faaa3fd07fe847d07ff27fae4faff87cd6bffe7cd7e912a93fe0ff1ff07c1f1ff2a492bffffeaa83ffffd083fff1e71e667f33539dafeb53bf
  | 3, 11 => 0x6db500000555f00000bdf0012495fffff5541ffffe841ffd225527fc1fe3fe0f83e3fe549257ffffd5507ffffa107ff00002400400200000000006b2495fffff5541ffffe841ffdbfd7b7ff9fffff0fd3f7fe513f8727873c3e6b5ce73e6bf
  | 3, 12 => 0xfd20ff5547ff0ffd08ff0fff049479ddf4440e77fe840efc0001b5550aa8000000003fff7de9e666bbbfb9dad7ffbbfd80f1b0f1878329463183281fffffffffffff5adef7bf501225527fc1fe3fe0f83e3fe57ffffffffffffd6b7bdefd75
  | 3, 13 => 0xff6affffffff0fffffff0fffd73a7999aeedee76b5fdeefeddaad803e01c01f07c1c01affffc9555eaafffffffff800f9003f45467e07bd08de07ffb01e241430a06528c63060000001b5550aa8000000003e5000780050c00180031801800
  | 3, 14 => 0xfd20ff5547ff0ffd08ff0ffe38e1866243329189085291038400f11119981ce423581df804a8000000078000000780061002c444666072908d6077fdf7a7999aeefee76b5ffeeffee30ff3759fa9efd6b7a9ffdbfd7b7d7fc3e7fffff3e6bf
  | 3, 15 => 0xfd20ff5547ff0ffd08ff0fffffff25557aabffffffffe003fffe4aaaf557ffffffffd5ffe907faaa3ff87fe847f87fff100ff5546ee0ffd08d60fffffff25557aabffffffffe0009fc393c39e1f35ae739f35ff3de1e666bb3f39dad7bf3bf
  | 4, 0 => 0xffffdbffbffdffffffffff94000000000000000000000000948391411e1c35a4239c35f91c01662631342958c6343bfffff92aabd55fffffffff001ffff25557aabffffffffe001225527fc1fe3ea0b82e3fe57fffc9555eaafffffffff800
  | 4, 1 => 0xe38c3cccd666a73b5ad6a77fffff25557aabffffffffe002dfebfffffebf3fffff9f3fffff87ffaf3ffe7ffce7fe7fffd25ff5547ff3ffd08ff3fffc7187999accd4e76b5ad4efc0001b5550aa8000000003ff812500005c0000000b800000
  | 4, 2 => 0xffff92aabd55fffffffff514912a93fe0ff1ff07c1f1fffff6d7fffd1fffeb5b82f7ea07fffc9555eaafffffffff80082083cccd222073b5a42077e0000c8a08504000000001afc9d829003801c01a0701c01affffc9555eaafffffffff800
  | 4, 3 => 0xe9007d5547fe0fb908fe0ffffffffffffffff5adef7bf503f6d7fffd1fffffffa3ffffff1c79e676f335b9dbdeb5bbfffff92aabd55fffffffff06b2495fffff5541ffffe841ffff483fd551ffc3ff423fc3ffffffc9555eaaffebfbfef800
  | 4, 4 => 0xff6affffffff0fffffff0ffe05be01557001e005ee01e003603c683861c0ca518c60c8013f9f27977c3eeb5def3eebffffffffffffffad6f7bdfa8038e784645322b1894a52b0000b7c02aae003c00bdc03c0013f8727873c3e6b5ce73e6bf
  | 4, 5 => 0x489549ff07f8ff83e0f8ff95c30878888ccd4e7211ad4efc31c704cc8665630290a56207e907faaa3ff87fe847f87ff02df00aab800f002f700f0000000000000000050100400d7fffe4aaaf557ff5fdff7c007e907faaa3ff87fe847f87ff
  | 4, 6 => 0x2da00aab800c002f700c0000000120a0050000000000503f483fd551ffc3ff423fc3ff8000000000000294842102bf48956dff47faff83e0f8fffe000092aa0550000000001f29bfd793eb9f5fffaff3fff5f8c29e19994cc2c6252942c40
  | 4, 7 => 0x924afffffaaa0fd7f7400f95fa41feaa8ffe1ffa11fe1ffdb6d5b5551fffc00002f7fff800000000000000000000000fd20ff5547ff0ffd08ff0fff420078888c4c0e72118c0effce38fb33799a9cfd6f5a9dfb6da800002aaf800005ef800
  | 4, 8 => 0x924afffffaaa0fffff420ffe0000000000000a5210840afc948391411e1c35a4239c35f93f876fff3d7e7f5fe73e7ffffffffffffffffffffffffffd73a79ddaeedff77f5fdeefffffffffffffffffffffffffa44aa4ff83fc7fd5f47d7fff
  | 4, 9 => 0xffff92aabd55fffffffff001b5bffffffff5fffffff5fffc0b7c02aae003c00bdc03c0036da800002aaf800005ef800d8051b0f0078329460183281ffff25557aabffffffffe0038400f11119981ce423581dffffffffffffffd6b7bdefd40
  | 4, 10 => 0x82083cccd222073b5a42077fffff25557aabffffffffe003ffffffffffffff5fdff7ea0000036aaa1550000000007fffd2aff555fff0ffd0bff0fffb01e361e30f06528c630650000000000000014a4210815f93fd72787fc3e6b5cff3e6bf
  | 4, 11 => 0xeb8d3cccd676b73b5adeb77e000000000000000000000003feb3ff775ffebffd6bfebff8e39e19994ccac625294ac401c62c333299908c4a5290881c73a79ddaccdee77f5adeeff8e30f333599a9ced6b5a9dffe907faaa3ff87fe847f87ff
  | 4, 12 => 0xfffaffffffffcfffffffcffffffffdfdffeffffffffffeffffd7ffff9ffffffff3ffffff9c67feeeb7757ffad6b57ffeb9d3ceed776ffbbfafef77e05be01557001e005ee01e002dfea4aaaf4173fffff9f0007fffedffdffefd6b7bdefd40
  | 4, 13 => 0xda4afffffffa0ffffffa0fffffffffffffffffafeffbff2b8e31f7775bba9ced6b5abffdbb549005c02803e0f838000eb8c7dddd7feafbb5afeafffffe1ffebcfff9fff39ff9ffc00010444022000000000220000000000000000000000000
  | 4, 14 => 0x4ad5edffe7faffebfcfaffffc7187999accd4e76b5ad4efe4823ff774aa83ffd69083fffffffb7d7febfffffffffc00ffeeffffffffafffffffaffffffffffffffffffffffffffffffffffffffffffffffffff812076fff15507f5fe2107ff
  | 4, 15 => 0xd895ffff47faffffe8fafffffffffffffffffffffffffffffffffffffffffffffffffffc8050d878c14014a31800140fffff6faffd7fffffffffd7f6a416c00800e00f8100e00d7fff3fff7dfffbfff7bffbfffedaedff83fefffff47fffca
  | 5, 0 => 0xf3cebeeefe66afffffd6a77f2495edf5f5041ffffe841afffffffffffffffffffffffe57fffffffffffffffffffffff1462820028010044050100012001240000001ffa10840003bff7f7ffdfffffeffbffffffed87ffaa3ffe7ffc47fe7ff
  | 5, 1 => 0xfd20be4447770ffd08ff077f24956c01f00400f83e0400d7f6d64aa81557ffffa3ffc0075ce88554aaa7fddfd7f7800ffacbeccd777afff5affa77fe79d255578895fffffad4003fffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 2 => 0xffffffffffffffffffffffffffffffffffffffafeffbff2bffc24a8295573ffe73ff00000298011140028005280280082087dffd2aa0fbbfa420ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 3 => 0x92daffffffaacfffffe2cffe186200000222a0000052a002492afbbbe8883ffffd081dfc8007fffa15507fff42107fffbdffffffffefffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff87ffaf3ffe7ffce7fe7ff
  | 5, 4 => 0xf7feffffffefeffffff7effffffffffffffffffffffffffff6d7fffd1fffff5f83f7fe57fb07ffaf3ff87ffce7f87ffffffdbffbffdffffffffff95fa41eca08fae1ffa11fe1afffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 5 => 0xdadffffffffaffd7f7f8ff95ffe1ede1cfaf9fff39ff9affffffffffffffff5fdff7fe57ffffb7d7febfffffffffebfffffffffffffffffffffffffff59ffbbafff5ffeb5ff5ffffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 6 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd649444aaad7ffad7fd000e38c7dffd6eeafbbfad6afffffffa5f57fabfffffffffa2bf483fffd1ffc3fffa3fc3ffffdeffffebfffffffd7fffff
  | 5, 7 => 0x3cf3bfffffbbabfffff5abffa4028487803c1940300c1940
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 95 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 95 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 698 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 698 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 698 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 698 then wireAt i else 0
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
  | 5 => 5
  | 6 => 96
  | 7 => 711
  | 8 => 418
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdab9adb9b89317ae8932e62465bf55ea36f81bf6
  | 6, 0 => 0x9feb65d89ccfba159bd9d0d69b7e0b3c991f8330952e44db91b4fa168cd3e6e88b519803895fcb278770d2e9876464ba84747c4583d284528246d528815a45bb80229c2b7fbbbe007cfb892e7c27438e7b34caad79a616a3743fe7a97346579c71e6dfde70b143587033695b6e3e6fe3649ce4a76267bfe45d6c929a5d6a3fd555d1012851918937515b62374d0475a7497d94624918d7513df386f93ce114f339f6af9b32c01d73324dab4b313ded65304a38dc2fcf95e22b2c5d7326d30cac244b74c7240251f51ef95f351e5b5e511d2c090415a871a1152eb91712253a6e101344f50f26aa570b2f75a70927e89805a1fbed055ed8e00200232301233404
  | 6, 1 => 0xff3e886cf9d9e0a1f7324f91f67371f9f38f7126f35cf643f1eeaaa8f10d705cefb6620fe51a71b2e426bdc4de20a5eddc610a68d790068ed2625f3ad256d7b8cde6f856cd96a099ca2017aec7e6bd24c2cec4fabb94bef9bb22420dbabd3c41b8d20e11b28247b0af93b330aef1076aaaa5e883a4b8678fa3ca4d55a0ae19d2
  | 7, 0 => 0x16fa6d0e16db87d516d9da4616a045db1665bcdd1566e6f213ecef1312f79db512344f221234443f122445001193db231015f67c0facef040fa26a3a0f544ec70db22c3a0d69f8b30cd142340cd12b4c0cbe7aec0ca67d530c51f0e90c0222b40b9cd77b0b20270b0ac65b250a6e173a0a448bfe0a43a2c80a27a3d709f4a63c098867910975d7d209380fd408426d4b07f001d1079798d6074f518406eb5efe06e0b53e069a9c1e068504fc05adbcb6057547160562d82e0508f76c04f27c6e04c9cdcd04bc783904b758f40469870f04597f0c0430c5bf041491590406ef9302dd727602bc34270285c8da025be685024c165b00fe0bba00ddacaa00ab292d
  | 7, 1 => 0x2eecde952e44bd4a2dc2dfc42d6bd8602d3c4e342cf0b8ef2cdd6e902cc7021e2c9af34c2ba14e5f2b9b32122b7aa7222b6264c42b57d14a2b2a4f652adea7142a9d1417291bb89a285c4dd927b71d7427b0a806279a93582795f4ba275e425426bde4b62699e792260f2fa525c8e2e82592bbe8254d36b024d2d63e24b2ba81247d0fd323f4142323e6a35b23d66c01237cdf75235f00c722853e7422508b8921d7624f21c76e4921462e59213bcf5820e552502095c48220610577202c095d1e6fda161e4bb9171e164d8a1cef15081cd9d5571c9b82401c93e7991c1546661acd78dd1a74c35919a37236195e111b193520121931313f17c643f817bf34b4
  | 7, 2 => 0x48d1af4748a074f047f53279470492d1461e398f45f9c4884543d72d452fd3f844e89d0944a9e418449cab7f444e344d442f315143c02be1420439e541e1cfe041a332174195e459414c2a24413e9ec740f80d6b4062af31404261af40383abf3fa462ac3f565a033e06d4c33dda2b833dcc738c3da1925e3d7fd1de3d79f0be3d53b7463d459d153c799cf33c7351063c3132a73be97a793b7ba0d23b772aa23b6cdcb23abf5c353a6750383a13611739c157c739b588833926d0fb37235dc336ee023836e9b4de369f1995362e5c243506e00b34cc2cbc347febe23456d397341521d832dee4323202a67731cb1f3230166e862fce003c2fc206492f2ce4cc
  | 7, 3 => 0x5d81b6995d2738d75d2251fb5cbea7345c35b7855c1482955b9bbe6b5b956cea5b72c7095b5bdba75b2597be5ac5551e5aa9b1995a9ace705a50481d5a022caa59775ad458abd5f657fe302e57bbc010577cac4657725e565756bf36570d3e8b57070c4f566cd1dc562a450e56156b0c55cf124055beac2a55919f6c55801ac55569db40551bf51d54f180ab54f0ea985459f5dc542b245f53877f1851c743a151b27c0b519388af5132e2df51231ff251133db9508cb8124ff417044f8d054f4f794c924f3dc68f4f2eb7bd4ddd2f934dcababa4d854fa84d5727714d4a10db4cbfb1264c7a7c9d4be2eb4c4b453a6c4a4638e34a3fadf24982a83a48eba986
  | 7, 4 => 0x73348dae72d5e807729972dc722f1a6071b92228717cb6c070fde924705096566fb564ed6ee49ddb6ee1d8926ec921136def1a866dc9ac696da6f3c16d9071996d3864836cf6ca2c6cd6c8606c85ab036c15e9156bfb4b7e6bdbbe3f6bc734426b72a6146b71051d6af397156a31dc946a2ef03b6a28a5d769da8a64699adaf269659e8c68f996fa6880bd9d67fe6ecb679e9220679d2e7c6770f1946713386466eefd9965a0717364f452d764e7d4c564c9de65643c4cfc640b0b2163e67dd563e0daa3638280e963340903630d969562ccf2c46140747e610b40996107235260ad96c65fd157055fbe80c75f93d1ef5f58cc9f5ea479365e7a48b85d8b5095
  | 7, 5 => 0x89791292896d434e8955c375893e6377890870db882df26787e6404786b9a161868e905285966c7e85820d04854bebae85325e86846c584a846045eb842ce847840eb8c683cb0ce182af60f1829bc4ac827fdacf82075aa181f9df8781f1649781bf0b0b817ed1338031dae5800163fe7fefb15a7f7740317f34ac6f7f16c98d7ed72b9e7e36f1407e1a41d17e09bf007ddf8e827d3698b97cea26557cd8d37e7c8d0e017c35fc257bfd909a7b694c667b6057077b3c6fc47b35cfc17b2cdee67a7d51517a7bde1f79f6d08478efc14078d1f4b478273e62775bb929774daf8576cf6a3a7655c9c17516bf6674e5738374dd1885744b2fc67422bf8973f9033c
  | 7, 6 => 0x9f9ed0dc9f55cc2d9ef135449ee8402f9ed902429e937c8b9e57715f9d94ea5e9d693aad9d2c109c9d2794039c542b6c9b69b2ca9b65e7b79a9a9c9d9a8f70539a53094c9a3a2cdd9a1f044199eba47299e8769b98d1428798a1d40c97acbdb19757991a97457b0a9661c83b96563e0c95dcf3a8955b5d46950e478c9430861d937441ff928f374990f27a009066cae39041c92b901edd428ff1716e8fe15a178fb3ae968f9cdb348f7a7b728f599bbe8eec82708df2c8258dc0fb368dafcf868da15e9c8d6344ae8d6196138d31ab898d0967c28cec95968c6299ca8c5bedf68be79df08b09f57a8aa2b39f8a6c67b38a543bd989bda9a389aeb17089a81592
  | 7, 7 => 0xb5c738d6b5c72fceb5a174f8b4dfba77b3e0c6e7b3b5714eb398956eb38e477eb3425201b2de4f3db2ab3aa7b257ff9eb21132e4b17be717b14e9730b14d27d4b12b8a76b0986419b03607c1affadb47af95b2a8af12edf9aeb15ffcae320383ae27b593ada54cd5ad3c9579ad222919ac52b293ac013418abc7603fabb50135ab96218aab5b74a9aac1d3c5aa66fef0a9c4022ca908566ea8d1e28da89574a1a84c7657a75efc19a711ac78a699b8eba6076445a5b70c88a4bc5e18a4b15724a46037bda454e127a408e3d7a30fcefea30438a1a2b7fc6fa2ac0e11a257c8cfa21e5207a20951b7a1cdfa4aa13bc272a11191f4a0d8e4b1a00816c69fabd1cf
  | 7, 8 => 0xce44f224cdd1fc9ccd97494dcd88a925cd221a8ccd0b20feccbd058bcbcd89eecbc0b069cb503a95cb10e67ecaaacbaaca68ec72ca6087f4c9b7449fc9544dabc952a32ec8844109c8755623c871f6cbc7d6cdfec7b0a9cac7ac598cc579d2b2c544ca0dc4b81831c45af3f8c3edbbc0c25b691bc1e6d52bc1a882d3c1816788c16ce0f6c11c134cc07bc497bfeb2b97bfc0ef26bf9eb5febf6e1062bebb03bdbeb18fb5be3befbebdb64b1ebd482c64bd3a3532bd0f724abbed647ebbacd4a2bb8d5eefbb33d263bade83e6baaa81e8baa2c51eb966b376b951cb63b8e23f5db89cf869b7ae08a2b7a087e6b7599c14b6b87180b678c9cab5f12616b5e6daed
  | 7, 9 => 0xe8d49d57e835be74e804970ae772088ce604c103e5cf861ae5ba54d6e53c10bfe51bf545e500e72fe4cb9d88e43165f4e2e37376e2e25028e2b526d2e1ed1569e154300ae13c4d92e123dac1e11b01c6e102f5a9e059d6cae0316550dfcc4edcdedfcd84de8292f4de6f68a2de635fcdde27176cdd8c6fafdd7500a9dd1f7e3fdd1950dedc31a644dbb46fdbdb4e918ddb126aabda925f1dda8f37fada208f12d9d9559ed9963291d899d53fd88220ead832cc93d66adc9dd6377cd4d5c22955d54c0da9d4faffb6d4f9c91cd4c3fe82d4a27a0dd43c941bd34fbd5ad271b2e9d2239776d1f036bad1b7081dd0070b00cfb91ec9cfa4cb5dcf7262f4cf1008b0
  | 7, 10 => 0xfd3b8b21fcef2995fcd4e632fc29c4fafbc1fe0ffbb3eaeffb97cd91fb7b65c8f9ff19d6f9fde3c6f9b7fe42f9b23920f905cab7f8b10098f882ce78f72cb833f719cb24f694b99ef6819ca5f5aa601df55246cef53ae9b1f4eb92e3f4d944e9f4a87c20f4737d4cf4668ef8f3cf99bdf3977d39f330b8e6f2fc3cbbf29d48ebf22a66b7f199cb83f1558e16f0efa983f0c94cbff0befecff0af8180f0adf601f0a226bdf01e2c64efb97255eefdf988eee682d4ee4b3756ee39fae2ee23b6ebee232b98ed36b700ed1e88abec3446d8ebe9a055ebbf6fd7eb5b6847ead7139aeab87239ea86bbddea6795b4e9e44460e9dfcb52e9c7d1f7e9a8f5b4e96612c8
  | 7, 11 => 0xffd52eb8ff27f417fef5b678fe7a9e70fde618fefdb3b671fd9364ac
  | 8, 0 => 0x2337f35b22a83ace227957f721bca95921462e591dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d18668b021795e89716bebe4f165c071915d5932115837862137c4e3813753dcd136fccfe1203cd3d11f56dd8113370610fccaf800fc3b1df0f597a970f3fa5900f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0d82bce40c773f860c61d3620c0d30c80a39349c0a332f5109d68ccf09b19a3508f35af2089092cb088e2d480833f08107db97c807c4f17b074f616d074f5184069910f8068a022605dedabf053879fc04d9263804a55b440449746d03b7b65302aad2c5025d084f024505f002364b0c0225911700e490f200e34df100ddf2a3
  | 8, 1 => 0x44bce07c43baff444319324343007ac4426ce2424231548841ce8a674127055141082a1641063c8740fbaa51404f1c0b3ff68f7c3f2081f13ef803273e95daab3dd5d1c13dd234a33d79f0be3d5b38783d4653de3cecc7523caadeff3c5a87423b7a38d33b26574a3a93fdb63a5d6d8d39b9f00639b5888338e13390386f3fd6378e462f375cae6736b8da2f36a4a3bc3674907335758c3a353ad8eb343d60ba32f7a6263281b02f31f62cad31cd2cc231a908832f2a78582ed6cecf2eaf12402e4d59812dbc729b2d8692982b44983c2aa02e0c2a709c1529c1469029bd37e2298a64c92946da27281f54352795f4ba264ef7d7254a64ef24ebbc022406283b
  | 8, 2 => 0x6aa615616a64da186a49ed7c69dfb6346992b6f7696c7d4d687be4eb686b79bd67fd978d670c27f96673a3f365b7cff0658d4dec653f837664fe0ced64bf703963e0daa36379968f632cf89862fdb383628e8b8f61ea5a3f61acaf40615fcb716123ef47611f4c95610435b360e2837260800df65f0070025e7a48b85df503545d9313835c4f4d0e5b642e405a718fc25a07587a586cdc5d574bad0e57071c3856f6dacc56e8bb23563eb45255ca6f1f54e7127f547a381d53a138d55169f3c25146eedb4ddd2f934b8bd0864b68370a493fdda9490f85aa48729a87475dbbe8473ca4804732c7a146710d20465f838145f21165455186bb4518904744fac764
  | 8, 3 => 0x9422854893ed392e93676f2d92e93b1e9222e77091ea8263913f15cc90bdf7528ed83cbc8e6174548dbd45de8dbb17a38d6196138c564a1f8bbd1c568b44b64e8a1e349e87eccaff878bfb7786ca8c4985096e75847d64f5847427a684515c6283f51b85838f117381c436db8166b81280f2af938065600a800163fe7fd0a08c7f3218677e1a41d17df89e587ddf8e827d7af2fe7cd1c3137c5139427b9511f57b4906297b0689127a73dcc578e8b0d5769239d8767fbeac75835276757c98e975001a6b74c2d76b74b531aa73f5bfea722f1a6071ed8a39716e180b70c409cc701cc08b6ff842d26fe334a96fdeeb236fc605806db13d6a6d9071996be756ea
  | 8, 4 => 0xc28895cfc2838668c23db30dc1c961a3c1a17268bffa6377bf932072bf203be4bf043721beaa9bedbe46a967be137c31bde04f65bc493651bc1bf5eebbe65413bb8c1028b91bb9acb8d96746b8acea46b87c35b6b873dd03b5f3d32ab3f98d29b2f317fab29d1a79b1c03c6db074c118afb0ccd5aec60e88ae13f666ad2b887facd12ef0ac905a35ac03c689aa179779a873edcca854886da8249728a7d86a90a7d6ccb2a787170ba58c2264a4b1058ea4219285a390573ea31aba40a2801d8da1c2e01da11191f49f665d639ea809f79e937c8b9e6b37349e2ebeaa9d88b8ae9c2db8489be8037b9980045f988a940b96d0746a95cf9faa95a5e4029510fdda
  | 8, 5 => 0xeb937f53ea52f08fe7484ecae682d354e5b9d19ce4f1973be42de242e3d8d44fe2b31bb3e1daa23be10884fde052c65fdf752a01ddcd5c28dd4e61d9dccf8335da3e4308d9ce1a0cd98aad38d8a178c2d85ec19bd7202886d70629ebd6d9413cd6d774dfd58cc4afd5785759d4faffb6d3f402b4d3803890d33ae6d7d3360f72d2ef6187d2cc32a8d292fa8ed12c9509d0a04b2ccf2bfc21cd2c68a3cd221a8ccd087d4bccf7257bccc2315bccaea0ebcbf8a2e1cbf453a8cbc2a3a1cb644391cb4cccc0caea6e3dcad798a1cacc134fca61dc07c8200e9bc7b2b977c7a1eb60c6ff1725c6961c3bc65c11b6c5d12534c5b466f5c57106b6c401c7bcc3c94e1e
  | 8, 6 => 0xff4ee851ff1600c5fbb07c3ffba4bd59fb97cd91fb7f6cb6fb7dff07fb692170fb443382fad91c3efa8ae9a3f9cf5244f98822def7965a78f6b1a46cf649ea54f60d202bf4d53b27f4985f28f42190f3f4063ffcf3f7ad9df3b5d1abf3481209f2d2750bf284aa95f2721ab8f110d2ecf0cb414aefced22eee7ae469ed407379ecdca221ebbf6fd7
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x18220200050404004a08080002101001002020035040400070808000a1010020020200048404000b080800061010008220200150404008a0808000000100000000d4450805288a100c5094201c418240298104806286a100800841000022820114150804000000121114200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x94622108321c43208231844130ca41048118041
  | 6, 1 => 0x5081a0621846819c621904308c211886609464
  | 6, 2 => 0x19c6a10c80114631a5011086308505108a430823
  | 7, 0 => 0x92e4488590091c15ac2c0b02c5bc2e084216b18b
  | 7, 1 => 0x6ac216dc2c6056d686c162d626556163031a4d93
  | 7, 2 => 0xac21088610b58e62c6c084210846f0856b82c21
  | 7, 3 => 0x62c330e5777042d8c9a3a0421bdd81c2d965c021
  | 7, 4 => 0x605ce5d598caf4c6318b0b2d0086a20858108578
  | 7, 5 => 0x8bb30585eb75d811057ad858b0c4330d0211c98c
  | 7, 6 => 0xb46615b421085cd0843a0d68c60c2da903966a11
  | 7, 7 => 0x5b02b66f215d02c0cac10aee1c64230e981085d7
  | 7, 8 => 0xc848c5ac342ae219b56162f0c65dc10902d60581
  | 7, 9 => 0x842c0b30bc85a392dac7318c5856b0c837bd823
  | 7, 10 => 0x62d81631d1685610b1740842e0ac380d82ba049b
  | 7, 11 => 0x858c5b20ea6181aad810db0108d810ac2c5c021
  | 7, 12 => 0x32e21a068d9843965c21ab58170f010862c0a18c
  | 7, 13 => 0xb82c6b161607715864c0b1756058c5aeef08c30
  | 7, 14 => 0x2074ca9c37084598c5c20ae04b2ee172dc160561
  | 7, 15 => 0x843708c396482ba058c5ae0c0b1b8c859a90721
  | 7, 16 => 0x587035b02bb85810b20c085ab086d39058c5d6a3
  | 7, 17 => 0x6842b6583363036bbe0b5ae4188a6125e8e586ac
  | 7, 18 => 0x902c62db159061b85d5d318c90c76085700aeab
  | 7, 19 => 0x5b1810ad6b8060b5ad6ea32a15c82c5dd6cb8703
  | 7, 20 => 0xa0d6cc66810b34b5e3720842c0b1950d5b758456
  | 7, 21 => 0xb1810ad8b5b04b5d5618b561a0481a482cbb821
  | 7, 22 => 0x496cd302c
  | 8, 0 => 0x5c58108561605c15b02cad16c0b56bc31a163190
  | 8, 1 => 0xad6b62d915ad8e0b16c6319b5842b65c350ad81
  | 8, 2 => 0xb02c6318165c2c0cc2b6318b64aa162d8c0c990
  | 8, 3 => 0x6318b08421631755858b62d8b0858c5da0b0b02c
  | 8, 4 => 0x6320cbb1a15b16c0d18bab2010de4b6842162d8b
  | 8, 5 => 0x635975d18b5d18bc31816330c605815d42c64999
  | 8, 6 => 0x8b18c0c42c7316e0858b0e82162c2c6496c08581
  | 8, 7 => 0x5842c634380b181631815ac2c5b18c086e16b192
  | 8, 8 => 0x5ae815c70c62d81585816b16162d810b98b6302c
  | 8, 9 => 0x5b031aac2c5b20c72c307856c0ad6c605810b16c
  | 8, 10 => 0x6058b5d18c0b2eb0858cc2d8cb84210b18b632ab
  | 8, 11 => 0xb021a4581961d26302c8318c5ad8c0b16c0858c
  | 8, 12 => 0x5b191631810842ea042c5858c6070c6316b0858c
  | 8, 13 => 0x2b
  | 9, 0 => 0x318c6318c
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 2 => checkCutEntry dom_124 roots_124 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 5 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 54 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 6 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 54 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 z6_496)))))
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
private theorem z7_2032 : ∀ i, 2032 ≤ i → i < 2045 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 13 2032 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2045 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112))) (range_split (range_split (range_split z7_128 z7_144) (range_split z7_160 z7_176)) (range_split (range_split z7_192 z7_208) (range_split z7_224 z7_240)))) (range_split (range_split (range_split (range_split z7_256 z7_272) (range_split z7_288 z7_304)) (range_split (range_split z7_320 z7_336) (range_split z7_352 z7_368))) (range_split (range_split (range_split z7_384 z7_400) (range_split z7_416 z7_432)) (range_split (range_split z7_448 z7_464) (range_split z7_480 z7_496))))) (range_split (range_split (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 z7_560)) (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624))) (range_split (range_split (range_split z7_640 z7_656) (range_split z7_672 z7_688)) (range_split (range_split z7_704 z7_720) (range_split z7_736 z7_752)))) (range_split (range_split (range_split (range_split z7_768 z7_784) (range_split z7_800 z7_816)) (range_split (range_split z7_832 z7_848) (range_split z7_864 z7_880))) (range_split (range_split (range_split z7_896 z7_912) (range_split z7_928 z7_944)) (range_split (range_split z7_960 z7_976) (range_split z7_992 z7_1008)))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 z7_1072)) (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 z7_1136))) (range_split (range_split (range_split z7_1152 z7_1168) (range_split z7_1184 z7_1200)) (range_split (range_split z7_1216 z7_1232) (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split (range_split z7_1280 z7_1296) (range_split z7_1312 z7_1328)) (range_split (range_split z7_1344 z7_1360) (range_split z7_1376 z7_1392))) (range_split (range_split (range_split z7_1408 z7_1424) (range_split z7_1440 z7_1456)) (range_split (range_split z7_1472 z7_1488) (range_split z7_1504 z7_1520))))) (range_split (range_split (range_split (range_split (range_split z7_1536 z7_1552) (range_split z7_1568 z7_1584)) (range_split (range_split z7_1600 z7_1616) (range_split z7_1632 z7_1648))) (range_split (range_split (range_split z7_1664 z7_1680) (range_split z7_1696 z7_1712)) (range_split (range_split z7_1728 z7_1744) (range_split z7_1760 z7_1776)))) (range_split (range_split (range_split (range_split z7_1792 z7_1808) (range_split z7_1824 z7_1840)) (range_split (range_split z7_1856 z7_1872) (range_split z7_1888 z7_1904))) (range_split (range_split (range_split z7_1920 z7_1936) (range_split z7_1952 z7_1968)) (range_split (range_split z7_1984 z7_2000) (range_split z7_2016 z7_2032)))))))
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
private theorem z8_1056 : ∀ i, 1056 ≤ i → i < 1063 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 1056 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1063 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 (range_split z8_768 z8_784))))) (range_split (range_split (range_split (range_split z8_800 z8_816) (range_split z8_832 z8_848)) (range_split (range_split z8_864 z8_880) (range_split z8_896 z8_912))) (range_split (range_split (range_split z8_928 z8_944) (range_split z8_960 z8_976)) (range_split (range_split z8_992 z8_1008) (range_split z8_1024 (range_split z8_1040 z8_1056)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 56 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 56 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340282304882811334725627343928496750592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [9, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [0, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102316__k11_aux

theorem PEqualNP.Outside.V_meta_102316__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304882811334725627343928496750592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282304882811334725627343928496750592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102316__k11_aux.upper, PEqualNP.Outside.V_meta_102316__k11_aux.lower⟩
