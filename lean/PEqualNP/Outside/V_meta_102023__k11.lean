import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102023__k11_aux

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
def goal_123 : Nat := 0xff88aa00ff880000cc00000000000000ff88aa00ff880000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0f0f0ff000000cc00000000000000fff0f0f0ff000000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8faf0ff880000cc00000000000000fff8faf0ff880000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(19, 83), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (41, 105), (42, 58), (43, 59), (43, 107), (50, 58), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (67, 83), (72, 88), (73, 89), (73, 105), (74, 90), (75, 91), (75, 107), (80, 88), (81, 83), (81, 89), (82, 83), (82, 90), (97, 105), (99, 107), (99, 115), (104, 105), (104, 120), (106, 107), (106, 122), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [19, 24, 25, 26, 26, 27, 27, 41, 42, 43, 43, 50, 51, 51, 56, 56, 57, 57, 67, 72, 73, 73, 74, 75, 75, 80, 81, 81, 82, 82, 97, 99, 99, 104, 104, 106, 106, 112, 113, 113, 114, 114]
def r2sG : List Nat := [83, 88, 89, 58, 90, 59, 91, 105, 58, 59, 107, 58, 59, 115, 58, 120, 59, 121, 83, 88, 89, 105, 90, 91, 107, 88, 83, 89, 83, 90, 105, 107, 115, 105, 120, 107, 122, 120, 115, 121, 115, 122]
def mpG : Nat := 0x3ffffffffff
def pool6G : List Nat := [47396229306426, 124361738180691, 29043294169432, 62893107402810, 124361639148120]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x935fccb460d528e841e4e9c020203355
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000ff0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f000f000f000f000f000f000f000f00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a3030303030303030303030303030303f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf000f00000000000f000f0000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x4387206543720654726065432106
  | 7, 0, 0 => 0x5437206
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc66c710fde7e1fe043801fff000ffe03e03e03f87f07807ef1ff8c1cdb736e539938ef021bfffffc0000
  | 0, 1 => 0x1e0003c780
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd66d715fde54114042001fff048ffea3f53edffb7fafbafef7ff9cbddb736e529928ea021bfffffea4d7
  | 0, 1 => 0x2bec123dfa8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 42 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 42 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 9 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 9 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 9 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 9 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z6 : ∀ i, 0 ≤ i → i < 4 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 4 0 = true)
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(24, 88), (26, 58), (26, 90), (28, 92), (30, 62), (30, 94), (36, 100), (38, 102), (42, 58), (44, 108), (46, 62), (46, 110), (50, 58), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 100), (70, 102), (72, 88), (74, 90), (76, 92), (76, 108), (78, 94), (78, 110), (80, 88), (82, 90), (84, 92), (84, 116), (86, 94), (86, 118), (96, 100), (98, 102), (104, 108), (104, 120), (106, 110), (106, 122), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [24, 26, 26, 28, 30, 30, 36, 38, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 72, 74, 76, 76, 78, 78, 80, 82, 84, 84, 86, 86, 96, 98, 104, 104, 106, 106, 112, 112, 114, 114]
def r2sG : List Nat := [88, 58, 90, 92, 62, 94, 100, 102, 58, 108, 62, 110, 58, 116, 62, 118, 58, 120, 62, 124, 100, 102, 88, 90, 92, 108, 94, 110, 88, 90, 92, 116, 94, 118, 100, 102, 108, 120, 110, 122, 116, 120, 118, 122]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [85891531564120, 85959982602340, 50707699095610]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x239d0cbe
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x155540001555400015554000155540002a802a802a802a802a802a802a802a8055555555000000005555555500000000aa000000aa000000aa000000aa00000141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x26a886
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
  | 0, 0 => 0xf03f00ff03f0f00fcf0f3fffc000fffc0000000f003f003cf3ceef8ccb2ca0ddb6ffffff00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfa3f5cff53faf17fcf5f3fffe8a3fffd2aa175cf553f55fcf3ceef8ccb2ca5ddb6ffffffaaaed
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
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
def pairsG : List (Nat × Nat) := [(19, 83), (23, 87), (24, 88), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (36, 100), (37, 101), (38, 102), (39, 103), (41, 105), (42, 58), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (67, 83), (68, 100), (69, 101), (70, 102), (71, 87), (71, 103), (72, 88), (73, 89), (73, 105), (74, 90), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 88), (81, 83), (81, 89), (82, 83), (82, 90), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (86, 87), (86, 94), (86, 118), (96, 100), (97, 101), (97, 105), (98, 102), (99, 103), (99, 107), (99, 115), (104, 105), (104, 108), (104, 120), (106, 107), (106, 110), (106, 122), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [19, 23, 24, 25, 26, 26, 27, 27, 28, 29, 30, 30, 31, 31, 36, 37, 38, 39, 41, 42, 43, 43, 44, 45, 46, 46, 47, 47, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 67, 68, 69, 70, 71, 71, 72, 73, 73, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 81, 82, 82, 84, 84, 85, 85, 85, 86, 86, 86, 96, 97, 97, 98, 99, 99, 99, 104, 104, 104, 106, 106, 106, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [83, 87, 88, 89, 58, 90, 59, 91, 92, 93, 62, 94, 63, 95, 100, 101, 102, 103, 105, 58, 59, 107, 108, 109, 62, 110, 63, 111, 58, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 83, 100, 101, 102, 87, 103, 88, 89, 105, 90, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 88, 83, 89, 83, 90, 92, 116, 87, 93, 117, 87, 94, 118, 100, 101, 105, 102, 103, 107, 115, 105, 108, 120, 107, 110, 122, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0x7ffffffffffffffffffffffff
def pool6G : List Nat := [67307864021050, 116888983266409, 82580128818264, 93592659584083, 124361706520152, 94899087693907, 87063805974633, 56192489251898, 66204057817914, 67308333783098, 109192386205801, 93592659581011, 29043361539416, 51811522794298, 84925183900248, 67204786246458, 87063805974628, 94924857490003, 94692070548570, 87063807868516, 67204685583162, 82708977837144, 109054441186409, 67273504282682, 85891548408152, 116811017905240, 108985822369875, 85959999443812, 93592559182936]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 2
  | 6 => 187
  | 7 => 1563
  | 8 => 1044
  | 9 => 54
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x74cff1fd17cb22e8
  | 6, 0 => 0x490631db46d9b8fa44f2f247442f1a90441b9c8442516c67406b17813b16514939a3bab137d054a03701c371366fd6a230d6b87e2fb0e3eb2faa7fae2db2f07e2d7402e62d332ccb2c5aabf92ae68ffa298af0a8294a1a8d260a110525c98aab24d2b392232f8d6f231fa8bb222cc7f921fe232b21b7d722216b54a81f8dc9211b96c3df1a55bd621a2f514517f6bf5a14e6531a13cf386b138e625012f62ab611bdec380f16fb550db140450da4120c0a3cfd460a2f024c09d210e409a901a90863b3ff0755f599071be35507151f7e0653eb0806267052047c4d100453b61d040e888003eb20ac029db88301e21a6a01c6b55201b1e6520164b52c003fdc58
  | 6, 1 => 0xb1c02771a981bb9aa6e54136a658badfa3507cf8a1373b579d588c439785756a9599685f9443154091983f6d90f5063290b43017905a03028cf6f2258cdb9e198c9852738b72df23890e09fe870571c0853bfdba84295d4d805a86237f54d1e87ea63d3d7e7d7a26799a89ef789afcba7770511176737ed1756cf263741a191f7244487b71b9c740704013747009635a6f1c74b16e2507f36dbe00926d7e0e756c8893e66c47bdcb69efa3fe69babba5696280086817474b6807925567d056d065ddb53165dbb6056457da09628b6c5f5ec0473e5e0cd01e5d3febd5597a18b75960bc74594311d4563ff2dc522f30924e303c224ce779a24a722e7149518e46
  | 6, 2 => 0xfed3f6a6fd58ce12fc8ff7dbf880a269f7c4188cf74b0d6af5d78a13f490ecd5f41cddedf0de5299f09d7c7ef09832cbeda255a1ec261583e9588eede8dffbfae7ac0757e74f12ace704dad0e6e12b12e4c261bfe41eeff9e34217c4e3157cc8e05d2cebe04d03bfdf4548b4dd2ef7ead357a640cfce8bd2cf8ef8eccde17cf8cda74cf9cbdd043fcbb9cd70cba6c32dc9439cb4c5cf0c20c405e489c35c01d4c358b69bc18e893ec139ab93c11ed75ac067cfb8c001035dbf5f408abf446e33bf2e0c2ebf191d62bd58f4f8bbdce0baba1a5619b96108cfb798594bb37d4853b33d77d1b2536edab21a17ef
  | 7, 0 => 0xb802fe30b4e86960b37ca880ac65b250a91bd830a6e173a0a61ec200a5779500a4627ff0a43a2c80a35e04f0a15f3e709e8b8d709a901a9098f4acd098bc15f0983d09309380fd408ff05a508c240fe08b4f0a308b20ca80891d3ec07dca6b807b3f6a5079798d6076ca8b5072f7f9a0706b2c406eb86ba06e6a5af06d3b6a906cb4f9005f64e7405d5d5b505adbcb605936841055d923e05566afd052a474c0508f76c04e05b26046c56c7045ad59203d63cb303ccfee4039d8bc8037b898703652a720313334202fecccd02f6ee5302dd727602d6b59702cd2a1102c3a51a0285c8da01d9bbc601c0a2e7014b17eb0145ee080102bc3600bd33700026efe0
  | 7, 1 => 0x190d62d619011df918c30b6f188ddd571827dd851815c0da17bf34b4179f56e0175808f0173e0bcc17219a4d1720c0661706d02816d9da4616ba2c22166030cc165ad6cc161db57d160187df15e7beba15e1007b15c963171581e159152e33751524509814e9bf2214a271321455064213db80c413cca60e13b644a213a9910b139202bd137d159a13525e14122f385d120d0f3e120bfa3c11ed677b11a581a2119b4df5114521371129b4bb1116dee61100ace410fa400110c2f5051060928510516370103f057d103489f20f4c529b0e2613790e18e35e0e150fb00dc3bf030cff68d80cd582ae0ca660d80c7697f70c451f2e0c3bfefa0beef12f0bb16cc9
  | 7, 2 => 0x24a7126b248f15d7246cacb8245979bf24115f1d23daaaca23d66c01237c2733233bb58923283cb8231e03d822ee679722bcc22e22b3a1fa22776461226f8be62248501022290fc921af3d442174f911216f5119211c5a1e20ec656720d44a1520cd6dc520b904b820ae554020a9d5a3208cfc252086e9f0207ba2a3200418631ff036351fd811c61f5c86281e4bb9171df8bd821d1043301cf51ab41cd9d5571cd1546f1cbc460c1caf01861cadccc41c9b82401c71e4881c1b4f211c0f84c21be51b771bbca6341ba487b41aefe2661ae187861abab8251a8af6b41a82b8fc1a7a907b1a62c6ea1a44a1e41a25149619f69888198ad642193520121910df2a
  | 7, 3 => 0x2d0bae422d0125432cd3970b2cc663a72c46766c2beec9102bbc8b712ba14e5f2b895bc02b6264c42b57f9062ae9ebb22ae907422ae68ffa2adb17f52abb391d2aafe87f2a9d14172a994cca2a97ccdf2a6230c02a5c92ff2a42d7a52a23f4e029ffda8d29e34875294ccd72293a71f92931c02929118cb729018c1128f77bf628e9e73f28e7344628c747de28b34ca628a985ec28a5e6ce2899f5ac2894550428727a44283e1289283886fe282aaa3b27b71d74279ef905279a9358278b7ca5277d11c12763609f274327e327240e7a26bde4b626aad175268b5817267858ab26668a4326566d842604191425fbf88525c8bcd8259602d1253a3e04251ff9a0
  | 7, 4 => 0x3734ec33370cfcf836d70d0736c2c61036ae2358367e9fd2366f70bd3652973f35d2ac593582d567352a871635223f6634b1ebf2348bc674347febe2347ab70e3422af8e341697003407c4b833cd87bd33a2557d339a8ba2334bd9f53315346132bdc41632958d9432865e7f328181fc327dfa05327d376f32698501326242f332607e9c31e788883151dea330f8a76830cdbf4d30cc821c30c1874830be633530b1fb2c307643023056d59930166e86300855542f9746aa2f8cd8d72f8501c02f4f3ae72f3605002f2ce4cc2ec3067e2ea2529b2e3eee8a2e30869a2e2d98992df7d7e62dc2dfc42da88bcb2d993d4d2d920e5c2d8fa4172d6bd8602d3c4e34
  | 7, 5 => 0x44046dfa43c02be143bd80ee4365acc6434e2aa4431a0059428bfec1427afdc542158be141dca50e4128b85840f0e39e4080d437406ff8b6406732c94062af3140383abf4019330d3f66c3a93f61959f3f1d89ce3f0028873ed3e4373ec9dbe13e6e63313e02b9c43df1af803dc114fa3dbcd7213da1925e3d8a41553d6d90453d42acdb3d0b30453c97c1f93c799cf33c763adf3c58ab683c01a6cb3bdd40a63bbfd1513b8dcaae3af7f12a3a7ddcbe3a6dfa2b3a3fb75d3a292a323a15bdcf3a12801f39ab11f43976a0a9395d73d239529d45393eacb73927368d390fc926390150a338b37c9b388af8173878e26b386169bc382d9bbf37e6fc0437e6f419
  | 7, 6 => 0x4deb8f024db3d8414dac8f334d9e9b624d9b1f0e4d849ff84d745a754d5727714cdeec904cd089404cca61154cafc42b4ca055284c83a5fa4c37c6724c30b8a94be803844bd606374bbd02394bb054c54b96cca04b49022a4b0369744af7ca634a9e88914a77870c4a6df7934a122ea249e1d71549dd75b749b20cd049a100fa498c6bec49597aea494dc8ea493c1125491384b748eba98648e36a4a48d1af4748a6f85548a074f0485aadf0484b38dc48471d1647f4ffc147c2e0ae4740aba6472c79c2471f10cd46ec3db946dbfe3246ccef2a468e74ce4598f8e745553f884552fee744f1bd3d44e89d09446036eb445e0ad8445677d7443ebf0244376a15
  | 7, 7 => 0x5a25d2055a1bef285a04736659fde2ca59df87b459b96e7759b0721d5973576b5966d708593f69f9593190ac585f81d55821f3d6577cac46572a366257105f8756fee7b256cf2e8f56be6d8f56b52cfd56b5173b56b3e7e056b389355690d60d568b7174563cbfc755eca32755cf124055be50ef555b6abc5504e78254ff352254c5c3a154a85da15497707f549072755476faa35465cdfe5462dc165442c4755422d80d541c01f05410e65d53fe502253b74a9a5347aaef52e892b352bef0ce52bede43529eb812529265b75205269551b27c0b510e3f3a510595cf508cb8125025c54b4fce385c4f794c924f3dc68f4f0792e54edfaee24e04f6154dfd2faa
  | 7, 8 => 0x66fc8cd366efff2b66e9484066028f3c65f834e665e403f765a3f96a65a2e468653b971b64e7d4c564cfb0566412c20e6401096263e67dd563d7187c630a18df62feb19d62d1bbfe628134386236c44d621a7d2a61c4ca09615284dd61072352603392ad5fd6aac35fd6473d5fbf91bb5f77a7ea5ef28c9d5ea905645e7a70745e21f32a5e087dba5e0501665dfd2e695ddd22a35ddd122b5dd98a345dbf7c615d8b50955d85382e5d5341295d414e7f5d2251fb5ca815a85c6f44e05c6f06355bf3cfaa5be9bf4c5bc1c96e5bb265c85b5bdba75b37ca5e5b2f385c5abff3265aa9b1995a9d9cf05a85d80d5a7412d45a6aa0d55a659f515a5679105a3f1ea5
  | 7, 9 => 0x713c407e710157bd70ce1c10709007b3708f8134708c04e070833a4e7063380a703f9d3c703d20ac70303bef7014f6926fe18a426fc74e8e6fb99b076f0d31046ed9ebf36ea37a076e93a4626e6c0d696e295eb96e144d456e1219f96def1a866de78ef06d6e40fc6d3864836d25bd346cf2dada6cf2899a6cec92016ca2f2a26c8a5b1b6c8448876c4729b16c35f3ef6c0ef7276bfb4b7e6bf1c49f6b7f01cc6b7def1f6b7c8a826b47c2456b34f9f16b12ba756af5956d6af397156add70fe6ac05b686a9942516a5d6d8d6a40c5b76a31dc9469d17f0b69cebe9e69944ca7698375266937a9b768c920746884795d67dfa9406770f194676907366714e3fa
  | 7, 10 => 0x7a9af9cf7a7d515179fe75a079f6d08479f31e1879a807f8799459167991e5e679725be4796f10ab795538f878cfeaa478c5d11c78af36c178a679a978975718787729be786ac26e7806fab377f5cd5477dab3ce779a6982776d562d776b85a1775bb9297759e1837756b3d07718926876f2570576cb073e768628ac764e4dc376497d3375f169c575b65fd375a999bc759330d2758df98c758401bd7567283f755880e175517b82754b767574ffc07c74bbd4ba746f70fc746f14e6746eb095744b2fc6743ee0ce74371f6173a2ad4573803e2a73631c91731e70dd72d6cc9f72d028f172cd55e772bce2ca72b66a1272378e6171b922287199e6aa718fe5f4
  | 7, 11 => 0x842ce8478423565c841b5931840eb8c683fff40483bdb7d783bda70983b5fb2483b3d109836a57f883420aeb830b170782c7909582a18ab28285c69182688dbc8266625e82649a2082125c30816145a2815e45788159c9f08142ead880b868b780b0623380980f6f8096d1e380761e00804426fb7ff65c857f98ff3b7f9565377f7740317f34ac6f7f16c98d7f0d5c5f7ee2ae6c7ecb9a337ebd748f7e1cc0b37dd0fff87d7f39fa7d475ee27d2177ed7cfd474b7caee35a7c8e66227c4a36d27c35fc257c049b887bd4fcb57bce67de7bb75a647b92d5907b7562417b72c8097b6994847b4e4f277b4e07a07b3f20127b35e3317b2246947b205a2c7aa4048c
  | 7, 12 => 0x8d32f1478d31ab898d2a907c8d1a424e8d126c0d8d01ff228cafb00e8c5bedf68c384a368c1c911a8c0fcc978bee0bd78ba885288ba4d5568b41456d8b313f378ac96ee18a4cadd08a344baf89fc154189e0e4fd89d827e9898c180c8956a05b895177728949df0989260e2888e0c85d88dc4f8288b094458899a3e9887a3a628850a225880cee8687f8a54687ef607b87e6404787bd0df2876543ae875bae16872c744a86cc72ee86a6bff68698f625868ac88b8687d549868151188647bd1d8645f25585f34bf985c77d6f85ad787d857a9b80856331c08550838c85325e86851b1d0784b70d6c84a2a9738496e31e8494ef12848f9194847892e484554d61
  | 7, 13 => 0x9705111196ec295d96dbb83896908a20966c1a70965daa8995738f3a95599b5195100f3094b35c5a94640375939604c3937bc7e4933652cc9334d6a19303171f92cbdb9a927c3e889274984b926ace639267466c92581d029254013c9248a43492460ade920fd1ec91e1bce691d10b0191c827d0919a97cf91945fd99181ceca9176e290911ba78c9113a2ba9110daea90fb7e4b90f0952e90ea7f4990a7af9c907f14049066cae390402200901edd42901abae78ff1716e8f9cdb348f4736618f212ce38eeeccbe8e7650ab8e6aeefe8e51afca8e26bfae8e24fbd48e0bc07a8dc931fe8dc0145e8dbf47778db185918da15e9c8d5a122c8d581d288d44168d
  | 7, 14 => 0xa0c3b027a0aa0458a060c9f49fadbcd99f9ed0dc9f73db939f473ef19f2837459f22ad409ef5815a9ebf4db09e7e37929e28e6169e0b91d79dede79d9dec55739dc450069dbfc3e49dbd96649da4174a9d94ea5e9d8adec59d56dcac9d1992669d1299bd9cf785229cf576d99cbc98229cb6c4159ca0039b9c8253ef9c6c5b109bab27c59b8fb2109b680f909ab5ef7f9a9a9c9d9a5d01ff9a5746929a552cae9a53094c9a1ae87b99ffa31e99f0740999e8f17699d39a8b999ffc31999572f69964da9a993a6305991a769d98f6b6c898dcbe0e98cd057098b731ef9886f9ef988348d29845fb43981f8bc497d5e87897b68f5e979656a29751a6df97332a14
  | 7, 15 => 0xaa1d5a1caa0b4670a9cc75e1a9c19100a975b853a9430d46a93de178a92d13a9a8e27163a89574a1a830697da82e5aaba80d0559a7ac2d15a7501816a6f4aca9a6d67604a6b3d68ea6a2b598a699e0a7a67bea5ba639e012a638dc61a616e4bfa610798ba5efcd55a5b7b460a5b70c88a586cc79a5034202a4d55030a4cde5cda48eb513a46037bda458f83ba450281ba44f2b4aa447573fa40dcb03a401d783a3c6529da39daa41a391dc37a385af78a378b4b9a2ed63c6a2d4b0bba2d128c4a29e7d11a294f7bea2754b28a257c8cfa23c6f93a2323327a1d567b1a1d49452a1cdfa4aa1bba7cca1b8e86da1af4b50a17419bfa10bcbd8a0e07800a0d8e4b1
  | 7, 16 => 0xb532e75fb50cda0bb4b13997b47b05edb4098ec8b40281c5b3ce7facb398956eb350a29bb33107d2b2df2d80b2de4f3db2b73e45b2ab3aa7b29efa65b2754e97b2115aa0b1935d20b17be717b12d927fb123c7cdb11c225ab0cee992b0b93c27b05ddf64b044a1abb03607c1b0062f0caff01394afdf39f1afb0dd90afa095e0af7c2f46af67e2a1af607fceaf5c0aa0af44ccefae92901dae42d19aae322b3fae1fa21eae1cc239adf88a58adc0bf04ad5da6dcad5428b2acc838f7acbd1471ac9d4b7eac65e7a8ac5bd2c7ac52b293ac262f19ac013418abd1ae2faba64ea0aba17a17ab8d39dcab392a54ab2b35feaae116caaabce0f0aa5056b2aa3337fd
  | 7, 17 => 0xc047c27ebff94b15bfed5b53bfd91259bfb78c9abf96f89dbf74741ebf5f408abf3fd4d6bf3f0888bf16cc31bea80c7dbe898476be3316a8bdc78934bdc054e3bdbbc94abda6d551bd67066dbd482c64bd3ced99bcf6d852bc53f60abc1030f8bbe2090bbbc864ccbbc3745abb3418a8bb1884c3bb0ba955bace1b3bba286b0cba1a5619ba0ae387b966b376b94cd0e8b9375b9fb89a4bd5b87d3650b864182bb84bc6d0b846c6edb8364a28b8160f6db7f81430b7ae08a2b78e6097b789a7bfb777c4cfb754e947b739b4d9b72f2cf1b7103733b710088cb6d0dfbbb678c9cab659775cb5f12616b5c738d6b5c72fceb5a4d64fb55bb435b5582c3eb54488ca
  | 7, 18 => 0xca9d12e7ca9be243ca3cff01ca1c45f8c9f0a1b0c9dbe0cfc9b8d592c9783d58c945605bc8c84686c8bc9a67c8b49109c86f33eac861f688c7dde41ec7d6f5bac7adb006c793c55ac77d6521c7383d11c6ebced0c6ead366c6e5d93ac6e1bd74c68757acc67ed741c61e73d1c5d9fc4ec5cbca26c59b4121c57678aac56630fac55a2346c54c0438c5464492c537b917c5321e52c490a242c45af3f8c4177da0c3ede37cc3e25d53c3d6a785c3b495f9c33fdbf7c3246cf4c313fc70c2f8ab36c295c503c24e5a2fc22a08b0c1e2b7e8c1d7e97bc18604b2c17e92afc15d3254c158b9cac1275bc5c11c134cc1141562c0eda9cac0c99b53c07bc497c05b6139
  | 7, 19 => 0xd303e4a1d2c617f7d2bf91f9d2b6a24ed27663d3d275bea4d240b5b8d202a09cd1f036bad1d9204fd1b12bfdd1ad1defd19027c3d1833311d168923cd12462ecd11087f0d0f9b3c2d0d19668d0af28cfd0a00e0cd0563805d04e8caed045cd86d02833bad0100f4bcfcce651cfb91ec9cf5d67b2cf03fb04cf007eb0cefcf6b9ce973472ce860bb7ce85770ace7c4248ce6fb730ce143b7dcdd866edcdd59e19cdd53e1bcdd1fc9ccdbe22e3cd955fcccd8b25c9cd886acdcd3d5fe9cd2dcdf1cd12eb77ccd5d24dccb0237dccab5ddbcc88d239cc700e40cc669e25cc478247cc1f4056cc057ca9cb82671bcb48f4f9cb214f4fcb1e4658cb176c72cb10e67e
  | 7, 20 => 0xdbbbd8b2dbb49797dba99926db8828b0db80ec10db57c61adb2d59dedae8fa02daa84752da706628da208f12d9ec8cf9d9bea2ced972d370d969bdaed9616ea0d9541a87d8c49050d8b3a6c1d8a943e7d8540ed5d818a4a0d7eff94dd7b762f6d79fc674d786c149d766d170d74fbb92d74b9fccd739dc77d7244ef1d723b091d71006a7d6ecf6dfd6e6c563d6cee20ad69e9c4fd682427ad66a4724d64c5e49d6377cd4d633f60ad6037abbd600ba5dd5fe0f03d5998810d582a74bd5723b89d56d569bd5669d3bd5411c2fd515bb5fd4efb751d4a27a0dd46da0e1d46a1c4fd43ee6d4d42dbc0fd40d082cd3b1d570d3b13f3bd39c51fed3984e2ad3628d8e
  | 7, 21 => 0xe5d3c32de5abbc3ae592816be574d706e523c675e51bd518e4d7559fe4cb9d88e485ba91e441dd62e43e99c8e3d9d697e3ae8bf7e3a2571ce38db4d9e35afae6e32084a6e2bad37ce2a5312be293de15e22c6feae2225662e1ed1569e1e899f6e1a96f2de13de105e13c0a65e11b01c6e0f8803fe0e9f8b1e0dd078ce02fe6a6e02ea024e0277a65e01c9ac7e01bdd19dff0c459dfdf8bdfdfa6d682df7e4a35df71e8a8df358e02deea97d0deb8a0cbde5a3219de50faa1de13fccdde096a95dde397fcdda7b50cdd8dea65dd8c6fafdd87a3d8dd596074dd455094dd1c8e0fdd1950dedd0b76a4dcd3cf97dc77b289dc3351e5dc198727dc185a64dbef145f
  | 7, 22 => 0xf008d9a9efd50b66efc020d8ef2bee39ef102628eecbb1d5eec41471ee9f484bee5ea42fee587d50ee543b65ee0f2c2aedcfb3f3edb5ee6dedb54efbedb4ffc6edb1d2a7eda63b9ded8598dfed853575ed784389ed772186ecb0f16cec8630b2ec1a5c24ebf24c07eba62559eb7388ebeb477ce2eab89a10eab87239eab5526beab46117ea86bbddea72a264ea5ac554ea4dbb54e9f35729e9d6bf0ce9d2a346e9c8c069e9c7d1f7e96eb876e95de944e8eb90d0e8bdf12de8b96856e8555ecde83f33b2e83bfeede7f9ecdfe7d186bee776c717e772088ce744fa7de735b29ae6d0fdd1e6cb2dc4e668c321e603d098e6036a68e5fdd998e5eb0704e5e99108
  | 7, 23 => 0xfb0291e7faa06856fa6d2ca9fa0434e2fa009b7ef9e8ef85f9deadd5f9dc8960f9bce6f2f986b781f8d059a2f88a6de2f85763bff8534844f80b89c9f7aedcd5f7ae3510f778a92bf766e720f7610cd8f72cb833f6be1b59f6b5523af64e45d9f5fd26dcf5ef30d3f5edb246f5aa601df5a78820f590d538f55246cef54c801ef53ae9b1f51b9b1bf4d1d519f4cee2faf4b52652f4a87c20f494a606f48dc47df47c8197f47418e3f4216b0bf4182a96f3c522d2f3a93316f3667e36f2ef5589f2d5091bf2840f3ff25253aef23efb04f23d4da3f1ee5b8bf1814993f180fe26f1584bc4f10f8f43f0ca90eaf0c94cbff0b3f493f0af8180f0a4b23ff0980234
  | 7, 24 => 0xffed5e5cffdf9f6aff8e5b83ff8e117aff68985bff3fcb85ff3a73d5ff3887e2ff0ccf6afeff169ffe8323fafd9c6aa0fd69f4c2fd3b8b21fd0886c5fcbf687cfc792c06fc6ba056fc6a6169fc699d43fc5978d2fc419938fc09642efbdf11d5fb9fd784fb7822e1fb44f4a7
  | 8, 0 => 0xf011b9a0ebc67fb0dcb36fc0dadfa5a0d3268a60c773f860c5d09e50c3965cf0c0d30c80bfe0a830b907baf0b0609310abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a6e173a0a4627ff0a39349c0a332f510a2c15650a1fa6d609b19a3509362f25090539cd08f35af208acfdab089092cb088e2d480833f08107d6e69c07c4f17b078c2302074f616d072f7f9a0706b2c406f8520306d3b6a9069910f8068a0226068504fc0636a78e0542e9eb04d92638048b09aa039fa6b50335e21d030b9f2e02c61e3b02b2e7c002aad2c5029f3d0302364b0c021425eb0207384501dbcf080151f42a01203cb5011ae94c00ddf2a300cfb35b0028e6e6
  | 8, 1 => 0x1d29cf891cf51ab41ceb37d71cca14431c4f9d401c429a3b1bfa5e071b7a5e6c1b5611741b2c93f61afe2ed51ac0a6871a8a871e1a69146e19d9378519cec22119adf713194af0fa191da051190c087619056fde18f6971718d249fc188bc8eb18668b02179e92531795e897168f19c115d1728715c9f8f41526407d14e4c63813e03d4013d5d67113b9b2991398ef50137f559c13741cbf136e7e0313525e1413172ba712afea6012859ef0127e084312125046120d0f3e12034bf411f56dd811aa665d11a74fbc1134d98b1133706110fb98ac10cf47f7107bd7e21046f544100673930ff72b020fd78a7a0fc3b1df0f8b0a810f3fa5900f3ad1d20f0eb80d
  | 8, 2 => 0x2d8fa4172d85324f2d0125432c76797b2c54b4db2c15bd4a2c07c3d52b7606152b6edaf12b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a709c152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29c14690299e18fb292cd5a028f77bf628e43b1e28d33cda28c93b4a28b34ca6286ba29d283e128927b71d74279ef9052770017727335ae8264ef7d72629e4ba2603f20d254a64ef25050bbd24adcced24582c842406283b23d66c0123d4433c23c8f7f12386ef392337f35b22cbe4a5224ab55922081eaf21b11340211ed878210bef7d20e76f1520d7c66920d53b2f20d44a15209f67772073dbac1f6c42e51f598dcd1f233dd11e7a9e281d6cc125
  | 8, 3 => 0x3b833cf43b6409d33b6203c23b256fed3acd677c3ac240543ac0c3fa3ab903833a292a323958a0f3394fb8b4392c4c5d3918c5e238b598033878e26b3828b64038066d96379bce51378e462f37839df337599ab23758d8c13740a3f836c21e2336b8da2f36650291360eea8235d682b2357b3705351f28e73517af45343d60ba3415ef49340a2dc333fa8a6f33c660013380ffa7330fd5ca32b0d2f1327bf053326090e2321af5983209bee431e4c1ee31caa44b31a90883316461b031579351313616a930f8a76830ef0df930be6335308c6c302f2a78582efd20052efb36e42efa42272ee480802ecb0af82e8161812e4d59812e1d54c32de250752dc2dfc4
  | 8, 4 => 0x48c49ed0488161e44881287348729a87485d335648262bfc47e83f4847aa8650479eb2bf4747e7a84732c7a14729fcca46a00c7e467d24f346710d20466ebc01465f8381462e36a1460f732745c4a49d454ab35b451c491b44cc331244a1f9124464ac9d443d19be4340ea8c4328eb01431145a4429c681a4273a13c426ce242422334834210a9cf41dca50e41bedf3841a5e610416b83fa41579f7d4129e34b4127055140bb7374404bf199403c12c63fb6052e3f4c73e93f3c68383f2081f13ed3e4373eb9d19d3eaffdf93ea9d6383e8e344a3e70b6583dd5d1c13d79f0be3d6e44253d4653de3d421e443cecc7523cc69ad73c5a87423bef7fd43b860e3b
  | 8, 5 => 0x5b642e405b5f44915b104e755b03cc9f5ab1743c5aa50f235a85d80d5a659f515a5db14f5a3189ca59140b1a58d9d41758afec955843cc145759a0dd5709eed657071c3856e4d51856cab36256bc14ea56b3b5c655cccda355ca6f1f55c416e955802c59555817c9554b873754faa4b65497707f549491a2548865cf547a381d53af9a6d53a138d5536d36bc52f4ce4052d9dbb352c743405288adbf528778155259d3f651e8ca4851b693ab5146eedb4fd860234fb656414f3dc68f4f23b3f54f0792e54ef8d9b44ea4dd984ddd2f934db846f84d654bd94d625a1e4d1f0d0a4c197ce34beff0934bb054c54b8bd0864b7de2204b79a6c14982a83a493fdda9
  | 8, 6 => 0x6905f1de68cac9576820446d67c38335670c27f966a00faf668492776633c4bb661c891c65a9e55465a3f96a658d4dec6589e6d0657e3cb1653f837665386bc5649c97a164551b2863edca6b63c0dad36388f31c6379968f632cf89862e4a82462df2e22629d57ab6256236e623d59bb61ea5a3f61c4ca0961aab76f619d587e615fcb7161437d3a611f4c95610435b360de9ed75ffebdc45fe8db155efb95e65ed814615ec4e5225e9179445e7a70745e76f40d5e6fdd7c5e46c38d5e10b92b5dfdfb1f5df314645d85382e5d5a6afc5d2251fb5d220a4f5d17af7e5cf92bd15cd9d4965ccd19515c99a7b05c6f44e05c19f3645c09abb45be9bf4c5bc11720
  | 8, 7 => 0x769239d87656ba3b75df2cbd75ae762f75a33844757993917546e97a75091c447506df3b74b531aa744b2fc67433b9e774202eff73fcdb2e73f5bfea73f2d57473effae773d65445739aba4d72f0848b7238ba2071df6540716e180b712eded37124643070c409cc709f29e0709007b36ffb47d66ff842d26fefbffa6fed42076fe72bac6efb5b9c6ee24f846ecbe70b6e9f6f316def1a866ddf9bf86ddf391b6dd143dd6db13d6a6d9071996d7021b16ce1db266ccba2d86c9dac1a6c7230226c3fb0cc6c2af9786c21c35c6be756ea6ba28d866b6945db6ab65cf36aad1ab56aa615616a9ca6ba6a2305c36a08f33d69dfb63469a020e96990f250696c7d4d
  | 8, 8 => 0x8158cd25811449ba80f8674380bf2f298096d1e38080963d80761e00805cdfa18059a252802bb5fe800163fe7fd0a08c7f4e6f717f4caa8d7f3218677f07cb617ee8f9c37edf79a77eb1fcf27e439ce07e29b6107e22d36f7e1a41d17dbe67387cd1c3137caee35a7cacc4a47c5cd0ed7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b4906297b34b1e67b0689127b0410d47a915ed17a7d51517a72d5957a5260d57a4a86af7a00961c79fe75a079eed83c79eac4a478e8b0d578bbf1df789c2ad678684b4e781bbe8877f911f877808246777bd8b37761408c775fe21d7703944876f5200b
  | 8, 9 => 0x93ed392e936e5d7d92e0a5cc92b76c1d924c0e4492271bc392251e76916cbbed913ca0a890f3b9b090bdf75290a7af9c904481bd9016997d90063eec8fd5b8278f7e85b78ed83cbc8e51afca8dbb17a38d8d8c8c8d7d2b808d7050208d6196138cf9d90f8cf5db518ca08ee28bfe1f158bf9ac1f8b44b64e8b313f378af104c38abc432d8a80765f8a59084f8a4cadd08a31c075891d8b738916220788e0c85d887fc317887d9a7e8836d17687d44ae6878f7c00878bfb77873abcfc873a7812869920c38679d8ee866762fa863e8dca85618e778533b15684a4eb0984833e2e84554d6183f51b858379858d8335bccb82912c53825ef9ea81a96b4a81825f16
  | 8, 10 => 0xa5efcd55a5b90342a5979a20a54897d8a493f4f9a3bc95ada390573ea34944c9a2dc573ea2bcd0bba2b5914ca2856c09a250b03aa22ad984a1f93924a1227608a11191f4a0cdf1f5a0580e3aa02f27bea01ea3699fdffdca9fb759849f7083209f586b5d9e7fde839e3da5289e2ebeaa9d99e6009d88b8ae9d74f3089d5b548d9d4346a79cc887c49c702a6a9c35912b9c2db8489bab54569b2729919a6fb1559a1ae87b99f3538199e605dd99b0d3c29980045f99563c299953801d98a02c339856c76d976cea5a973ed5bb973e1753971b78fa96bfd52d9676bde99631d63d95f6170295beaa3695a5e4029575775e9501a085946db52f943c37c093ef512a
  | 8, 11 => 0xb777c4cfb6e81122b6c6f64cb64c94f2b54ee1f2b5416367b3a73663b398956eb36f1e86b359fd8cb3491b5db3294770b2eae545b2b08fa7b2840b19b270e6dfb1c7f7b8b1b9b89cb1935d20b1835a13afe6373aafb0dd90afb0ccd5aedf1bd4ae42d19aadeac070ade48d5aadb40031ad3efc7bacfa78fdac857047ac6a2aeaac0707d9ac040c56ac03c689abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab623f55ab5143c1aaf8f363aaab0016aa913bfaaa8f5ebaaa83b7faaa179779a9167427a8d2b317a8adeb37a89c5e09a87d0737a85be6eea854886da8249728a7d6ccb2a7b45779a7451c10a7325707a707e295a69ea38aa6132c8f
  | 8, 12 => 0xcaa8a944ca6f605dca247a61c93813c2c8056c20c7b2b977c74fc98cc749d4ecc665ab70c5abd254c57678aac56e85b2c541960cc4fea445c4c3a943c401c7bcc3fbbc62c397ce49c35c2706c31a71ffc2f82f95c267a10bc25b793ec24a4dcbc23db30dc2054b3fc1c961a3c1c7c6d9c1a17268c18d666cc0b1d38bc05ae385c01f313fbf932072bf604b5fbf258e37bed389eebe9151c1be46a967be3cff8dbe137c31bde04f65bdadf2e6bda79e73bd0b56b6bceb6dddbca76cc7bc61b383bbec2fc5bbe65413bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba5dd02cba193071b917cd8fb91526ddb8a6039ab893fc46b87c35b6b7f3667a
  | 8, 13 => 0xd92f797bd909a4cbd8bf007fd76b586dd7575791d74a8cf3d744e4e4d7244ef1d70629ebd702bf77d64c5e49d6069045d5a17579d56e1b5dd54d50f2d513ef94d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3e62795d382f9b6d3803890d3261dd9d303e22ad2ef6187d2e7ae7fd2cc32a8d292fa8ed220727dd2093797d20329e7d1bae1c4d170931fd134612bd0cad57cd0198869cfe6e6c3cfe18f39cf7e006acf2bfc21cf1e1ca8cee4c0d7ce88a557ce2f4783cdfdc547cdd866edcd94c6eecd8669b3cd75390ecd3d5fe9cd221a8ccd12eb77cd087d4bccf611f9cbf8a2e1cbc2a3a1cb9ed109cb4cccc0cb0bf4d2caff024acacc134fcaada87d
  | 8, 14 => 0xe98d012ee955a311e90c618ae857eb01e7b46f4be7ab06f8e7a23e5ee79942e3e7919837e7484ecae6c9add1e6b6c017e682d354e6593239e646e807e61bc707e60659a2e5b3348ae548998ee5439b84e4fa4eb6e4f1973be4ee52bee45009ede43e99c8e42de242e3e7eb29e3db6be9e39c45fae2b31bb3e2699555e1b418c1e15a8946e11b01c6e10884fde052c65fe02ff8c6dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfb9ecf3df995cf2df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536dec9a6b6de2301cdddcd7784dd4e61d9dd2676c2dcae7700dc73032bdb9cc1d4db22e5a3db1f1e4fdb1011a3da67937eda3bba91d980a4da
  | 8, 15 => 0xfa15893bfa0434e2f9cf5244f98822def9305a69f889789af886cad6f8213c27f7e6f7f4f7705476f6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f61b22a4f60d202bf5d284e5f5b7f4c5f54c801ef50052a3f4ea3e47f4e5aef1f4d26aa8f4a87c20f412b20ef4063ffcf3f7ad9df3481209f2d80fa1f2d2750bf2b86089f2721ab8f2355aabf2301733f1c13b9ff16dda4df1585dc2f1551f9cf11ca230f0ca0198f0c94cbff09436cef02010b5efbf048eef602a22ef463ff4ee43f5cfedc22ff3ed560f72ed4cb68ced407379ed235708ec49cb77ec02065ceb9a0147eb937f53eb6e52dfeb693e5beada512aea5ac554e9f35729e9ece1f0e9b0e5b2
  | 8, 16 => 0xff59cf87ff4ee851ff42f187fea82cddfe1aa226fe02d276fdae81a5fd7c02acfcfd74c7fc959272fbdf11d5fbd7cab9fbb7c077fb443382faea3f8cfad91c3efab63cc8fa8ae9a3fa551912fa3b72c5
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a71f529ca31aba40a11191f490a7af9c904481bd85e9baae7be7163e7b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d4d8b8bdc4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe419d9378515d5932113753dcd12859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00aa00ff00aa00ff00aa00ff00aa00ccccccccccccccccccccccccccccccccaaaa0000aaaa0000aaaa0000aaaa0000fff0f0f0ff000000fff0f0f0ff000000ff00ff0000000000ff00ff0000000000cccc0000cccc0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffffffffffff0000000000000000
  | 0, 1 => 0xffff0000ffff0000ffff0000ffff0000ffffffff00000000cccccccc00000000aa88aa88aa88aa88aa88aa88aa88aa8800000000ffffffffffffffffffffffffffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fff0faf000000000fff0faf000000000
  | 0, 2 => 0xf0f0f0f000000000f0f0f0f000000000ffff0000ffff00000000000000000000aaaaaaaaaaaaaaaa0000000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000
  | 0, 3 => 0xcccccccccccccccccccccccc00000000ff00ff00ff00ff00ff000000ff000000f0f0f0f0f0f0f0f0f0f00000f0f00000eeeeeeee00000000eeeeeeee0000000088888888888888888888888888888888ffffffff00000000ffffffff00000000cc33cc33cc33cc33cc33cc33cc33cc33ffffffff00000000ffff000000000000
  | 0, 4 => 0x33333333cccccccc33333333ccccccccfff0faf0fff0faf0fff0faf0fff0faf0ffaa0000ffaa0000ffaa0000ffaa0000aa00aa00aa00aa00aa00aa00aa00aa00f0f0f0f0f0f0f0f00000000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ff000000ff000000ff000000ff000000aaaaaa00aaaaaa00aaaaaa00aaaaaa00
  | 0, 5 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc0000000000000000aaaaaa00aaaa0000aaaaaa00aaaa000000ff00ff00ff00ff00ff00ff00ff00ffcc88cc88cc88cc88cc88cc88cc88cc880000000000000000ffffffffffffffff00000000ffffffff0000ffffffffffff33333333333333333333333333333333
  | 0, 6 => 0xffffffffffffffffff00ff00ff00ff00ffcc0000ffcc0000cccc0000cccc0000ff00ff00ff00ff000000000000000000fff0fff000000000fff0fff000000000fff0f0f0fff0f0f00000000000000000aa88aa88aa88aa888888888888888888ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff00ff00cc00cc00cc00cc00
  | 0, 7 => 0xffff0000ffff00000000ffff0000ffffaa55aa55aa55aa55aa55aa55aa55aa553333cccc3333cccc3333cccc3333ccccf0f0f0f000000000f0f0000000000000aaaaaa00aaaaaa00aa00aa00aa00aa00aaaaaaaaaaaaaaaaaaaaaaaa00000000ff00ff00ff000000ff00ff0000000000cccccccccccc0000cccccccccccc0000
  | 0, 8 => 0xaa88aa00aa88aa00aa88aa00aa88aa00ffffffff00000000ff00ff0000000000cccccccccccccccccc00cc00cc00cc00faf0faf0faf0faf0faf0faf0faf0faf0ffcc0000ffcc0000ffcc0000ffcc0000f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0cccccccc00000000cccccccc00000000aaaaaaaa88888888aaaaaaaa88888888
  | 0, 9 => 0xffffffffffffffff000000000033ffff0033ffff3333ffff3333ffffffff0000ffff0000ff00000000000000fa00fa00fa00fa00fa00fa00fa00fa0000ff00ff00ff00ffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000ffff0000ff000000ff00000055555555555555555555555555555555
  | 0, 10 => 0xf0f0f0f0f0f0f0f0f000f000f000f000aaaaaa00aaaaaa000000000000000000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0aaaaaaaa00000000aaaaaaaa00000000ffffff00ffffff000000000000000000aaaaaaaa55555555aaaaaaaa55555555fafafafa00000000fafafafa00000000cccccccc88888888cccccccc88888888
  | 0, 11 => 0xcccc3333cccc3333cccc3333cccc3333ffccff00ffccff00cccc0000cccc0000f0f0f0f0f0f00000f0f0f0f0f0f00000ffff0000ffff0000cccc0000cccc0000f0f0f0f00000000000000000000000000000ffffffff00000000ffffffff000000000000ffffffff00000000ffffffff00ffffff00ffffff00ffffff00ffffff
  | 0, 12 => 0xaaaaaaaaaaaa00000000000000000000aaaaaaaaaaaaaaaa5555555555555555ffccffccffccffcc0000000000000000ffff0000ffff0000cccc000000000000ff00aa00ff000000ff00aa00ff000000f0f0f0f0f0f000000000000000000000cccccccccccccccccccc0000cccc0000ff00f000ff00f000ff00f000ff00f000
  | 0, 13 => 0xcc880000cc880000cc880000cc880000cccccccccccccccc3333333333333333cc00cc00cc00cc00cc00cc00cc00cc00cccc0000cccc0000cccc000000000000cccc8888cccc8888cccc8888cccc888800ff55ff00ff55ff00ff55ff00ff55ffffaaaaaaffaaaaaa0000000000000000ffff00000000ffffffff00000000ffff
  | 0, 14 => 0x3333333333333333cccccccccccccccc999999999999999999999999999999990000ffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffffffffffcccccc00cccccc00cccccc00cccccc00000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ff0000ffff0000ffffffffffffffffffff
  | 0, 15 => 0xffffffff0000000000000000ffffffffffaaaa00ffaaaa00ffaaaa00ffaaaa0033cc33cc33cc33cc33cc33cc33cc33ccffffffff00000000cccc00000000000000ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00000000000000cccccccc33333333cccccccc33333333aaaaaa00aaaaaa00aaaa0000aaaa0000
  | 1, 0 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa000000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff555555ff555555ff555555ff555555ffaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ffffffffff00ff0000000000000000000055ffff0055ffff0055ffff0055ffff
  | 1, 1 => 0xffffffff00000000cc00cc0000000000fafafafafafafafafafafafafafafafaffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0aaaa5555aaaa5555aaaa5555aaaa55550000ffff0000ffffffff0000ffff0000f0f0f0f0f0f0f0f0f0f0f0f000000000cc888888cc888888cc888888cc888888
  | 1, 2 => 0xcccccccccccccccccccc0000000000000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0acccccccccccc8888cccccccccccc8888cc88cc00cc88cc00cc88cc00cc88cc000000ffff0000ffff0000ffff0000ffffcccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000
  | 1, 3 => 0xffffffff00000000ffffffff0000ffffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc80000ff000000ff000000ff000000ff00ccccffffccccffffccccffffccccffff333333333333333333ff33ff33ff33ffffffffffffffffffcccccccccccccccc000f0f0f000f0f0f000f0f0f000f0f0fffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 4 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa0033ffff0033ffff0033ffff0033ffffeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffffffffffffffff0000ffff0000ffffaaaaffffaaaaffffaaaaffffaaaaccccffccccccffccccccffccccccffccffffcc00ffffcc00ffffcc00ffffcc00f0f0f0f0fffffffff0f0f0f0ffffffff
  | 1, 5 => 0xffff0000ffff0000ffffffffffffffffff00ff00ff000000ff000000ff000000ccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000ffffffffffff0000ffffffffffff00008888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000
  | 1, 6 => 0x333333333333333333333333ffffffffaaaaaaaaaaaaaaaa8888888888888888ffffffffffffffff000000000000ffffeeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaf0f0f0f0ffffffff00000000fffffffff0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0ffffffffffffffffcccccccc00000000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 1, 7 => 0xff00ff00ff00ff00ffffff00ffffff0f0f0f0f0f0f0f0f0f0f0f0f0000000033330000333300003333000033330000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222ffccff00ffccff00ffccff00ffccff00aaaaaaaaaaaaaaaaffffffffffffffffffffffff00ff00ffffffffff00ff00ff
  | 1, 8 => 0xffffff00ffffff00ffffff00ffffff00ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffffff000000000000ffccffccffccffccffccffccffccffccfefefefe00000000fefefefe00000000cccccccccccccccccccc8888cccc8888f0f0f0f0f0f0f0f0ffffffffffffffff0000cccc0000cccc0000cccc0000cccc
  | 1, 9 => 0xffffccccffffccccffffccccffffcccc33333333333333333333ffff3333ffffbbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00ccfffff0f0fffff0f00000000000000000faf0faf0aa00aa00faf0faf0aa00aa000f0f0f0f0f0f0f0f0000000000000000
  | 1, 10 => 0xffffffffccccccccffffffffccccccccffccffccffccffcccccccccccccccccc8888888888888888ccccccccccccccccffaaff00ffaaff00ffaaff00ffaaff00ffaa0000ffaa0000ff000000ff000000ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f0ffffffff00000000ffffff0000000000
  | 1, 11 => 0x55555555555555550000000000000000fff0fff0fff0fff0fff0fff0fff0fff0ffffffffff00ff00ffffffffff00ff00f0f0f0f0f000f000f0f0f0f0f000f000aaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000cccccccc000f000fffffffff000f000fffffffff
  | 1, 12 => 0xaaaaaaaaaaaaaaaaffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00ccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333ffffffffffffffffff000000ff00000033333030333330303333303033333030ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 1, 13 => 0xfff0f0f000000000fff0f0f00000000011111111111111111111111111111111f0f0f0f000000000ffffffff00000000ccccccccccccccccccc0ccc0ccc0ccc00f0f0f0f000000000f0f0f0f0000000000ff00ff00ffffff00ff00ff00ffffff33ff33ff33ff33ff33ff33ff33ff33ff0f0f0f0f0f0f0f0f0f0f00000f0f0000
  | 1, 14 => 0x3333ffff3333ffff3333ffff3333ffffccccccccccccccccccccccccc0c0c0c0ffffffffffffffffcccc0000cccc0000cccc0000cccc00000000000000000000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffccccccc0ccccccc0ccccccc0ccccccc0ccccccccffccffccccccccccffccffcc
  | 1, 15 => 0xffff0000ffff0000000000000000aaaaaaaaaaaaaaaa888800008888000055555555555555555500550055005500f0f0f0f000000000c0c0c0c000000000ffffffffffffffffaaaaaaaaaaaaaaaa00005555000055550000555500005555f0f0f0f0f0f0f0f0fafafafafafafafaffffffff88888888ffffffff88888888
  | 2, 0 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ff00fa00ff00fa00ff00fa00ff00fa00ccccccccccccccccccccffffccccffff0000ffaa0000ffaa0000ffaa0000ffaacccc8888cccc0000cccc8888cccc0000aaaaaaaaaaaaaaaa0000aaaa0000aaaaffaafaaaffaafaaaffaafaaaffaafaaa
  | 2, 1 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa88880000888800008888000088880000cccceeeecccceeeecccceeeecccceeeeffff0000ffaa0000ffff0000ffaa000000000000ffffffff00000000ffff0000ff00ff00ff00ffffff00ff00ff00fffff0f0f0f000000000fffffffffffffffffffffafa00000000fffffafa00000000
  | 2, 2 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ccccccccccccc0c0ccccccccccccc0c0fff0f0f0fff0f0f0ff000000ff000000ffffff0000000000ffffff0000000000aaaaaaaaaaaaaaaaaaffaaffaaffaaffff00cc00ff00cc00ff00cc00ff00cc00ffccffcccccccccccccccccccccccccc
  | 2, 3 => 0xff00ffffffffff00ff00ffffffffffffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff0000000000000000000000005555555555555555ffffffffffaaffaa0000000000000000ffff0000ffff0000ffff0000aaaa0000cccccfcfcccccfcfcccccfcfcccccfcfffffaa00ffffaa00ffffaa00ffffaa00
  | 2, 4 => 0xff00ff00ff00f000ff00ff00ff00f000ddddddddddddddddcccccccccccccccccccc000088880000cccc00008888000000003333000033330000333300003333ccccffffccccffffccccccccccccccccfffffff000000000fffffff000000000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000
  | 2, 5 => 0xffff0000ffff3333ffff3333ffffffee0000ffee0000ffee0000ffee0000cccccccccccccccccccccccc88888888ccccffffccccccccccccffffcccccccc3333333333333333ffffffffffffffff00555555005555550055555500555555cccccccccccccccccc88cc88cc88cc88ffff0000ffff0000ffff0000f0f00000
  | 2, 6 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbf0f0f0f000000000f000f00000000000ffff0000ffff0000ffff0000cccc0000ffffffffffff0000ffffffff00000000fffc0000fffc0000fffc0000fffc000033333300333333003333330033333300aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeee
  | 2, 7 => 0xff00ff00ff00ff00ee00ee00ee00ee00ffff0055ffff0055ffff0055ffff005500000000000000003333333333333333cccc8888cccc8888cccc0000cccc0000ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300f0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcffffffff000f000fffffffff000f000f
  | 2, 8 => 0xf0f0f0f0f0f0f0f0fffffffff0f0f0f0cccccccccccccc00cccccccccccccc0055555555555555554444444444444444ffff3333ffff3333ffff3333ffff3333ffffffff00000000ffccffcc00000000050f050f050f050f050f050f050f050f5555555555555555ffffffffffffffff333333333333ffff333333333333ffff
  | 2, 9 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aacccccc00cccc0000cccccc00cccc0000ffff0000ffff0000ffff0000ff000000ff00ff55ff00ff55ff00ff55ff00ff55ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffffcccc0000cccccccccccc0000ccccccccf0f0f0f0f3f3f3f3f0f0f0f0f3f3f3f3
  | 2, 10 => 0xaaaaaaaaaaaaaaaaaaaaffffaaaaffffccccccffccccccffccccccffccccccfffffafffa00000000fffafffa00000000ffaaffaa00000000ffaaffaa00000000cccc0000cccc0000ccccccccccccccccff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0
  | 2, 11 => 0xff00ff00ff00ff00ff00fffffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000ff00ff0000000000ff00ff00ffffccccffffccccccccccccccccccccaaaaaaffaaaaaaffaaaaaaffaaaaaaff0f0f0f0f0f0f0f0f0f000f000f000f0000ff00aa00ff00aa00ff00aa00ff00aa0000ffff0000ffff0000ff000000ff00
  | 2, 12 => 0xf0f0f0f0ffffffff000000000000000033333333333333333333000033330000fcf0f0f0fcf0f0f0fcf0f0f0fcf0f0f0ffccccccffccccccffccccccffccccccffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff000000ff000000ff000000000000000000000055555555555500005555555555550000
  | 2, 13 => 0xff00ee00ff00ee00ff00ee00ff00ee00ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff33332222333322223333222233332222fff0f0f0f0f0f0f0fff0f0f0f0f0f0f0
  | 2, 14 => 0xffff0000ffff0000ffffff00ffff0000ffffff00ffff0000cccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff00ff0000000000fffafffafffafffa0000000000000000
  | 2, 15 => 0xf0f0f0f0f0f0f0f03030303030303030ffffccccffffcccc00000000000000003322332233223322332233223322332200330033003300333333333333333333ccccc8c8ccccc8c8ccccc8c8ccccc8c8ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aa
  | 3, 0 => 0xffaaaaaaffaaaaaaaaaaaaaaaaaaaaaaff00ff00ff00ff00cc00cc000000000000ff00ff00ff00ffffffffffffffffff0f0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cffffffffffff0000ffff0000ffff0000cccc8800cccc8800cccc8800cccc8800ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000
  | 3, 1 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f0ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffff0000ff000000ffff0000ff000000ffff0000ffff0000ffff00ffffff00ffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaaf0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 3, 2 => 0xffff0000ffff0000ffff0000ffffffffffff0000ffff0000ffff3333ffff3333faf0faf0faf0faf00000000000000000cccccccc88888888cccccccc00000000ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000cccccc00cccccc00cccc0000cccc0000ffff0000ffff0000ffaa0000ffaa0000
  | 3, 3 => 0xfffa0000fffa0000fffa0000fffa0000cccccccc00cc00cccccccccc00cc00ccfaf0faf0faf0faf0aa00aa00aa00aa00ff88ff88ff88ff88ff88ff88ff88ff88f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffcc0000ffcc0000ff000000ff000000
  | 3, 4 => 0xffffffff00000000ff00ff00aaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa00000000aaaaaaaaffffffffcccccccc0000000000000000f0f0f0f0f0f0f0f0c0c00000c0c00000cccc000000000000cccc00000000000033337777333377773333777733337777cccccccc88880000cccccccc88880000
  | 3, 5 => 0x33333333777777773333333377777777f0f0f0f0ffffffffffffffffffffffff0f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f000000000cccccc88cccccc88cccccc88cccccc883377337733773377337733773377337700330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00
  | 3, 6 => 0xccccccccc8c8c8c8ccccccccc8c8c8c8cccccccccccc0000cccccccc00000000fffcfffc00000000fffcfffc00000000f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affff0033ffff0033ffff0033ffff003300cc00cc00cc00cccccccccccccccccc
  | 3, 7 => 0x5544554455445544554455445544554455555555555555555050505050505050ccccddddccccddddccccddddccccddddff00aa00ff00aa00ff000000ff000000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000f0f0f0f000f000f0f0f0f0f000f000f0
  | 3, 8 => 0xffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff000000000000000000000000555555550000000055555555cccccc00cccccc00cc00cc00cc00cc00ffffffff00000000eeeeeeee00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00cc000000cc000000
  | 3, 9 => 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffffffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fffffff0fffffff00000000000000000aaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000aaaa0000aaaa0000aaaacccccccccc88cc88cccccccccc88cc88
  | 3, 10 => 0xffff0000ffff0000cc000000cc000000ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaff000000ff000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffaaffaaffaaffaa0000000000000000ffffffff00000000ffffcccc00000000f0f0f0f0fafafafaf0f0f0f0fafafafaff00ff00ff00ff00ffffffffffffffff
  | 3, 11 => 0xffffffff00000000fcfcfcfc00000000aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffffff00ff00ffffffff00000000ffffffffff000000ffffffff00000000ccccccccccccccccccccc0c0ccccc0c0cc88cc88cc88cc88cc00cc00cc00cc00ff00ff00ff00ff00ff00ff00ffffffff
  | 3, 12 => 0xffccccccffcccccccccccccccccccccccccc0000cccc0000cc000000cc000000faf0faf000000000faf0faf000000000ccccccccffffffffccccccccffffffff00000000cccccccc00000000cccccccc0000ffcc0000ffcc0000ffcc0000ffccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff
  | 3, 13 => 0xaabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ff00ff00ff00aa00ff00ff00ff00aa00ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffff55555555555555555555555500000000cc88cc8888888888cc88cc8888888888f0f0f0f0a0a0a0a0f0f0f0f000000000
  | 3, 14 => 0xfff00000fff00000fff00000fff00000ffffffffffffff000000000000000000fff0fff0fff0fff0000000000000000055555555444444445555555544444444ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000
  | 3, 15 => 0xffffff00ffffff00ffff0000ffff000000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffffffffccccccccccccccccccccccccfffcfffcfffcfffc0000000000000000cc000000cc000000cc000000cc000000f0f0f0f0f0f0f0f000f000f000f000f0ccddccddccddccddccddccddccddccdd
  | 4, 0 => 0x33333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff0000cccc888888888888cccc888888888888ff00ff00ff00ff00ff00ff00aa00aa0033333f3f33333f3f33333f3f33333f3fffffaaaaffff0000ffffaaaaffff0000
  | 4, 1 => 0xcccccccccccccccc0f0f0f0f000000000000000000000000ee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaaaaaaaaaaaaaaaaffffffffaaaaaaaa88880000aaaaaaaa88880000f0f0f0f000000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0fffffffffafafffffafa0000000000000000
  | 4, 2 => 0xffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffffaaaa00000000ffffaaaa000000000000000000ff00ff0000000000ff00ff0000ffff0000ffff00ffffff00ffffff00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff
  | 4, 3 => 0xf8f8f0f0f8f8f0f0f8f8f0f0f8f8f0f00000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc0000f0f0f0f0f0f0f0f00000f0f00000f0f0333333ff333333ff333333ff333333ffffffaaaaffffaaaa0000000000000000ffffffffccccccccffffffff00000000
  | 4, 4 => 0xfffff0f0fffff0f0fffff0f0fffff0f000550055005500550055005500550055ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff000000000000ffff0000ffff0000cccc0000ccccffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000
  | 4, 5 => 0x33333333ffffffff33333333ffffffffaaffaaffaaffaaffaaffaaffaaffaaff00aa00aa00aa00aa00aa00aa00aa00aaffffccccffff0000ffffccccffff000000000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5ff880000ff880000ff880000ff880000
  | 4, 6 => 0xf0f0f0f030303030f0f0f0f03030303055555500555555005555550055555500f0f0f0f00000f0f0f0f0f0f00000f0f0ff00ff00ffffffffff00ff00ffffffffffccffcc00000000ffccffcc00000000ffffffffffffffff333333333333333333333333333333330000000000000000ffff8888ffff8888ffff8888ffff8888
  | 4, 7 => 0xffff0000ffff0000aaaa0000aaaa000000ff00ff00ff00ff33ff33ff33ff33ffffffffffffffffff0000ffff0000fffff0f0f0f0c0c00000f0f0f0f0c0c00000ffffffff00000000ffffffffffffffff0000000000000000ffffffff00000000000000000000ffff000000000000ffff55555555555555555555000055550000
  | 4, 8 => 0xcc00cc0000000000cc00cc0000000000ffffffffeeeeeeeeffffffffeeeeeeeeeeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffccccccccccc00cc00cccccccccc00cc00eecceecceecceecceecceecceecceeccfffffffffffffffff0f0f0f0f0f0f0f0ffffffffaaaaaaaa0000000000000000
  | 4, 9 => 0xffccffccff00ff00ffccffccff00ff00f0f0fffff0f0fffff0f0fffff0f0fffff0fff0fff0fff0fff0fff0fff0fff0ffccccccccc0c0c0c0ccccccccc0c0c0c0000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0
  | 4, 10 => 0xffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfcfc0000fcfc0000fcfc0000fcfc0000fffffffff0f0f0f0fffffffff0f0f0f0000f000f000f000f000f000f000f000ff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
  | 4, 11 => 0xffeeffeeffeeffeeffeeffeeffeeffeeff00ff00ff00ff00aa00aa00aa00aa00fff0fff0f0f0f0f0fff0fff0f0f0f0f000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfc44444444444444444444444444444444
  | 4, 12 => 0xffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0eeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0
  | 4, 13 => 0x3030303030303030303030303030303ffffaaaaaaaaaaaaffffaaaaaaaaaaaaffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff0005050505050505050505050505050505ff00000000000000ff00000000000000fefefefefefefefefefefefefefefefe
  | 4, 14 => 0xff00ff00aa00aa00ff00ff00aa00aa00eeeeeeeeeeeeeeee0000000000000000ffaaffaaaaaaaaaaffaaffaaaaaaaaaafffffcfcfffffcfcfffffcfcfffffcfcffffffffaaaaaaaaffffffff00000000ffffffff00000000f0f0f0f000000000ffffffffffffccccffffffffffffccccffffffffffffaaaaffffffffffffaaaa
  | 4, 15 => 0xfafaf0f0fafaf0f0fafaf0f0fafaf0f0ffffcccc00000000ffffcccc00000000fffffffffffffffffcfcfcfcfcfcfcfcfafa0000fafa0000fafa0000fafa0000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafaffffffffffffffffffaaffaaffaaffaa
  | 5, 0 => 0xfafafafafafafafa0000000000000000fcfcfcfc00000000fcfcfcfc00000000fffff0f000000000fffff0f000000000ffff0000aaaa0000ffff0000aaaa0000fffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc
  | 5, 1 => 0xfffffff0fffffff0fffffff0fffffff0ccccccccccccccccc0c0c0c0c0c0c0c0ff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffaaffaaffaaffaaff00ff00ff00ff0055005500550055005500550055005500ffffaaaaffffaaaaffff0000ffff0000
  | 5, 2 => 0xeeeeeeeecccccccceeeeeeeeccccccccfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffffffffffffffaa00aa00aa00aa00ff00ff00f000f000ff00ff00f000f000ffffffffffffffff8888888888888888ffff0000000000000000000000000000ffffffffffffffffaaaaaaaa00000000f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 5, 3 => 0xcc00cc00cc00cc000000000000000000ff00ff00ff00ff00f000f000f000f000fafafafafafafafaf0f0f0f0f0f0f0f0fffffffffffffffffffff0f0fffff0f05555555500000000555555550000000055550000555500005555000055550000ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00
  | 5, 4 => 0xffaaffaaffaaffaaaaaaaaaaaaaaaaaaffff0000f0f00000ffff0000f0f00000cccccccccccccccc8888888888888888ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffff0f0f0f00000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 5, 5 => 0xfc00fc00fc00fc00fc00fc00fc00fc00ff00ff00000000000000000000000000ffccffccccccccccffccffccccccccccffffffff00000000aaaaaaaa00000000cccccccc000000000000000000000000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 5, 6 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8ffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffafffafffafffafffafffafffafffafffff0f0fffff0f0f0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeccccccccccccccccfffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | 5, 7 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccffffffffaaaa0000ffffffffaaaa0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x20070180500140400c02004005
  | 6, 0, 0 => 0xf02809004270018000682105c060800060001a09807018050018000682505c060900060001a01c060140008d80006822084060800060000b0280907c0104d8000681e074060041660000f028170701b0018000680f024190040060001802817018010598000480a024060401560000b050090180104d80004811024060041060000f028090380d0018000300b02809018016
  | 6, 0, 1 => 0x3408409008010018000680f028060cc1560001a03c090c03200180003c31024060040060001a03c300bc010b980006821024200a00060001a094090902800180006009018010b01660001a084090182d0018000600a024010a01660000b024060042c04d8000680f01c090ac0060002a068070240601580002809018010a41660000b028090042804d8000480a02406004106
  | 6, 0, 2 => 0x2a06821024060818000a81a094090182460000f0240e0c0010b98000680a024360040060001a084060800008d8000682501824000236000180283c0180105980006821024060ec00600018028060041608d80002c0a024060e81360001a028090d80005580003c3905c0600400600012028090e00104180003c140241f0041360001a0dc090d8010d580002c0a0180104c236
  | 6, 0, 3 => 0x1a124060043508d8000480a024061201060001a084090184700180003c46024450043560001a03c30004230b98000680f028440ac0060000f050090183a04d80010c0a0240e0040060000f028421044000180003c08028060040060001a02809018010fd8000480a024020041060001a03c090183e0018000680f024300340060001a09407024060018000680a024010f4006
  | 6, 0, 4 => 0xf028171044000180003c0a154501500060001a0940a1100600180002c0a018011281360001a084060045308d80003c0a0240614800600012024060042c04180003c0a1440914000600012028090042804180013c0f028090180160001a028090044e0018000284d024060041360001a0944c024060018000480a05c060041060001a03c4b024060058000680701805128006
  | 6, 0, 5 => 0xb028060041316d800068210240211c006068030840900800055c00028090180116800600012028060041008d8000680a05c3600400600007024060145900180006809018201600060001a084060804a00180006825018241280060001a03c57114010d580006821024060005660001a10c090c0010018000680a024361200060001a078060041608d8000600a01801128166
  | 6, 0, 6 => 0x12028090181019d8000680f0280901866600018078090180105980003c0a0240e0046560000a024061900104d80006863024020040060001202806004101898000600a024610041660001a028090d832001800068090d8010b00060000f0d060018010018000680a0245f0040060001a028091700d001800068210245e004006000120285d01801041800028090385c0042e6
  | 6, 0, 7 => 0x1a03c0a024011b980003c0a05c501500060001a024360c00100180f0280305c020001570001a0844400801001800068430246d0340060000b028091b00104d800068070246b0140060001a024060146a0018000a81a028090d80160001a03c0a0186908d80008409018201640060002502406090590018000680a0d8010002360001a094090ac240018001a00a02406004006
  | 6, 0, 8 => 0x180281d018010598000680f028091dc0160001a03c0a024760018000600a024060041660000a024060047504d80003c46024060d41560000a02406004740418000682102473080006000720480a0240600580002c0a024060041360001a03c09018011c58000600a02406058156000700600a02406005800068250246f0900060000b02809018130558000480a01801128106
  | 6, 0, 9 => 0x1a1f821024060018000680a0d8011280060000f020070180100180003c140240604c1560000f010030180100180006807024020140060001a03c090047d001800028090187c0041660001a03c450043508d80006809018011ec0060000a1e8090180105980003c0a024790040060001a0100a008010018000680a0081608c1560004612409018010d580006821024061e0006
  | 6, 0, 10 => 0x1a01c09014280018000680f01c092200060001802809008010598000680f1b40119423600018028090188705980003c09018012180060001a12457018010d580006885024060040060000b028090080104d80006821024062100060001a01c17018050018000480a0240620c1060000f11809018820d580003c03024062041560001a024060908000180003c0a024060047f6
  | 6, 0, 11 => 0x680a0240622c0060000b028170180104d8000600a024061201660000a024021f001059800028090d8011640060000b028090184804d8000688a028090180160000b028890180104d80000c2105c020040060001a08409008200018000682502402090006
  | 7, 0, 0 => 0x1a03c0a018012580070008d03c0a024020041370001a24409008010b00070001a03c0a1ac011280070001a03c0a024950040070001a03c37018011283570001a03c0a024940040070001a028090180124c1070001a03c0a024920040070001a03c0907c010b00070001a24409018012400070000f02809038010a00070000f028090188f0040070000f0d00a238060040070008d02c0a024060041370001a03c8c02806004007
  | 7, 0, 1 => 0x720680f028090180170000f028020044a1640070001a02809008011600070001a03c0a0249e0040070001a03c0a1cc011280070001a02809008012740070000a0249c004931640070000f02406038010b00070001a03c0a0240126c0070001a02821008011280070001a03c0a0249a0046570001a03c11018011280070001a03c0a018012640070009803c0a024021500070001a03c0a024970040070002a0680f028060bc017
  | 7, 0, 2 => 0x1a02809018012980070000f028092941b1640070001a2900a0240621c1670001a28c07024060140070002a0680f028170181570001a028091ac0124c0070001a0dc090180124c3570001a028092880124c0070002a0680f028890180170001a2840a024020040070001a03c0a224060e80070001a03c09004280b00070000f028a0018011640070001a02849018011280070009f03c0a024060040070001a10c0a02406004007
  | 7, 0, 3 => 0x1a03cae024060040070001a028091cc0124c0070001a03c0a024ad0040070001a03c0a024ac004007000ab0480a0240620c0070002a0680f028090184870001a02809018aa24c0070000f02809018831640070001a02809018930001570001a03c0a024501200070001a028010a04a24c0070001a044090180124c0070000f02809018a9164007000000480a024060041060001a03c0a024012a00070001a03c0a024a706c007
  | 7, 0, 4 => 0x1a03c0a05c500040070001a03c0a018012cc0070001a03c0a05c060e80070002a0680f0880a0180170001a03c0a238091400070002a0680f02806004b270001a018011282c24c0070001a03c0a024360040070001a03c0a024880040070001a03c0a174061200070001a03c09008300040070001a03c0a024b10042e70001a2900a024020041670001a03cb002402090007000af0680a024020040070000a0240200493164007
  | 7, 0, 5 => 0x1a2e821024020040070008d03c0a02406120137000b90680f028090180070002a03c34028090180170001a028090180124c007000b803c0a05c060040070001a03c0a024012dc0070001a028550180124c0070001a028090185c2d80070001a03c0a0a00008c1570001a03c0a02406004b570001a03c0a05c021200070001a03c14018010002370001a03c0a024b40180070008d03c0a224060041370001a03c0a05c06034007
  | 7, 0, 6 => 0x1a02809270013000070001a03c060c02f0040070001a03c0a018401280070001a03c09018012fc0070001a03c0a018012f80070001a028570180124c0070001a03c090c00106c0070002a0680f028090a01570001a03c060b00008c1570002a0680f050090180170001a03c14024060e80070001a03c0a024482f40070000f0600a0240621c0070001a0281d0180124c0070001a03c0a07c010002370001a03c0a024bc2ec007
  | 7, 0, 7 => 0x2a0680f024060b01570001a31c21018011280070001a03c0a0180114c2370000f3180a024061640070001a0940a0242b0040070001a3140a024060041670001a03c0a0249a2d82e70002a0680f0280907c0170001a03c0a0241f0e80070001a310430246d0040070000f0600a024020040070000f028c3024060040070000f02806038010002370001a03c0a024c2004007000c10a81a03c0a0080170000f028061204a164007
  | 7, 0, 8 => 0x2502809018011640070001a028090184024c0070001a028090080104c1670002a03c0a024060380170001a03c0a024063340070000f02809018b61640070001a03c0a02406004cc70001a03c0932c010b00070001a03c0a024063281570001a03c0a05c012f40070009803c0a05c061500070001a03c0a324060040070001a31c09018011600070008d03c0a05c060041370001a28c0a018051280070001a03c0a01800054c87
  | 7, 0, 9 => 0x1a33c0a024020001570001a028090185c0001570001a03c0a174010a00070001a03c0a024451200070008d03c14024060041370001a03c09018301200070002a0680f028090042870001a03c0a0240d0a0007000700680a024020040070001a03cc41b4011280070001a2900a024061201670001a03c0a0243a0a00070001a03c0a024013380070000c2340f028090180170000a02406120931640070001a03c0a02461000157
  | 7, 0, 10 => 0xb90680f028093540070000a05c0600493164007000ab0480a024060041070000f02809018011641070001a03c09008480b00070001a35021024060040070001a02809008000581570002a0680f024060042c70001a028d3024060001570001a03c090180d0b00070008d03c0a0241f0041370001a03c09140010b00070001a03c090183a0b00070001a03cd2024060040070001a3440f02806004007000d003c0a02406004007
  | 7, 0, 11 => 0x1a03c0a0e0011280070001a03c0a0242836c007000da0680f028090180070001a03c0a05c450040070000f02809018013640070002a0680a018011289370001a03c0a024610040070000f028090087c0040070001a03c5d018010b00070000f02809018013600070001a03c1701830004007000d703c0a104011280070001a2900a05c060041670001a03cb005c060900070001a310091b40124c0070001a03c0a35801128007
  | 7, 0, 12 => 0x1a03c17008010b00070000f028091ac011640070000f0dc0901801164357000c10a81a03c0a0184870009803c0a024540a00070001a02807024060140070001a03c0a01820128007000dd03c03370060040070001a0284d024060040070680f00c21024060001580008d03c0a024010a01370001a03c0a0249a0b81570001a03c1e024060001570001a03c0a074610040070001a03c0a0242b000157000b90a81a03c0a0184a7
  | 7, 0, 13 => 0x1a02821024730040070000f028010a04a1640070000f04409018011640070001a0280900801000167000d7028091040124c0070001a03c07024020040070001a03c0a024e01200070001a028d3024060040070001a03c0a018821280070001a03c0a02406000df70001a03cde130060040070001a028093580124c0070001a33c0a024020040070001a028090185c0040070001a03c0a0242b0900070000f0600a02406120007
  | 7, 0, 14 => 0x1a03c09018e50043570009803c09018540b00070001a03c0a024e40040070001a03c0a0240138c0070001a028090e00124c0070001a028e2024060041670680f02803024020001580001a03c0a024013840070000f028091cc011640070008d03c09018010b01370000a08409008011640070001a03c0911401000357000ab0480a024060001570001a028420180124c007000ab04811024060040070000f0280901859000157
  | 7, 0, 15 => 0x1a02806004eb24c0070001a03c0a0242b0040070001a03c09018013a80070000f018011282c1640070001a028090182024c0070001a03c0a370020040070001a03c0a0240211c0070001a03cc4024013a40070001a03c0a018013a0007000b90680f02809018e770000a12409018011640070002a0680f0280608c1570001a3980a02406004007000000680a02436004006000b90a81a028090189370001a03c09004bd0b0007
  | 7, 1, 0 => 0x1a03c1e074060040070001a2900a024010a01670001a03cb0024240a0007000c10680a0180124c0070000a024010a0931640070001a03cef028060040070001a03c0a0240620c1070001a028090188224c0070001a03c0a0241b3b80070001a03c0a0249a0042e70001a3b40f028060040070000f0600a05c060040070000f02406038300040070001a03c1e024060040070001a03c0a024501500070001a03c0a024ec004007
  | 7, 1, 1 => 0x1a03c0a024f60040070001a03c0a024f5004f470001a03c0a0084a000157000ab0480a024060040070001a02809270aa24c0070001a03c0a024f30040070001a03c09018013c83570000f02809018011640070001a02809270930001570001a03c0a0245e0040070000f02855018011640070001a03c0a024f1004007000c12e41a03c0a0180070001a03c090c0010a00070001a03c0a024f00040070000a00c170180124c007
  | 7, 1, 2 => 0x2a0680f028f9018017000f803c0a024410040070001a03c0a05c480a00070000f028a000801164007000dd03c03018011280070001a10c0a024020040070001a03c0a008480002370001a29009018010b01670001a03c0a270011280070001a03c0a0180d0002370001a03c0a1400100023700009018010b0931640070000f0281d018011640070001a03c0a024483dc0070001a03c0a0183a0002370001a03c0a28006000157
  | 7, 1, 3 => 0x2a0680f028090084870001a02809008930001570001a31825028090180070001a02c0a018011280070001a03c0a024063f40070002a0680f028090180d70002a0680f028091400170002a0680f028090183a70001a03c0a018871280070001a03c110240620c0070000f02809018010a40070000f02806038fc0040070001a03c09114010b00070001a03c0a024023ec1570001a02809018053e80070000f0285701801164007
  | 7, 1, 4 => 0xf0600a024010a0007000c10a81a03c0a0042870000f02809018b1004137000dd00c090180124c0070001a028090180140c0070001a03c0a025020040070001a02809018934040070001a03c07024061200070002a0680f0285d0180170001a03d00028090180070001a03c0a05c013dc0070001a028092700124c0070000f0dc46024060043570001a0280900801000ff70001a03c0a024023f80070001a03c17018480b0007
  | 7, 1, 5 => 0x2a0680f028170080170001a03c0a024062a40070001a03c0a004bd0002370009803c0a018540002370000a11849024060040070001a03c0a370061200070001a03c0a024024180070001a03d05024060040070008d03c0a0180104c2370001a028090188724c0070001a03c0a025040040070001a02809008012f40070000f02809018401640070001a03c63024060040070001a03c0a280060040070000f0284602406000157
  | 7, 1, 6 => 0x9803c0a02450150007000b90680f028090080070001a03d0a024060040070008d03c0a024060e81370001a03c0705c060040070001a03c09380010b00070001a028090080124c007001090a81a03c0a0180170001a0940a0246f0040070010803c0a024060040070000f06009018010b00070001a03c0a024b40080070001a03c0a0180141c007000a30280901805164007000c10a81a03c060042c7000c70840901801164007
  | 7, 1, 7 => 0x1a10c0a024061200070001a03c0a025150040070001a03c0a450060040070011303c0a05c060040070001a03c0a024064480070001a02911024020040070002a03c0a018011285970001a03c0a025100040070001a03c0a0250f4380070000f02846024060040070000f310091b4011640070001a028094340124c0070002a0680f02809004bd70001a4300a024060040070000f028090180142c0070002a2600f02809018547
  | 7, 1, 8 => 0x1a03c0a025190040070001a03c0a0246c0040070001a03c091b4010006570000f02809358011640070001a46021024060040070001a03c0a114010002370000f0284615c060040070011702809018014580070001a03c060c0010002370001a2900a018010582370001a03cb0018240002370001a03c09120280b00070000a0180124c590002370001a02809018360040070001a3180a084090080070000f028a001848164007
  | 7, 1, 9 => 0xb90a80f028090185970001a03c0a02441034007000ab0480a024380040070002a0680f024060c00170000f028090e0011640070001a03c0a024064701570001a03c09004f70b00070002a0680f2c0090182470001a03c0a024060051b70001a03c0a018fb2c81570001a4680a024060040070001a028060bc0124c0070002a028090180124c5970001a02809018f50041670000f02842018011640070001a0940a02406000157
  | 7, 1, 10 => 0x1a03d21028090180070001a02920024060040070000f02806004eb1640070001a03cc6028090180070001a03c07024010a00070001a03cb001c090180070001a03c0a05c063ec1570000f02809018201640070000f028170180147c0070002a0680f028091140170001a03c17004280b00070001a10c0a05c060040070001a02821024060800070011e02809018014740070001a03c020042c0002370001a0940a02406090007
  | 7, 1, 11 => 0x1a03d27024060040070001a03c0a02526000df70002a0680f028170184870001a03c0a00801000c870002a0680f024020042c70001a0281701893000157000c103c0a018011640070001a03c0a0246121c0070000f02809018821640070001a03c0a024060401570001a03c0a025250040070001a02809008014900070001a03c11024060041070001a028890180124c0070001a0280948c0124c0070012203c0a02406004007
  | 7, 1, 12 => 0x1a03cdc018010b00070001a03c37024060d41570001a02809018014bc0070001a4b80a024060040070001a03c0a0252d0040070001a03c0a0252c0040070000f0600a0f0060040070012b0680f028092680170001a03c0a024064a80070000f0600a018010002370001a03c0a025290040070001a028090184824c0070001a0940a024060040070001a03c0a370010a00070001a4a00a024060040070680f0282105c06000158
  | 7, 1, 13 => 0x2a0680f028093800170001a02821024020001570001a03c0a024060041070001a4c80a02406004007000dd03c090180147c0070001a02809170020040070001a03c0a024014c40070001a03c0a0a04a0001570001a03c11024060001570001a0880a0180124c0070002a0680f028094c00670001a03c14018011280070002a03c18028090180170001a03c0a0246f0040070001a02806004b224c0070001a03c0a0246b000157
  | 7, 1, 14 => 0x34028090180124c0070001a03c0a024064d80070000f028a0004281640070000f028464d4060040070001a4d00a024060040070001a03c0a07c011280070001a0284902406000157000b90680f028170180070001a10c0a024010a00070001a03c0a120280002370013303c0a024060041370001a03c0a0243820c0070000f02809008590001570001a03c0a024730001570001a03c0a02402000df70001a0dc4902406004357
  | 7, 1, 15 => 0x2a0680f028091202870001a03c061202c0002370000f02806038011280070001a028090a0930001570000f02939018011640070001a050090180124c0070001a03c0a024a20040070001a02809018640040070001a03c21110060040070013803c0a024060040070002a0693703c0a0240670001a31cc6084090180070001a03c061282c0001570001a03c0a024fb0a01570000f02809270011640070001a03c1e0240621c007
  | 7, 2, 0 => 0x1a4f80a024060040070001a03c11024060040070001a03c0a024014f42e70001a03c0a154060001570001a03c09018fb0b01570001a03c0a0253c0001570000b02809018011640070001a03c0a004f70002370001a03d3b024014e80070000f280060042c1640070001a03c0a0246b0040070001a02809358360040070001a10c09018010b00070001a03c37024060043570001a03c1e024020040070000f0280901887164007
  | 7, 2, 1 => 0x1a03c3715c060043570001a03c0a01848000c870002a0680f024061202c70000f02846024062080070001a028061702f0040070001a024060b0930001570001a03c0a07406000157000ab0480a024020040070001a03c0a024015000070000f02809008011640070001a03c0a110020040070001a028091700106c0070001a03c0a024730040070001a03c094fc060040070001a02821024020040070001a0280907c0124c007
  | 7, 2, 2 => 0x1a03c0a0253c0040070001a03c09019060b00070001a03c0a018015080070001a0284915c060040070001a03c2601c060040070001a028090042824c0070001a03c07018010002370001a03c0a024611200070002a0680f02817004287001410680f028090080070001a03c0a15c060001570000a024060380124c0070002a0680f028020042370001a03c0a025060a00070002a0680f02809004f770001a0284902406004007
  | 7, 2, 3 => 0xf028060bc011640070001a03c0a28002004007000b90680f024060b00070001a03c0a02406514007000a40600a024060041670001a02809008480001670001a024060042c24c007000b803c17018010b00070002a0680f01c090180170001a33c0a024021200070001a028090185c1200070002a0680f05c060042c70001a03c0a2682f0042e70001a5100a024012f40070000f50c0a02406004007000b90680f028090a0007
  | 7, 2, 4 => 0x1a03c1e024061200070001a03c0a024cd0a00070001a52809018012740070001a03c0a0240220c0070001a03c0a0242b1200070001a31c21024730040070001a03cb0130090180070000f02809524011640070002a0680f2300a0180170001a03c0a520060040070001a31c21024060001570002a0680f028dc0180170002a51c1a03c0a0180170001a03c0a025460040070001a28c0a0246b0140070001a03c0a05c61004007
  | 7, 2, 5 => 0xf02809018015400070001a03cc40246d0001570001a10c0a018010002370000f02817018590001570001a03c090182c53c0070001a03c0a0254e0040070001a02817008010001670001a5340a024060040070001a02809018012000070001a03c0a05c06000df70001a03d4c024060040070000f02889018011640070001a03c0a0254b0040070001a33c0a05c020040070001a03c0a0249a1202e70001a028170185c004007
  | 7, 2, 6 => 0xf3140a024060041370000f02846024020040070001a03c0a0240655c0070001a03c0a02556004007000ab0480a024061200070001a03c0a238090ac0070000f5540a024060040070000f02809018481640070002a0680f028061281570000f5500a05c060040070001a03c0a018fb08c1570001a03c0a025530040070001a03d52024060040070000f02809018015441370001a03c0a024380041070001a03c010a02c000237
  | 7, 2, 7 => 0x1a03c0a0240656c0070001a03c0a05c9a0042e70001a03c1e05c060040070001a31c21024060040070001a03c0a00428000c870002a0680f024010a02c70001a03c37024d60043570002a03c0a280060045970001a03c0a05c2b0040070001a03c0a018015680070002a06843028090180170001a10c0a024060340070002a0680f028061202370001a03c09018015640070001a0280624c0008c1570001a0280901801560007
  | 7, 2, 8 => 0x1a03cc40246d0040070001a03c1102438004007000ab0480a05c060040070002a0680a0240624c1570000f0295e018011640070000f02809038010002e70001a03c0a108060001570001a03c0a024d50040070000f02817018015740070000f0880a018011640070001a0280957002004007000d703c0a024410001570001a03c0a024d60001570001a03c0a024f50042e70000f02806004b21640070001a02c0a0246c004007
  | 7, 2, 9 => 0x1a03c0a008481280070001a5900a024020040070016303c0a024060040070001a028092704824c0070001a03c0a0180d1280070016203c03024060040070001a03c0a140011280070001a03c0a0183a1280070001a02809008010016170000a024060385c004007000af0a81a028090080170001a03c0a024065800070001a028093d4020041670001a03c090180157c0070001a03c0a024380001570001a03c060042c000c87
  | 7, 2, 10 => 0x1a03cc6028090080070000f05009018011640070001a00c21024020040070001a03c0a02428000df70001a03cc6024060900070000f02806004590016770001a03c09184010b00070000f3100a0240e0040070001a03c0a024730800070001a03c0a280061200070001a02809170010a00070001a03c0a018eb0001570001a03c0a024015980070001a03c0a594060040070001a03c3702406208357001410680f02817018007
  | 7, 2, 11 => 0x1a0284902406208007000d703c0a024410040070001a03c0a024d60040070016e03c0a024015b40070001a03c0a024015b00070001a03d6b024060040070001a03c0a5a8060040070000f0280305c060001570001a03c04028060040070001a03c0a0181608c1570001a03c0a024015a4007000c10680f02806000157000b90680f028060002370000f028090a0590001570001a03d68028060040070002a0680f02809019067
  | 7, 2, 12 => 0x1a03c0a024380040070001a028090084824c0070001a03c090182c000df70001a0940a024020040070001a028172700124c0070001a03d6f024060040070000f028092680e0042e70001a08409018010800070002a0680a024060049370001a028090180d24c0070001a33c09008010b00070001a028091400124c0070001a02406170010b00070001a028090183a24c0070000f0280907c011640070001a03c0a024022d8007
  | 7, 2, 13 => 0x9803c0a018541280070001a03c0a025750040070001a03c0a025740040070000f02846024061200070001a03c0a5cc060040070001a03c0a0249a0340070008d03c0a018011281370001a03d72024060040070001a0285d0180124c0070000f02971024060041370001a03c1e024010a00070000b02809018010001370001a03c0a02406005707000b90a81a03c0a0240670000f024060b0590001570001a024020042c000167
  | 7, 2, 14 => 0x180280901801000167000af06977028090180170001a028170080124c0070001a5d821024060040070001a03c0a024020041070001a03c09268010b02e70001a02c0a024060041370001a03c0a05c0620c007000ab0480a024010a00070001a03c090ac010b0007000c10680f028060040070000f02809004281640070001a03c0a110010a00070001a03cb0028440180070001a03c0a05ca506c0070001a03c0a004bd128007
  | 7, 2, 15 => 0xd703c0a024411000070001a03c44018010b00070001a03c0a0182f2d80070001a03c0a0246d0340070001a03c0a024015f00070001a03c0a15c062080070001a03c07024060140070001a03c0a0257b0040070001a03c095e8015e4007000dd03c03024060001570001a03c09019780b00070001a10c0a02441004007001410680f028090a00070001a03c0a0249c2a80070001a03c0a0249c0001570002a0680f028010a0237
  | 7, 3, 0 => 0x1830480a024060040070001a03c0a025820040070000f02817070060040070001a03c0a024060058170001a03d80024060040070001a03c0a004285fc0070001a02809004bd24c00700098028090185424c0070000f0284605c060040070001a37821024020040070001a02809008010017e70001a03c0a024015f40070001a03c0a10806100007000ab04809018010b00070008d028090180124c1370000f024060042c164007
  | 7, 3, 1 => 0x1a03c060c0011280070001a03c0a620060040070001a03c0a0241c06c0070001a2900a018011281670001a03cb0018241280070001a03c0a0240661c0070001a03c09019860040070000a01801128931640070001a03c370240200435700012028090180104c167001410680f024060b0007001850680f0dc090180170001a02c0a024060001570001a0600a024060041670001a03c0a018016100070002a0680f018010b0237
  | 7, 3, 2 => 0x1a31c21024060800070001a03c0a0249c0040070002a0680f02806004c870000f11809018010003570001a03c0a280010a00070002a068d103c0a0180170001a03c0a114011280070001a03c0a025260040070001a03c0a630060040070001a03c0a184010002370001a62c0a024020040070001a03c0a024020001570001a6280a024060040070001a03c11024020040070001a08409008010900070001a03c0a0258906c007
  | 7, 3, 3 => 0x2a0680f028091840170001a03c0a024830a00070001a33c0a008010002370001a03c0a0180163c0070001a02806170010002370001a03c0a4e4060040070001a03c020044a0b00070001a33c0a024013dc0070001a0940a024061200070000f0298e018011640070001a0249c0042c24c0070001a03c0a024062041570001a0280963402004007000b90a81a03c0a024d570001a0284902402004007000dd03c0302406004007
  | 7, 3, 4 => 0x1a03c0a0740621c0070001a03cc6028170180070008d03c0a0180104c5b70000f028061640008c1570001a02c0a024060040070001a02802004000582370001a03c0a024cd2f40070001a024060c00124c0070002a3681a03c0a0240670001a03ca0018010b00070001a03c223180a0180070001a03c0a0180008cdf70001a2c0090182424c0070001a03c0a0242b1500070001a02809004f70001670001a6400a02406004007
  | 7, 3, 5 => 0x680308409018020040080001a03c0a05c062d80070002a068cf028090080170001a03c09018830b00070002a0680a024061700170001a6580a024060040070001a03c0a018010019570001a03c0a024020040070001a03c0a025940001570001a64c0a024020040070001a03c0a154020040070019203c0a024410040070001a0940a238090180070001a03c092941b0b00070001a03c0a025910040070001a028091140124c007
  | 7, 3, 6 => 0xf0600a018011280070001a028170184824c0070001a03c0a0ac010002370001a024020042c24c0070001a03c0a074020040070001a03c0a0182f0001570002a03c0a024061641570001a03c0a664060040070001a0940a05c060040070002a0680a024020041670001a02998024060040070001a65c0a024060040070001a03c0a024061201070002a0680f02809018df70000f02846024010a0007000d703c0a10841004007
  | 7, 3, 7 => 0x2a068ed03c0a0180170002a0680f078090180170001a03c0a0259e0040070001a03c0a22406000157000ab0480a018010002370002a0680f028090ac0170000f11809018010b00070001a03c0a018016740070001a03d9c0246d0040070001a03c0a66c060040070001a03c0a15c020040070001a03c070240606c0070001a02809018011d40070001a03c0a2680108c2e70001a02809668060040070001a03c1e01801000237
  | 7, 3, 8 => 0xc12e42a0680f0280670001a03c0a120281280070001a03c11024061200070000f0280910401001a470001a03c0a009a30040070019203c0a025a20040070001a03c0a0240168400700018028090180124c007001410680f028060002370001a03c0a02594004007000c10a81a028060049370001a03c0a05c060041070001a03c0a0246b1200070001a03c37024061203570001a03c0a025a00040070001a67c0a02406004007
  | 7, 3, 9 => 0x1a02849024061200070000f028090180e2d80070001a03cc6028090a00070000f02809008481640070000f02809019a66940070000f05009018010001370001a03c0a024021000070002a2ac12028090180170001a03c0a024731200070002a03c0a024060045970000f028090180d1640070000f02809140011640070002a0680f028440180170000f028090183a1640070001a02821024021200070001a028093800124c007
  | 7, 3, 10 => 0x1a03c0a05c6b0040070001a03da8024060040070001a03c0a004f71280070001a03c3705c060043570001a03c0a024b60a00070001a28c0a024020140070001a31c21024020040070001a03c061204a0b00070000f0280907c010001370000f02c0a024060041370001a03c0a018b2000157000ab0480a174060040070001a03c0a025490040070000f028090180169c0070000f0285d01801164007001410a81a03c0a024067
  | 7, 3, 11 => 0xf02817008011640070001a03c0a154061200070001a03c0a05c730040070001a0282105c020040070001a03c0a024016a80070001a2900a024610041670001a03cc6024060b00070001a03c1105c060040070001a02809004f72f40070001a028091202824c0070001a0940a024010a00070001a0880a084020040070001a03c22028060001570001a03c0a025230040070001a03c091b4016a40070001a0289c00493000237
  | 7, 3, 12 => 0x1a09409018010b00070001a03c0a025b00040070002a0680f028020044a70001a03c0a024016bc0070000f0600a02406004167001ae0680f028060040070002a0680a0249c0049370001a03c0a018016b40070001a03c0a2941b000237001ac03c0a024060040070001a0284905c060040070001a03c090c0010002e70001a03c09018b60b00070000f0d00a024060001570000006807024060140060001a03c0a025ab004007
  | 7, 3, 13 => 0x1a08409008010003570001a03c0a024e50042e70001a03c0a018016c80070001a03c07018011280070001a03c0a024010a01070001a02802004930002370001a6c40a024060040070000f02809004bd1640070001a03c14024060001570001a02406170300040070001a03c0a594020040070002a0680f028a00180170001a02809004f724c0070001a03c0a018830002370001a024061202c24c0070001a03c0a07406120007
  | 7, 3, 14 => 0x2a0680f028090188370001a03c25024060900070001a03c0a578060040070001a12409018010003570001a03c0a0241f0001570013303c0a05c060040070001a60c0a024060041670001a03c39024060040070000f6d40a024060040070001a03c22028060040070001a03cc4024300040070002a0680f028092941b70000f029b4018011640070001a028170042824c0070001a6cc21024060040070001a03c0a15c06120007
  | 7, 3, 15 => 0x1a03c37024010a03570001a01c090180124c0070000f028090180e0001570001a03c09268300042e7000b90a81a03c0a0240270001a03c0a025b60040070001a03c0a1740620c0070001a2901e024060041670001a05c060042c24c0070001a03cb00242b0900070002a0680a024020049370001a03c09018010b01070001a3180a024060140070001a03c0a108020040070000f02846018010002370001a03c2102406080007
  | 7, 4, 0 => 0x1a08409018016ec0070000f02809018016e9b97000a402809018011641670000f2c009018241640070001a03db8018010b00070001a03c0a025b70040070001a03c0a024280001570001a03c0a008013ac0070001a03c11024010a00070001a03c14024060040070002a03c0a118090180170000f00c09018010008170001a03c0a024020800070001a03c0a018010016770000f0600a024610040070000f00c2105c06004007
  | 7, 4, 1 => 0x1a03c0a024066f80070001a2440a024020040070001a0940a024061500070001a03c0a025bd0040070001a10c0a018011280070001a03dbc024060001570001a03c0a0241f0040070001a02849024010a00070000f0280305c020040070001a03c091ac010b00070000f02809114011640070001a31c2102406120007000c10680f028020040070001a028dc0180124c0070001a03c0a024022080070000f024060c001164007
  | 7, 4, 2 => 0x1a12409018010b00070000f028090180e0040070001a03cc40246d1200070000f02817018481640070001a03cc6028060002370000f024020042c1640070001a03c0a05c061000070001a03c091cc010b00070001a03c0a704060040070001a03c09019c00040070001a03c0a018fb1281570001a08409008010b00070001a03c0a0250f06c0070001a03c0a024066fc0070001a03c090182c0001570001a03c010a04a0b0007
  | 7, 4, 3 => 0xa28006004931640070002a0680f3180a0240670001a02806120930002370001a0940a018010002370000f0601e024060040070001a28c0a05c060140070001a31c2105c060040070001a03c0a024010a00070001a03c0a018b60002370001a03c0a154010a00070002a0680f028061204a70000f02809018547100070001a02806128930001570001a03c0a025c30040070001a31c22084060040070000f0280970806004007
  | 7, 4, 4 => 0x1a03c09018010b00070001a03c0a15c010a00070002a0680f02809018b670001a03c0a024d61200070001a03c55018010b00070001a03c0a02406005cb7000c10a80f028060045970001a02809019ca7240070001a03dbc024060040070001a02809018fb24c1570001a03c0a025c80040070001a03dc70246d0040070001a03c0901801719c570001a024010a02c24c0070001a03c0a074010a00070002a0680f4840a024067
  | 7, 4, 5 => 0x2c0a024060041360001a03c0a018010402370001a03c0a024381200070001a03dce024060040070001a03c1d018010b00070002a0680a024061209370001a10c0a0249a0040070002a0682502809018017001cd03c0a024060040070000f02809380011640070001a03c0a018011942370001a03c0a10806120007000dd03c0302402004007000d703c0a024411200070001a03dcc024060040070001a03cc405c6d004007
  | 7, 4, 6 => 0xd703c0a05c410040070000f02809120281640070001a028090190624c0070001a03c0a024400a00070001a03c0a05cd60040070001a03c0a0180174c2370001a08409018010005370001a03c0a018483ac0070001a0280918401000167001d203c0a02406004007000b90680f028061280070001a03c57018010b00070001a02c0a024020040070000f029d101801164007001d00680f73c090180170001a03c0a0240221c007
  | 7, 4, 7 => 0x1a31c21024010a00070001a03c0a1ac01000237000b90a81a03c0a05c0670001a03c37018010d42370001a02809019d70040070000f7580a024060040070001a03c0a05c38004007000000600a024060041660001a03c0a754090180070001a03c0a638060040070000f02846024450040070002a0680a05c060049370000f0280305c061200070000f0280600459750007000c10680f028061200070001a10c0a0246d004007
  | 7, 4, 8 => 0x1a03c0a1cc01000237001dc03c03024060040070000f02809004f71640070001a0282100801000237001db03c0a024060040070000f024061202c164007000b90680a0240624c0070001a03c11018010002370001a03c0a05c060800070001a03c09018400b00070001a03c0a025da0040070001a02821024013dc0070001a03c0a025d90001570001a03dd8024060040070001a28c0a024050a00070001a03c0a17406004107
  | 7, 4, 9 => 0xf7840a024060040070001a03c0a024500001570002a0680f044090180170001a03c0a024067800070000f029df024060040070001a03c093586d0040070001a28c09018050b00070000006821024060800060001a02849018010002370002a0680f028091ac0170000006825024060900060000f02817004281640070001a03c0a05c062080070001a03c0a024067780070000f02809018017740070000f0280200459000237
  | 7, 4, 10 => 0x1a03c11174060040070000f05c060042c1640070001a03c0a0249c1200070001a028010a0930002370001a03c0a024cb0040070001a03c0a794060040070001a03c0a0082f0040070002a03c0a024020045970001a03c0a025261200070002a0680f028091cc0170000f028097900178c0070001a02809018017880070002a0680a084090080170001a07809018010001670002a0680f028090181570002a0680f028010a04a7
  | 7, 4, 11 => 0x1a03c0a108010a00070001a2c025024060900070009803c0a144090180070001a03c26028060040070001a03c0a7a0060001570001a03c09018302d80070001a03c0a025e70040070000f00c17018010003570002a0680f018011282c70001a02c0a224060040070000f01c09018011640070001a03c0a025d90040070001a02849025e6004007000dd03c03024061200070001a03c0a174060001570002a0680a12409018017
  | 7, 4, 12 => 0x1a03c0a024500040070002a0680f028550180170001202809018010001070001a03c0a154500040070001a03c0a024067a80070001a03c0a0183508c157000b90a81a03c0a0242870001a03c0a184011280070001a03c0a05c020001570000f028dc018011640070001a02c0a024061200070001a03c0a018010406270002a0680a024010a09370001a03c0a224020040070001a018010b0930002370001a03c0a025e9004007
  | 7, 4, 13 => 0x1a03c0a004283ac0070001a7b80a024060040070008d03c0a0240604c1570001a03c42018010b0007000dd03c0305c06004007000d703c09104010b00070001a03c0a024021200070001a03c0a025e60040070001a03ded024060040070001a03c0a024200a00070001a03c0a024d60c80070001a03c09358010b00070001a03c0a05c9c0040070001a03c0a02406005ec70002a0680f028090180170001a03c0a7ac06004007
  | 7, 4, 14 => 0xf0280305c010a00070002a0680f028570180170001a0480a024060041070001a03c0a0184a000df70001a03c0a05c0621c0070001a03c0a024067bc007000c10680f028010a0007000b90a81a03c090182c70001a33c0a008011280070001a02806170011280070001a03c090e0010b00070001a03c0a024820a00070001a03c0a024bd0001570001a0280600493000c870002a06809018010b09370002a0680f0281d018017
  | 7, 4, 15 => 0x1a03c0a018400002370001a03c0a024067d00070001a03df3028090180070001a03c22028020040070001a03c06004eb0b00070001a03c09018017c80070001a03c0a025f10040070001a028091840124c0070001a03cba0246d0040070001a7c00a024060040070001a03c09018200b00070000f0d021024060040070001a02c0a05c060040070001a03c0a008012c80070000f02806128590001570001a028020044a000167
  | 7, 5, 0 => 0x1090680f028060040070001a03c0a02406005fb70001a03cba025fa0040070001a03c060042c7e40070000f00c17018010b00070000f02809018fb1641570001a03c0a025f80040070001a7dc0a024020040070001a03c0a02406005f67000c10680f018010b00070000f024010a02c1640070001a03c0a024067d415700043028090180116400700070068a4028090180170001a03c09018820b00070000f0280612059000237
  | 7, 5, 1 => 0x1a03c09018017f80070002a0680f028090184070001a03c0a024017f40070001a03d71024060043570009803c0a154061500070002a0680f0280954c0170001a0280901893000df70008d03c0a024060041370001a28c0a018050002370001a03c0a268011282e70001a31c21018010002370001a03c1e018011280070001a02c14024060040070000f0d00a024020040070000f028097f0410040070001a03c0a0ac01128007
  | 7, 5, 2 => 0x1a03c0a024450001570001a03e02024060040070001a02c0a0241f0040070001a03c0a6d0060040070001a03c14024020040070001a03c09018300001570001a03c0a024018040070001a2900a024060581570001a03c37024450043570001a03c0a024060406770001a8000a024020040070001a03c0a0182f1200070002a03c0a024061205970001a7fc21024060040070001a03c0a024012f40070000a0240624c59000157
  | 7, 5, 3 => 0x1a078090180124c0070001a02849024450040070000f81803024060040070001a03c0a22406120007001410680f028061280070001a03e05024060040070001a028090ac0124c007000dd03c03024010a00070001a03c09018018100070001a03ce2024060043570002a068a3028090180570002a068c7084090180170001a03cc41b4010002370001a03c0a02603004007000ab0480a018011280070000f0280337006004007
  | 7, 5, 4 => 0x1a03c09270010b00070002a0680f310091b40170002a0680f02a0a0180170001a03cc40246d0340070001a28c0f028090ac0070002a03c0a05c060045970001a03c0a824060040070000f02806004b31640070001a03c0a024870a00070001a03c09009c00040070001a03c0a024060060870001a03c090082c0001570002a0680f028093540170001a03c0a0240181c0070000f02809019061640070001a028092680124c2e7
  | 7, 5, 5 => 0xf02809104018480070001a03e1102406004007002100680f0280983c0170001a03c0a018010020e7000d703c0a104010002370001a03c09018300040070001a03c0a0260d06c0070001a2900a024060041670001a03c0a35801000237001330480a024060040070000a02406004931640070001a028440180124c0070000f02809038020040070001a03c0a024068300070001a03c0a0240282c0070001a02c0a024010a0007
  | 7, 5, 6 => 0x1a03c22028061200070001a03cde180060040070001a028090180184c0070000f0600a02406000157000c10a81a03c0a018157000b90a81a03c0a0182370001a03c0a018b21200070001a02c09018010b00070001a03c0a0e0010002370001a2900a07406004167001410680a0240624c0070001a03c0a024450040070001a03c09018870b00070001a0289c0044a24c0070002a0680a0180124c237000b903c0a02406164007
  | 7, 5, 7 => 0x1a028090180185c1670001a03c0a024068580070002a0680f028090e00170001a03c0a018820002370001a03c0a018010003370021503c0a05c060040070001a03c0a15c450040070001a03c0a2941b1280070000f00c09018018500070002a0680f028420180170001a03c09008010b00070002a35c0f028091040170001a03cc601c090180070001a03c0a024e00001570001a03c0a018200002370002a0680f02809358017
  | 7, 5, 8 => 0x2a0680f029730180170002a0680f02806004eb70001a03c0a174380040070000f028060382f0040070002a0680f028090182070001a03c0a024018680070001a028020044a24c0070000f028090380106c0070001a03c0a018018642370001a2e82102406004007000ab02809018011d00070001a03c14224060040070000f0d00a024061200070021803c0a024410040070001a03c0a018831280070000f028010a059000237
  | 7, 5, 9 => 0x1a03c0a025300180070001a028092941b24c0070001a03c09678010b00070000f0600a024060040070000f0284601801128007000c10a81a03c0a0180170001a03c0a0bc010a00070002a03c0a024010a05970000f018010b0590002370001a03c0a024411000070001a02809170010002e70002a0680f028090188270001a028060049386c0070001a03c14024061200070001a03c0a2241f0040070001a028a00180124c007
  | 7, 5, 10 => 0x2a03c09018010b05970001a02809270020040070001a03c0a024f70001570001a03c1e024610040070022103c0a024060040070001a3100a0245c0040070001a03c0a024060062070000f0480a024060041070000f0600a074060040070001a03c0a87c020040070001a028090188324c0070001a03c0a0241f1200070001a02809018018780070001a03c09018018740070001a03c0a0261c0040070002a03c0a00c17018017
  | 7, 5, 11 => 0xa118090180124c0070001a4dc0f028090180070001a03c0a270010002370001a03c0a024060006970001a03c0a05c280001570001a03c1405c060040070000f028090180e1200070001a03e25024060040070000f0280901859890007000b803c090180188c0070001a03c0a0080008c1570001a03c0a224010a00070680a08417018010001680001a03c060bc010b00070000f0280600459000c870001a0280901801888007
  | 7, 5, 12 => 0x1a03c0a018870002370001a03c070246b0040070001a03c0a8a4060040070022703c34028060040070002a0680f028090081570001a03c89018010b00070001a03c0a05c1f0040070001a028092685c0042e70001a8a00a024060040070001a89df7028060040070000f0287a024060040070001a03c0a024480a00070000f02809184011640070001a03c0901824898007000dd03c03018010002370001a03c09018011a8007
  | 7, 5, 13 => 0x1a8b00a024020040070000f0280901859000df70000f028170180e0040070001a03cc6028092200070000f02809018018ac0070001a03c09018480b0007000cf02809008011640070002a3740f00c090180170000a02406170011640070001a03c0a004b20a00070001a03cc6028061280070001a03c07024060001570001a02c0a018010002370002a0680f028092700170022a0680f028090180170001a03c170182c000157
  | 7, 5, 14 => 0x2a0680b028090180170001a0940a018011280070001a02c0a024060e80070001a03c0a370060001570001a03c0a024018ca3170002a0680f028090188770000f028090187c0040070001a03c0a018b61280070001a03c09358300040070001a03c140241f0040070001a8c00a02402004007000d703c0a024018bc0070001a03c22028010a00070000a02402004590001670001a03c0901a2e8b40070001a03c0a024013dc007
  | 7, 5, 15 => 0x1a03c0a024068d80070000f02809268011642e70000f07809018011640070002a0680f028090080170001a02a350180124c0070001a03c0a024020340070000f028090ac011640070001a3180a0240624c0070001a03c0a024020e80070001a03c22018010b00070001a028090d8010003570000f0d00a024010a00070000f8d009018015740070001a03c06004b20b00070000f8cc0a05c060040070001a028061204a24c007
  | 7, 6, 0 => 0x1a02809018018f4ff70000f02844018011640070001a03c0a024452080070001a03c0a018011281070001a03c0a8f0020040070023b8e80f028090180170001a03c0a174020040070000f028093c0011640070000f0d009018010b00070001202809018018e400703c0a00c17018010001680001a02809018b624c0070001a03c07024060040070001a03c0a024068e00070001a03c0a8dc010a00070001a03c14024010a0007
  | 7, 6, 1 => 0x14103c0a02406164007000b90680f028090181570002a03c0a018011642370001a28c25028090180070001a03c090a02c0001570000f028a0018590001570001a028094b00124c0070001a02809008018fc0070001a10c0a024060001570001a03c09018018f8007001470680f02806004007
  | 8, 0, 0 => 0x1a03c0a02406004009020000680f3180a024060040080001a03c0a0240600524002000068a403c0a024060001580001a03c0a0240106c2800200035c1a03c0a024061200080001a03c0a02406688010020000680f0dc0a024020040080001a03c0a025e4018010020000680a024067280124c0080001a03c0a05ca5018010020000680f02809018016e80080000f028090186d004590020000680f02806004481280080001a4600f02809018010020000680f0480a02406120008
  | 8, 0, 1 => 0x1920680f02809008010020000001a03c0a024063ec1570001a03c0a02642018010020000680f02809018bc004008000000680f024010a02c001c000000f028a0018011640070001a03c0a90409018000560000001a10c0a024060040070001a0280901801120930020000680f024060041b0b0008000000680f028061200008dc000680f0480a05c060040080001a03c0a00c09018010020000680f02809018e0004008000000680f0280612800055c003740f0280901801164008
  | 8, 0, 2 => 0x1a0288e0240600493002000068a403c0a02406004008000000a81a03c0a02406121c000001a02809018930001570001a03c0a02406120280020000680f02809624060040080001a03cde028090180005600003c0a024060042c1640080001a03c0a0241c018010020000680f028090180188c0080001a03c0a1180901801002000068a303c0a02406120008000d70680f02817018010020000680f028090180178c0080001a03c0a018010140008e0000680f4ec0a024010a0008
  | 8, 0, 3 => 0x1a28c0f02817018010020000680f02809018013dc0080001a03c0a024a5004280020000680f02809018b10040080001a03c0a02645018010020000a81a03c0a024060040580001a03e440280901801002000068a403c0a074060040080001a03c0a0240690c0100200003c0a02406004590002e80001a03c0a024020040005a0000680a02406004934740080001a03c0a08409018000560002600f02809018011640080001a33c0f02809008010020000680f028090185c004008
  | 8, 0, 4 => 0x1a03c09294060042c0020000680f02a4802406004008002100680f02809018010020000680f0280901a47004008000dd03c0a00c09018010020000680f028090180185c008000000a81a03c0a05c06005c000680f02817018010a00080000f3100a02406004590020002341a03c0a01801000238002460680f02809018010020000680f02809018fb1200080001a03c0a018020040008e0000680f0280901a0f004008000000680f0280901906001c000680a0240600493724008
  | 8, 0, 5 => 0x2a2341a03c0a024060060002ac0f0480a024060040080001a03c0a024060051c0020002341a03c0a024060e80080001a03c0a92809018010020000a81a03c0a024060080180001a03c0a018fb004b2002000000b90680f028090180070001a03cb0028060044a0020000680f0480a024010a00080001a03c0a08409018010020000680f0dc0a024061200080001a03c0a02406000130560000001a028090180124c0070001a9240f02809018010020000680f02809006320a0008
  | 8, 0, 6 => 0x1a03c0a02406005c40020000680f02a4d024060040080001a03c0a024060063d0020000001a03c0a00428000237000d70680f024060042c0020000680f02809268062d80080001a2c00a02406004930020000680f0dc0a05c060040080001a03c0a0180106c0008e0000680f02809018010001080001a03c0a02406930010020000680f04809018010b00080001a03c0a05c063ec010020000680f0280901801000658000d70680f02809004280020000680f028090180192c008
  | 8, 0, 7 => 0x1a03c0a02406006510020000002a0680f02809004287000000680f018010b00008dc000680f0280901848000df80002a0680f028090180106e0000680f02a50024060040080001a03c0a024061200005a000068a303c0a024010a00080001a03c0a0249c00493002000068a303cb0028090180080001a33c0f02809018480020000680f93c0a024060040080001a03c0a024060040074e00089c0f02809018011640080001a03c0a024060040004e0000680a938090180124c008
  | 8, 0, 8 => 0x1a03c0a024fb004280020000680f02817018010001680001a03c0a02402004930020005881a03c0a024060040080001a33c0f02817018010020000680f02809018015b4008000000680f0280600400321c003041a03c0a02406004008000000a81a03c09018010b1c000680f02406004280b00080001a03c0a025fc018010020000680f02809019a60040080001a28c0f024060042c0020000680f029cf02406004008002520680f02809008010020000680f0dc0901801000358
  | 8, 0, 9 => 0x2a0680f02809294060060000680f02809268060001580001a03c0a02441008010020000680f024063ec010b00080002a06a3a03c0a0240600600003c0a02406004481640080001a03c3702809004280020000680f0280900801164008000ab0680f028060044a0020000680f0280600454128008000000680f0280918401001c00068c703c0a024730040080001a03c0a02406005c60020000680f028a5018010002380001a5100f0280900428002000068c703c0a02406000158
  | 8, 0, 10 => 0x1330680f02809018010020002ac1a028090180124c0080001a03c0a024060003505600006a5403c0a024060040080001a0280901801150930020000694a028090180124c0080000f0288e02406004590020000000f02809018590001570001a03c37024060042c0020000680f02809570060040080001a03c0a94c09018010020000001a02809008010001670001a03c12028060040008e0000001a03c0a02406000df700000068cf0280900801001c000001a028090185c004007
  | 8, 0, 11 => 0x680f0780901801001c00068cf03c0a024010a0008000000680f028090ac01001c000680f028090186d0001580002a0680f0480a024060060000680f0280900801000f480001a03d64028090180100200006a5703c0a024060040080001a03c0a02406004005860002bc2a0680f028090180180001a03c0a024060061200200035c1a03c0a018010002380001a9580f0280901801002000068c703c0a024060040080000f0280901801165a50020000680f0280995406004008
  | 8, 0, 12 => 0x1a28c0f028060040008e000000ab0480a02406004007002180680f02809018010020000000f0280901801164007000000680f0284401801001c000680f028091040106c0080001a03c0a02402688010020003741a03c0a024060001580001a03c0a0249a018010020009481a03c0a024061200080002a35c1a03c0a024060060000680f02809004280001680001a03c0a02406122580020000680f00c21024060040080023b0680f02809018010020000001a03c0a0249a0042e7
  | 8, 0, 13 => 0x1a02a5902406004930020002e42a0680f028090180180001a2900f02809018870020000680f2c00a0242b0040080002a0680f5dc0a02406006000001410680f02809018007000000a81a03c0a0180108dc000680f02806004280002380001a03c09018010b00005a0000680f028090184824c0080001a03c0a00c09008010020000680f0940a024060040080001a03c0a02406004000d60000680f0280943c060040080001a33c0f024060042c0020000680f0281402406004008
  | 8, 0, 14 => 0x1a03c0a018fb0040008e0000680f02809018019700080001a03c0a024067e80100200003cb002809018011640080001a03c0a024060002e0560000680f028090180196c0080001a2900f02809008010020003741a03c0a024060040080001a03c0a02406104480020000a81a03c0a02406004288000980680f02809018000560000680f02a5a024060040080001a03c0a024060b0000560000a81a28c0f028090180180001a03c0a02406120590020000680f028090186d004008
  | 8, 0, 15 => 0x1a03c0a02402004f70020000697603c0a024060040080001a03cc402809018000560000680f02817018011640080001a03cde08409018010020000680f97c0a024060040080001a03c37028060040008e0000680f02809018010017e8000000680f028a001801001c000680f02809018019780080000f0280901801165160020000680f9740a02406004008000000680f028020044a001c000a81a03c0a01801128008000000680a0249c00493001c000680f028170180124c008
  | 8, 1, 0 => 0x680a0240200493001c000680f3780a024020040080001a03c2102406004240020000a81a03c37028090180180001a03c0a02406004007160000a81a028090180124c008000980680f02809018010020000001a03c0a0240620c007000980680f02855018010020000680f02809018610040080001a03c0a024060042c0020000680f0280901a600040080001a03c0a05c06104010020000001a03c0a024a506c0070002a0680f02809018fb0060000680f02a4102402004008
  | 8, 1, 1 => 0x1a02809018020040005a0009881a03c0a024060040080000003c0a1180901801001c000680f0280963406004008000d70680f02809104010020009481a03c0a024010a00080001a03c0a12409018010020000680f02809018015440080001a33c0a02406008010020009841a03c0a024060040080001a03c0a024010a0bd0020000680f0280900801000158000b90a81a03c0a024060020000680f02821024020040080001a03d8b02809018010020000680f02809018010002e8
  | 8, 1, 2 => 0x1a03c0a02406998010020000680f0880a024060040080001a03c0a994090180100200006a2703c0a02406000158002520680f024060042c0020000680f02a64024060040080001a31c0f02809018200020000680f028090042824c0080001a03c0a02406004008660000680f02806004000582380001a33c0f028060040008e0000680f3100a024060040080001a03cc502809018010020000680f02809008010900080001a03c0a00c09018480020000680f0280998c06004008
  | 8, 1, 3 => 0xab03c0a02406004590020000680f0280305c060040080001a03c09018010b09300200003c0a0240600454164008001d00680f02809018010020000a81a03c0a024060041680001a03c0a024d6004000d6000068a403c0a024061200080001a03c0a024010a0590020000680f02809018018e40080001a03c0a0249a018010ba0000a81a33c0f028090180180001a03c0a024020040004e0000699303c0a024060040080001a03c0a024060ac0100200099c1a03c0a02406004008
  | 8, 1, 4 => 0x68250280901801001c009ac1a03c0a024060040080001a03c0a024060066a0020000001a03c0a024062d80070001a2900f02817018010020000680f02a69024060040080001a03c0302406004000d60000680f02406104010b00080001a03c0a9a009018010020000680f02a4102406120008000000680f3180a02406001c000680f02806004051280080001a03c09018010b05900201a03c0a00c0901802004009000000680f028061204a001c000680f02809104010a0008
  | 8, 1, 5 => 0x1a03c0a0240672801002000068a303c0a024060140080001a31c0f08409018010020002341a03c0a018011280080001a03c095e8060042c00200003c0a96409018011640080001a03c0a018020044a0020000680f0dc0a02445004008000dd0680f00c09018010020000680a0249c0180124c0080001a03c0a5c409018010020000680a024060040524c0080026c0680f02809018010020000680f0282102406120008000000680a0240612093001c000680f3780a02406120008
  | 8, 1, 6 => 0x1a03c0a024bc0042800200003cde0d00a024060040080001a03e6d02809018010020000680f02809018010008180001a03c0a05c0600400056000068b00940a024060040080001a03c0a024a50181b0020000680f0282105c06004008000ab0680f02809018830020000680f028e202406004008000000680a05c0600493001c000680f02803024010a0008000000680f0280901801041c000680f0880a084060040080001a03c0a23809018000560000680f024060042c8b4008
  | 8, 1, 7 => 0x1a03c0a0180106c4a00200006a2703cde028060040080002a9481a03c0a024060060000681202809018010001680001a03c0a18009018010020000680f0840901801000358000000680f028091ac01001c000001a03c37024060043570001a03c0a0180124c0008e000068a403c0a024010a00080001a03c0a05c06004240020000680f00c09018010b00080008d0680a02406004930020000680a024060080124c0080001a31c0f02809008010020000680f0280901848000138
  | 8, 1, 8 => 0x1850680f02809018010020000680f02809018019bc0080000003c0a0240200459001c000680f0280600459000238000000680f028091cc01001c000a80f02809018011640080001a03c0a05c060040004e0000680f02809018014f40080001a03c0a024060051d0020000680f024060042c88c0080001a9b80f02809018010020000001a0282102402004007000000680f0280901800055c000001a03c0a00428128007000000680f0440901801001c000680f0280926802004008
  | 8, 1, 9 => 0x1a03c0a0260d018010020000a81a03c0a024060045980001a028090180106c930020000680f028090086d004008002710680f02809018010020000301a03c0a02406004008000000680f018011282c001c000680f02806104010002380001a03db302809018010020009c01a03c0a024060040080001a03c0a02402004000d60000001a02849024060040070001a03c0a90409004280020000680f0280943c020040080002a0680f028090180124e000068a403c09018010b0008
  | 8, 1, 10 => 0x1a03c0a0249a0041b0020000680f02809009fa0040080001a03d9c0280901801002000068a303c0702406004008000dd0680f0280900801002000068a303c0a0240606c0080001a03c0a024010a0000560000a81a03c0a024061040180001a03cb002809018000560000680f02a5a024020040080001a03e41024060042c0020000680f02821024010a00080012b0680f02809018010020000001a028090042824c0070001a03cde02809004280020000680f028099c806004008
  | 8, 1, 11 => 0x1a8540f02809018010020000680f0280901801240008002730680f0280901800056000068c703c0a024061200080001a03c09018010b0000560000680f02809018016ec0080001a03c0a294060044a00200003c0a0240600459001b980001a03c21024060042c0020000680f02809018300040080000006809018010b093001c000680f02809004240a00080001a03cde024060042c0020000689103c0a024060040080001a03cb002809018240020000680f0289a0182f004008
  | 8, 1, 12 => 0x1a0280929406004930020000680f02809268061200080001a03e7502809018010020000680f02809008010002e80001a03c0a93809018010020000680f0480a018011280080001a03c0a00c060040008e00006a7403c0a024060040080001a03cb002809018010020002601a03c0a024020040080001a03cde0288e018010020000680f02809008010b00080001a03c0a0246d0041b0020000680a02406004932740080001a03c0a024010a00004e0000680f02406004240b0008
  | 8, 1, 13 => 0x2730680f02809018010020000680f02809018480003580001a0282102406004050020000680f02851024060040080002a0680f02803024060060000000f0280901848164007000d70680f028060044a0020007701a03c0a024060040080001a31c0f02817018010020000680f0280901801002768000000680f0280901840001c000680f024060042c0001380001a03e4d024060042c0020000680f02809018016a4008000ab0680f02809018010420000680f0280901801458008
  | 8, 1, 14 => 0xab0680f04409018010020000a81a2900f02809018018000d70680a02406004930020000680f02809018f50040080001a03c0a05c9a018010020000680f02809008014380080001a03c0a024061b4480020000680f02c0a024060040080001a0480a02406004930020000001a28c0a024060140070001a03c0a024010a16d0020000001a31c21024060040070001a03c34028090180100200003c0a02406004051640080001a03cc40280900801002000068a403c0a01801000238
  | 8, 1, 15 => 0x1a03c0a024061cc010020000680f02809018010005380001a0282102406008010020000002a0680f028060044a70001a03e7802809018010020000680f02806004281280080001a03c0a02406004008c60000680f02817018010003580001a03c0a9dc09018010020000680f02809018018bc008000000680f310091b401001c00068a303c0a01801128008000ab0680f02809018000560000000f02817018011640070001a03c0a024061ac010020003741a03c0a02406120008
  | 8, 2, 0 => 0xdd0680f02817018010020000001a03c0a024d60040070001a28c0a02406004930020009e81a03c0a024060040080001a03c0a01801000230560000680f028090180e0040080002a0680f0280901a0f0060000680f02809018011d00080002a0680f02a41024060060000680f0282101801000238000000680a0180124c0008dc000680f028170186d0040080008d03c0a02406004590020000680f02406005c60b0008002790680f028090180100200003c0a0240600801164008
  | 8, 2, 1 => 0x2a0680f02821024060060000680f02809018018980080001a03c0a9f009018010020000680f5280a02406004008000000a81a028090180124dc000680f02a7b024060040080002a0680f3780a024060060000680f02806004240002380001a02809018010a0930020002601a03c0a024061200080001a03c0a018fb0044a0020008402a0680f028090180180000035c0f0280910401001c000680f02809018480b00080001a89c0f0280900801002000068c703c0a024010a0008
  | 8, 2, 2 => 0x980680f0288e024060020000001a03c0a018013ac0070001a03c0a0249a004280020000680f02a7d024060040080001a31c0f024060042c0020000680f02a5902406000158000000680f0280901820001c000680f0dc0a018011280080002a0680f0280901801056000000b90a81a03c0a0240670000f0280926806038010020000680f024061b4010003580001a03c0a02406120000ba0000001a03c0a024380040070001a03e3302809018010020002ac1a03c0a02406004008
  | 8, 2, 3 => 0x3c0a00c1701801001c002601a03c0a05c060040080001a028090180124cc00020000680a024063ec0124c008000003041a03c0a01801001c000680f02817018010b00080000003c0a024010a059001c0006a7e03c0a024060040080001a03cc4028090184800201a03c0a00c0901801000169000000680f0280901882001c0003c0a024060041b1640080000f8d00a02406004590020000680f028060040004c2380002a0680f02809018010920003e01a03c0a02406004008
  | 8, 2, 4 => 0x1aa000f02809018010020003741a03c0a024010a00080001a03cc40281701801002000068cf03c0a018011280080001a03c09018010b0000d60000680f02809008011200080001a03dc702809018010020000680f02a7f024060040080000003c09018010b059001c000680f028091b4010a00080001a0dc0a02406004930020000a81a03c0a024060041380001a03c09268060042c0020000680f02817018010002e80001a03c0a01c09018010020000680f0280900428000358
  | 8, 2, 5 => 0x1a89c0f02809018480020000680f7dc0a02406004008000dd0680f024060042c0020000001a03c0a0249c004007000c10a81a03c0a0240600600006a8303c0a024060040080001a03c0a23809008010020000001a03c0a024020001570002a0680f029cf024060060000a81a03c0a02406000158002820680f02809018010020000680f024061b4010b0008002810680f02809018010020000680f02809018015e40080001a03c0a018011280005a0000680f8180a02406004008
  | 8, 2, 6 => 0x1a03c0a02406004fa0020000680f02809004280002e8000000680b0280901801001c000680f310090186d004008000980680f028090042800200006a0003c0a024060040080001a03c0aa1809018010020000001a03c0a0240621c0070001a03c0a024010a02c0020000680a02406004930001680001aa140f02809018010020000680fa100a024060040080001a33c0a02406004930020000680f0280929c06004008000003740f00c0901801001c0003c0a024a501801164008
  | 8, 2, 7 => 0xd703c0a02406104010020000680f02809358060040080001a03cc402809004280020000680f024060042c0002e8000d703c0a02406004590020000680f02809018010028780001a03c09018010b0007160002601a03c09018010b00080001a7fc0f02809018010020002900f0600a024060040080001a03c0a024010a0bb0020000001a03c0a024020040070002a0680f02809018010020000680f02809018018500080001a31c0f028060040008e00003c120280901801164008
  | 8, 2, 8 => 0x2a0680f02809268060060000680f2c00a024020040080023b0a81a03c0a024060060000680f02806004000d42380028b0680f02809018010020000680f31009018010b00080001a03e8a02809018000560000000f0280600459000237000b80680f02809018010020000680f0280901801a240080001a03c0a024060e0010020000680f0280901a2e0040080001aa200f02809018000560000680f0289a01801000238000ab0680f028090e0010020000a81a31c0f02809018018
  | 8, 2, 9 => 0x1a89c0f028090042800200006a8803c0a024060040080001a028090180124c003fe0003741a03c0a018010002380001a03c0a02406a38010020000680f02817018011200080002a0680f02809018010d60000680f02a8d02406004008000000a80f0280901801165c000680fa300a024060040080000f02809018010a0590020000680f028061b4010002380001a03c0a23809018480020000680f0280901801001b980008d03c0a024060040004e00028c0f0280901801164008
  | 8, 2, 10 => 0x680f0280901848001c000680f2e80a024060040080001a03c0a01801128590020000680f0284c024060040080002a3741a03c0a024060060009481a028090180124c0080001a03c0a024f50080100200003c0a024063ec01164008000000680f0281701800055c000680f0280901801001f580001a03e8a02809018010020002601a03c0a024061500080002a0680f028090186d0060005b81a03c0a024060040080008d0680f028090180104e0000680f028060044a24c008
  | 8, 2, 11 => 0x680f0880a01801001c000680f0280901801a440080001a03c0a02406394010020000680f02809018014e80080001a03c0a01801000230ba0000680f02809270060040080001a03c0aa4009018010020002601a03c0a018010002380001aa3c0f02809018010020002341a03c0a024060001580001a03c0a018010b00008e000068a402809018010001680001a03c0a024060080005600003c3702809018011640080001a03c0a018410044a00200006a2703c09018010b0008
  | 8, 2, 12 => 0x1a03c0a02406008010020004781a028090180124c0080000003c340280901801001c002ac1a03c0a024020040080001a03cc4028060040008e0000a81a03c0a024060042e80001a03c0a02402004540020000a81a03c0a02406004e780001a03c0a02401120280020000680f2c00a024061200080001a02809018410049300200003c0a28009018011640080002a2601a03c0a024060060002601a03c0a024500040080002a0680f02809018010b20000680a0240600493164008
  | 8, 2, 13 => 0x1a03c0a238090042800200006a3003c0a024060040080001a03c09018011202c0020000001a03c0a024280001570001a03cb00288e024060020000680f02809018013c80080000f02809018011640005a0000001a03c14024060040070001a03c0aa5009018010020000680f0280901801a4c0080001a8b00f02809018010020000680f0249a01830004008000cf03c0a02406004590020000680a08409018010001680001a03c0a0240600400a4a0002341a03c0a02406004008
  | 8, 2, 14 => 0xf0480a024060040004e0007402a0680f028090180180000003c0a0240603801001c000680f0600a024060040080001a03c8e024060042c0020000001a03c090182c0001570001a03c0a02406004ee0020000680f02809a5c06004008000000680f0280907c01001c000680f02a96024060040080001a03cb002817018010020000680f02803018011280080001a03c0a02406006950020003042a0680f028060040080002a0680f3100a024060060000680f3100a02406034008
  | 8, 2, 15 => 0x680f024060042c001c000a81a89c0f028090180180001a03c0a024060069b0020000680f02809294060001580001a03c0a024060063f0020000680f0280901801a680080011703c0a02406004590020000001a03c0a024010a00070001a0280302406004930020000680f0281e024060040080000f0dc0a118090180100200006a9903c0a024060040080001a2900f028060044a0020000680f02a59024020040080001a03e9802809018010020000680f8d00a02406004008
  | 8, 3, 0 => 0x1a03c0a02406004580020000680f028060044a0001580001a03c0a024060049d0020000680f02809104010002e80001a03c1202809018000560000680f02821018011280080001a03c0a0269e018010020000001a028060044a24c0070001a03cb002809004280020000680f02a4102406418008000ab0680f02809018480020000689103c09018010b00080001a2900a02406004930020000680f02a9d024060001580001a03d3b028090180100200006a9c03c0a02406004008
  | 8, 3, 1 => 0x1a3780a02406004930020000680f02809018010029f80001a03cc402809104010020002ac1a03c0a05c060040080001a03c0a05c06004540020009480f02809018011640080001a03c0a018010904a0020000680f2c009018010b00080001a03c0a024a5018010020000680f02806004480002380001a2840f028090180100200035c1a03c0a024060001580002a0680f02809008010020000680a904090180124c0080001a8e80f02809018010020000680f024060042c240008
  | 8, 3, 2 => 0x1a28c0f028090180005600003c0a02406004595740080001aa800f02809018010020000680f02a59024061200080001a03c120280901801002000068a303c0a0246b0040080001a2900f028090180105a0000680f028060044a0001380001a03c0a02406006320020002bc1a03c0a024060040080002a0680f028090180112200003c0a02406004931640080001a028090180124c000560000001a03c0a0180008c1570001a0282102406004930020000680f02a9d02406004008
  | 8, 3, 3 => 0x1a03ea30280901801002000068a403c0a024610040080001a03d7702809018010020000680f0280901801002a280001a028090180124c0004e0000680f028090181f0040080001a44c0f02809018010020000680a024060063d24c0080000f0280901841004590020000a81a03c0a23809018018000000a81a03c0a02406055c0035c1a03c0a024060040080001a03c0a024060a0000560000680f0280900428002318002a10680f02809018010020000680a024060042424c008
  | 8, 3, 4 => 0x1a03cba02809008010020000680f0dc0a024060001580002a0680f02809018480020000002a0680f02809018017000000680f028090180d001c000001a03c0a024500040070001a03c0a02406004280020000001a03c0a024060e80070001a03c0a02406006a5002000068a303c0a02406004008000ab0680f02809004280020000680f02809004540a00080001a03c0a02406a90010020000680f2c00a024061500080001a03c0a024063ec000560002e41a03c0a02406004008
  | 8, 3, 5 => 0x1a03c0a018010001316e0000680f028090180104c1680001a03ea602809018010020000698303c0a024060040080001a03c0a11009018010020000680f2c00a018010002380001a0dc0a12409018010020000680f0280900801014008000ab0680f024060042c0020000680f02406004540b0008000d70680f028090184000200003c0a025e4018011640080001a03c0a024060051f0020000680f028a0018011640080000f02809018016e8590020000001a03c0a02402120007
  | 8, 3, 6 => 0x8d0680b02809018010020000680f0280901801002a980001a03c0aaa00901801002000068a403c1e024060040080002a0680f2c00a024060060000001a03c0a05c020040070002a0680f02817018010020000694403c0a024060040080001a03c0a02406a9c01002000068c703c0a018011280080001a03c0a02406122890020001c01a03c0a024060040080001a03c0a02406004c00020000680f02809018fb0040080000f0280302406004590020003741a03c0a37006004008
  | 8, 3, 7 => 0x3c0a0180112859001c000680f0dc0a15c060040080001a31c0a02406004930020000680f0289a01801128008000a403c0a02406004590020002341a03c0a02402004008002aa0680f02809018010020000001a03c0a024012f4007000002600f0280901854001c000680f0280901800058158000002340f028090180104dc00068cf03c0a024060001580001a03c0a964090042800200003c0a024060045978c0080001a03c37028090180100200006a2703c0a024e0004008
  | 8, 3, 8 => 0x28090180124c59001c0003cde02809018011640080001a03c0a024060040005a0000680f0280901801ab00080001a33c0f02809018010020000680f0280901801002ab80001a0280926806004930020000680f028061b401128008000d70680f028420180100200003c0a90409018011640080001a03c09018010b1790020000680f3500a02406004008001920680f02809018010020000680f028a0024060040080001a03c0a01801128000d60000680f96409018010b0008
  | 8, 3, 9 => 0xab0680f028060040008e0000001a03c0a024450040070001a03c0a018011500008e00003c0a02406004590001580001a03c3702809018010d60000a81a03c0a024010a00080001a028090180124c000d60000001a03c09018300040070001a03c0a0240600400aba0000680f028090080106c0080001a03c0a024060040037e0000001a2900a02406004167000000680f2c00901824001c0003c0a0840901801164008000dd0680f028060044a0020000680fab40a02406004008
  | 8, 3, 10 => 0x1aac00f02809018010020000680f028060044a0b00080001a03c0a024060040032a0000a8ab0680f028090180180008d0680f02889018010020000a81a03c0a02406004548000dd0680a02406004930020000001a03c0a05c06120007000000680f024020042c001c000680f0288e024060140080001a03c0a02406004006920000a81a03c09018010b00080001a03c0aabc090180100200003c0a02406004241640080001a028090186d004930020000680f0281102406004008
  | 8, 3, 11 => 0xb80680f024060042c0020000680facc0a024060040080001a03c0901a2e0042c00200003c0a02406104010001380008d0680f02809018480020002ac1a03c0a174060040080001a03c0aac809018010020000680f02809ac4060001580001a03c0a01801128000ba0000680f02809018021200080001a45c0f028090180100200003c0a02406004590001380001a03c0a02406140010020000680f0281701801014008000980680f028060044a002000068c410c0a02406004008
  | 8, 3, 12 => 0x8d0680f02817018010020000680f02817018020040080001a028090180124c000ba0005b81a03c0a024010a00080001a03c0a0240624c0005600003c0a0240669801164008000980680a02406004930020000680f3100a018011280080001a03c0a02406004e90020000680a024060042c24c008000000680f0280938001001c000680f02809294020040080000003c180280901801001c00000c10a81a03c0a018017002520680f02809018000560000680f10c0a02406004008
  | 8, 3, 13 => 0x1a03c0a024061229a00200035c1a03c0a024020040080008d0680f05009018010020000680f02809018410001580001a03c3702809018820020000680f5500a024060040080001a3100a02406004930020000680f02809018019600080001a03c0a0249a004000ba0000001a03c0a024480a00070001a03c0a02406004bd0020000680f02809018590001580001a03c1202809008010020000680f02809ac4060040080002a0680f02a59024060060000680f0280901801000ff8
  | 8, 3, 14 => 0x1a03c0a0246d004000ba00006ab503c0a024060040080002a0680f028060040008e0000001a03c0a024013dc0070001a03c0a024010a13a0020000680f028090180124c0080008d0680f0280907c010020000680f3100a0249a004008000000680f024061202c001c0003c0a00c09018010001380001a03c0a238090181b0020000680f0280901848a6c0080001a03c0aa400900428002000ad01a03c0a024060040080001a03c0a02401014280020000680a0249a0185c004008
  | 8, 3, 15 => 0x1a03cc4028091b4010020000002a0680f028090080170001a03c0a02402004280020000680f02809018410040080001a03c0a4440901801002000068a303c0a024020040080001a03c0a02406006b60020002ac1a0480a024060040080001a03c0a024060045900200031c0f0280901801164008000000680f0281700428001c000680f02809018015740080001a03c09018010142c002000068c702821024060040080001a03c0a05c060041b0020000001a03c0a00801000237
  | 8, 4, 0 => 0x8d0680f024060042c0020000680f0280901aba0040080001a03c09018020042c0020000680f0280302406000158002b90680f0280901801002000ae01a03c0a02406004008000000680f01c0901801001c0003c0a0249a018011640080001a89c0a02406004930020000680f02809294061200080011e0680f02809018010020000680f0280901ab7004008000000680f05c060042c001c000680f02809018450040080001a03cc602821024060020002341a03c0a024010a0008
  | 8, 4, 1 => 0x1a03c0a024023ec010020000680f0280901801000f480001a03c0a0257a0180100200003c0a0240600459000358
  | 9, 0, 0 => 0x3741a03c0a024060040080680f028090186d0040080680f02809018010003580000f02809018011640070680f0280926806004008068c703c0a024060040080680f02809018010001380680f02809018010900080680f02809018010001580680f02821024060040080001a028090180124c0070680f3780a024060040080680f02a41024060040080001a03c0a01801128007068a403c0a024060040080680f0280302406004008
  | 9, 0, 1 => 0x1a03c0a024061200070001a03c0a024020040070a81a03c0a024060040080680f02a59024060040082ac1a03c0a024060040080680f02809018011500080680f2c00a024060040080001a03c0a024060040070680f0288e024060040080001a03c0a024060001570680f028090180112000806a2703c0a024060040080680f3100a024060040080680f02809018010002e82601a03c0a024060040080680f02809018010b0008
  | 9, 0, 2 => 0x680f0dc0a024060040080680f02809018fb0040080002a0680f028090180170680f02809018010a0008068a303c0a024060040080001a03c0a0180100023735c1a03c0a024060040080680f0480a024060040080680f02809294060040080001a03c09018010b00070001a03c0a024010a00070680f028090180106c0082341a03c0a024060040080680f02809018020040080001a03c0a05c060040070680f0280901801014008
  | 9, 0, 3 => 0x680f02809018410040080680f02809018011640080680f028090180124c0089481a03c0a024060040080680f0280901801000168068cf03c0a02406004008
  | 10, 0, 0 => 0x1a03c0a02406004007
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x333603fc019687ff9c1c78e0c7871c8079fcecf3cc7000038600000cccb000196580000000000001fff8fc3fffc00fc0000000003fc01ff80001c0000e0c000000079c000f3cc700ec386ccdb5cccb65b5965fffffffffffffe00000000000
  | 0, 1 => 0xff0007ffc00003fffe0007ffffffff000000000079fcec0000000e0000ccdb1ccc365b1965800003fffffffffffffffffffff0007ffc00003fffe000000001f800007ffe07f803ff0fff000001fe0ff03ef0fc7e1ff8100000000000001fff8ff7c000
  | 0, 2 => 0x3c3f1f878001fe000fff80000000000000000700ec386ccdb500000000000007e00001fff81fe00ffc0000fffff80000000000000000001fe000000000007fffc000000003f0000000000ff007fe1ffe7fffffffe0000000000000000
  | 0, 3 => 0xe0e3c7063c38e403cfe76000001f800007ffe07f800000fff000001fe0ff03ef0fc0001f817e71f80000000199f7fbf8000000380003030c4030d8646187fffff000000007fffffff00007f80e3e7f0e06000c79c7e787ffffc00000001ffff0000000
  | 0, 4 => 0x1f1c3f063c38e7fc30189f9e600000ff07fedf7ffe3fdffff87000038600000ffcb0001fff80000000199b019800cb432c8000007f83fc0f80000000000000000ff07f81f7ffe3f0ffff80000000000000ff000001ffe0e000070d99b019996cb432cb
  | 0, 5 => 0x7f83fc0f803c1e067805c1c78e0c7871c8000000000007000038600000cccb65a1965ff81ffffe0007e01ff003c00300e380003c38c4030de7479e600000000000007ffffffffffc00001ffffffff00007ffffff8f8e1c7ce1e38dfe180c4c30c
  | 0, 6 => 0xfffffffffffffffc01ff87ff9c0000e0c000000079c000f3cc03f00000fffc000000000000007e0000000001fff8fffc000000007f83fc0f80000000000000070000666d88061b0c8c30c03f01fff0003fff007fe0001807e00001fff800000f383cf0
  | 0, 7 => 0xff0007ffc000000001fff8001c6009e3ce66c5661a72d5cb207f8f03e7f0e39ff0c79d818600000000000001e1f800000001c0000e1b3360330019686590380761c3666dae665b2da000003f0000000000ff007fe00007071e38300000001e7f3b3cf3
  | 0, 8 => 0x333603330d9686597fffff000000007f803ff00003838f1c18f0e39000079c1e78000003fc1ffb7df9f8ff7ffcae0000706000003ffce0007ffe00000e007801c787e3f0ff00b838f00000000000f3f9d80000e01d8001818639996cb6b0c3
  | 0, 9 => 0x7fffffffffffffff80003ffff1f3fffffff863fff0c33fc001fff00000ff000000000000000001ffb01f800ff43fc8ff03ffffc000fffc01ff87ff9fffff00f807e08781c0f003f7fc001fff00000ff000001ffe71fe278f26649466693494d34
  | 0, 10 => 0x7f83fc0fbc001f807e00380001c3666c000000000000000000380cc034f0fc7e1f9010e01d8000000019996cb68000fffc07ffffff000000000000038076e3c999256665b2da34d0700ec00000000fcff7fbe0007071e00018186201e7f3b30c3
  | 0, 11 => 0xe01c3f0603c71803ce189f9e7c1f80e0c7ffe00079c000f3cc00001fe000000f0fc7e1ff817f8003ffe0000001e70003cf3000000000000000000000000001ffffff8000000003ffffffc00001ffffffff00000001ffffffffffffffffe01fffffc003
  | 0, 12 => 0x1c03b0e180000000000000000380761c3666da999a4d2534d383ff1c18ffff9000000000007f8003ffe0000001e7000000000000000000003fc019687ff800000ff000000000000000003838f1c18f0e3900f38001e79800000001fe001fe00fc03ffc
  | 0, 13 => 0x30c00079e7c1c78e0c7871cff8603130c3003800000f0e00000079c1e787000038300000001e70000000e00387063030c403cf86479e7ffffffff9993f807fcd2f000c700ec386ccdb5000000000007f8000001fffffffff0000000
  | 0, 14 => 0x1f1c38f9c3c71803cfe7679e6063f1030e1e3999e3b1c9c71c03ffe000fffff00007ffffff807ffffffffffe0000fffffffe0e007063c380003cfe7079e6000000007fffffffffffffffc03f00000fffc000ff801e001807ffc001ffffffffffffffff
  | 0, 15 => 0xfffff80000000000000007ffe380001c3666c07fe5b2d0ffff807f1c180f1f9fff38638187fffffc0000000001e70000000fffc07ffffff0003ffff80007fffff000000007f8000000003838f03e70f1c600f3f9d81860e000070d99b01999600032cb
  | 1, 0 => 0x1c03b0e1b336d7332c0006597fe07f0007ffe0007fc00ffff0000fe0000003fff00001fffe71ffff8f2664fe666934bcd341c03b0e1800003332d96d6596380761c3666dae60032d0cb23ffffe000fffc00000000000071ffff8f3ffffe0069fffc000
  | 1, 1 => 0xfffff8000000000001e70000038076ff37fedffe7fbfdfff2fffffffffffffffffffffe000000003fc1fe07dfff8ffffffe1cfc48e18cc92b332c692e59601fff0007ffffffffc000fffc00001fe0ff03ef0fc7e1e0000001c0001818620186c323cf3
  | 1, 2 => 0xe0e3c7063c38e403ce0000001fffff00f807e0860180d00327838f1c18c0c3100f3f9d9e79807000001e1c000186f383cf300fff8003ffffc0001fff8001c1c78e0c7871c8079fce0f3cffc0fffff0003fffff801ffffff8003ffe0000001ff0000003
  | 1, 3 => 0xfffff800000003fffffff800001c70e007871c8079bcecf3cc03f00000fffc000007fe0000707fff831ffffe01e7ffffcf31f1c38f9c3c71bfffe18f861ffffffffffffff8079fcecf3cfffffe01f00fc1000381e0000fffffc70d99b6bffffffff2cb
  | 1, 4 => 0x1ce3b0e1bf3ed7332df7d7df63ffff1f3fffff80063fff0003f38fdf9efcfbdccfbfdfdf7dffffffffffffffffff0003fffff03b7fff336d7ffff96d7fffc1ff8e0c7fffc8079fffcf3cfff801ffff0e00fffff9c1fff800003ffffffffe1f8fc3ffff
  | 1, 5 => 0xff0007ffc00003ffffffffffe01f80000000007f800000fff3838f1c18f0e3900f3f9d9ffff071e3831e1c7200000003cf0ffffffffc00003ffffffffffe00076000666da8061b2dac30c700ec386ffff5cccb65b5fff8f8e1c7ce00001fe180c4c30c
  | 1, 6 => 0x1f1c38f9c3c71bfc30189fffe380761c3666da8061b0c8c30ffffffffffffff000000000000e01d870d99b6b9996cb6befb000007fffffffc00000007ffe00000ff07f81f6064320ac80bfffffffffffff00f3f9d80000e7fd870dfffebff96ffebfff
  | 1, 7 => 0xff03ffffc000fc03fffff8007fffff00f807e08781c0f000007c0003e700000ff0c00001860f8fdc7cf9fbefff9ecf6f3cf1c0030e183061330201090411c1f80e0c7ffe07ff9fff0fffc700ec386ccdb5fffffffffffffffffffe0007ffffffffc003
  | 1, 8 => 0xfffc07ffffff03ffffff87ffe380761c3666daffe5b2dafffffffffffffffffffff8000000707fe3831ffff3ffe7fff3ffffce3f000000003f3fffff8001c1c78e0c7871c8079f0c8f3cc00001fe0ff03efffffffffff8071e0001e1c720000f3b0000
  | 1, 9 => 0xffe3c7fffc38e7ffffe767ffe3e3871f3878e37f863fff0c307c0ec3e7ccdb5ffcf65b59e7ffffffffffe07c00000000000e003c7060000e403ce00679e7fe000fffff81f00000000000000000000ccd80fcfc7fbf9647ffffc03e01f8200000000000
  | 1, 10 => 0xffffff063c38e7ffffffff9e7c1ff8e0c7fffc8079fcecf3cc000e0000c0c3100f3f9d9e798e7e0070dfff81ff96ffc3fff1c0000e1800003fc000007ff801f800007ffe07f803ce0fff000001fe0ff03efffffe1fffffffffc00000001ffffffc0000
  | 1, 11 => 0xe3fc4f1e4cc9280000000000001f80ff07ffff7ffe3ffffffbffffe000fffc0ffffffffffe000000001fe001e1f8fc3ff001c03b0e1b336d730201090410380761c3666daffffffffcb2c00001ffffffff00000001e79ff81fffffffffe00070003fff
  | 1, 12 => 0x3332d96d6597fe000fff800007ffe0000fffbfffffffffffff000079c1e787071e38f3e7cf601e7f3b3df71ffc38f9ffff1bfc301898619fffffffffffffff800000fff07c0003e70f006ff0c0606186700003831e007001e7f033cf3
  | 1, 13 => 0x3fff1f87800006381030818211982010104100000000000000fffffffe0007071e3831e1c7201e0f3b3cf2fffff8000000003c0e0780001fe07fffffffff807fc00f000ffc7fffff0f1ffffff863e187fffffc03e01f821e0700000fd
  | 1, 14 => 0x1ffff8f9fffffffc31fff8619c1c78e0c7871c8079fcecf00bfffffffffffff00f38001e79f000038300000000000000000e0e3c7063c38e40001e7000000000000000000007fc00f000f83801c18f0e3800f3f9d9e79f071e3831ffff201e7f3b3fff
  | 1, 15 => 0xfff8003ffffc00000000000380761c3666da80618000c30f8ff13c793324a33001a4069a0000000000000001e0f030000ffffffffffffff332d96d659601f890001992500000d25000000001fe0ff03efcff7fbffe5fffffc00181863ffffffff0c3
  | 2, 0 => 0xfffff807c000003c0e07801fa380761c3666dae064320ac80800000000ffd80ff007fa1ffe7071e3831e1c7201e7ffffcf300ffb0003fffd40001ffd0001c0070e0c000000079f0c8f3cc700ec386ccdb5000065b40000e01d870dffb6bff96ff6bfff
  | 2, 1 => 0xfc03b7e7b336d733ef96d7df6000000000000000618000c30f838fdc18fcfbd00f3fdfde79ff800070c00001ffff0003fff000007fffffffc00000007ffe01f800007ffffff803ff0fff00000000000000fffffffffffff81d800000001ffffff7c000
  | 2, 2 => 0xff0007fffffffffffe0007ffe00000fff8000000000000ffff838f1c18f003800f3f9d9e79800003fc1fe07dfe000003ffcfffc0000000003ffffff80000380761c3666dae67ff2dfcb2c03800000f0e00ff0079c1ffe707fe3831e1c7201e7f3b3cf3
  | 2, 3 => 0xff03fffffffffc03fe007fffffffff0007ffffffffffff000003ffe0000000000007ffe0000000000000000066693494d34fffff8e1bfffd400000000001fe000fff800007fffc000cb2f83fffc18f0ff900f3f9f9e79ff8003fff99b01ffffcb43fff
  | 2, 4 => 0xfc00003fc003fc01ff87ff9c7ff9e3cf9f3d8079fcecf3cf800000000000000f38001861800e1c0001e38c00000c4c000e0ffff063ffffc03cfe7679e7fff80000000007fffffff0000700ec386ccdb5ffcb7ff5fffff8003ffe00001e1ff0003ff3
  | 2, 5 => 0xfff8003ffffffc31fff8619f8000fcf000007ffdc000ffff838f1c18f0e3900f3f9d9861f07fff831e1c7201e7ffffcf31f1c38f9c3c71bfffffffffffc7f89e3c99925001a4d250003838f1c18f0e3900c379d1e79ff8003ffe00001ffff0003f02
  | 2, 6 => 0x1c03b0e1b336d7ffff96d7ffe380761f3e7efbe665b2dacf3c0000000000000f0007e000007f8003ffe00001ffff0003cf3ffffffffc00003fffffff8001c0000ffc000007fffc000fffc7c7003e70f1c0ff0c06201860e01d870d99b6b99f7fbfbefb
  | 2, 7 => 0xfc00003fff033001f787df1fe009fff800057fffc005fffc0000000000000ff0c06261867001c38318186201e70003cf31ffc38f9ffff1bfc31ff9fff800380000078e07f8003100c3000001ff8ffe3ff0fc7e1fff9fffffc03e00003fffffffc001
  | 2, 8 => 0x7f83fc0fbffffffffe05c1c78e0c787000079fcecf3cf8ff13c793324a003098486187f8e1fffe1e38dffff0c4fffffffff800000003ffcfffe0001fffff00f801208181c02000d78ff13c793324afffffffffff8f8e1c7cfffffffe180c4c30c
  | 2, 9 => 0x1c03b0e1b336d4032c0050007c1c00e0c000000079fce0f3cffc001fff00000ffff8001ffe007e24001fff95fe00ffd7ffce0e3c7063c38e403ffe77f9e601fff0007ffffff803ffffff380001c18f0e3900f38001e79800003fcffe3fde1f8fc3ff0e
  | 2, 10 => 0x1c03b0e1b336d7332dfffe597c1c7fe0c7871f8079fceff3cc73fec00000000ffff7ffe0000e7fd800000001ff96ffe8000e000070600000003cfe7679e601f800007ffe07f8032d0fff0000000000000000000001fff800003fc1ffffc00000003ffe
  | 2, 11 => 0xff03ffffc000fc03fe007fffe00000fffffffff87e3f0ffc0800000000fffc000000001ffe7ff1e3fffe1c7201e7f3b3cf31c03f8e1b336ff332d96fe597fffff00f807e0878000f003f3fc0edfff0003500ff8014001807ffc001ffffe0000ffc0000
  | 2, 12 => 0x7fffffffc000000000003e3871f3878e37f8600000c3000001fe0ff03ef0fc7e1fff97071e3831e1c73ffe7f3b3ffffffff800000003ffff96d0001fffff000000007ffffffffff000000000000000000000000071fe278f20000066693494d34
  | 2, 13 => 0xe000003f3e03fc01f787ff9fffff1f3878e37fffffff0c307c70e00000000ff0c06260000f8e1c7ce1e38dfe000c4030c00fc00003fff03c001ff07fe000000fffff81ff87e3f0ffc0c7c00c3e70c184ff0c0424186000003fc1fe07dfff8fc3ff02
  | 2, 14 => 0x3fffe0007ffffff80fff800007ffffff0ffff838f1c180000000f38001e79f071e3831e1c7201e7f3b3cf0000007f83fc0fbc3ffff7ffe601f800007ffe07f863ff3fff3fffffffffffffff007fe00000e7fdbfcdffffe00000000000
  | 2, 15 => 0x7f83fc0fbc0301818601ffc78ffff871c8000000000007070c3860f1c4ff0806241860f801c7ce0000dfe180c4c30ce00387063c30e403cfe6679e7ffc7fffff871f807ffceff3cf800f1c180003900f380180018e01d870c0006b9996cb68003
  | 3, 0 => 0x1c03b0e1b336d7332d96d659601f800007ffe000003ce00003fc0fffff0003fffffffffffffffffc03001c021e0703c00f1ffffffffc00003fffe0007fffc0000e0c606000079f0c0f3cfffffffffccdb500000000000007e00001fff81fe000000000
  | 3, 1 => 0xfffff800003f003c0e07801f800000fffff81f787e3f0ffffffc001fff00000f0fc0001f81000003fc1fe07dfff8fc7ff0eff000000000003fffe0007ff9fe000fff800007fffc00ffffff38fc386ccdb5ccfbfdfd965800003fc1fe07de1fffc3ff03
  | 3, 2 => 0xff0007ffc00003fffe0007ffffe000fff800007fffc313fffc00001fe0ffdbe000000000007071e00018186201e7f3b0000ffe3c7fffc38e7fffe0007ffffffffe0c000007ffffffff3cf83801c18f0e0000f38001e79ff8003ffe00001ff960003fff
  | 3, 3 => 0x1c0007f9800003fffc0007fffc1c78e0c0001c8079fcec000c00001fe0ffdbecc0065a1964007fc0001fffe3ff86ffe3fff000007f83fc0fbcff3f97fe6dfe000fff80000667dc000fbec00001fe0ffffff0fc7e1ff8170000383000001fe000003ffc
  | 3, 4 => 0x7fffffffc00000007ff838076ffffffffe665b2dafffc00000386ccdb500000001965ffffff831e1c7200000000000000007f83fc0f803c00007805c0000000000000079c00000007ff1e3e73f3ceff0c1e6e1867071e00000000001e7f3b30c3
  | 3, 5 => 0x1f1c3fffcfcf3bfc301899e7800000ffffffffffffffffffffffffe01f00fc1000381c0078fffffc00000001fffffc3c000e0e387063c38c403cfe7479e7fe38ffff878e77f9e43170c307c00e3e700006000c0006000007e00001fff81fe00ffc3cf0
  | 3, 6 => 0xe0e3c7003c30e403cfe767987c1c78e0c000000079fcec000383ff000000000fffffffe000000003fc1ffffde1f8fc3fffefffc07ffffff03fc01ff87ff9fffff003006c08781c0f00327fc00ffff00006ffff8007ffff001e38300007201e7f3b3cf3
  | 3, 7 => 0xe0fc47060cc920ccc26921a69c7f89e3c99925181a0d05340383ff3c18f3e7b00f3fbdbe7980000000199b01fe000003ffc0003f8000000fc00000078001fffffffffffff80000000fffc00001ffffffff00000000000000003fc00007de1f8fc3c002
  | 3, 8 => 0xe0ffc7063fffe7fc01ff87ff9fffffffffffff807fc00f000ffc0fffff0003f000000000000000038f26649400000000d34e0e007063c38000001e7079e1fffff00000000667dfefe000000001fe0ff03ef0fc7e1ff81007e00001fff8000000003cf0
  | 3, 9 => 0x3fc01ff87ff801f800007ffe07f803ffffff3ffffe00000000fffffffe001807e00001fff81fe00fc03ffcfffc07fffffff80000000000039fff1c37ffffe665bfffcb2c000ec000ccdb5000065b40007071e0001e1c6201e7f3b3cf3
  | 3, 10 => 0xff0007ffc00000000000079e1fffff000000007fe5bffa0000700ec386ccdb5ff000001ffe000003fc1fe07c00000003f021cffb0e1bfffd400000000001fffff000000007ffffcec000000001fe6ffdbff0fc7e1ffe5807e00001fff81fffffffffff
  | 3, 11 => 0xfffff800000003c3ffff78000380761c3666daffe7b3dbcf3c00001ffffffffff0c0627ffffffffc001fff81fffffffc000fffff800000003fffffff8001c1c78e0c7871c8079fc0cf3cc038e0000f0e31000079c1e78007e00001fff81fe00ffc3fff
  | 3, 12 => 0xe0e3c7063c38e403cfe7679e7c0000e0c0000000000000f3c00000000000000fcfc7fbe0007071e3fffffffe01e7f3b3fff000007063c38e4000000079e601ff80007fffc80003ffc0003ffffe00000000fffc7ffe0000e01d870dfffff9996cb6b2cb
  | 3, 13 => 0x1f03b8f9f336df333d96de597fe000fff800007ff9c000fffc03f00000ccd80ff007fe1ffe7fffff831ffff200000000000000007f83fc0fbc3f1f87ffffc7f89e3c99925199a4d250000038e0000c0c3100c379d186180000070198069e1f8fc3c000
  | 3, 14 => 0x7f8000003fff00007ffdfffffffffffe000000000000003f01fe0ffffe0000000000071fe278306041066693494c301c03b0e1b336d7ff2d96d6597fe07ffff8001f807fc000000f838f1c18fffff00f3f9d9e79ff800383000001ffff0003fff
  | 3, 15 => 0xfffc07ffffff03fffe0007ffffe07ffff8001f8079c00c000c7c70e3860c184ff0c06261047fffff831e1c7201e7f3b3cf3e0ffc7fe3ffffc00000000000000000000000000000000f3c000001fe0ff03e00fc001e00171f1e78f3e1c7601eff3b7cf3
  | 4, 0 => 0x1f1c38f9c3c71bfc301898001fffff0007ffe07f803ff0fff003f00000fffc0ff007fe1ffe7f81ffffe0000001ff003c003e00380003030c403cf864618601f800007ffe07f803ff0cb207fffe3e70ffc7ff0c07e61867f81dbffe00001ffffcb6bfff
  | 4, 1 => 0x3cfe7679e7fffff0000000000000000000003800000fcf80cc007de1f7c0e01d870d99b6b9996cb6bfff1c03b000000003332d96d61860000000000000787e3f0ffc0800001fe0ff03ef0fc7ffff817f81dbfffffb7e00000000000
  | 4, 2 => 0x1fff8000380761c3666dae7e5f2facbfffc0ec00000000ffffe5b4000000003ffe0007e0000000000300fff8003ffffc03fffff8006000001f3878e3000000000c3003f00000f0e00ff007fe1ffe7071e3831e1c73fffffffffff
  | 4, 3 => 0x7f83fc0fbc3fdf87ff8601fff0007ffff80003fff0003fc0fffff0003f00ff801e0007071e3831e1c7201e7f3b3cf3000007f83fc0f80001f8780003e3ff1f3878ffff86031f0c33fc0edfffccdb5000000000007fffff831e1c73fffffffc000
  | 4, 4 => 0xff0007ffffc0fbfffff87ffffc6009e3c80005001a4005000003f00000fffc0ff007fe1f800e01d870d99b6a000000032cbff03f80000000003fe007800001fff0007ffff80003cec0003ffffe00000000fffffffe1867ffffffffe1c7200000000000
  | 4, 5 => 0x1f1c3ffffffffffc30189fffffe07ffffe66dfe67ff2dfcb2c700ec3860003500cb0014001fff1e3ffe00001fffff3b3fff000007fffffffc03fe007fffe00000000000007ffffffffffc00001ff9ff27ef0fc7e1ff9b00000000000001ff860003fff
  | 4, 6 => 0xf803c01bc3f1f878601c7f80e3c99920199a4d2034d000000000ff03ef0fc7e1e000007e03fffffffffe00ffc3fffe0ffc000000003ffcfffe0001fffffffffffffff8603130c307c70e3e70f1c6000000000007f81c3fff81863ffffc323fff
  | 4, 7 => 0xff0007ffc00003332c0006597fe07ffff8001fffffc31f0c3ffffffffffffff00007ffe00000000380000001e1f8fc3fc02fffff800000003ffffffffffe00000000000007fffffff000000000000fffff0000000000071fe278f26649466690000d34
  | 4, 8 => 0xe000000000000001e700001ffffffcf7e7defffffffffbeff38f1f9ef0e39ccfbf9d9f7df07fe3ff1ffffffffffffffffe0e3c0003c380003cfe7679e1c1c78e0c7e7dce679fefcfbefffffffffffffff0fc7e1ff817ffffc70d99b6a00000000000
  | 4, 9 => 0xe0ffc0003fff03ffcfffe7ff801fffff07fffff87e3ffffc0bfc0fffffff03ff0fffe1ff81f071e3801e007001e7f3b3c0200000007c03f04000000001fa38076ff07f81f7e7fbfdffc0bffff1fffffff9fffffff9ffff071e3ff1ffc7fe1f8fc3ff02
  | 4, 10 => 0xffffb7ffffffd7ffffffd7fffffffffffffffffffff2dafffffffffffffffffccfbfdfdf7dfff1e3831e1c73fffff3b3cf3e00007fe000003c3fe0007fe7fffffff07f81f7ffffffffc0bfc0fe01f00001000380000008001c3fc1ff87fe1feff3ffc3
  | 4, 11 => 0xfcfff7e7bffff7ffeffff7ffe01f800007ffe0660032d0cb2003f01fe0ff03efffc7ffff81007ffc00001f82000003c0000000000000000003c0e07801fbc0000ffc7f81f787fff0fffcf838f1ff8ffe3ff0ffffdfff9f070238306041000613090c30
  | 4, 12 => 0xfffff800333603fffffffe591f9c7efcf7e7dee665b2dacb2fffffffffffffffcff7fbffe5fffffffc1fe07de1f8fc3ff02fc0007e780000333ee0007df7fffffe0c7fffcffffffffffffffffffe0ffffefffffffffff007003801e1c7001e0f3b3cf2
  | 4, 13 => 0x1f1c3801c007003c000080019fe0761c3666dafffff2dacb2ffc001c1800000ffff8001e79fffffffffffffffffffffff02ffffffffffffffffffffffff9c7f8900c801200180402000d00000000000000ff0000000007e71fbffdfff7ff9ffffffffb
  | 4, 14 => 0xfc0000333603fc01ff86591f9c7efcf7e7de80000000000073fec386ccdb5ffcb7ff5965fff1e3fffffc7fffffffbfffffffff8e1b336d7fffffff8001fffff00000000787e3f0f0003fffffffff0e39ffffffffffffffffffff99b6bfffffffffff
  | 4, 15 => 0x1c0007f9bfc0fbf3fdf87ff97ffc78000000007ffffcec0003ffffffffffffff0ffffdfff98e0003fcc00001f9fe0003fcb00e007f83ff8fbc3f1ff7ffe5fffff1c37fffaffffffffffffffffffe6ffdbffffffffffe5ffffffffffffffff96ffebfff
  | 5, 0 => 0x1c03b7f9bff6fc00000000001c1c7800000000787fffef0003fc00000000000fffffe1e0007f800070c00001ffff00032cbff03b7fffff6fffffffeffffffffff000787007ffffffff3c3fffffffffffffffffffff965fffffffffffffffffff3b3fff
  | 5, 1 => 0xfffc07fffffffbfffffffffffc1c78e0c7871c80783c0cf00803f00000f0e00ff007fe1e787fffffffffffffffe7fff3fffffffffffffff03ffffffffffe39ff61c37fffaff803ff0fff003f000003324033001a4069a7f81dbfff99b6bffff0003fff
  | 5, 2 => 0xfce3f7063c38e733eff7f79e601f80ff07ffff787e3f0ffc0bfffffffffffffcc0065a1964007e00001fe001fe00ffc3f00fffffffffffffc030d8646187fe00000000000000000000003fffffffffffffcccb65b40000f8e1ffcffe3fdfff8fc7ff0e
  | 5, 3 => 0xe000003c38000000000000001f800007ffe078003f00fc00700edfe6ffdbff0fc7e1ff817ffffffffffffffffffc3ffffe3fc4800000000ccd26928001c6000e3c80000199a400034d3fff00000fffc0ffffffe1ffe0e7fd8001fff81ff96ffebffc
  | 5, 4 => 0x1cffb0e1bfffd7332d96d6597fe000ff0000007fffc000fc0b838f1c18f0e3900c36191861fffffc70d99b6b9996cb6b2cbfffffffffffffffff1ffffffdfffffff07f81f000000000003fffffffffffffffffffffffffff1fbffff9f7bfffffbfbfff
  | 5, 5 => 0xe000003ff803c001ff07fe001f800000000000000000000383ff1c18f0e39fff3fff9e79fffffc000000019996cb68000e0e3c00000000000000000001fffffffc7ff1fffffffffffcf838f1ff8ffe3f000000000007071e3fc1fe07de1ffffbff02
  | 5, 6 => 0x387003c30e403cde667987fffffffffffffe6658000cb2ffffffffffffffffffffe1fffffffffffffe07dfffffffffff1cffb7f9bffffffffdffffffffe000fffff81f787e3f0ffc0bf38fdf9efcfbd00f3f9d9e79ff8003fc1fe07dfffffc3ff02
  | 5, 7 => 0x1fe076fffe66dae665b2dacb2ffffffffffffffffffffffe79fffffc70c00001ffffffff2cb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92b5224d777f03fd47b787ff9c9c78e4d7871caaf9fcecf3ccf008078e44491cccb2081965edec6f6ebfedddfffbfdbfffc92fd20002aa403fd47ff828a1c9040e4d28308aaf9d460f3ccf09ec78eccdb5cccb65b5965ffffffffffffff555cae7ebaf
  | 0, 1 => 0xff9207ffd55b47fffea307ffffffff920554977fffffff5140d09e858eccdb1ccc365b1965800001b7eaada2aaa35183fffff9207ffd55b47fffea307fff25fa449afffe07fa8fff0fff125237fe0ff03ef0fc7e1ff816dfefe4815525dfffbfffd450
  | 0, 2 => 0x4948dc902a80bbc3f1f87a801ff240fffaab68d5570000aebcf09ec78eccdb5888a4535145c97e9126bfff81fea3ffc3ffcfffffc902aa4baaab95cf8001ff240920000007fffd46051424bf48935fffc0ff51ffe1ffe7fffffffffffff555cae7ebaf
  | 0, 3 => 0xe4e3c726bc38e557cfe7679e725fa449afffe07fa8fff0fff125237fe0ff03ef0fc7e1ff817e73fa40151259bbf7fbf945024238122b030c5130d8646187fffff920554977fffffff514227846a50f0e06555df9c7e787ffffe4815525dfffffffd450
  | 0, 4 => 0x1b1c3bb6969c5ea830189d147b7fbfffafffff7ffefffffffafa480fbf556d1ffdba8c1fff88129020999b019882cb432c84948dff83fc0fa82b1587d605b7b1bffaffb7f7ffeff6ffffa4a400935556c0ff51a8c1ffe1e1390f1d99b239996cb432cb
  | 0, 5 => 0x4948dff83fc0fbc3f1f87fe05c9c78e4d7871c8051288ca28cf09c878eccd91cccb65a1965b6816ed940007e015c003c003a4e38326bc38c5574fe7479e600000000000002aa8d460514000000dbf556d1000000015d78d8e1c6ca1e38d54180c4c30c
  | 0, 6 => 0xfffffffffffffffffffffffffed240edfaab68fff9d460fffe4bf48935fffc0aa0057215d66dfefe4815525dfffbfffd450dbd8dffd7fdbfaaab1587d75c684f42c7666d8e661b2d8cb2e4bf4848aaa911ff51ffe0a29c97e9126bfff81fea3ffc3ffc
  | 0, 7 => 0xff9207ffd55b46aab8000575ea24ad8a2666c56632b2d5cb206dc70365a58e8aa0c511818624a46e4815405de1f8fc3d4003c2721e3b33647332d9686596784f63c7666dae665b2dacb2e4bf48935fffc0ff51ffe1ffe7271e3935e1c72abe7f3b3cf3
  | 0, 8 => 0x34272163b33647330d9686597fffff920554977fffffff5143938f1c9af0e3955f3f9d9e79acb6fffc9ffb7df9faff7ffcaf692076fd55b47ffcea307ffe9291bf607d01f787e3f0ff00b938f1000a082855f3f9d8a281e13d8d1591a6b9996cb6b0c3
  | 0, 9 => 0x36fd55b455546a307ffe12dbf1205549700062b9f0003fe481fff556d1ffffa8c1fff883691249ffb01f8a2ff43fc86d02ddb28000fd57fea37a8a76d6e400f807e08781c0f003f7fe481fff556d1ffffa8c1fffe1ec270e26649466693494d34
  | 0, 10 => 0x4948dff83fc0fbc3f1f87fe04784e43c7666c8c44522908a2d252377c0ee03ef0fc7e1fb011e13d8401112499996cb69040ffff27ffffff46aab95c8575e784f6518ccdb26665b2da6591f5bff240aa92efcff7fbea207271e2915c1872abe7f3b34d3
  | 0, 11 => 0xe48e3f26969c5d57cebb9f9e7edfe4edffffe8fff9fff0fffd25237fe0ff03ef0fc7e1ff817fc903ffeaada3ffff5183fff4948dc902a80ba82b1587800000dbf6dffffff80002b9faebc00000dbf556d1000000015d7b6b7fed955527e015cae7c003
  | 0, 12 => 0x3c27b1e3b336d6222914d4516784f63c7666dacccd66ba9a6fdbff9dbfffff9aaa257395d7ffc903ffeaada3ffff5183fff92b5224d777f03fd47b787ff89291bff07f81f50562b0fac0b938f1c9af0e3955f3f9d9e79c96c0126bfed81fea3fd83ffc
  | 0, 13 => 0xa4820326941845574ea3079e7c9c78e4d7871c8051288ca28e03840810f0e005551f9c1e78724103934a0c22abe75183cf3e4a38726b438c557cfa7479e6da95bb651101f8057090f000efadecfbfddff5aa8a45355d7ffc90248000001ffff5181450
  | 0, 14 => 0x1b1c38d943c71bfd76bb9aeb84e771275e1e39b363b1c9c71c01b7e000aa92e0000573e0000036fdb7fffffe0000ae7ebafe4e30726bc384557cfe7079e600000000000002aa8d46051424bf48935fffc0aa0057215d60036fc0015525caaa3fffd450
  | 0, 15 => 0xfffffc902aa4baaab95cf80017d6e47dfeefe8ffedf6f0fffdd87b95af0f1f9aaa20638187fffffe4815525dfffffffd4506d6f25b2aaa44402b95c80007fffff920554977fffffff5143938f1125a58e855f3f9d8bae1e1390f1d99b239996cb432cb
  | 1, 0 => 0x3c27b1e3b336d7332d96d6596da05bdbaaab770057000faeb24a436935556eeff51a8dfffe61ec6f0e2664dc666934bcd343c27b1e3b336d7332d96d6596784f63c7666dae665b2dacb2ffffffb75fffeeaaae573f5d620b6fe0815525c0048ae7c000
  | 1, 1 => 0xfffffc902aa4bbfffffffa8a0fadffff77fedffe7fbfdfff2fffffffffffffffffffffffffa4a46ffc1fe07debfbfdbff523c4a49e399926f332cca2e59600dbf000554972aa8ffff514125237fe0ff03ef0fc7e1ff815251c1935a1c62aba7d3a3cf3
  | 1, 2 => 0xe4e3c726bc38e557cfe7679e76d6e400f807e0870180d003b7938f1c9af0e3955f3f9d9e79d27181935e1c22aba7f383cf3006df8002aa4b800015cf8001c9c78e4d7871caaf9fcecf3cffe4b7fff556ffffffa8dffffb68102d9400022015c0000003
  | 1, 3 => 0xfffffc902aa4bbfffffffa8a1c9c78e4d7871caaf9fcecf3cc01b48000aa900000057200007277ff935f5e7eabe7ffffcf31b1c38d943c71aa8301898619ffffffffffffffffffffffffc909c800a0090100020120000fffffef9dddb7fffffffff6db
  | 1, 4 => 0xbce7b3e7bf3ed7776ff7d7df612dbf1205549700062b9f0003f39fdf9efcfbdddfbfdfdf7dfffffffffffffffffffffffffffb7b7fff77fd7ffffb7d7fffc9dfce4d7d79caaf9fffcf3cfffcc1ffff5ed1fffff9c1fffa4a46fffffedffe1f8fc3ffaf
  | 1, 5 => 0xff9207ffd55b47fffea307fff25fa449afffe07fa8fff0fff3938f1c9af0e3955f3f9d9e79f271e3935e1c72abe7f3b3cf3ffffffffffffffffffffffffe484f62456469aa261b2dac30cf09ecfbfddff5cccb65b5df78d8e1c6ca1e38d54180c4c30c
  | 1, 6 => 0x1b1c38d943c71aa8301898618784f63c7666dae665b2dacb2ffffffffffffffaaae573f5d7de53d9f3db9f6bbbb7dbebefb4948dfffffdbfe82b1587d75e9291bff07f81f70763b0fec0bffffffffffffffffffffffffdf7fd9f7ffffebffb7ffebfff
  | 1, 7 => 0x6d02ddb28000fc02b800780076d6e400f807e08781c0f003f46c400365050c0aa0c00001861f9fdcfdf9fbefdd9ecf6f3cf180430c103061220201090411edfe4edffffe8fff9fff0fffcf09ec78eccdb5dddbedf5b6dfffffed955527ffffffffd453
  | 1, 8 => 0xffff27ffffff47ffffff87fff7d6f67dfeeffaffedf6fafffffffffffffffffffffffffffffb7ff3b7fffff3ffe7fff3ffffdeffc902aa4bbf7fffffa8a1c9c78e4d7871caaf9fcecf3cd25237fe0ff03ef5fdfedffa90030e0001410500000a230000
  | 1, 9 => 0xfff3c7fffd7be7ffffe767ffe363871b2878e3550603130c30fcdec7efcddf5eecf65b59e7ffffffffffffff555cae7ebafe482c7269418e557cea3679e7ffb5bfffffb7fd5572b0faebd65b7f344eedaefcfd7fbfb645b5b9003e01f82140402400ad
  | 1, 10 => 0xffffffb6bebcffffffffff9e7edffcedfffffcfff9fffcfffc908e048ac0c3155d3e9d1a69df7f91f7ffffa3ffb7ffc3fffbe9203efd55b47ff6ea307fff25fa449afffe07fa8fff0fff125237fe0ff03ef5fdfedffa97ffffe4815525dfffffffd450
  | 1, 11 => 0xc3d84e1c4cc92888904829249b7fbfffafffff7ffefffffffbfffffb75fffeeffffffffffe24a46f6c1fe05de1f8fc3ff003c27b1e3b336d6222914d4516784f63c7666daeeedf6fadb6c00000dbf556d1000000015d7920101b7eaada200040002baf
  | 1, 12 => 0x111048202081ff240fffaab68ffffd460fffffffffffffffffffffffffffff271e3977e3cf2abe7f3b3df79bfd3add7fff1aa8315c9d759ffffffffffffffffffffffffc6c6063650f0c6aa0c0606186726163935e0c72abe7f1b3cf3
  | 1, 13 => 0xdbd8dc902a80bbfff7fb7a8a0063010308182111020101041125237240aa02ef5fdfedea287271e3935e1c72abe7f3b3cf3b6b720000024003c0e07800a0da05bb650001f8057000f000dfc7bf7ef0f1ffaaae063e187db5b9003e01f821e0703c00fd
  | 1, 14 => 0x1b7df8d96be7baa8315cf8619c9c78e4d7871caaf9fcecf3cffffffffffffffffffffffffff24103934a0c22014400028a3e4e3c726bc38e557cfe7679e60000000000000000000000003938f1c9af0e3955f3f9d9e79f271e3b7febdf2abe7f3b3fff
  | 1, 15 => 0x6df8002aa4b800015cf8000784f63c7666dae665b2dacb2f0f6138713324a33349a4a69a24a46e4815405de1f8fc3d400ffffffffffffffbbbddeff7de009090001100500000905000125237fe0ff03ef4fd7e9ffa17ffffed95d5a7fffffffff4d3
  | 2, 0 => 0xb6b72007c03f043c0e07801fa784f63c7666dae465329aca2e4bf48935fffc0ff51ffe1ffe7271e3935e1c72abe7f3b3cf3006db0002aa49000015cd0001c9470e4d68718aaf9f4e8f3ccf09ec78eccdb5888a4535145df7fd9f7ffffebffb7ffebfff
  | 2, 1 => 0xfca7b7e7b73ed777efb7d7df64804024520208a2619040c30f939fdc9af8f3d55f3fdfde79ffc903ffeaada3ffff5183fff0000036fd55b440000000575f25fa449afffe07fa8fff0fff125237240aa02ef5fdfedea287ffffe4815525dfffffffd450
  | 2, 2 => 0xff9207ffd55b47fffea307ffe000006dfaab6880000000aebf938f1c9af0e3955f3f9d9e79edec6ffebfedfdfffbfdbfffeffff24902aa403ffffff828a0784f63c7666dae665b2dacb2e4bc40935f5ec0ff51f9c1ffe7b7ff3935f5e73ffe7fff3cf3
  | 2, 3 => 0x6d02dfffd55bfc02b8007d75ffffff920554977fffffff514001b7e000aa92e0000573e0000000000000000022211080410fffffffffffffeaab95cfd75fff240fffaab68ffffd460ffff939f9c9af0f3955f3f9f9e79ffdb93fffbbfa3ffffdbc3fff
  | 2, 4 => 0x92fd224d7fff03fd47ff87ff9cff79e7df9f3dbbfbfdedf7df9208148a4041155f3a8c1a6980061c0001420c00000c4c000e4efff26bebcfd57cfffff9e7fffff920554977fffffff5140f09ec78eccdb5dddbedf5b6dffc903ffeaada3ffff5183fff
  | 2, 5 => 0x6df8002aa4b800015cf8001fd240fdfaab68fffdd460ffff938f1c9af0e3955f3f9d9e79f277ff935f5e7eabe7ffffcf31b1c38d943c71bfd76bb9aeb88290982011005001209050003938f1c9af0e3955f3f9d9e79ffc903ffeaada3ffff5183fff
  | 2, 6 => 0x3c27b1e3b336d7776fb7d6db6784f63d7e6efae665b2dacf3d25237240aa02ef0fc7e1ea007fc903ffeaada3ffff5183ffffffffffffffffffffffffffffff240fffaab68ffffd460fffc6c7083650f1c0aa0c06201861e13d8f1d99b6bbbb7dbeb6db
  | 2, 7 => 0x92fd224d7fff03fd47ff87ff9ff249fffaab6dffffd465fffc0000000000000000000000007251c3935a1c62abe7d3a3cf39bfd3add7fff1bfd77ff9fff824384092878e0550003100c3125237ffaff63ff0fc7e1ffd1fffffe4955525ffffffffd451
  | 2, 8 => 0x4948dff83fc0fbd7f7fb7fea5c9c78e4d7871caaf9fcecf3cf0f6138713324a33349a4a69a7fcf1fffebefafffff5dcfffffffffc902aa4bbfffffffa8a14d24000d801208181402000d70f6138713324a7775bacaeba0d8e1c6ca1e38d54180c4c30c
  | 2, 9 => 0x3c27b1e3b336d6222914d4517c9c60e4d78708aaf9fce0f3cffe481fff556d1ffffa8c1fffc97eb526bfff95fea3ffd7ffce4e3c726bc38e557cfe7679e725fbf49affff77fa8fffffff392081c9a5061155f3a8c1e79a4a46ffcbfe1fde1f8fc3ff0e
  | 2, 10 => 0x3c27b1e3b336d7332d96d6597c9c7be4d7871faaf9fceff3cffffff240aa92efffffffea285f7fd840155249ffb7ffe9450e482072694184557cea3079e725fa449afffe07fa8fff0fff0000000000000000000000000000001b6aaada000000002bae
  | 2, 11 => 0x6d02ddb28000fc02b800780069291bfffffb7ff87e3f0ffebc00000935556c0000000015d67ff9e3fffebdf3fffff3b3fff3c27f9e3b336ff332d96fe5976d6e400f807e08781c0f003f5b40a56ca0003500ae00140018036fc0015525c0000ae7c000
  | 2, 12 => 0x4948dfffffdbfe82b1587d75e363871b2878e3550603130c3327237ff0ff63ef5fdfedfff97b79e3b7febdf3ffe7f3b3ffffffffc902aa4bbfffffffa8a1fffffdbaffff77ffffffffff24a400935556c0aa0000015d661ec270e26649466693494d34
  | 2, 13 => 0x92f5224d7f7f03fd47f787ff9fffff9b2d7cf77fffffff5d706c70e2400a106aa0c06260000d8e1c6ca1e38d54180c4c30c92fd224d7fff03fd47ff87ff89291bff57f81ff87e3f0ffc0c6c50c3650d1c4aa0c04241866dec6ffc1fe07dfffbfdbff52
  | 2, 14 => 0x15546a3028a1fffe4ffffffe8fffffff0ffff938f1c9af0e3955f3f9d9e79f271e3935e1c72abe7f3b3cf34948dff83fc0fbd7f7fb7fea525fa449afffe07fa8fff0fff3ffffffffffffffffffffffffffffffffffffff555cae7ebaf
  | 2, 15 => 0x4948dff83fc0fa82b1587d605ffe78ffffaf7cd557288caebc6870c3250f1c4aa08062418604800c4800000c0018000c000e4e3c726bc38e557cfe7679e7dbc7bf6d7871faafffceff3cd900b148a0003900a200180019e13d8d151126b9996cb69043
  | 3, 0 => 0xbeb7b3eff77fd7bb2d96d77df25fa449afffe07fa8fff0fff1b40b76ca0003f55ffa8dea29db5b9003401e021e0703c00f1fffffffffffffffffffffffffc9460e4d68708aaf9f4e0f3cffffffffffffffaaae573f5d7c97e9126bfff81fea3ffc3ffc
  | 3, 1 => 0xb6b72005403f003c0e07801f89291bfffffb7ff87e3f0ffebffe481fff556d1fafe2801fd7a4a46ffc1fe07de1f8fc3ff02ff9206dd555b03fffea307ff9ff240fffaab68ffffd460fffff39fd78eecdbdddfbfdfdb6da4a46ffc1fe07de1f8fc3ff02
  | 3, 2 => 0xff9207ffd55b47fffea307fffff240fffaab68ffffd460fffd65b7ffe4ffdbea8ac573f5c57271e2915c1872abe7f3b34d3fff3c7fffd7be7ffffe767fffffffff6d7d79ffffffffff3cf938c1c9af0e1155f3f9c1e79ffc903ffeaada3ffff5183fff
  | 3, 3 => 0xff9207ffd55b47fffea307fffc9c78a455041caaf9fcec514d65b7ffe4ffdbeeced77bfde55b7fd1b7ffffe3ffa7ffe3fff4948dff83fc0fbc7f3f97fe25ff240fffaab68ffffd460fffd25237fe0ff03ef0fc7e1ff817b4903b7eaada3ffe75183fff
  | 3, 4 => 0x36fd55b440000000575e784f67dfeeffae665b2daefbc0000058e4449100000001145ffffffdb5f5e7f555cae7e8a34948dff83fc0fbc3f1f87fe05c9040800000002af9d46051406d71e3652f1ceaa0c162e1867271e2915c1872abe7f3b34d3
  | 3, 5 => 0x1b1c3add47cf1aa83018996589291bfffffb7ffafeff6ffffedadc801f00fc10f0381e007efffffe4815525dfffffffd450e4e38726bc38c557cfe7479e6b638f9b2878e7551603170c302400624000006000c0006000497e9126bfff81fea3ffc3ffc
  | 3, 6 => 0xe4e3c722bc30e557cfe7679a7c9c78e4d7871caaf9fcecf3cffffff240aa92efffffffea2824a46ffebfedfde1f8fc3ffaeffff27ffffff47ffffff87fff6d6e4007006c08781c0f00367fe487fff556d7ffffa8c7fffb2016291400072abe751b1453
  | 3, 7 => 0xc2d8460c4cc920ccc26921a6987b09c3899925191a0d05349393af3c9af2e3b55f3fbdbe79c95a9126bbbf81fea3dbc3ffc0000d8000000b800000078001fffffffffffffd5572b9faebc00000dbf556d1000000015d7a4a46ed815407de1f8fc3d402
  | 3, 8 => 0xf6ffe76fffffe7ffcfffe7ffffffffffffffffd5572b9faebdb40b76ca0003f00ae001e0018000010622248000000000924e4e30726bc384557cfe7079e7fffff920554977fffffff51436f637ff5ff6fefafc7e1ffd7497e9126bfff81fea3ffc3ffc
  | 3, 9 => 0x15546a3028a125fa449afffe07fa8fff0fff3fffff240aa92efffffffea28497e9126bfff81fea3ffc3ffcfffffffffffffeaab95cfd75e78dff3c7776dfe665bbdfcb2c0096c00088924000045340007271e3935e1c72abe7f3b3cf3
  | 3, 10 => 0xff9207ffd55b47fffea307ffffffff920554977fffffff5142fadecfbfddff5ffdbedf5fffa4a46ffc1fe07d4158ac3eb02beffb3efffffd6aa295cd575ffffff920554977fffffff514125237feeff4bff0fc7e1ffc5c97e9126bfff81fea3ffc3ffc
  | 3, 11 => 0xfffffc902aa4bbfffffffa8a0784f63c7666dae665b2dacb2c00000dbf556d1000000015d7ffffff6ebfffddffffffffffcfffffedd7fffbbffffffffff9c9c78e4d7871caaf9fcecf3ce938e0c9af0e3155d3f9d1e79c97e9126bfff81fea3ffc3ffc
  | 3, 12 => 0xf6f3c76ffd7be7ffcfe767fffc9040e4d28308aaf9d460f3cd65b7f240aa92efcfd7fbea207271e3b7febdf2abe7f3b3fff000003269418440000000514600dbc0005549400002b9c0003fffff240aa92efffffffea281e13d8f1d99b6b9996cb6b2cb
  | 3, 13 => 0x3d27b9f3b336df333d96de597ff240fffaab68ffffd460fffe4bf48935fffc0ff51ffe1ffe7fffffffffffff555cae7ebaf4948dff83fc0fbc3f1f87fe0587b09c3899925199a4d2534d2938e048ae0c3155d3f9d1a69a4a46ef81dc07de1f8fc3f602
  | 3, 14 => 0xdb9007fd555b43fff6a307ffdfffffffffffffd5572b9faebf6ff7fff5ffffeaaac573f5d761ec270a06441466693494c30beb7b1e3b336d7ff6fb7d6db6da05bb650001f8057000f000f938f1c9af0e3955f3f9d9e79ffc903ffeaada3ffff5183fff
  | 3, 15 => 0xffff27ffffff47ffffff87ffeda05bb650001f8057000f000c6c70e3440e186aa0c06261047fffffdb5f5e7fffffffffcf3fffffffffffffeaab95cfd75f01000408283002aa8d460f3c125237fe0ff03ea0ac561f58172f1e79b5e1c76abeff3b7cf3
  | 4, 0 => 0x1b1c38d943c71aa8301898619fffffdbaffff77ffffffffff24bf48935fffc0ff51ffe1ffe36816ed940007e015c003c003e4a38522b030c557cfa7469a725fa449afffe07fa8fff0fff06cf4e3650f9c6aa0c07261867fdbdbfffbbfebffffdbebfff
  | 4, 1 => 0x15546a3028a16d6e40000048005010090000243948914fcf80dd51fde1f7c1e13d8f1d99b6b9996cb6b2cb3c27b1a2b234d7332d96d61869291b92055017787e3f0f500125237fe0ff03ef0fc7e1ff817fffffffffffff555cae7ebaf
  | 4, 2 => 0x784f63c7666dae6e5f2facb6ffeded24088924ffffedf4a280000009140002200000000003006df8002aa4b800015cf80000000009282860000000000c324bf48935fffc0ff51ffe1ffe7271e3935e1c72abe7f3b3cf3
  | 4, 3 => 0x6d4adffabfd0ffd3fdfa7ff8600dbf0005549700002b9f0001b40b76ca0003f00ae001e001f271e3935e1c72abe7f3b3cf34948dff83fc0fa82b1587d6043639f1b2878f75506031f0c33fededfffddff5aaae45355d7ffffffdb5f5e7fffffffffcf3
  | 4, 4 => 0xffdadfffffdbfffffffb7fffe82009820000050012000500024bf48935fffc0ff51ffe1ffe1e13d8f1d99b6b11148a6a28b6d02dc900000b802b8007800000dbf0005549700002b9f0003fffff240aa92efffffffea287fffffffffffff555cae7ebaf
  | 4, 5 => 0x1b1c3bffd7df5ea830189d75efa4ffbe7666dfe677b2dfcb2cb00a468a00035008a0014001fff9e3fffebdf3fffff3b3fff0000036fd55b440000000575e00000000000002aa8d460514125237ff1ff27ef0fc7e1ff935b4901b7eaada3ffa75183fff
  | 4, 6 => 0x4948dcd82bc0bbc3f1f87ae0187b00c3899920199a4d2034d125237240aa02ef0fc7e1ea00497e91b7ffffa3fea3ffc3ffff6ffe4002aa4a3ffcfffe28a1fffffffffffffd5572b9faebc6c70e3650f1c6aa0c06261867fd9c3fffabde3ffffd3a3fff
  | 4, 7 => 0xff9207ffd55b47bbbc82077deda05bb650001f8057000f000ffffffffffffffaaae573f5d7a4a46fd81f407de1f8fc3fc02fffffc902aa4bbfffffffa8a000000000000002aa8d460514000000000000000000000000061ec270e26649466693494d34
  | 4, 8 => 0x80e100002820015547e7028a1ffffffef7f7dffffffffffbeff38f1f9ef4eb9ddfbf9d9f7dfffffffffffffffffffffffffe4e3c6043c38a157cfe7679e1e9cfcecf7e7dceef9fefcfbefffffffffffffffafe7f3ffd7fffffef9dddb7f555cae7e28b
  | 4, 9 => 0xf6ffe64d7fffa3ffcfffe7ff892dbfff07fc9f787e3f9ffc09b52b7feaff03ff0fe7e1ff81f271e3901e1070abe7f3b3c5200000007c01b040000000015afadffff07fc9f7e7fbfdffd0bffff9fffffff9fffffff9ffff6f5efff5ffc7fe1fcfe3ffa3
  | 4, 10 => 0xffffb7ffffffd7ffffffd7fffffffffffffffffffffffffffffffffffffffffffffffffffffff9e3db5e1c73fffff3b3cf3ed8207fe955847d7fea307fe7fffffff07fc9f7ffffffffd489008000a0000100020000000b6b5effd5ff87fe9feff3ffc3
  | 4, 11 => 0xfefff7effffff7ffeffff7fff25fa449afffe07720bbd0efb36ff7ffe0ff93efffdfffffa9001290000012000000024000000000000000000140603000a1db95bffd7fb1ffaffff6fffcfb7af7ffaffe3ff5ffffdfff9e060230206041022613090c30
  | 4, 12 => 0xfffffcd13bb6bbfffffffedb1f9cfefcf7e7dee675badeebafffffffffffffffeff7fbfff7fffffffc1ff27df5fcfe7ff02fc8207e7951a4777eea307df7ffffffffffffffffffffffffffffffff5ffffefffffffffff6070e3921e1c70abe3f3b3cf2
  | 4, 13 => 0x1214200140070028000080019ff6f6be7666dafffff6fadb6ffe481eda50611ffffa8c1e79ffffffffffffffffffffffffffffffffffffffffffffffffff05200008801200180402000d24a40000000000ff51a8c0a287ef7ffffdfff7ffbffffffffb
  | 4, 14 => 0x92fd20413bb603fd47ff86db1f9cfefcf7e7dec4552a9eaaaefbfec78eeedb5ffdbfff5b6dfffdeffffffdffffffffbfffffffffdf3bbb6fffffffffedb7fffff920554977d7f3f9f5003fffffffffffffffffffffffffffffffffffffffffffffffff
  | 4, 15 => 0x7d4adffbbfd2fff3fdfa7ff97ffe78920504147ffffcec5143ffffffffffffffffffffffffbe8103fdcaa923f9fe5103fcbc9e9dffc3ff8fbd7f7ff7ffe5fffffffffffffffffffffffffffffffeeffdbffffffffffedfffffffffffffffffffffffff
  | 5, 0 => 0x7d6ffffbbff6fea2b95cfd717dbd7b920554177affffef5143ff6b7240aa02efffffedea287fc902f9c88923ffff51836dbffffffffffffffffffffffffffffffd287d7977ffffffff3c3fffffffffffffffffffffffffffffffffffffffffffffffff
  | 5, 1 => 0xfffffffffffffffffffffffffc9c78e4d7871ca8793c8cf28e4bf48810faf00ff51ffe1e787fffffffffffffffffffffffffffffffffffffffffffffffff7dff67dfffffaffedfffafffe0b6008313324033109a4069a7fdbdbfffbbfebffffdbebfff
  | 5, 2 => 0xfce7f7a6be3cf777eff7f79e7b7fbfffafffff7d7e3f9ffebbfffffffffffffeeef77bfdf7c97e91241ff201fea3ffc3f50ffffffffffffffbbbddeff7dfff24092000000555700000003fffffffffffffeeef77bfdf7adae7ffcbfe3fdf5f8fc7ff0e
  | 5, 3 => 0x80e102043c38000001440514125fa449afffe07d283f90feb1f5bfffeeffdbff8fe7f3ffc5fffffffffffffffffffffffffc3d84c10088028ccd2692882187200c3888920199a442034d3fffc9b75fffc0ffffffe1ffe5f7fd966bfffc9ffb7ffebffc
  | 5, 4 => 0xbeffb3efffffd7bb2dded77dfff240ff02a8087fffd460fd4b938f1c9af0e3944e37199c71fffffef9dddb7fdddeef7f2cbffffffffffffffffffffffffffffffff07fc9f55572b9fac0bfffffffffffffffffffffffffffbfbffffbffbfffffbfbfff
  | 5, 5 => 0x80e9024c3ff803d547ff07fe125fa40005548055002b900003dbff9c9afaf39fff3fff9e79fffffe4815525ddddeef7d040e4e3c4002820a002894460001fffffffd7ff9fffffffffffcfb7af7ffaffe3fa0ae571f5d1f6f5effc1ff07debffffbff52
  | 5, 6 => 0x6463c722bc30e553cde667987ffffffffffffff777bbdfefbfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb5bfffffb7ffd7f3f0ffebff39fdf9efcfbdddfbfdfdf7dffed6ffc1fe07dfffffdbff52
  | 5, 7 => 0x1ff6f6fffeeffaf777b2daefbffffffffffffffffffffffffffffffef9dddb7fffffffff6db
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 99 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 99 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 699 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 699 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 699 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 699 then wireAt i else 0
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
  | 6 => 13
  | 7 => 335
  | 8 => 276
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfe683d33fd1128f9df411d88c4177da0c3d6a785a0e078009d6369a4920e3d53908239128cf25387662760645b5add8753b484b4
  | 7, 0 => 0x2ea7b6542e44bd4a2db8c1c32d2626e52bb7946e29689b0728c584f12799272d26cf67d3265d76572592bbe8254d36b023f4142323bd7fd623981680231151c2228d49a2220049b521aab8b821811b9d20e5525020d7c669208cecac2014f6c61f3d62c71dd37b561dcbd4a91ceb37d71c0acd051bf5e1041931313f190c087618780cfb1838238b183573b714cb53df146ac20b1443e5c613f7d325130cb9c812373fbc12344f2212244500122108601090d493107bd7e2106e8c780f3ad1d20e46261f0c51f0e90b20270b0975d7d2091783d607c4f17b068504fc06702c4b060a6a3f04c274a204bc7839048b09aa00e3454100ddacaa00ab292d002bd691
  | 7, 1 => 0x5fd8f5d75fbe7b1f5f58cc9f5f57bf115d2738d75cbea7345c8581a55c4423e25c35b7855c19f3645c09abb459ed4b4759df749a59cbb91359b50b98593b8456588f44ed588dd5fc583bc269567d76b855e5f96d55662b08554b873753f4d428527949cb525990e15143c95d50dcb1634fee32ef4e5aeb3a4ddd2f934c0a60d84bd466e349d14abc4982a83a48d1a1fe452fd3f844fc48b0449cab7f421dfd1941c9edef413e9ec740b084f13d7fd1de3d79f0be3c5a87423c1464d73b54e5a03b3bf7503af8c42b3abf5c353918c5e236e9b4de35ab76f535758123343e2e1c341521d8330fd5ca32b0d2f1327e91ab30f6cd0c30e893b3308c6c302fab20bf
  | 7, 2 => 0x8a6c67b389a8159289602e0788b7e00c868e905285d32e138567524b846045eb8395fa1282af60f181f6aa928191f8fd817ed1338158cd258141899c800163fe7edf79a77e36f1407e1a41d17e0913087d6d98b07c56eef57b3c6fc47b35cfc17b31f1ee7ae5581c7929a61478b96292787d4dbb7780824675ae762f754a76b374ae44da7431651f73fcdb2e7318b35072ba791d70c409cc6fa1b7316dbd23816da735336d9071996c15e9156bdbbe3f6bcc5de36bc287d068cf74db6889e07367ed2e82679e9220679d2e7c67493d3e6602c52a65a07173655ad61764e4a61b64b2fce363e0daa363794d0762ccf2c462c37339617e618d60fd27c85fe8db15
  | 7, 3 => 0xca8bab1eca5f237fca3701a0c9544dabc8894cafc8435f1ec661a852c639282cc3569fdbc3418c63c25b691bc1ef4465c18d666cc1816788c16ce0f6c1609695c03691f8bebb03bdbe31eb63bd816734ba7e2584b9d697aeb86b0164b7abe818b7a1f54db7a087e6b7599c14b5cf45d4b5422f97b53d267fb1bad7c1b14d27d4affadb47afcd29d1aef18a41ac20bb8eabc06816aafa63baa964a337a8d2b317a890d603a71f529ca5d11986a4bc5e18a48c7509a13bc272a11191f49f586b5d9ec525f09e57715f9d693aad9c542b6c9a9081629a1f044197033c9d9631d63d95c5ea9c93da54a190faa97290907c538eef412e8eac1c1c8d6196138afb01f2
  | 7, 4 => 0xf3e928d1f270447af26eee40f264f621f1b34fb0f1558e16f0efa983eefdf988ee5c41c7ec112b10ebc13645eb693e5beb5b6847ea43a18ae973ebefe8e85597e8d49d57e804970ae76fbce9e6d02b6de5ba54d6e512fc49e511578ae45009ede3b16424e37f4679e2e25028e270f368e123dac1e0a6ace1e0943642dfcc4edcdfc005fcdf752a01debad3e1de6f68a2ddf25f6fdcc77d80dc9f5b07db2c0f0edb126aabdaeafa2fda925f1dd9c529f5d92f797bd8c02ba6d8bcdf0bd7494f29d72631afd70629ebd4f9c91cd4d75b0cd3e62795d3bef083d3628168d1b788efcffe75a4cff89383cfa4cb5dcf1008b0cd679067cd221a8cccf611f9cbc0b069
  | 7, 5 => 0xffd52eb8ff27f417fef5b678fcef2995fbb3eaeffbaa49f4fb7b65c8fab63cc8f9ff19d6f6d70d67f6819ca5f66c47fbf644478ef61b22a4f5fe56cc
  | 8, 0 => 0x3dd234a33d5b38783c82caf53a5d6d8d38e13390375cae673674907336703f89360b263135758c3a353ad8eb34f2412832f7a6262eaf12402eada9342e5ad0f42dbc729b2b44983c298a64c92946da2728775138281f543526e82b012592bbe824ebbc0222a83ace227957f721bca959219736711dedaf2f1c0acd051b23c1681aea0a4d1ab270b8183573b717beeb92165c071915ecdf7b15d59321143b447a13753dcd134c04e311f2fca40ebf39420e0eabe20e0815b50dd52f760c995b070c51f0e90bb5404509d68ccf07db97c8060e483705dedabf05c70dc8053879fc04c063540449746d03b7b6530373a729034fb32f00e490f200e34df100274461
  | 8, 1 => 0x6fe334a96fdeeb236dc9ac696dbc6b376be59fe46bdfc9916992b6f7698745fb687be4eb686b79bd67fd978d679d2e7c6673a3f365a07173650d018564fe0ced640b0b2163e0daa363794d0762c0d36d61cbcfb86119ebcc60e2837260b4fdac5faa0f485f0070025d9313835c4f4d0e5b75e7395abc8ed059ae2624599a7f12586cdc5d57273c3756f6dacc563eb45255eec6f45531749d53064a7251fdb13b5169f3c250a5f51e4f47666b4f402cf04d8b8bdc4c976bcf4b68370a4999d4f8475dbbe84719203d455186bb4518904744fac76444bce07c446b0d1e43007ac441063c8740fbaa5140c7e707404f1c0b3ff68f7c3f96d4a93ef803273e95daab
  | 8, 2 => 0xab2c30bba9dcb0daa873edcca7c9a9c0a787170ba71f529ca6c36e48a4df6420a4c972f6a4bc5e18a31aba40a2816e639f8dc5079f665d639e6b37349e57715f9db428559d7dd3be9be8037b9b53d3019af4a6149a24df759a1f044199a889eb980b9786971576b396d0746a96598bf095cf9faa92e93b1e9222e77090ca03d58e6174548d0fc2b58c564a1f8bd5dd3d8a5c0031890870db86ca8c4985e9baae8552cf1785096e75848e7339847d64f584515c62833507758245fc6c7e66cd0b7df89e587d7af2fe7b9511f57ae5581c7a73dcc5796de2c777666fac7610422375835276748f851c7432ac4a742490e173ce2ab673c806ee723112c26ffad12e
  | 8, 3 => 0xf023cf4bef56e089eb5d2db6ea6b2033ea52f08fe9c11186e5b9d19ce48b24f7e2a438f4e28124aee1daa23be04b7191def13f23dcdb46dbda3e4308d9ce1a0cd9572f2ed8a178c2d8a058a1d85ec19bd6d9413cd3360f72d2ef3c3dd20732cdd12c9509d0a58c92d0a04b2ccfa4cb5dcf539ec1ccaea0ebcad798a1c9544dabc92832a7c88e04d1c78ef939c6961c3bc3c94e1ec28895cfc2838668c1c2c016bf203be4bf043721bee9bc69beaa9bedbd29a123bc493651ba6412eab94a71c2b8d96746b8c5c946b7304f88b6b87180b5f3d32ab31d631cb2fefee4b2f317fab1c03c6db12b8a76b0ba412eaec60e88ae13f666ad8c860fad2b887fac905a35
  | 8, 4 => 0xff87ae4aff27f417fdf36a02fdcbb131fc481500fbb254fcfbb07c3ffb8c9ad2fb7f6cb6f9ebca26f5fca222f589f083f4d53b27f4062968f3e99500f3b5d1abf1b3c92ff110d2ecf0cb414af08bbb4a
  | 9, 0 => 0xfbb07c3fac905a359222e7706992b6f7475dbbe82eaf1240227957f7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1401010908083840588202161018408080840414202141010308080000400000c8100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 21 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x11215491a12198447212116315143121
  | 7, 1 => 0x921112171826211a1111122821452a23
  | 7, 2 => 0x2269291112211134a429122131812b11
  | 7, 3 => 0x291a12c4113b2216210bb6a1c9791712
  | 7, 4 => 0xc2ba1151112253413227422a12216115
  | 7, 5 => 0x11225181b3282741221b161202521a83
  | 7, 6 => 0x12412647121226141218924b19b28111
  | 7, 7 => 0x21a211a6282541251213a91c51197211
  | 7, 8 => 0xb11293521128b31281119a7212228111
  | 7, 9 => 0x6b7892126719119b21212b260921a511
  | 7, 10 => 0xb21127252328791
  | 8, 0 => 0x142a281b112212122222122122212215
  | 8, 1 => 0x2222612b811222421212914212227222
  | 8, 2 => 0x1222121221592a3122212122121a2412
  | 8, 3 => 0x2221262212221282222142116b129a22
  | 8, 4 => 0x121842121261125312122b2511291231
  | 8, 5 => 0x1a222262421222221b21522283191222
  | 8, 6 => 0x2b212212129152232122222112812112
  | 8, 7 => 0x1b21265211311a21915262812a226212
  | 8, 8 => 0x2293322b822a11412121
  | 9, 0 => 0x2222222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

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
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 2 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 0 = true)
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 187 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 187 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_1552 : ∀ i, 1552 ≤ i → i < 1563 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 1552 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1563 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)))))) (range_split (range_split (range_split (range_split (range_split z7_784 (range_split z7_800 z7_816)) (range_split z7_832 (range_split z7_848 z7_864))) (range_split (range_split z7_880 (range_split z7_896 z7_912)) (range_split z7_928 (range_split z7_944 z7_960)))) (range_split (range_split (range_split z7_976 (range_split z7_992 z7_1008)) (range_split z7_1024 (range_split z7_1040 z7_1056))) (range_split (range_split z7_1072 (range_split z7_1088 z7_1104)) (range_split z7_1120 (range_split z7_1136 z7_1152))))) (range_split (range_split (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248))) (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344)))) (range_split (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))) (range_split (range_split z7_1456 (range_split z7_1472 z7_1488)) (range_split (range_split z7_1504 z7_1520) (range_split z7_1536 z7_1552)))))))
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
private theorem z8_1040 : ∀ i, 1040 ≤ i → i < 1044 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 1040 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1044 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 z8_240)))) (range_split (range_split (range_split (range_split z8_256 z8_272) (range_split z8_288 z8_304)) (range_split (range_split z8_320 z8_336) (range_split z8_352 z8_368))) (range_split (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)) (range_split (range_split z8_448 z8_464) (range_split z8_480 (range_split z8_496 z8_512)))))) (range_split (range_split (range_split (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576)) (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640))) (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)) (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)))) (range_split (range_split (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832)) (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896))) (range_split (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960)) (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 54 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 6 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 54 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340245918242313192614003704000820543488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 9]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [6, 10]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [15, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102023__k11_aux

theorem PEqualNP.Outside.V_meta_102023__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245918242313192614003704000820543488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340245918242313192614003704000820543488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102023__k11_aux.upper, PEqualNP.Outside.V_meta_102023__k11_aux.lower⟩
