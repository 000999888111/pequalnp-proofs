import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102032__k11_aux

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
def goal_123 : Nat := 0xff88ff8800000000cc00000000000000ff88ff8800000000cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfff0ffc0f0f00000cc00000000000000fff0ffc0f0f00000cc00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfff8ffc8f0f00000cc00000000000000fff8ffc8f0f00000cc00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_123
def pairsG : List (Nat × Nat) := [(26, 58), (27, 59), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (50, 58), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (67, 99), (72, 104), (73, 105), (74, 106), (75, 107), (83, 115), (88, 120), (89, 121), (90, 122), (91, 123), (96, 104), (97, 99), (97, 105), (98, 99), (98, 106), (112, 120), (113, 115), (113, 121), (114, 115), (114, 122)]
def r1sG : List Nat := [26, 27, 35, 40, 41, 42, 42, 43, 43, 50, 51, 51, 56, 56, 57, 57, 67, 72, 73, 74, 75, 83, 88, 89, 90, 91, 96, 97, 97, 98, 98, 112, 113, 113, 114, 114]
def r2sG : List Nat := [58, 59, 99, 104, 105, 58, 106, 59, 107, 58, 59, 115, 58, 120, 59, 121, 99, 104, 105, 106, 107, 115, 120, 121, 122, 123, 104, 99, 105, 99, 106, 120, 115, 121, 115, 122]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [124430359673448, 62893108455482, 124430457661539]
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
  | 0, 0 => 0xffc00fffcf83e0fe03003def1fbc63390fe731ab5cd96fffff0000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffffffff83e0fea3ad7def7fbd6b395fe773ab5cd96fffffa95c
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
def pairsG : List (Nat × Nat) := [(20, 84), (22, 86), (26, 58), (28, 92), (30, 62), (30, 94), (38, 102), (40, 104), (42, 58), (42, 106), (44, 108), (46, 62), (46, 110), (50, 58), (52, 116), (54, 62), (54, 118), (56, 58), (56, 120), (60, 62), (60, 124), (68, 84), (70, 86), (70, 102), (72, 104), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 84), (82, 86), (88, 92), (88, 120), (90, 94), (90, 122), (96, 104), (98, 102), (98, 106), (100, 102), (100, 108), (100, 116), (112, 116), (112, 120), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 22, 26, 28, 30, 30, 38, 40, 42, 42, 44, 46, 46, 50, 52, 54, 54, 56, 56, 60, 60, 68, 70, 70, 72, 74, 76, 76, 78, 78, 80, 82, 88, 88, 90, 90, 96, 98, 98, 100, 100, 100, 112, 112, 114, 114]
def r2sG : List Nat := [84, 86, 58, 92, 62, 94, 102, 104, 58, 106, 108, 62, 110, 58, 116, 62, 118, 58, 120, 62, 124, 84, 86, 102, 104, 106, 92, 108, 94, 110, 84, 86, 92, 120, 94, 122, 104, 102, 106, 102, 108, 116, 116, 120, 118, 122]
def mpG : Nat := 0x3fffffffffff
def pool6G : List Nat := [59572880954426, 85891531826772, 125542806731368, 86020112143464]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 1
  | 6 => 10
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb1348241
  | 6, 0 => 0xfb022fceef1d8f74d37497c9c9dcc0d1a17fd5a877c76deb777b35664900c2cb47cb630814e06d24
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402222222222222222222222222222222255550000555500005555000055550000aa00aa0000000000aa00aa000000000141414141414141414141414141414142222222200000000222222220000000055555555555555550000000000000000
  | 0, 1 => 0x15401540154015401540154015401540002aaa80002aaa80002aaa80002aaa911111111111111111111111111111110a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a000000015555555400000001555555540000000000000002aaaaaaaaaaaaaaad0505050505050500000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0x7425e067625d067462c067465b0674621064625a067432506974625674650867462506
  | 7, 0, 0 => 0x7462506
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
  | 0, 0 => 0xffc0007fff0000f3f1e1fbcc1b2cb06eddbc0fc01fe03f000000787e003803cf9dc7bc1800006ed03fffffe00000
  | 0, 1 => 0x3ff0c0e1e0430fc0ff807f00f934d3e4489f1ff0c188e1000fffe0003f0000007ffffc3803ce00000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe8ae7fff5295f3f1ebfbcc3b2cb2eeddbe0fd47fe93fa568ac7afe517a5fcf9dc7bc3a08a2eed53ffffff556eb
  | 0, 1 => 0x16a0c0e1404307c0ae005b00f134d344489a1680c188e10005d460002b0000002aa4517a5fcf1546b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 46 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 46 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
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
private theorem z6 : ∀ i, 0 ≤ i → i < 10 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 0 = true)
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
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (22, 86), (23, 87), (26, 58), (27, 59), (28, 92), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (35, 99), (38, 102), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 108), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (50, 58), (51, 59), (51, 115), (52, 116), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 58), (56, 120), (57, 59), (57, 121), (60, 62), (60, 124), (61, 63), (61, 125), (67, 99), (68, 84), (69, 85), (70, 86), (70, 102), (71, 87), (71, 103), (72, 104), (73, 105), (74, 106), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 84), (81, 85), (82, 86), (83, 87), (83, 115), (88, 92), (88, 120), (89, 93), (89, 121), (90, 94), (90, 122), (91, 95), (91, 123), (96, 104), (97, 99), (97, 105), (98, 99), (98, 102), (98, 106), (100, 102), (100, 108), (100, 116), (101, 103), (101, 109), (101, 117), (112, 116), (112, 120), (113, 115), (113, 117), (113, 121), (114, 115), (114, 118), (114, 122)]
def r1sG : List Nat := [20, 21, 22, 23, 26, 27, 28, 29, 30, 30, 31, 31, 35, 38, 39, 40, 41, 42, 42, 43, 43, 44, 45, 46, 46, 47, 47, 50, 51, 51, 52, 53, 54, 54, 55, 55, 56, 56, 57, 57, 60, 60, 61, 61, 67, 68, 69, 70, 70, 71, 71, 72, 73, 74, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 81, 82, 83, 83, 88, 88, 89, 89, 90, 90, 91, 91, 96, 97, 97, 98, 98, 98, 100, 100, 100, 101, 101, 101, 112, 112, 113, 113, 113, 114, 114, 114]
def r2sG : List Nat := [84, 85, 86, 87, 58, 59, 92, 93, 62, 94, 63, 95, 99, 102, 103, 104, 105, 58, 106, 59, 107, 108, 109, 62, 110, 63, 111, 58, 59, 115, 116, 117, 62, 118, 63, 119, 58, 120, 59, 121, 62, 124, 63, 125, 99, 84, 85, 86, 102, 87, 103, 104, 105, 106, 107, 92, 108, 93, 109, 94, 110, 95, 111, 84, 85, 86, 87, 115, 92, 120, 93, 121, 94, 122, 95, 123, 104, 99, 105, 99, 102, 106, 102, 108, 116, 103, 109, 117, 116, 120, 115, 117, 121, 115, 118, 122]
def mpG : Nat := 0xffffffffffffffffffffffff
def pool6G : List Nat := [60676704326714, 125685161219174, 111313596660328, 85891548669780, 125780019598438, 111253565101158, 51811521947706, 67308334835770, 46670041277288, 66169967170874, 86020128986472, 62858547582010, 111253565106275, 100292305245283, 86995354937428, 67308133509178, 124447704634467, 124430359673448, 87063807801960, 51811522401850, 46567367332922, 100448319596628, 77198537210452]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 4
  | 5 => 50
  | 6 => 713
  | 7 => 2900
  | 8 => 1308
  | 9 => 58
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd39cf909cdc8f1aa9c6cd57112462b95
  | 5, 0 => 0xffcf32bcfaaee81ded469e98ec7e930ee6c12e7ee2a4f7a6e22512d9dc7b2458d6420f5bd37f25ddd195f1e5cbc653ffca46268bc995a296c72c9372ba8941d8b97f6d3fb0ac7f92b04b1625a7aee3b998a9afe19794d5f496487e54857c396a855720f980ff4012807fa90d7be00f4c7959d0966f137482669cf25664e7f33a636677d65f18778e46d306de4380c1bb3e525e73381bdeeb3805dabb2e8281f31e8e2d6a17d9ddb715c498f20f67a943079819df05dc072e05b6ef3c02f677970264764201deadfb
  | 6, 0 => 0x10fbf6ca10b4a9cd109f91cb1052256b100d57ca0f5b19430f16fb550ef756c20ec930df0ec867210e2072300db140450d2b097d0cf95e9b0cf2c20b0c191b960bdfbdb60affaa420ac74b810aa394cb0a69d3250a67d9390a5c09f50a4db9bc0a48b3450a2f024c09d210e409a901a9098e666d0984466e09646995095f7e7c090b474608edc28e08ba67ac0863b3ff07f1031807b9224e075b8dd1075a15f806e4dad0066e8a5b059b8de9057af33204c3f0f80489e896047c4d1003eb20ac035a9dd80357546302a0da1a02821f8802146de901e21a6a01c6b55201b1e6520190ece201735e18014b5771013df82400d77a5b009a09310072688c003fdc58
  | 6, 1 => 0x24d2b392244b75d723c8bb9323c6b8b223a95c58232f8d6f23200de6222c2d7c2222c14621fe232b2161bc5e213343bc209a9876201354d6200ec5f81fe448011fb82d731f8dc9211f8088f31ef0f7e01eaf896e1ea8366d1e83b1051e1c999b1e0b9a5d1d087b5b1ce117df1ca01d261c8bfb3f1c56d6371c2a42981c1ed71c1b2ffadf1a77cc2e1a7343021a2e84fa1a2929ac19af845c1938e70e191e13d41910f027187993bf18775bf917f6bf5a17c0991e175bdb2f1718ebbf16928db315cf6dc5159fb1621571f3401559b7ad155846441527dde914e6531a148e49bb1486d6f714820ea51424534712f62ab6122dd14211cc76e7118f828f114bb9bb
  | 6, 2 => 0x3b442d2a3b3e57ac3afdced23a6e1f5a39ef705239d23e4638b779ee3843afee3837d2f937fb2b2d37a5665c3701c371365537c43651b6773646f2e536015789359ad449358dd144355946ea34b7b82734875c15347aa6c633d5be2733992f003310a8c532ee2fee32da1fef32cd81d6321d810531bdf4d031b1c20b31376735310d185630fe0a22309eb6543022694c2fff4e112f28b14a2f2796872f20f1e62dde10ab2db2f07e2d9a373c2cca8ca52c9fd0ad2c6866752c6262b02b156fea2a7d9c132a47e57f2a39d1be2a19d8dd2a0d106828c2bf50281e788127f5b56a272951622720be8d27027e97255a695f255510512540b77c253df1f12500774e
  | 6, 3 => 0x51c7d1cf513d535550a7e570505d7c7a4f9bfc504f5b6ff94f4bdbdb4f30967e4eb2b5d14e99625d4e860ff44e52724d4de5611e4d9787324d55aaa34d5564cc4d3707d64cc3050a4c1015f64b62c99d4b1863cb4ae0826f4ada4d644ac0671d4abc29ab4a722e714a2b2ba14a219f00494cfb1b482703b8476b5dcf470c69ff46d9b8fa4657780c4654f7a14648437e45e89c5144e1324b44479e1d441ee503441b9c84430c7d9943086eeb42a2c92442066b3e41d95d404157167f40ecc6243f7eeaf13f4582c03ee03f833e525e733e36f30b3e0c10933dbb50843d7a278b3d6d9c853d515f443cc953333cbc73f73b9a31613b96a0e83b6307fc3b4f1252
  | 6, 4 => 0x675f594967299cc766f8fdd166ead25565104c2b64e3042b64731598640a6a60638b147663408a89631763b5628b6c5f61d9fc2661cd7d44619a481d618fb78c616b166d60cce5f6606c6498601e9a225fbc44295f27e5d65f1b48555ef8313c5eee0c9d5e26046a5e0817855df469ac5de09f7c5d470b4e5d3febd55c7f732f5c68c1085bdbf5115b97788159aef24d5960bc74594311d4593278155912f1fe591270ca5883b1a35878cac65868643e5825812757f2a97457c24650578becf95716337856da300c568bc85c561dd60155f7e7d755c6e302555348b45523ef20547f5200545b5d9c533fc2a5531052f4522f309251ff547d51e5210151d14907
  | 6, 5 => 0x7c19726d7bcd63687ba3b3067a85ee087a6a839e78fa264d789afcba7860921f7849c8c87825dddd77e0581a77c06c7577359c4776f7d5c6764f7266762c856c75d8d16b75d7057775d4831a75a5196c75a44626759a8417756cf2637562df8a753c42fc7523f39574af6549746c1ae0741a191f73ce317d73058b85730342a7728379d0722539c57169c4e671545458715330be714fbe2a710d96b670731d4a7009635a6f1c74b16efdf2d16e1313286dc6e6656d3ac3366cf3180a6cac86556c8ff7f26c15be2c6b344d1e6ad6fd896ac585b36a9761ca6a38edc46a01ee9269efa3fe69ea282069946483698d6d19684e63f267f014a167d056d0676edef5
  | 6, 6 => 0x96d444a996c5d004969cbffa96765a54961cfa1c960a4ead95840a6f952ba3e9942ed1b9942e5406941b8b30941383c093f4981f93e9999a92bff664927f8574925f79a79233e7de9214df0091c43b3f8fe59d7c8f87f5038e606cdb8e35d6928dba5b838d05e19e8cf978fa8cec0a2b8cdb9e198ca0c3288c9852738c48c40b8b29a01c8b24a6f68a4bbf02890e09fe881f920188171e1485e06207856cfa65855ba408853bfdba846cd95a844853af843d215083f14c6a82cbd807828affd981d2ee4781d20be881a4c1be81924a24816e793681216ff48086f014805a86237fbedafc7fb96f6b7f54d1e87f22a7c57f153dd87da649837d3901747ccfe184
  | 6, 7 => 0xb2a1c493b29eff08b2677c5ab2536edab22017beb21a17efb2043877b1c02771b068ef45b024cba7afb46ae1ae850ba9adf4fb33ad53efd2ac7fdd07abf94c1cabf512ffabc18bcdab7252ccab398ddaaae46116aaa78c85aa1fb118a9c7aeefa86b9cbba7f6a02ca7ed83a2a76556e8a6c51bd4a63e2dc7a60c9b34a5a18128a48fed57a4480a14a4024db0a3e46ebaa366136ba26647dea1e95c79a1c8be58a15ff497a12a092aa101eba2a0d349dca0667902a04b4ccf9e3e16829df0d3859de3e15b9dde8afb9dc89bfe9d9c936b9d45752e9d3813939c6c6a7d9bba51fe9a9a8b1099facf1d9941058b980f71fa97f5783897f2084f977cf53e970741bd
  | 6, 8 => 0xcb392cb0cae38feccab14746ca9d3bcfc9ed516cc9b4237fc9439cb4c6d95c72c6d143adc6921207c5cf0c20c5c3c72fc5a1fce2c4ed7aa6c4eb3e84c4badccdc41cb7e8c405e489c3b382c9c2e5663cc291b920c289b0abc239ceefc1ed3c40c18e893ec14d4ac5c11ed75ac0be44adc067cfb8bf8d0446bf5f408abf446e33bf39e588bf191d62bee0de68be9d1648be941437be11a2e4bdb7e2e2bbdce0babbc44fa2baf8882fba99d89bba7a02d3ba1a5619ba0bf251b96108cfb92f674ab9187551b8fe54d8b7aef793b798594bb788dc31b779da97b6c0c5f1b6b6cf90b660d648b54b6ca2b4b09f87b4807731b450d3fcb3c7c284b3c5e555b37d4853
  | 6, 9 => 0xe3fc10eae3f8df86e37b72bee34217c4e2b390b0e139b2b5e1039e56dfe15344df4b389cdf4548b4df2a8fc8def7095ddec35cedde986f54de90c7bfde286f56dcf8725bdc8b009fdc6210cbdc068f6edba8d2d7db1498acdb0df71fdaf6f65ddaeca971da1360dfd9fa6539d9a61a8ed8b30582d81e010fd72b866ed6ef1647d6d77360d5b20becd539c612d5318b1cd5257922d510e398d4faac52d4bb9b4cd45ecb3ed363ba75d2f0e9c9d279167bd24e8563d1ad4141d16e1c26d12d4ba0d0bc6936d048555ad0122d55cfd33c38cfa19bacce90be1fce356180cdd5e740cd92c295cd801498ccbadeb7cc97e3ffcbdd043fcbcf4222cbb9cd70cba6c32d
  | 6, 10 => 0xfd110da5fcf09ceffc8ff7dbfc7ea6e8fc59fc89fb2d7e1bfac2459bfa9ac4b2fa793c43fa5c0232fa53bc06f99fa519f96ce5c8f8f44c53f8e493fbf88d2ecef8457a77f7fd732ef775e945f74b0d6af70d0bb5f6c38893f6393d5af6063042f5d78a13f5389e9af490ecd5f3d1a440f3cec7c3f3b5b6e2f3897a11f17e47dbf14a7f31f0c792e3f0aa62f9eff68111ef7d8045ef0bdef8eec97fabee862185ee79fcc8edcc085aed4dd1b0ece81995ece52232ec816324ec7154e2ebe7cef6ebc3d7feeae06d6dea7df53aea091f01e9e33d5fe964bf72e9588eede8dffbfae7c2e805e7ac0757e704dad0e69a245be5ef5695e5b7cd81e4c1734fe427df21
  | 6, 11 => 0xffa80e9aff1e5b36ff1398f3feeb3ebcfe7e3586fe3cce44fdcd1781fdcc0564fd461ee0
  | 7, 0 => 0x59b8de9058b0cfc05809f57056b3734053fd1390531292b052e909a052a474c051f44d70508f76c04e3e22c04dec94f04c8ed3704c274a2049521790484cc9b047e33be046c56c7045ad592044e3021043d53af04370225042f063b0409a9b203ef893903ec4e1803b66013039d8bc8039ca40c037b8987036ac18803652a720353253c031ccbe5030285c302f837d302dd727602d6b59702c3a51a02bc342702af43b6029260bc02862a770285c8da027a1092027125bd026b0ef8024a685701d9bbc601c0a2e701b36e50014b17eb0145ee0800fd4d7500e3454100bd337000b4ce0c00a6187500957acb008cadbf0041bcb5003ca10300296a2e0026efe0
  | 7, 1 => 0xa8682730a7e38a70a6cb8d80a61ec200a5779500a503fce0a35e04f0a2b19e90a15f3e70a106d0709e8b8d709e815d909d2cdcf09bba5df09a901a90998f671098f4acd09854898097f320209717e68094af262092ba0000929abb7090bc3260908571508ff05a508d7ea3a089a90f10891d3ec087bc6d50863fbfc085d631f0846faa1080ed28007fc343f07f99ff407dca6b807b3f6a507778738076ca8b507689f95072f7f9a0728576d06f3af7a06eb86ba06e6a5af06e1b52406e007f306da9beb06cb4f9006a7373d06a58873069ee05906931115067fba65067b72fa06702c4b0630f1ee062261d5061c45b505ff4b8705f27b2705e8b3f905adbcb6
  | 7, 2 => 0x1129b4bb111f173d1100ace410ffcc9c10fa400110c2f50510b4a9cd109d10ee10820ec2105b5a67105286ac104373431019c3b40ffb2b260fdc72e50fc78a690fc703630f3775340f00e8f20ef32bf10eda3acc0ea4b72a0e9bbe830e977a600e7c53330e5087eb0e34febe0e2613790e18e35e0e150fb00debac260de89fb60d757c760d65691d0d5866180d4eb07c0d1c85c60d16ba5e0cde70a10cd582ae0c774c3c0c7697f70c7135af0c6102920c60c8a70c18ba750c0a8b450c0222b40bfd43840be626c50bdfbdb60baf790e0ba052fb0b9faaee0b9a2f320b802fe30b6f40850b4d23150b37ca880b3753da0b0786ce0ac65b250a91bd830a891028
  | 7, 3 => 0x16ac241d16658c1a166030cc165ad6cc1656649f165248d9163d2d17161db57d160187df15ef054815e7beba15e1007b15cdc5e315c96317159bd474158ea45c158e7030157da31b152e33751525feb91525436f15245098151fd902150d896314e9bf2214de85cd14a557e014a27132148bcc92146ac20b143cdd421404aaa313ecef1313df42de13db80c413cf6c7313cca60e13b644a213870ab21380f38d137d159a13525e14132087721313846d1305d17812c994d31269369b124f981e12468c3812373fbc1234443f120d0f3e1205f30a11ed677b11ec4a0911ca90d311b5688e119b4df5119491301192bda41184775f115dfbf9115b715011452137
  | 7, 4 => 0x1c9b82401c7cdbcc1c748d341c71e4881c27c3031c1b4f211c0f84c21c0c404f1c03fc361bf5e1041bd8fca61bcad3701bbca6341b4580a61b22c89e1b0361b61aefe2661ae84c021ae187861ad7126d1abab8251aaaa2731a8ed1bd1a8af6b41a82b8fc1a42a17d1a4084d81a39ebfb1a20c47019f6988819edad7f19bdb68d19a027c119564e12191fe1571910df2a190d62d6190c087619011df918be3e00188ddd571883f6f61874ded0187148f9184dc4d1182d10ee181c0ca31815c0da18043d5a17f82e6017e67a6017bf34b4179f56e0175f864b175808f0173cff5e17115e691706d02816e500d916d9da4616c52c0a16c0768316b96edf16aed34e
  | 7, 5 => 0x2169b05721377e6e21352512212b630321028e3020f3be7620f2b3e120d7c66920d44a1520cd21e820bf63c920b904b820ae554020a9d5a320a3fdbf20917237208e2214208cfc252086e9f0207ba2a3205bea2e204044352022bf7d2015e9912014f6c6200418632003596b1ffdbfd21ff036351fd811c61fc528921f5c86281f0ebbb21ed15e401ebb6f221e9a3b961e54eed61e51f3791e4bb9171e320d4e1e2997161e22fe391e1458bc1e0e51b91e0bcd4b1df8bd821df416091df2033f1de21e2a1dcbd4a91d971fe11d6997a81d3c2d0e1d1043301cf51ab41ceb37d71ce40faa1cd9d5571cd19f961cbc460c1caf01861cadccc41ca7503e1c9e75a2
  | 7, 6 => 0x27893e3127805611275e42542759ad24274327e327240e7a26eb0ba526a7a47a267a268c26668a4326653d7e265d76572650a4c8262a02d82616ccf42608a2b82605cd0d2604191425ff2b8025fe02b425fbf88525fb628a25ddddd225c8bcd825c807b925b8ea7e25b64e9e259602d1251ff9a0250a137524dfa62b24b2ba8124a7126b24974eef248f15d7246cacb824115f1d23daaaca23daa7b423d66c0123ae3ad023a126b0238c1e28237f6d08233bb589231151c2230f3d0b22ee679722e8322522d4f880227eed502277646122732d06226f8be6225d151d222e29c8222d056d221cbacf21c8a7c121af3d4421aef5ac21833ea12182218f2174f911
  | 7, 7 => 0x2cc074d62cb24ee02caa9bf32ca68d6a2c6000622c2442da2c0bc31d2be83dee2bdcebf62bc41b672bb31bf82ba56a5f2ba14e5f2b895bc02b6ded562b57f9062b4fb9e82b4a4e572b41ce8e2b067f2b2aff62512ae9ebb22ae907422adb17f52ad287a52ac92e7d2aafe87f2a994cca2a97ccdf2a838c252a71b0ff2a6230c02a5c92ff2a1bc42929f8957f29e83dbe29e3487529aa786a293a71f92931c029290193c529018c1128e7344628d8faf328ccdb7c28c9e06028c747de28a985ec289e16f4289969d02891e9e228727a44284d8d95282aaa3b2822d25f28115a8227f0a73527e9a6bc27e6ad5c27c49a3a27b71d7427af3d69279ef905278b7ca5
  | 7, 8 => 0x31d1dc0f31d1db6931c4d86431bd82ed31980a4b3104722e30fdd95130fdb59830f8a76830e893b330d6ab4330cc821c30c1874830be633530bcf94230af243b30a4d5ff3096061d3084f21b305d900f304fadc8300cc54730096b34300855542ffdb8462fce003c2fa68c182fa1bc442f9746aa2f97392e2f8cd8d72f89382a2f822b562f4f3ae72f497c342f40f00d2f3605002f3496002f01caf22eea13e72ee83a8a2ec3067e2ea2529b2e62bb862e5b0b2a2e5488252e30869a2e2d98992de8c92b2de1a7bd2dcef4e22dcabd7e2dc2dfc42da4c5112d920e5c2d8fa4172d62ead42d4018832d3c4e342d2583f22cff58222cf5ce802cd3970b2cc663a7
  | 7, 9 => 0x38b37c9b388cd087387ce917386169bc3844886a383f0611380140bd378e14053786d8fd3768ce1f3762894336c96b7d36c2c61036b585e236b4cd4d36b1bf2b36ae235836a54b32369a158a367e9fd2366f70bd3652973f364a8554360e644d35d2ac5935d1a1ce3582d567357ec456352a871634ee810e34e5302834d99d8934b1ebf234a3be49349c32e334875c15347ab70e345b762c3455f3d3341521d833b070ed33af252d33a7fd0033a2557d338ca3333386d2de3350d0d33315346132efd1de32b0d2f132958d94329222e132865e7f328181fc327dfa053269850132607e9c323d584732385ea9322ea59131fa58a831e86e6d31db9e1631d5f72f
  | 7, 10 => 0x3ec2225c3ea6761b3e9e3d9f3e7aae723e70278a3e5784fc3e4b1ee13e47ef593e2525023dfd546b3df1af803dc4c6ca3dbcd7213d8a41553d7d44913d6d90453d45f12b3d459d153d41f7523d2edc593d0b30453cc844ce3cc318d63c763adf3c6f7c3c3c3bb3923c338dad3c2e3a943c2b97fe3c1464d73bf15eaf3bbfd1513b8dcaae3b8d52153b56b80b3b5279633b4c96d33af7f12a3a973dfe3a7944eb3a6e72be3a6dfa2b3a6769953a3f04ee3a3938693a15bdcf3a12801f3a0ea20039fd135939cae2fd39c4b5a939c3ebeb39bab40c39ab11f439886664397755e63976a0a939751d05395d73d2395d477e395cdeed3927368d390150a338e0a825
  | 7, 11 => 0x44f1bd3d44d1e47744acb68144a83e89448f31c94482dbe7446036eb445e0ad8442e6dcc442856a043d5c85c43c02be143865724437e632f437dd1d54361a93f434ed347434e2aa443442cca4336aed842fea59e42eea78f429820a9428bfec14286ca78427d6d00427afdc542671da642652395424d1e51422a4e424207394041fe401641dca50e41af948d41add9084173eeaf412de94d412a71bb4128b85840f764a340bc82d5407c8821406732c9406011a840560b37404f3bbe403f4462403878c8402224163fd7371e3fbaa9753fa462ac3f883c963f85770b3f6e21d43f66c3a93f61959f3f5a3a443f4384b93f3f760b3f3928bc3f1870c53ef44091
  | 7, 12 => 0x4a4c44124a1511f049ff594849dd75b749dc731d498c6bec497b7dc24974c047496f69e7496638ed495d7fa1495a959749597aea494dc8ea494aa0a1494a500e493c1125493bd0c7492e02a5492d7257491384b748f03d5148ee065148e27d6448be5a6148be4be248bd39c5488aaf3a485aadf0484b38dc48471d164842a79c483e998a481ce81547f4ffc147555d4e474f6aeb474b30ea474419f0471a17ac470c69ff46ec3db946dbfe3246c0e4b8468e74ce464014534634331746305cb346163cbf45f9c48845ec0c4145eb763a45b5c21a45b379fc4598f8e7459003fa458bae094575c7ca45639814455bb31c45553f884552fee74544f0674537fad1
  | 7, 13 => 0x4f7b1cf74f794c924f475a144f2366ae4eec50ff4ee6b9a24ebfaadc4e6f646e4e6507c84e52724d4e4888c44e4481e94e0ac3704e04f6154df743f24deb8f024dd8066a4d920e7b4d8ff10f4d745a754d7353e94d599d444d5727714d3068584d2bcbe84cdeec904cd089404cc975b84cafc42b4ca055284c9c28014c999c884c958f244c905d3b4c8d97b04c87408b4c8404be4c83a5fa4c6437ef4c5d378e4c5619084c55cdc74c4da15a4c3c8bd24c16ca034bea8d404be803844be2eb4c4bdef1464bdc2bbb4bd606374bb054c54b4b224f4b49022a4b1ddb444b19e1294b16c5504b0f9b704b0b215c4b04e2a14ae07b7b4abd17144ab3b23d4a77870c
  | 7, 14 => 0x5594c92c5566d9d9555b078655590d9a554d3e565539e7a65517ad0b5506e3675503964854ff352254edeb3854d16d1a54aff8ce5497707f549072755476faa35442c475543448ec5422d80d5410e65d5406d71e53fe502253fc7ba753e2c52953b74a9a53a4f46553877f18537e628e532037405302960f52f635d452f5349d52e892b3529eb812529265b75283bea7527bd512523518725208a87851f3d5ae51d60f3151bceae651b27c0b5192d435516870d551413f6d51326014512a4ed85123498050e58228508cb812508636e150546cb050495e42503ee0055025c54b5020cc4350145d9c4ff417044fd735c54fd4703a4fce385c4f8217a04f7e7cf4
  | 7, 15 => 0x5be9bf4c5bcfa0de5bc1c96e5bbbe13e5bb5aa935b56835f5b50d13e5b4549cd5b2f385c5b21f82e5b0e71645acaf7bb5ac5f2ec5abeb49d5aa9b1995a659f515a3f1ea55a25d2055a1f30785a1bef285a0cd1305a04736659fde2ca59dd02e559c7dc1a59b96e7759b0721d59936b9e5973576b593190ac5911a69158b753e758990b0c5889655a586e969a585f81d5584349555843081a5835900e5821f3d65810bbf357efe95c57e3f66c57896fd05785f1eb57105f87570331b856e1778d56cf2e8f56b5173b56b3e7e056b3893556ab2ee356996fef56903c2056515fdf563cbfc755eca32755e8acb955e5f96d55cf124055c9a3d555b87fe2559ae243
  | 7, 16 => 0x61d7e5dd61c4ca096183c21461824b9e6176ff936150bc8e612363dc610723526105ed1760eb032f609c33b86090e5c3607c51dc606b45c560601bda5feac0205fe8db155fe1b2e85fd6473d5fce97245fbf91bb5f90ee575f57bf115f4173ee5f1587a85f13bdfb5ef789045ef28c9d5e7eeda35e7a70745e21f32a5e20bb495e12b3985e087dba5e0842b65e0501665dfe5fd95dfd2e695de5ef405ddd22a35ddd122b5dd98a345da550395da366f15d8b50955d745ae15d448e255d3e28165d378f395cffb3df5cf3b5ca5ca815a85c9683485c8581a55c7888225c7829765c6f06355c4423e25c3cee1c5c16ec3d5c09abb45c08ddbd5bf9ce315bf34b49
  | 7, 17 => 0x67dfa94067d0742167c25a2a67ba188f67886c83678286006770f194676ab94367626fc1675bbe4b67480a9866fc8cd366e9484066e73e2f66cc1280669ef612669225b26689ded76681715a66769177662ab7876602c52a66028f3c65f834e665cb6ba365a3f96a659cd13d6569008f654ca819651fb95b651a5e0d650c761a64e9940364e7d4c564e4a61b64df1eeb64cfb05664c8f191648545f6645d12ab64271bc1640f48356401096263e67dd563d7187c63a10d95639973c2632f3cb56319bb1d630a18df62f9466b62f2ad8e62e9a1cf62e09b4262d1bbfe62c3733962c2cbd062b1cd7f6248593a6236c44d6227006461f1b53461eaee6b61e77217
  | 7, 18 => 0x6ed607c66eb7ed136ea2cc196e9a90b96e93a4626e730c246e4858996e295eb96e22980c6e1219f96e0351376de78ef06db9b56c6cfe579d6cf638bd6cf4bea56cf2dada6cf2899a6cec92016ceafa406ca2f2a26c895a616c8448876c5f0b096c55282c6c30ddd46c2baf5e6c0ef7276bb9b00a6ba464f66b8bccd76b828e3b6b7f01cc6b73e6246b34f9f16b3104636b1de3326b12ba756b0f69a26af397156ad57c626acac4746ac56eb26ac05b686a9942516a71bd546a5d6d8d69fc764669f7c3e869d744bb69cebe9e69946483698375266974e5666912fe9568fccebe68ca457668c9207468c8312968b22107687dea256875f8cb6810f87c67f86621
  | 7, 19 => 0x75517b82754a76b375421adf7522dad374ffc07c74fe44c974fcac3d74c24d2f74ae44da7480cfe8746f70fc746f14e6746eb095744b2fc6743ee0ce73c3faf373b41ee373a2ad4573631c9173405c567318b35072d5e80772bce2ca72b66a1272b15712729ab36a725c1e6272378e61721a85c3720bcf6a71d18b3771b9222871b813667199e6aa717a4b487170b8117154a61b71545458715367b171483d0f70f0696570e66c6970dfdc7e70d40c7e709007b3708f8134708c04e070833a4e706a167b7044a6ce7041b6be703e3a6a703d20ac702f26526ff1abaf6fe18a426fe02be06fb99b076f61bd9c6f3caa386f2fc79b6f14064c6f0d31046ed9ebf3
  | 7, 20 => 0x7a7e1f3b7a7d51517a33cbf27a219d0b7a18cae87a12264779fe75a079f6d08479f31e1879a807f879700894796ca7a07966c62c7964f55f792cbe247929a6147911f3f07907e91678d1f4b478cfeaa478cf450c78c5d11c78af36c178a679a978975718788b6b9d78860f82787d85aa78756459786ac26e77f5cd5477bbc10677a1618777967ecd7791050e77808246776d562d776b85a17760210e7759196a7756b3d07753971177353d2377210dc97708e95a76feaf8876f2570576dcffa076a18abe768628ac7679e2cb76436b72761b003275bcc55b75bb765a75b65fd375ae762f759a8417759330d2758df98c758401bd7570a549756ed0747567283f
  | 7, 21 => 0x804e43568028538a7fa2c0f47f7890767f34ac6f7f16c98d7f0d5c5f7ee2ae6c7ec6f2887ebd748f7eb5b3787e93545f7e8a63617e3a8bc17e1cc0b37e1af66f7e09bf007e0913087e01dd267ddf644f7dd0fff87dcb54507dbeb6377d7f39fa7d6c15fc7d65569f7d5c7fdc7d4e079d7d475ee27d4424c07d36dba77d2cd0197d2177ed7d1437bf7d0eb5667cfd474b7cf9946c7caee35a7ca2f66c7c8e66227c5e952b7c5e48357c5a822b7c35fc257c107dbf7bf7c5337bf5e21c7bd4fcb57ba4ee717ba30c417b7562417b6994847b4e4f277b4e07a07b3f20127b35e3317b2a396c7b2246947b205a2c7b1a1ca07af082727abe18eb7aa2ea437a9af9cf
  | 7, 22 => 0x848f9194847892e484554d61844e253484408b86842f58ea842ce847841b5931840328a083fff40483f14c6a83e9904a83bdb7d783b5fb2483b3d10983a8ae4f839770f68395fa12836bd5b0836a57f883631c4283420aeb834163da833ce7a08334e44f8327345183203149831cc3928319158283044c6082efcd1082bc655a82a48f0e82688dbc8268524c8266625e82649a2082517189821ac3468215a0808211b84281b2137381ab1ba081aa4a1781a8115581a4018581632176816145a28159c9f08142ead88141899c813e4678813bbc6e813827468130b352812d36fe80f28bea80c26a0880b062338096d1e3808c08aa807f05a580761e00806297bd
  | 7, 23 => 0x8986d05989791292897095a7896d434e8961623c8959ec9e895177728949df098928276c8923114b88f805f588de689b88dc4f8288db1f0e88d88a2d88a91eb68889514788856b3a88816c498850a225884293a588100a5d880cee8687f7e5ee87ef607b87bd0df2876543ae875bae168709dc0086ff344386cc72ee86c9ad6386c4cffe86a57798869ed60b8698f625868ac88b8687d549867d885d8676cf7186543c5d864a57048647bd1d8645f2558635618b8611d76785ef033385eba8d185c7cf0885ad787d859142d4857a9b808576cc73856cfa65856331c0854bebae8536f97a852758b68505c93884e66f2484e0a4b384d1ef8584a63bd984a2a973
  | 7, 24 => 0x90f0952e90e9361a90e37b6190dcb83e9066cae3902b9f3f901edd428f89be728f5a87fa8f5371058f4736618f235d358f212ce38f15c2b78f15abf18f156fc48f0c51aa8f0a6bf48eef412e8ebddac68eb9fda38e6aeefe8e51afca8e446f9c8e1bccad8e0bc07a8dfdb1fa8df9a34c8de891008dc931fe8db185918d93fd858d69410a8d5841f38d4c72af8d44168d8d391bff8d32f1478d31ab898d2a907c8d126c0d8cff7a538c5bedf68c3f7de58bc23f968ba7fbe18b7232308b58077c8b313f378b2c5d868b27fb438adaba358ac43c358a960dca8a87e8498a55d2268a543bd98a344baf8a21a6ab89fc154189d827e989d173e489b4ce24898c180c
  | 7, 25 => 0x966c1a70966738579631d63d96150724960ed4269609982c960312b095dcf3a895cb81c595aa988195a3c70c95962b7395738f3a9564ff679555fc96950e8f5a94f59e5e94eb329394e3145094e048fe94b35c5a943f0d86943e2f7c9408121693c53f13939eb107937bc7e49366e3c2933652cc93358ca09334d6a19331cd6c932f1741931838199309bfda9303171f92f47ab592cbdb9a92581d029254013c9248a434921a0072920711b69201595291d10b0191c827d091bbdcff91aa172b919a97cf91945fd99162ab09915194519148ac6d9146956391462c02913b08ea913362cd9126fbd29113a2ba9110daea91109a7f910866ae90fb7e4b90faa972
  | 7, 26 => 0x9bc0095d9bab27c59b9919d19b8fb2109b875ffd9b78c7539b680f909b56ddee9b0e5f319ab2a5309a8db0ae9a8d30b19a61f4169a5d01ff9a552cae9a1ae87b9a0adbb49a06c13999ffa31e99facf1d99f0740999d39a8b99a96ef699a3ea32998905879982f66d997744559964da9a994f0535993fbe53993a630599229835991a769d9916efcd98f6b6c898ede31198deb09c98d142879886f9ef9878f881987606ad9876011e9846992d98349cdc98283c37981f8bc4980233ce97cdb1f897ad9c0c97a7e280979656a2976dcbb09749932f9748622597332a149714bc0197047a5c97014a5796ec295d96dbb83896c3850396908a20967f0342967128a0
  | 7, 27 => 0xa23591f7a1f52c42a1f04adca1d88848a1d49452a1ca1c46a1bba7cca1af4b50a17cfcbda17419bfa13bc272a113d58ea0fc0317a0c97d86a0c6f477a0801229a0761805a020cf0b9fdc60179fabd1cf9f8d98769f73db939f7086619f62832c9f473ef19f34cacf9f2f26c99f2e7a269f28fb8b9f1a58fd9ef5815a9ee672889ee33ce79edce2429e9bcccd9e4b06549e1e2fe69e0187559dede79d9de7e4dc9de3e15b9dbfc3e49db3b2ca9daefebd9d94ea5e9d68ba619d6834e89d6134479d3bb7589d1cd3b69d1992669d12b76f9d1299bd9d0f26c79d0baa739cfce74e9cf785229cbc98229ca0039b9c8253ef9c6925139c5871cf9c2e87b69c0dd3d3
  | 7, 28 => 0xa82e5aaba7f0e008a7dcc229a7beda6da7b04a97a7a959eca7a34756a7501816a71a47eba6daaecca6d67604a6b7216ca6a4e888a699e0a7a6971700a67bea5ba6672961a644f92aa638dc61a616e4bfa610798ba5f3d264a5ecd2b1a5e49af2a5d9f735a5b7b460a5a23351a59c86faa52edc54a52e01a8a513dd9ba4fdc4b4a4d55030a4cde5cda4a026aea49e2640a47572e7a46037bda44f2b4aa421071aa411b0a7a40160d4a3f43a8ba3d65963a3c6529da39daa41a399d6f6a38c8de9a38b0130a359989fa3556107a3397c00a31ddd0da3120dc9a2feb719a2ed63c6a2d7f20ba2d4b0bba2d128c4a299a634a294f7bea257c8cfa24894e6a23c6f93
  | 7, 29 => 0xadf88a58adf4e34bade460c9adc0bf04adadf1bbada54cd5ad97e07ead3a037dad3007c6ad17eb54ad062a91acf5c393acda571bacbeb1a5acbd1471acaf05f1ac9d4b7eac80ebedac65e7a8ac5c4aceac5bd2c7ac523555ac2d1129ac0fcd90ac013418abdbc5feabc91156aba17a17ab8d39dcab790feaab739c09ab5f7f49ab53afa1ab392a54ab2b35feaafa63baaaaf3a22aaad788aaaa477dfaa5056b2aa34e810aa1d5a1ca9ef7099a9e9659da9dc256fa9cf8fa6a9cdad30a9cc75e1a9c70475a9c19100a999d69aa964a337a954f54ba9430d46a93de178a92d13a9a92cf8e1a9287ba8a91738cba8f94be6a8f144dda8ddedc8a868787fa84c7657
  | 7, 30 => 0xb4098ec8b3bfe351b398956eb374fb76b36ab6fab35a91ceb350a29bb34a013ab32dd002b2e6f780b2e488ceb2e14902b2df2d80b2b73e45b28eac9cb28ace4bb2754e97b21ad128b2115aa0b1ea7882b1c98c10b1a32fb5b1935d20b17be717b170af62b15d032fb12eba5eb125e16cb123c7cdb0f31319b0c7f7c4b0c2fb64b082e866b06b73f1b044a1abafe89d7eafdf39f1afd6c359afbdde2cafbaf55fafb46ae1afa095e0af7c2f46af702828af5b809baf52cb6aaf489187af2541fbaf1ad6b3aefb7690aef18a41aee8334faedc33f9aeb1f0d4aea20834ae73f8f6ae5030dbae42d19aae429fcbae3a189dae322b3fae31beeaae31b906ae301382
  | 7, 31 => 0xb8f1c043b89a4bd5b893aa48b88eb957b88b3d03b87e39feb84bc6d0b8364a28b7c8b347b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb7709ca2b754e947b753c938b739b4d9b72f2cf1b72bcdb7b71603e4b7071ed1b6d0dfbbb6c626e1b6c19e31b6b6cf90b690892eb6595b28b63473b7b60c7992b5f8b825b5ece8e1b5d99231b5c738d6b5c72fceb5b6ba14b5b29e4eb5ae0107b5a4d64fb5a3bbd3b5a3a737b599ab0eb574d8fab5678a0cb55e57c8b55bb435b5582c3eb54488cab51290e2b50de9bfb50cda0bb50a61c8b4f05d68b4cd11d0b4c678f3b4b13997b4ac0da2b4a22ac5b49f0a9db48598e4b47ea17ab46dded8b45d2689b44b4698
  | 7, 32 => 0xbed35d5dbe455becbe3316a8be14056cbe106f4dbe001364bdc78934bdb67b22bdb248eebda6d551bd816734bd7c0a4ebd6fdd6cbd67066dbd49aed6bd492427bd482c64bd339cbebd166e26bcf6d852bcac7970bc8cd5b6bc7cbc86bc62989dbc53f60abc4588b9bc42ac35bc40f28bbc2d3522bc1a0e58bbfa41b6bbe8989fbbe2090bbbc864ccbbc40b66bbc3745abba7e2a8bb9e36b6bb907953bb8d5eefbb881878bb70eca8bb4387a2bb3418a8bb33d263bb119da2bae4bf4cbace1b3bbabe8c3abaa380d7baa00935ba7e2584ba51b58aba1a5619ba0ae387b9ef2732b9c83264b9b1511cb9a4f6d3b966b376b9509c4ab94cd0e8b9375b9fb9012b50
  | 7, 33 => 0xc43be9b6c42598aac4083ae5c403ad38c3ede37cc3b5201bc3418c63c33b081fc33afd29c3246cf4c313fc70c2d18c7bc2ac82fec2a9caabc2a30e25c25a4aa1c25696b2c24e5a2fc248e519c2236c9fc21db6f2c219a844c1ef4465c1a9f9e5c1a7f180c1977e3bc1894602c18604b2c17e92afc1609695c15d3254c1275bc5c11c134cc0db97f3c0c99b53c0c5b77bc0b8bcd5c0ad224fc09c8d01c08bb878c05b6139c05413ebc047c27ec041c7fec03e47a5c01f28a7bffe1095bff9f808bfe32be9bfd91259bfb78c9abfb53233bfa099aabf9a88d3bf96f89dbf7ad17dbf6e1062bf5f408abf55ebf3bf3fd4d6bf2e94b3bf2df6e9bf16cc31bf127549
  | 7, 34 => 0xc90df1b9c8c84686c8af9a56c8a2afbdc89a8419c88d7966c88abe90c87f4718c871f6cbc861f688c82a35d5c81d73e1c80901c9c8064942c7f61b65c7e7b523c7dde41ec7d6f5bac7adb006c7696402c75404f1c7383d11c7211be5c6ebced0c6ea729bc6b66a53c660c04bc639282cc61e73d1c616139fc608ab1ac5fce653c5f95e5cc5f8d7a5c5f63e88c5d810bac5bf63e6c5ba0898c5a1fce2c59b4121c590bfb9c5809079c579d2b2c5687563c56630fac55bb7ffc55a2346c5469705c5464492c537b917c537b708c53766f3c5321e52c5186684c4f5ac40c4c92326c4a1cf13c490a242c4852277c47efdb2c465a25dc463f80ac45d8058c4497720
  | 7, 35 => 0xce3ec4abce2a00c4ce229952ce183ed9ce143b7dce135fd6ce08cc85cdd53e1bcdbe22e3cdbd0c68cdb5eb8acd97494dcd955fcccd846b84cd679067cd3d5fe9cd2dcdf1cd2b12f3cd2a2ddccd1e72efccd6c374ccccd2a2ccc34049ccb0237dcc8bc1fbcc88d239cc700e40cc6737a0cc669e25cc5fad97cc56fdb1cc493475cc478247cc446739cc3e4f03cc2b7762cbc5e90bcb9fec7acb82671bcb7526edcb66181bcb48f4f9cb214f4fcb176c72cb03894ccad384d9cab00f5dca6ad993ca67c5dfca5ac2daca3cff01ca299d24ca148ff1c9f7080bc9e741a6c9dbe0cfc9da876dc9b8d592c9b4237fc99c7949c98e3e2dc96865f5c945605bc92452be
  | 7, 36 => 0xd39c51fed3984e2ad3628d8ed323907bd31ed56bd30e7a80d3085275d303e4a1d2dccc7ed2d5c605d2c617f7d2bf91f9d275bea4d240b5b8d230cccfd2218c4dd202a09cd1ffc9acd1d3c1d7d17678aed16d7dc2d168923cd140a754d130158dd10f2d3ad10c8ecdd1012d1bd0f9b3c2d0e8f49cd0d19668d0ced0ddd0af28cfd0aad1dcd091563ad064c7a3d05e2ec6d0563805d04e8caed045cd86d02cc86ad02833bad0100f4bd000c238cfe00e55cfdc54c3cfd87c68cfcce651cfb91ec9cf6f4511cf64d7cccf57979ecf4d4a37cf304b41cf03fb04cf007eb0cefcf6b9cee80324cee280cbceb75b5dcea14582ce860bb7ce85770ace6cd0a9ce43d518
  | 7, 37 => 0xd84cc917d8495b0fd8465216d8211faad818a4a0d7f715ffd7f3419cd7dd3e8cd7d96f2fd7b762f6d7a4dddfd79fc674d791f789d786c149d74fbb92d74b9fccd744fe3fd739dc77d7377236d72631afd723b091d71006a7d6ecf6dfd6e6c563d6cee20ad69cffafd670a0d3d66a4724d64c5e49d633f60ad61e9a62d615db57d6076318d6037abbd600bbaed600ba5dd5fe0f03d5f63ab4d5dd21aed5d8c46bd5cab0aad5aab7c9d5a4643dd582a74bd56ceadad5669d3bd517a3b0d515bb5fd4eb6a13d4cc00b5d4a41cafd45ecb3ed4550fcad43ee6d4d42dbc0fd40d082cd3e96be5d3e51f19d3c7b23dd3c73abbd3bf3db6d3bef083d3bbcba1d3b1d570
  | 7, 38 => 0xdecd7d82de547bccde50faa1de096a95ddf1c139ddee81f2ddbba01fddae5ff1dda7b50cdda2ff2fdd8c6fafdd5f9754dd455094dd42a0f7dd251c3fdd1950dedcf8725bdcae06e2dca5f28adc9f5b07dc8ee90edc3e8f5edc2f9540dc203b73dc198727dc185a64dc16dd87dbef145fdbc2816ddbbe72bfdbbbd8b2dbb49797dbb34838dba99926db8828b0db57c61adb2e107ddb2656a1db205071dae8fa02dad9b0c3dad6d1dddad63e3adad2c205dacbd15adab1d0d2daa84752da9b2f8cda706628da6b6eeeda576289da010b13d9ec8cf9d9c529f5d9bea2ced99397fcd969bdaed9541a87d92f797bd8c49050d8c02ba6d8b3a6c1d8726130d85b6b91
  | 7, 39 => 0xe406020be3fe676ce3d9d697e3d48edae3ce679fe3c4c299e35afae6e353018ae32c2062e3240b5ce31ab5a9e2f11c14e2c2be6be2b390b0e2acace3e2a5312be2997e16e293de15e28e07fae26e299fe2326e0de22c6feae2269ec9e2225662e1e899f6e1df7134e1db59c8e1d9f1d3e1d7d1d1e1b70465e1a96f2de193e6c9e1923675e18df45be182e072e13de105e12bb335e11eb030e11b01c6e10e2e7de0f8803fe0efbecce0dd078ce0d06929e0cf0ae9e0753ed0e02fe6a6e02ea024e0277a65e0268d43e01cd84ae01c9ac7e0183b01dff0c459dfdf8bdfdfc005fcdf7e4a35df71e8a8df669d13df65bab4df358e02df1f8867deea97d0dee5cc80
  | 7, 40 => 0xe9615dc4e95de944e95d0352e8eb90d0e8e23e30e8df48b8e8d515bce8bdf12de8b9d05fe8b96856e8b66f58e8aaa14ae8a85c02e8a59ddce8975068e88dc7cce87e4c4ee857d366e83f33b2e82947f4e7f9ecdfe7ed8c62e7e1bd1ee7da129de7d186bee7ce666ee7911db5e7889a4fe75d9edee73c13c8e7014dfae6e9c486e6cc7cd7e69d1a69e69c1567e668c321e6422b07e604c103e603d098e5fdd998e5ef5695e5eb0704e5e99108e5d3c32de5c35f4fe5ae792ee5ae36e0e5abbc3ae59bc692e592816be58bbf71e575d4bfe574d706e55f3bdfe52a800ee4ec037ee4d7559fe4d3fea7e4ae3a4ae485ba91e459506ae453c108e44858dae40d0bf6
  | 7, 41 => 0xee08eb95edceb31bedc55d3dedc280a3edc161b4edb5ee6dedb54efbedb4ffc6edb1d2a7ed853575ed784389ed772186ed565736ed489653ed1ba3cfed145c1aecdf4bdaecd6a87fecc85af6ecc76e41ecc76811ecb0f16ceca061deec8630b2ec84cd3dec4e636dec48cf8fec1a5c24ebf66933ebeee81bebc656c8ebc47e3debadf6cfeba62559eb8a2c20eb7388ebeb6727f9eb477ce2eb3c8130eae07d5bead661acead19e9beab89a10eab87239eab46117ea7fb8f7ea74a873ea72a264ea5ac554ea59e22cea4dbb54ea2a57a9ea267ae4ea010cc7e9f35729e9e33d5fe9d6bf0ce9d38161e9d2a346e9c8c069e9c7d1f7e988f496e984d8d0e96eb876
  | 7, 42 => 0xf3c09ea2f3b7e2a4f3a0b23af38ac399f383f695f3667e36f342bbfbf31fd969f2fc3cbbf2d5091bf2cf0fadf2a68522f2a5904bf29d48ebf2967310f270447af264f621f2467e6df234ecb7f21c923ff1fdc921f1f919cef1f7d9c2f1ee5b8bf1eb37aef1e5d68df1e4141cf1bd2ebdf1b65035f1aa0670f180fe26f1804b39f1797b3df12f6228f0e6f45bf0ca90eaf0b3f493f0a4b23ff092b589f05630cdf008d9a9efd50b66efc08131ef9277bbef8121b8ef5ebdf8ef55f99cef393e75ef34c5afef2bee39ef0bdef8eee6c40feec41471eeaa9cb3ee9f484bee9d5c85ee994dd7ee936416ee5ea42fee5d2287ee5c41c7ee587d50ee5747ccee0f2c2a
  | 7, 43 => 0xf8b68fc1f88aecd1f87c35dcf87247fdf8652d4af85763bff853e3f6f8534844f8452433f7fd7f57f7c7322ff7ba4c32f7b43823f7aedcd5f7ae3510f7a0f4e2f79fce03f7826cdbf76bee8ef766e720f75b0221f7481018f72f5007f72cb833f724aca4f70d37abf6ea807df6be1b59f6b5523af6a942b7f68ac326f68800fcf6685a38f663872df65f197bf64e45d9f6316362f5fd26dcf5ef30d3f5e039d2f5d119b6f5aa601df598c0e6f53ae9b1f527517cf51b9b1bf510cbeff4dc82a0f4c72f4ef4b8e350f4b52652f4abbd70f494a606f48dc47df48935bff47c8197f47418e3f44aa8f3f4264e6df4216b0bf3e928d1f3e90995f3e65ab9f3c522d2
  | 7, 44 => 0xfe2600bafe204b9ffdcd1781fdb433d5fdacc1effd9c6aa0fd903369fd77de46fd5aec58fd58b0bbfd576461fd3b8b21fd1521c2fd0886c5fcce3241fcbd0637fcb2b799fc792c06fc6db308fc6a6169fc671ccbfc64944efc5fb3e8fc5978d2fc4a3acdfc38c45cfc25c9e5fc23788dfc09642efbc7885bfbc1fe0ffbaff0d4fb9fd784fb914d86fb64dd8cfb44f4a7fb3a3182fb394d56fb160008faf72a31faa06856fa824da3fa7ade33fa77f12afa73d564fa6d2ca9fa6a700ffa479e7dfa16eee0fa03ea7bf9f6ba5df9f3480af9dc8960f992519bf98415fcf97bbcf7f976400af9573119f946cffaf928661ef925e562f906bdb1f8e643b8f8e4b3ac
  | 7, 45 => 0xffb09ff9ffa3360effa0c399ff91ba4cff8e5b83ff8e117aff797c13ff71ab92ff68985bff5f3e72ff5593b2ff54216afeff169ffed7e13afed01455feb05e48feae41b9fea131e0fe8323fafe6a0aaf
  | 8, 0 => 0xce9471e0cd5cba30c96cc030c7be21b0c5d09e50c51f0e90c3965cf0c0d30c80bfe0a830bb540450b0609310adca4e30abeb7b10ab35a530a944c7d0a7c280e0a7b81a90a79ceff0a7084620a6e173a0a6775ad0a4627ff0a39349c0a332f510a2c15650a1fa6d609de22d109b19a3509362f25090539cd08ff991c089092cb0833f08107778738074f616d072f7f9a06f8520306e1b524068504fc0681adb40630f1ee0542e9eb04d9263804c06354048b09aa040b5797039fa6b5034fb32f0335e21d030b9f2e030285c302c61e3b02b2e7c0029f3d0302364b0c02211b0c0207384501dbcf080149a9e5012c952501203cb5011ae94c0028e6e600274461
  | 8, 1 => 0x191da051190c087619056fde18f6971718d249fc18be3e0017d0b1b817beeb92179e92531795e89717483212172f8364168f19c1166078f415ecdf7b15c9f8f41526407d151fd8b114e4c63814d8760714a557e0143b447a13f1825713e03d4013d5d67113b9b29913a62290139e092c1398ef50137eadc713741cbf136e7e0313525e1413172ba712afea6012859ef0127e084312621fea12125046120d0f3e12034bf411f56dd811f2fca411aa665d11a74fbc1134d98b1133706110fb98ac10cf47f71081f41a100673930ff72b020fd78a7a0f8b0a810f3fa5900ebf39420ebc67fb0e6e27760e5087eb0e1ba54d0dcb36fc0dadfa5a0d7d6c860d4b7f02
  | 8, 2 => 0x279ef9052788a41f2770017727335ae826e82b0126bb1858264ef7d7263c19f42629e4ba2617efd5261184d22603f20d25c7729b25b8ea7e2592bbe825050bbd24b7414724582c8423d66c0123c8f7f12386ef3923511c7e2337f35b22e9472922e2f89f22cbe4a5224ab55921fceae3212b6303211ed87820e76f1520d7c66920d53b2f20d44a15209f67772073dbac1fdcceb81f6c42e51f598dcd1f233dd11f1de2f31ee09f861da0ad9c1d6cc1251d48f2521d29cf891cf51ab41ceb37d71cb620801ca7503e1c726da01bfa5e071bcad3701b7a5e6c1b2c93f61afe2ed51ac0a6871ab270b81a8a871e1a69146e19d9378519cec22119adf713194af0fa
  | 8, 3 => 0x321af59831fa58a831e4c1ee31caa44b31b98c5b31a90883316461b031579351313616a930f8a76830ef0df930be6335304d10ac2f822b562efb36e42efa42272ee480802ecb0af82e8161812e5ad0f42e33970b2e1d54c32de250752dc2dfc42da4c5112d964cd22d8fa4172d8ab2772d85324f2d616a342d3767d92ccb26342ca68d6a2c76797b2c54b4db2c07c3d52b7606152b6edaf12b61d0852b1fd4852ae1f8ba2adb030f2a92cbe42a68cb132a56ef152a4383fa2a23fcd82a134ad92a03bd0c29cf964b29bd37e229ad3a94299e18fb292cd5a028f77bf628e43b1e28d33cda28c93b4a28c7ba93286ba29d283e128927fb74ab27e9a6bc27b71d74
  | 8, 4 => 0x3f2081f13ebff62d3ea9d6383e8e344a3e70b6583e26646d3e110dca3d4653de3d421e443cecc7523ceb48163c82caf53c1a0eb13bef7fd43bec44403b6409d33b6203c23ac240543ac0c3fa3ab903833a9b4ae03a4ff2593a4adc8f39fd135939c157c739a231d33958a0f3394fb8b4392c4c5d38fa1ff638e1339038bf936638b5980338066d96379bce51378e462f37839df337599ab23758d8c136c21e2336b8da2f36703f8936650291360b263135fd664935d682b235a63ddb357b37053570ed58351f28e73517af4534f2412834ee810e34875c15343d60ba3415ef49340a2dc333fa8a6f33af252d3380ffa732c6f13132b0d2f1327bf053326090e2
  | 8, 5 => 0x49d14abc4982a83a4974c047493fdda948f2133348c49ed048be4be248812873485d335648262bfc47fa03ff47e83f4847aa8650479eb2bf4750e8494747e7a84732c7a14729fcca4719203d467d24f346710d20465f8381465611ed462e36a1462a81b7460f732745ec0c4145c4a49d458bae09454ab35b451c491b44a1f9124464ac9d44542e9c44474d23443d19be437dd1d54340ea8c4328eb01431145a44273a13c426ce242423aaae8422334834210a9cf41dca50e41ce8a6741bedf3841a5e610416b83fa41579f7d4129e34b41270551411db98440c24e1740bb7374407127ea404bf1993fb6052e3f96d4a93f6bf1183f3c68383f2f8ff33f22939f
  | 8, 6 => 0x57273c375709eed657071c3856fbbfa656cab36256bc14ea5628883b55b5695755802c59555817c955432b3054faa4b654c4023054acda405497707f5459f5dc53af9a6d5398c6f2536d36bc53203740530624a652f4ce4052d9dbb352c743405288adbf528778155259d3f6520cb61851e8ca4851b693ab5184b15050a4bc874ff417044fd860234fd5168d4fd261444fb656414f47666b4f3dc68f4f2eb7bd4f23b3f54ef8d9b44ee79c974eca5aec4ea4dd984df743f24d8b8bdc4d654bd94d6518eb4d625a1e4d1f0d0a4c976bcf4c5619084c197ce34beff0934bb054c54b8cf7014b7de2204b68370a4b4f885c4b1a6c944a91f7fa4a46c8134a3e1242
  | 8, 7 => 0x61cbcfb861c4ca0961aab76f619d587e6176ff93615fcb71615cecf961437d3a6119ebcc610b409960de9ed75ffebdc45fe8db155faa0f485f42f66a5efb95e65ed814615ec4e5225ec0a0d45e7a70745e76f40d5e46c38d5e2929975e10b92b5dfdfb1f5df314645d5a6afc5d2578a05d220a4f5cf92bd15cd9d4965ccd19515c99a7b05c83f2055c240b335c09abb45c0969285be9bf4c5bbbe13e5b8e454f5b4549cd5b104e755b03cc9f5b0107145aec5f875abc8ed05ab837c45ab1743c5aaf22835aabb59f5aa50f235a659f515a5db14f5a3189ca5a04d7e259e3bf5459e10fc759ae26245985c237596d879458d9d41758afec955843cc14583fe4dd
  | 8, 8 => 0x6ddf9bf86ddf391b6dc9ac696db13d6a6d7021b16d4e497e6d0443e06ce1db266ccba2d86caaddd26c9dac1a6c7230226c6fb5386c3fb0cc6c2af9786c21c35c6be756ea6be59fe46bdfc9916ba5f3e66ba28d866b6945db6ad2bbe86ab65cf36aad1ab569f4777369a020e96990f250698745fb694327da692341af6905f1de68fd01ac68cac9576810f87c67f4ec4c67c38335679d2e7c6718f76466a00faf668492776633c4bb661c891c65a9e55465a3f96a65a07173659bd6d46589e6d0657e3cb1655ad61765386bc5650d018564f452d764e74fd264bf7039648b31c7640b0b21632f3cb562f571bb62e4a8246256236e623d59bb61ef8f4561ea5a3f
  | 8, 9 => 0x781bbe8877f911f877e7dc9d77e702e177d5462577cf2def77b1a9377780824677666fac7761408c775fe21d7703944876f5200b769239d8768099a47656ba3b763302ef7610422375ae762f75a3384475846a7275799391755088bc7546e97a7506df3b74b531aa744b2fc67433b9e77432ac4a74202eff741e5852741b9d7c73f5bfea73f2d57473effae773d6544573c806ee739aba4d72f0848b72de8bd972ddcc4d7265fc277261ed79724be98d723112c271e3484c71d18b37716e180b712eded37124643071219ea5709f29e0709007b3700d6a296ffb47d66fefbffa6fed42076f18262b6efb5b9c6ecbe70b6e9f6f316e4858996def1a866deb298d
  | 8, 10 => 0x8269d1828245fc6c81a96b4a81825f16817a4a49814eb243813494a080f8674380bf2f298096d1e380761e00805cdfa18059a2528033a9f38028538a7f7890767f4e6f717f4caa8d7ee8f9c37eb1fcf27e6dab6a7e66cd0b7e64327c7e5546467e439ce07e29b6107e29734e7e22d36f7e1902957dbe67387d7af2fe7caee35a7cacc4a47c9d6db97c6652a27c5cd0ed7c5139427c35fc257bf5a68f7be7163e7be224367be06ce07ba151157b71e4607b6994847b560a617b4f81ea7b34b1e67b0410d47adff66a7aa961167a915ed17a7d51517a72d5957a4a86af7a32246e79fe75a079fcbc3979eed83c79eac4a4796de2c778bbf1df789c2ad678684b4e
  | 8, 11 => 0x8e446f9c8e2a5d028dbb17a38d8d8c8c8d7050208d6ad0bf8d3fc2168d2ca4e58cf9d90f8cf5db518cac0e998ca131358ca08ee28bfe1f158bf9ac1f8bf8ef468bd5dd3d8b44b64e8b313f378af699a08af104c38aebb8cd8abc432d8a80765f8a59084f8a31c0758a2c30a989e55ab8896abc1d891d8b73890870db88895147887fc317887d9a7e8836d17687d44ae687b9792f878f7c00878bfb77873abcfc873a781287229b2986b12f5d869920c38679d8ee866a8faf863e8dca863dcb34862c0e7885e9baae85d2e5c485618e77852a6cca84a4eb09848e733984554d61843c130383f51b8583a7510f8379858d836bd5b08335bccb82d244e082912c53
  | 8, 12 => 0x9a1ae87b99f3538199e605dd99b0d3c299563c299953801d98ede31198a02c339856c76d980b9786977ecc119749932f973ed5bb973e1753971b78fa971b0b0c971576b396f806e596c7ac3d96bfd52d9631d63d961097e395f6170295dafd7595a5e4029575775e94964da3946db52f943c37c09415222e9403e07a93ef512a93ed392e936e5d7d93676f2d92e0a5cc92b76c1d9292db56925f47ca924c0e4492271bc392251e7692239134916cbbed913f15cc913ca0a89117501e90f3b9b090bb5efa904481bd9016997d90063eec8fd5b8278fb8059a8f9deae28f7e85b78f532f108f15c2b78f07ff298ed83cbc8ebcff4e8e9eb3de8e8a72468e51afca
  | 8, 13 => 0xa707e295a6ca2c42a6c36e48a69ea38aa6762c30a641cd3da6132c8fa5979a20a54897d8a4f402a5a4df6420a4c972f6a4bc5e18a493f4f9a445f1fca408e3d7a3bc95ada390573ea381d7eaa34944c9a2dc573ea2bcd0bba2b5914ca2856c09a250b03aa230c1eda22ad984a1f93924a1817081a1227608a0cdf1f5a0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fabd1cf9f796eda9f7083209eb37de09eb0b8559ea809f79e7fde839e57715f9ddc40279d9b0b2d9d99e6009d88b8ae9d7dd3be9d74f3089d5b548d9d4346a79d1eedb49cf9dcd99cf57c319c702a6a9c35912b9c2db8489b2729919af4a6149ac5a49b9a6fb1559a24df759a1f0441
  | 8, 14 => 0xb3a73663b398956eb38bd90ab36f1e86b359fd8cb34acaf8b3491b5db3294770b2fefee4b2f97e81b2eae545b270e6dfb1c7f7b8b1b9b89cb1935d20b1902a73b1835a13b12b8a76b0ba412eb074c118afe6373aafdf0f0dafb0dd90afb0ccd5ae42d19aae0204a9adeac070ade478c5adb40031acfa78fdacf5c393ac928002ac857047ac6a2aeaac0707d9abdc3790abd1ae2fabb93d63aba938e9aba72f48ab8d39dcab8343f3ab5143c1ab31a285aaf8f363aae6729eaaab0016aa913bfaaa8f5ebaaa83b7faaa3c91deaa179779a9dcb0daa9c4022ca9a9ef92a9167427a89c5e09a87d0737a82ce72ba7b6a8d1a7b45779a7a34756a7451c10a7325707
  | 8, 15 => 0xc34e16adc31a71ffc2f82f95c25b793ec24a4dcbc249bed2c23db30dc2054b3fc1c7c6d9c1c2c016c18d666cc1162fb5c0b1d38bc0acaabbc08bb878c01f313fbf932072bf604b5fbe9151c1be3cff8dbdadf2e6bda79e73bd29a123bcfa3e40bceb6dddbcb47917bca947c7bca76cc7bc61b383bc4588b9bbec2fc5bb73ec4ebb57e24fbb314856baf6b536bac7e909ba7e2584ba6412eaba5dd02cba51b58aba304ae5ba193071ba0d321fb9797ea2b94a71c2b91bb9acb917cd8fb91526ddb8fca74cb8a6039ab87c35b6b816bc4ab7f3667ab777c4cfb7709ca2b7304f88b6e81122b6b87180b6ad522db574d8fab54ee1f2b4cd11d0b4c678f3b48598e4
  | 8, 16 => 0xd05e2ec6d0198869cfe6e6c3cfa4cb5dcf7e006acf304b41cf1e1ca8cee80324cee4c0d7cee280cbce88a557ce791111cdfdc547cd8669b3cd75390ecd3d5fe9cd12eb77cd087d4bcbf8a2e1cbf453a8cb9ed109cb56f0a8cb510693cb4a5d35cb0bf4d2caada87dcaa8a944ca6f605dca30b375ca247a61c9eba3e0c9c2ec3ac9819739c95ae30ec954b4f9c9544dabc93813c2c9317ce4c88e04d1c8755623c8281008c8056c20c7b2b977c78ef939c74fc98cc749d4ecc6fce2b0c6b13515c666052ec665ab70c61b6dcdc5af4d4cc5abd254c57e8c6bc57678aac56e85b2c541960cc50d2899c4fea445c4c3a943c4852277c397ce49c3951c46c35c2706
  | 8, 17 => 0xdf7e4a35df632782df333469df3041e7df14aed6deea97d0ded08536dec9a6b6de8fe568de2301cdddcd7784dd836026dd4e61d9dd2676c2dcdb46dbdcae7700dc400327db9cc1d4db22e5a3db1011a3dadfddefdacbd15ada67937eda3bba91d9ab3204d980a4dad92f797bd909a4cbd8bf007fd8a058a1d886ad6cd85153c2d76b586dd7575791d744e4e4d702bf77d6d774dfd64c5e49d6069045d5a17579d56e1b5dd553ab03d54d50f2d4f91132d4f48d21d4950c5cd46d5c29d4289873d4029aa7d3e96be5d3c19d67d3803890d33a43c5d3261dd9d303e22ad2ef3c3dd2e7ae7fd2cc32a8d220727dd1bae1c4d170931fd157a9bfd134612bd0a58c92
  | 8, 18 => 0xec49cb77ec02065ceb9a0147eb96dffceb937f53eb6e52dfeb5d2db6eb2abf7bea5ac554ea205b2ae9f35729e9ece1f0e9c11186e9b49d18e9b0e5b2e98d012ee955a311e90c618ae8d515bce8a0331ee8975068e857eb01e7b46f4be7ab06f8e7a23e5ee7919837e75a5974e7484ecae6e25abfe6dd75bfe6c9add1e6b6c017e682d354e646e807e642a797e6351d4ae60659a2e5ca1755e5b3348ae548998ee5439b84e5427ecae4fa4eb6e4ee52bee4ec037ee48b24f7e3e7eb29e3db6be9e39c45fae2699555e1b418c1e15a8946e1424fc0e11b01c6e1063b85e02ff8c6e0183b01e00c7aa9dffc3c88dff6d8e6dfdf8bdfdfdc66f4dfd17d5fdfae7212
  | 8, 19 => 0xfa615c89fa551912fa3b72c5fa15893bf9eda84ff9cf5244f98822def98415fcf98187cef9652d57f9305a69f92147e3f88aecd1f8213c27f81e769cf7e6f7f4f7705476f6ba45b7f65a6128f60d202bf5fca222f5d284e5f5b7f4c5f589f083f50052a3f4ea3e47f4e5aef1f4d26aa8f4abbd70f4a87c20f43ab31cf412b20ef3e99500f3481209f2d80fa1f2b86089f29d48ebf2301733f1c13b9ff1b3c92ff16dda4df1585dc2f1551f9cf0fd7c3cf0ec9208f0e506c5f0ca0198f0c94cbff09d6ea6f09436cef02010b5ef8f5aa1ef56e089ef463ff4ef3c85c6eee682d4ee9ef714ee936416ee43f5cfee40ed3bee2ab061ed4cb68ced407379ed235708
  | 8, 20 => 0xff8781e4ff6babe3ff4ee851ff42f187ff26a433fea82cddfe2600bafe1aa226fe02d276fdcbb131fdae81a5fd7c02acfcfd74c7fc566e63fc481500fc1715cdfbfa4a8afbd7cab9fbb7c077fbaff0d4fba678c4fb8c9ad2fb741cc7fb28c0b0faea3f8cfad91c3efac7f7bafa8ae9a3
  | 9, 0 => 0xfbb07c3ffb97cd91f98822def7e6f7f4f4ea3e47f1b3c92fe0183b01dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c9544dabc56e85b2c439c78cc2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779a4f402a5a11191f4904481bd85e9baae7f7890767be7163e6aa615616992b6f763e0daa35c4f4d0e5c19f3644d8b8bdc475dbbe84328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc8c8c8c800000000c8c8c8c800000000ffff0000ffff0000ffff0000ffff0000cccccccc00000000cccccccc00000000fff8fff8f0f0f0f00000000000000000fff00000f0f00000fff00000f0f00000ff00ff0000000000ff00ff0000000000ccc8ccc800000000ccc8ccc800000000ffffffffffffffff0000000000000000
  | 0, 1 => 0xff00ff00ff00ff00ff00ff00ff00ff00ccccccccccccccccccccccccccccccccfafafafafafafafafafafafafafafafaffc8ffc800000000ffc8ffc800000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00fffafffafafafafa0000000000000000fcfc0000f0f00000fcfc0000f0f00000
  | 0, 2 => 0xf8f8f8f8f0f0f0f08888888800000000f8f8f8f8f0f0f0f0f8f8f8f8f0f0f0f000ff00ffffffffff00ff00ffffffffffffffffff000000000000000000000000f8f8f8f8f0f0f0f00000000000000000f0f00000f0f00000ffff0000ffff0000c8c8c8c8c8c8c8c8ccccccccccccccccffffffff00000000ffffffff00000000
  | 0, 3 => 0xfffafffa00000000fffafffa00000000ff00ff0000000000ff00000000000000cccccccc00000000cccc000000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000fff8fff8f0f0f0f0fff8fff8f0f0f0f0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8faf8faf8f0f0f0f0faf8faf8f0f0f0f0
  | 0, 4 => 0xfffafffafffafffa0000000000000000fffafffafafafafafffafffafafafafaffccffcc00000000ffccffcc00000000eeaaeeaaeeaaeeaacc00cc00cc00cc00fff0fff0f0f0f0f0fff0fff0f0f0f0f00000000000000000ffffffffffffffffccc8ccc8cc00cc00ccc8ccc8cc00cc00ccc8ccc8c8c8c8c8ccc8ccc8c8c8c8c8
  | 0, 5 => 0xf0f0f0f0f0f0f0f0000000000000000033333333ffffffff33333333fffffffffaf8faf8f0f0f0f0f8f8f8f8f0f0f0f0ffccffcc00000000cccccccc00000000fcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0fafafafa00000000fafafafa00000000ffccffcc00000000ff00ff0000000000cc88cc88cc88cc88cc88cc88cc88cc88
  | 0, 6 => 0xfcfc0000fcfc0000fcfc0000fcfc0000c8c8c8c8c0c0c0c0c8c8c8c8c0c0c0c0cc88cc88cc88cc88cc00cc00cc00cc00ffaaffaaffaaffaa0000000000000000ff00ff00cc00cc00ff00ff00cc00cc00ffaaffaaffaaffaaff00ff00ff00ff00fcf8fcf8f0f0f0f0fcf8fcf8f0f0f0f0ffaaffaa000000000000000000000000
  | 0, 7 => 0xffffffffffffffffffffffffffff0000ffff0000ffff000000000000fff0fff0f0f0f0f00000000000000000aaaaaaaaaaaaaaaa0000000000000000ffc8ffc800000000ff00ff0000000000ffaaffaaaaaaaaaa00000000000000000000ffff0000ffff0000ffff0000ffff070707070f0f0f0f070707070f0f0f0f
  | 0, 8 => 0xffff0000ffff0000cccc00000000000088888888888888888888888888888888fafa0000fafa0000fafa0000fafa0000ccccc8c8ccccc8c8ccccc8c8ccccc8c8fff0fff000000000fff0fff000000000fafafafaf0f0f0f0fafafafaf0f0f0f0ffaaffaaaaaaaaaaffaaffaaaaaaaaaaffffffff00000000ffff000000000000
  | 0, 9 => 0xffffff00ffff0000ffff0000ffff0000cccccccccc000000cccccccccc000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000ff00ff00ff000000ff00ff00ff000000ffffffffffff00000000000000000000ffaaffaa00000000ffaaffaa00000000cccccccccc00cc00cccccccccc00cc00
  | 0, 10 => 0x33333333333333333333333333333333ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00000000ff00ff000000000000aa00aaaaaaaaaa00aa00aaaaaaaaaacccccccccccccccccccccccc00000000cc33cc33cc33cc33cc33cc33cc33cc33fff0fff0f0f0f0f0ff00ff0000000000fffafffafffafffafffafffafffafffa
  | 0, 11 => 0xffaaffaaffaaffaaffaaffaaffaaffaafff00000fff00000fff00000fff00000aaaaaaaa00000000aaaaaaaa00000000ccccccccc0c00000ccccccccc0c0000033333333cccccccc33333333ccccccccccccccccc0c0c0c0ccccccccc0c0c0c0aaaaaaaa00000000000000000000000055555555555555555555555555555555
  | 0, 12 => 0xff0fff0f0f0f0f0fff0fff0f0f0f0f0f44444444444444444444444444444444aaaaaaaaaa00aa00aaaaaaaaaa00aa0000ff00ff00ff00ff00ff00ff00ff00fffafaaaaafafaaaaafafaaaaafafaaaaa00000000ffffffff0000fffffffffffffff0fff0fff0fff0fff0fff0fff0fff0f000f000f000f000f000f000f000f000
  | 0, 13 => 0xffccffccffccffccff00ff00ff00ff00ffccffccffccffccffccffccffccffccaaaaaaaaaaaa0000aaaaaaaaaaaa0000ffff0000f0f00000ffff0000f0f00000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000ffaaffaa00000000aaaaaaaa00000000fafafafa00000000aaaaaaaa00000000
  | 0, 14 => 0x50005ffffffff00050005ffffffffff00ff00ff00ff00cc00cc00cc00cc00f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c0cccccccccccccccc000000000000000088888888000000008888888800000000f0f0f0f0f0f0f0f0f0f0f0f000000000ff00ff0000000000cc00cc0000000000fafafafafa00fa00fafafafafa00fa00
  | 0, 15 => 0xfafafafaaaaaaaaafafafafaaaaaaaaa00aa00aa00aa00aa00aa00aa00aa00aa0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffeaffea00000000ffeaffea00000000ff00ff0000ff00ffff00ff0000ff00ffeaeaeaea00000000eaeaeaea00000000ffffffff00000000cccccccc00000000ff88ff8800000000ff88ff8800000000
  | 1, 0 => 0xaaaaaaaaaaaaaaaa8888888888888888ccc8ccc8ccc0ccc0ccc8ccc8ccc0ccc0fafac8c8fafac8c8fafac8c8fafac8c8cccc0000cccc0000cccc0000cccc0000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffff0000f0f00000ffff000000000000ccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc800000000ffffffff00000000ffffffff
  | 1, 1 => 0xfafafafafafafafa0000000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfccccccccccccc0000cccccccccccc0000ffff0000ffff0000ff000000ff000000bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbfffafffafff0fff00000000000000000fffafffaf0f0f0f0fffafffaf0f0f0f0ffc8ffc8ffc8ffc8ff00ff00ff00ff00
  | 1, 2 => 0xaa88aa88aa88aa888888888888888888fffffffff0f0f0f0fffffffff0f0f0f0f8f8f8f800000000f8f8f8f800000000ccc8ccc8cc88cc88ccc8ccc8cc88cc88fafafafafafafafaaaaaaaaaaaaaaaaaeeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaff00ff0000000000ff00ff00ff00ff00aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 1, 3 => 0xcccccccccc00cc00cccccccc00000000ff88ff88ff00ff00ff88ff88ff00ff00aa88aa8888888888aa88aa88888888883333cccc3333cccc3333cccc3333ccccff00ff00cc00cc00ff00ff0000000000ff00ff00ff00ff000000000000000000ff00ff00cc000000ff00ff00cc000000f0f00000f0f00000f0f00000f0f00000
  | 1, 4 => 0xf0f0f0f0f0f0f0f0f000f000f000f000f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffff0000ffff00000000ffff0000fffff0f0f0f0f0f0f0f0f0f00000f0f00000faaafaaafaaafaaafaaafaaafaaafaaaf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0ffffffffffffffffffaaffaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xaaaa8888aaaa8888aaaa8888aaaa8888ff00ff00ffffffffff00ff00ffffffffffffffffcccccccc0000000000000000ccc8ccc8c0c0c0c0ccc8ccc8c0c0c0c0fffafffa00000000ffaaffaa00000000ffffffffffffffffff00ff0000000000ff00ff00000000000000000000000000aaaaaaaaffffffffaaaaaaaaffffffff
  | 1, 6 => 0xfff0f0f0f0f0f0f0fff0f0f0f0f0f0f0ff00ff00f000f000ff00ff00f000f000eaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeabbbbbbbb00000000bbbbbbbb00000000aaaaaaaa88888888aaaaaaaa88888888c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 1, 7 => 0xffffffffff00ff000000000000000000aaaaaaaaaaaaaaaafffffffffffffffffafafafa0000000000000000000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accc8c8c8ccc8c8c8ccc8c8c8ccc8c8c800ff00ff00ff00ffff00ff00ff00ff000055005500550055fffffffffffffffff0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 1, 8 => 0xfffafffafffafffaf0f0f0f0f0f0f0f0ffff0000ffff0000ff00000000000000fffffffff0f000000000000000000000fffafffafffafffaff00ff00ff00ff00aaaaaaaaaaaaaaaaaa00aa00aa00aa0088888888ffffffff88888888ffffffffaa88aa88aa88aa88aa88aa88aa88aa88ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 1, 9 => 0xfffff0f0fffff0f0fffff0f0fffff0f000000000ffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fffffffff00000000f0f0f0f000000000ccc8ccc888888888ccc8ccc88888888800ff00ff33ff33ff00ff00ff33ff33ffccc8ccc8ccc8ccc8cc88cc88cc88cc88eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaa
  | 1, 10 => 0xbbbbbbbbffffffffbbbbbbbbffffffff05050505050505050505050505050505ffc8ffc8ffc8ffc8ffc8ffc8ffc8ffc80f0f0f0f0f0f0f0fffffffffffffffffcccccccccccccccccc00cc00cc00cc00ffff0000ffff0000cccc0000cccc0000aaaaaaaaaaaaaaaaaaaa0000aaaa0000cc88cc8800000000cc88cc8800000000
  | 1, 11 => 0xff88ff88ff88ff88ff00ff00ff00ff00ffffff00ffff0000ffffff00ffff0000ff00000000000000ff000000000000000000ffffffff00000000ffffffff0000fa00fa00fa00fa00fa00fa00fa00fa00ffeeffee00000000ffeeffee00000000eaeaeaeaaaaaaaaaeaeaeaeaaaaaaaaaaa88aa8800000000aa88aa8800000000
  | 1, 12 => 0xf000f0f0f0f0f000f000f0f0f0f0ff0f0f0f0f0f0f0f0f000f00000000000f0f0f0f0f0f00000f0f0f0f0f0f00000f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0fffafffaf0f0f0f00000000000000000ff88ff88ff88ff880000000000000000ff00ff00fa00fa00ff00ff00fa00fa0005050505ffffffff05050505ffffffff
  | 1, 13 => 0xff00ff00aa00aa00ff00ff00aa00aa00ccccccccc000c000ccccccccc000c000cccc3333cccc3333cccc3333cccc3333ff00ff00f000f000ff00ff0000000000ffccffccffccffcccccccccccccccccc333733373337333733373337333733370005000500050005ffffffffffffffffffccffccff00ff00cccccccc00000000
  | 1, 14 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0f000000000000000000000aaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0aaaa8888aaaa0000aaaa8888aaaa0000cccccccccccccccccccc0000cccc0000ffccffcc000000000000000000000000fffafffa00000000fff0fff00000000088888888880088008888888888008800
  | 1, 15 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ff00ff00ff00ff00ff000000ff000000fefe0000fefe0000fefe0000fefe0000ffffffffccccccccffffffffccccccccfffffffffffffffff0f0f0f0f0f0f0f0fffa0000fffa0000fffa0000fffa0000fcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f0cccccccc00000000cccccccccccccccc
  | 2, 0 => 0xfafafafafafafafaffffffffffffffff00ff00ff0000000000ff00ff00000000ffaaffaaff00ff000000000000000000f0f0f0f0f0f0f0f0c0c0c0c000000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffaaaaaaaaaaaa00000000000000000000ffaaffaaffaaffaaaaaaaaaaaaaaaaaa
  | 2, 1 => 0xffffccccffff0000ffff0000ffff0000cccccccc00000000cc00cc000000000044444444000000004444444400000000a8a8a8a8a0a0a0a0a8a8a8a8a0a0a0a000f000f0f0f0f0f000f000f0f0f0f0f000550055005500550055005500550055ffaaffaaeeaaeeaaffaaffaaeeaaeeaa3333333333ff33ff3333333333ff33ff
  | 2, 2 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaffffccccffff0000ffffccccffff0000cccc000000000000cccc000000000000fff0fff0f0f0f0f0f0f0f0f0f0f0f0f0aa88aa8800000000888888880000000033ff33ff33ff33ff33ff33ff33ff33ff00550055555555550055005555555555ff00ff00f0000000ff00ff00f0000000
  | 2, 3 => 0xcccccccccccccccc3333333333333333ffffffffffffffffffff0000ffff0000c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffaaffaacc88cc88ffaaffaacc88cc88aa88aa88aa00aa00aa88aa88aa00aa00ff00ff00cc00cc00cc00cc00cc00cc00cccccccccc00cc00cc00cc00cc00cc00f000f00000000000f000f00000000000
  | 2, 4 => 0xffffffffffff0000ffffffffffffccccc0c0ccccc0c0ccccc0c0ccccc0c0ffffffffffffffffcccccccccccccccc000000000000ffffffffffffffffffffff00ff00ff00ff0000ff00ff00ff00fffaaafaaaaaaaaaaafaaafaaaaaaaaaaaff00ff00c000c000ff00ff00c000c0000000ffff0000ffffffffffffffffffff
  | 2, 5 => 0xff000000ff000000ff000000ff000000cccccccccc88cc88cccccccccc88cc88cccccccc33333333cccccccc33333333cc00cc0000000000cc00cc0000000000ccccccccc0c0c0c0cccccccc00000000aaaaaaaa00000000aaaa0000000000003333333333333333cccccccccccccccc0000ffff0000ffff0000ffffffffffff
  | 2, 6 => 0xc0c0c0c000000000c0c0c0c00000000033cc33cc33cc33cc33cc33cc33cc33ccffaaffaaff00ff00ffaaffaaff00ff00ffffffff00000000cccc000000000000ffffffffffffffffff00ff00ff00ff0000ffff0000ffff0000ffff0000ffff00ffffffff00000000ff00000000000000f0f0c0c0f0f00000f0f0c0c0f0f00000
  | 2, 7 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0fff8fff800000000fff8fff8000000000f0f0f0f0f0f0f0f0000000000000000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f55555555000000005555555500000000fcf8fcf8fcf8fcf8fcf8fcf8fcf8fcf8fffafffaff00ff00fffafffaff00ff00ccc8ccc8ccc8ccc8cc00cc00cc00cc00
  | 2, 8 => 0xff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffff0000000000000000ffffffffff88ff8888888888ff88ff888888888800330033ffffffff33333333ffffffffcccccccc88888888cccccccc88888888fff8fff8fff8fff80000000000000000
  | 2, 9 => 0xaaaaaaaaaaaaaaaaaa00aa00000000000000ffff0000ffffffff0000ffff000000330033ffffffff00330033ffffffffffaaffaaaaaaaaaaff00ff0000000000ffaaffaa00000000ff00ff0000000000aaaaaaaaaaaaaaaa8888888800000000fafafafa00000000f0f0f0f000000000ffccffccffccffcc0000000000000000
  | 2, 10 => 0xffffffffffffffffffffffff00000000f0f0f0f0f0f0f0f0fff0fff0fff0fff0ffffffffffffffffcccccccc00000000cccccccc000000000000000000000000cc88cc8888888888cc88cc8888888888fffafffa00000000ff00ff00000000005555555555555555000000000000000000550055ffffffff00550055ffffffff
  | 2, 11 => 0xff00ff00ff00ff00aa00aa00aa00aa00cccccccccccc8888cccccccccccc888888888888888888888800880088008800cccccccccccccccccccccc00cccccc00ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff000033773377337733773377337733773377ffffffff00000000cc00cc0000000000
  | 2, 12 => 0xfafafafaaaaaaaaa0000000000000000333333333333333333ff33ff33ff33ffafaaafaaafaaafaaafaaafaaafaaafaaccccccccffffffffccccccccffffffffcccccccccccccccccccc000000000000ff00ff00ff00ff00cc00cc0000000000fffffffffafafafafffffffffafafafa0f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a
  | 2, 13 => 0x33333333000000003333333300000000ffffffffff00ff00ffffffffff00ff00faaafaaaf000f000faaafaaaf000f000ffffffff00000000ffffffff0000ffffffaaffaafaaafaaaffaaffaafaaafaaafffffafafffffafafffffafafffffafafafafafac8c8c8c8fafafafac8c8c8c8f8f8f8f888888888f8f8f8f888888888
  | 2, 14 => 0xfffafafafffafafafffafafafffafafaaaaaaaaaffaaffaaaaaaaaaaffaaffaa33333333333300003333333333330000ffffffff00330033ffffffff00330033fffafffafffafffaaaaaaaaaaaaaaaaaaaaaaaaaafafafafaaaaaaaaafafafafffffff00ffffff00ffffff00ffffff00ccccffccccccffccccccffccccccffcc
  | 2, 15 => 0xff00ff00ff000000ff000000ff00000088888888cccccccc88888888ccccccccccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000ffffffffffff0000ffffffffffff0000ffaaffaaffaaffaacc88cc88cc88cc88fff00000fff00000ff000000ff0000008888aaaa8888aaaa8888aaaa8888aaaa
  | 3, 0 => 0xffffffffffffffffaaaaaaaaaaaaaaaaf0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffffffaaaaaaaaffffffffaaaaaaaabbbbbbbbbbbbbbbb3333333333333333fafafafafafafafafafafafa00000000f0f0fffff0f0fffff0f0fffff0f0ffff00000000ffccffcc00000000ffccffccccccccccffffccccccccccccffffcccc
  | 3, 1 => 0xeeaaeeaaeeaaeeaa0000000000000000ffffffffffffffff000000000000ffffffccffccff00ff000000000000000000eeaaaaaaeeaaaaaaeeaaaaaaeeaaaaaaffccffccccccccccffccffccccccccccbbbbbbbbaaaaaaaabbbbbbbbaaaaaaaaffffffff00000000ffaaffaa00000000ffaaffaaffaaffaaeeaaeeaaeeaaeeaa
  | 3, 2 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000aaaaffaaaaaaffaaaaaaffaaaaaaffaafafaaaaafafaaaaa0000000000000000bbbbbbbbbbbbbbbbfffffffffffffffff0fff0fff0fff0fff0fff0fff0fff0ff00f000f000f000f000f000f000f000f0fefefefefefefefefefefefefefefefe333333333333333333333333ffffffff
  | 3, 3 => 0xfafafafaf0f0f0f0aaaaaaaa00000000ffffffffffffffffffff000000000000fafafafafafa0000fafafafafafa0000ffffffcc00000000ffffffcc00000000cccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000cccc00ff00ff00ff00ff00ffffff00ffffff
  | 3, 4 => 0x33333333333333333333ffff3333ffff0505050505050505ffffffffffffffffff0aff0aff0aff0aff0aff0aff0aff0abbbbaaaabbbbaaaabbbbaaaabbbbaaaafffffffffffff0f00000000000000000cccc00cccccc00cccccc00cccccc00cc00ffffff00ffffff00ffffff00ffffff05050505050505050000000000000000
  | 3, 5 => 0xffffffff00000000ffffff0000000000fffffffff0f0f0f0ffffffff00000000ffffccccffffccccffffccccffffccccffff0000fafa0000ffff0000fafa0000ff00ff00ffffff00ff00ff00ffffff00ffaaffaaffffffffffaaffaaffffffff00aa00aa0000000000aa00aa000000000000000000000000fffffffff0f0f0f0
  | 3, 6 => 0xf0f00000f0f00000f0f00000f0f0ff00ff000000ff00ff00ff000000ff00f0faf0faf0faf0faf0faf0faf0faf0faeaeaeaeac0c0c0c0eaeaeaeac0c0c0c0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ff00ff00ff00ff00ff00cc00ff00cc00f0f0f0f0f0f0f0f0fffff0f0fffff0f088888888888888880000000000000000
  | 3, 7 => 0x55554444555544445555444455554444aaaaaaaaffffffffffffffffffffffff0000000000000000f0f0f0f0f0f0f0f0ffaaffaaffaaffaaffffffffffffffffaaaaaaaaaaaaaaaa2222222222222222aaaaaaaaaaaaaaaaffffffffaaaaaaaa00000000ffffffff00000000ccccccccbbbbbbbbbbbbbbbb0000000000000000
  | 3, 8 => 0xccccccccddddddddccccccccddddddddff33ff33ff33ff333333333333333333f0f000f0f0f000f0f0f000f0f0f000f0ffffffffffffffffff000000ff000000ffccffccff00ff00ffccffccff00ff00ffaaaaaaff000000ffaaaaaaff00000000050005000500050005000500050005050505050f0f0f0f050505050f0f0f0f
  | 3, 9 => 0x505050555555555050505055555555507070707070707070707070707070707aaaaaaaa00000000ffffffff000000008888888888888888ffffffffffffffff0f0f0f0f0f0f0f0f0f0f00000f0f0000ee00ee00ee00ee00ee00ee00ee00ee00ffff0000ffff0000fff00000fff00000ffffffffffffffffcc00cc00cc00cc00
  | 3, 10 => 0xfffffffffafafafa0000000000000000c8c88888c8c88888c8c88888c8c8888800440044004400440044004400440044ccccccccffccffccccccccccffccffcc55555555505050505555555550505050faaafaaafaaafaaa0000000000000000ccccccccccccccccccc0ccc0ccc0ccc000ff00ff00ffffff00ff00ff00ffffff
  | 3, 11 => 0x30303030303030303030303030303030fffafffafffafffaffaaffaaffaaffaaffffffff00000000aaaaaaaa00000000ccccccccccccccccccccccccc0c0c0c0fffafffafffafffafafafafafafafafafafaaaaafafaaaaaf0f00000f0f00000cccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ff
  | 3, 12 => 0xffaafaaaffaafaaaffaafaaaffaafaaaeaeaeaeaeaeaeaeac0c0c0c0c0c0c0c0115511551155115511551155115511555555555555555555550055005500550055555555550055005555555555005500faaafaaafaaafaaaf000f000f000f000fff0ff00fff0ff00fff0ff00fff0ff00f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3
  | 3, 13 => 0x303030303030303030303030303030300ff00ff55ff55ff00ff00ff55ff55ff04040404040404040404040404040404ccccccccccccccccccccffffccccffff00550055005500555555555555555555fefafefafefafefafefafefafefafefafca8fca8fca8fca8fca8fca8fca8fca8aaaaaaaaaaaaaaaa0000aaaa0000aaaa
  | 3, 14 => 0xff00ff00ff00ffffff00ff00ff00ffffffaaffaaffaaffaaffaaffaaaaaaaaaa00fa00fa00fa00fa00fa00fa00fa00fa8888888888888888cccccccccccccccc0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffffffcc00cc00ffffffffcc00cc000f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0cbabababababababababababababababa
  | 3, 15 => 0xbbbbbbbbbbbbbbbbaaaaaaaaaaaaaaaaffccffccccccccccccccccccccccccccffff0000ffff0f0fffff0000ffff0f0fffffffff33333333ffffffff33333333fafafafafafafafafafa0000fafa000000ff00ff0fff0fff00ff00ff0fff0fff00000000ffffffff00000000ffff0000fafaaaaaf0f00000fafaaaaaf0f00000
  | 4, 0 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff00000000fcfc0000fcfc0000fcfc0000fcfcaaaaaaaa00000000ffffffffffffffff05050505050505050f0f0f0f0f0f0f0fccccccccccccc0c0ccccccccccccc0c0aaaaaaaaaaaaaaaaaaffaaffaaffaafffffafffafff0fff0fffafffafff0fff0
  | 4, 1 => 0xffffaaaaffffaaaaffffaaaaffffaaaaffaaffaaff00ff00aaaaaaaa00000000ffff0000ffff0000ffff0000aaaa0000ffff0000fff00000ffff0000fff00000ffffffffffffffffcccc0000cccc000055555555000000000000000000000000eeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaa88888888aaaaaaaa88888888aaaaaaaa
  | 4, 2 => 0xff00aa00ff00aa00ff00aa00ff00aa00ff88ff88ff88ff888888888888888888aaaaaaaa00000000aa00aa0000000000ffffffff00ff00ffffffffff00ff00fffbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000ccccccccccffccffccccccccccffccff
  | 4, 3 => 0xff00ff00ff00f000ff00ff00ff00f000c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c00000333300003333000033330000333388888888808080808888888880808080ffeeffeeffeeffeeffeeffeeffeeffeeffffffff00000000ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000
  | 4, 4 => 0x3333333333333333ffffffffffffffff00555555005555550055555500555555fffffffff0f00000fffffffff0f00000fafafafafffffffffafafafaffffffffcccccccccccccccccc88cc88cc88cc88fff8fff8fff8fff8fff8fff8fff8fff800000000ffffffff0000000000000000ffff0000ffff0000ffff0000f0f00000
  | 4, 5 => 0xfffc0000fffc0000fffc0000fffc0000aaaaaaaaaaaaaaaaeeeeeeeeeeeeeeeeff00ff00fc00fc00ff00ff00fc00fc0000aa00aa00aa00aa00000000000000000000ffff0000ffff3333ffff3333ffffcccccccccccccccccccccccc888888880f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0aaaaa00aaaaaa00aaaaaa00aaaaaa00aa
  | 4, 6 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaacc88cc88cc88cc880000000000000000ff00ff00ffccffccff00ff00ffccffccaaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ffff0f0fffff0f0fffff0000ffff0000ffffffffffff0000ffffffff00000000cccccccc0000cccccccccccc0000cccc
  | 4, 7 => 0x303ffff0303ffff0303ffff0303ffff00000000000000003333333333333333eeaaeeaa00000000eeaaeeaa00000000aaaaaaaa22222222aaaaaaaa22222222ff33ff33ff33ff33ff33ff33ff33ff3333003300330033003300330033003300fafafafafafafafafa00fa00fa00fa00ff55ff55ff55ff55ff00ff00ff00ff00
  | 4, 8 => 0xffffffaaffffffaaffffffaaffffffaaffaa0000ffaa0000ffaa0000ffaa00000000000000000000ffffffff00000000eeeeeeee00000000eeeeeeee00000000333333333333ffff333333333333ffff00000000cccccccc00000000ccccccccff00ff00ff00ff00ee00ee00ee00ee00aaaaaaaaa0a0a0a00000000000000000
  | 4, 9 => 0xaaaaaaaa0000aaaaaaaaaaaa0000aaaacccccccccccccc00cccccccccccccc0055555555555555554444444444444444ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffff00000000ffccffcc00000000a8a8a8a8a8a8a8a88888888888888888f888f888f888f888f888f888f888f888
  | 4, 10 => 0xaaaaaaaaaaaaaaaa00aa00aa00aa00aaffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffaaaaaaaa000000008888888800000000ff00ffffff00ffffff00ffffff00ffff0000ff000000ff000000ff000000ff00ffaaffaaffaa0000ffaaffaaffaa0000f0f0f0f0f0f0f0f0fffffffff0f0f0f0
  | 4, 11 => 0xcc888888cc888888cc888888cc8888880000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffffaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeeeff00ff0033003300ff00ff0033003300ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffff0f0f00000f0f00000f0f00000f0f0000
  | 4, 12 => 0xff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0fc8c8c8c8c8c8c8c88888888888888888ffffccccffffccccccccccccccccccccfcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f0fffafffaffaaffaafffafffaffaaffaaffffffffffffffff00000000ffffffff0f0f0f0f0f0f0f0f0f000f000f000f00
  | 4, 13 => 0xf5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0fffafffaaaaaaaaafffafffaaaaaaaaabbbbbbbb33333333bbbbbbbb33333333333333333333333333330000333300008888888888888888aaaaaaaaaaaaaaaaffffffff00000000ffffaaaa00000000ffffffffff000000ffffffffff00000055555555555500005555555555550000
  | 4, 14 => 0xffffff0000000000ffffff00000000000077007700770077007700770077007733333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00ffaaffaaffaaffaaffaaaaaaffaaaaaaf8f8f8f8f8f8f8f800000000000000000000fff00000fff00000fff00000fff00000ffff0000f0f00000ffff0000f0f0
  | 4, 15 => 0xff00ff00fff0fff0ff00ff00fff0fff0ffaaffaaffaaffaafaaafaaafaaafaaacccccccccccc0000cccc0000cccc0000cccccccccccccccccccccccccc00cc00f0f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcccccccccfcfcfcfcccccccccfcfcfcfcff00ff00ff00ff00ff33ff33ff33ff33ffff0303ffff0303ffff0303ffff0303
  | 5, 0 => 0xf8f8f8f8f8f8f8f88888888888888888ccffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00cc00ff00ff00cc00cc00ff00ff00cc00ccaaaaaaaa00aa00aaaaaaaaaa00aa00aaffff0000ffff0000ffffffffffffffff0000000000000000ffff0000ffff0000fff0f0f0fff0f0f0fff0f0f0fff0f0f0
  | 5, 1 => 0xf0f0f0f0f0f0f0f0303030303030303088888888888800008888888888880000ff00ff00ff55ff55ff00ff00ff55ff55fcfc0000fcfc0000cccc0000cccc0000ffffccccffffcccc0000000000000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeffffffccffffffcc000000000000000000330033003300333333333333333333
  | 5, 2 => 0xff00ff00ee00ee00ff00ff00ee00ee00fac8fac8fac8fac8fac8fac8fac8fac8f0f0f0f0f0f0f0f0f0fff0fff0fff0ffffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa00ff00ff00ff00ffffffffffffffffffffffffffffff0000ffff0000ffff0000ffffffffffffaaaa0000000000000000ff00ff00ff00ff00ff00000000000000
  | 5, 3 => 0xffff0000ffff0000ffaa0000ffaa00003333ffff3333ffff3333ffff3333ffff00ff00ff00aa00aa00ff00ff00aa00aafafafafaf0f0f0f00000000000000000fffaaaaafffaaaaafffaaaaafffaaaaaf0f0f0f0f0f0f0f0f3f3f3f3f3f3f3f3ffffffffffaaffaaffffffffffaaffaaffff0000ffff0000ffff00ffffff00ff
  | 5, 4 => 0xffff0000fcfc0000ffff0000fcfc000005050505000000000505050500000000000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333ffffccccffffccccffff0000ffff0000ffffffffcccc0000ffffffffcccc0000eeaaeeaacc00cc00eeaaeeaacc00cc00aaaaaaaaaaaaaaaafafafafafafafafa
  | 5, 5 => 0x5500550055005500ff00ff00ff00ff88aa88aa88aa88aa88aa88aa88aa88aaf0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5ffffffffffffffff000000000f0f0f0fffff0000ffff0000eeee0000eeee0000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff05050505050505055555555555555555
  | 5, 6 => 0xffffffff00000000ff00ff00ff44ff44ff44ff44ff44ff44ff44ff44333333333300330033333333330033000055005500ff00ff0055005500ff00fffffffffffff0fff0000000000000000000550055005500550000000000000000ff00ff00ffffffffff00ff00ff00ff00cccccccc00cc00cccccccccc00cc00cc
  | 5, 7 => 0xf0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cffffffff00000000fffff0f0000000000a0a0a0a0a0a0a0a000000000000000000ff00ff00f000f000ff00ff00f000f0aaaaaaaaffffaaaaaaaaaaaaffffaaaa00330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc00a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa
  | 5, 8 => 0xcccccccccfcfcfcfcccccccccfcfcfcfffffffffaaaaaaaa0000000000000000fffaffaafffaffaafffaffaafffaffaaffffff00ffffff00ff00ff00ff00ff00ffffffffc0c0c0c0ffffffffc0c0c0c0aaaafafaaaaafafaaaaafafaaaaafafa00cc00cc00cc00cccccccccccccccccc33333333777777773333333377777777
  | 5, 9 => 0xcccccccccccc0000cccccccc00000000bbaabbaabbaabbaabbaabbaabbaabbaafffafffafffafffafff0fff0fff0fff0fafafafafafafafac8c8c8c8c8c8c8c8ccccccccccc0ccc0ccccccccccc0ccc0c8c8c8c888888888c8c8c8c888888888ff00ff00ff000000ff00ff0000000000fffcfffc00000000fffcfffc00000000
  | 5, 10 => 0x5544554455445544554455445544554455555555555555555050505050505050aaaaaaaafafafafaaaaaaaaafafafafa000000ff000000ff000000ff000000ffffbbffbbffbbffbbffbbffbbffbbffbbccccccccc8c8c8c8ccccccccc8c8c8c800000000ff00ff0000000000ff00ff00ffff000fffff000fffff000fffff000f
  | 5, 11 => 0xffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000fcfcccccfcfcccccfcfcccccfcfcccccffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ffffffff00000000eeeeeeee00000000ffffffffffffffffffaaffaaffaaffaaff00ff00ff00ff00cc000000cc000000
  | 5, 12 => 0xfcf00000fcf00000fcf00000fcf00000ffffffff00000000ffffcccc00000000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc000550055000000000055005500000000ff00ff00ff00ff00ffffffffffffffff0000000000000000ff00ff00ff00ff00ccccccccffffffffccccccccccccccccff00ff00ff00ff00ff00ffffff00ffff
  | 5, 13 => 0xff00ff00ff00ff00ff00ff00ffffffffc8c8c8c8c8c8c8c80000000000000000ffff0000ffff0000cc000000cc000000ffaaaaaaffaaaaaaff000000ff000000aaaaaaaaffffffff0000000000000000eaeaeaeaeaeaeaea0000000000000000f0f0f0f0f0f0f0f000000000f0f0f0f0ffffff00ffffff000000000000000000
  | 5, 14 => 0x5550555055505550555055505550555aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb00000000ffffffff33333333ffffffffffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000fffaaeeaaffaaeeaaffaaeeaaffaaeeaaccccccccccccccccccccc0c0ccccc0c0cc88cc88cc00cc00cc88cc88cc00cc00
  | 5, 15 => 0x44444444444444440000000000000000ffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffaaaaaaaaa0a0a0a0aaaaaaaa00000000ffffffff00000000fcfcfcfc00000000ffaaffaaffaaffaaffaaffaa00000000aaaaaaaaffffffff00000000ffffffffaaaaaaaaffffffffaaaaaaaaaaaaaaaa
  | 6, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0fffffffff8f88888f8f88888f8f88888f8f888881515151515151515151515151515151555555555555555555555555500000000ffccccccffcccccccccccccccccccccceeeaeeeaeeeaeeeaeeeaeeeaeeeaeeea05055555050555550505555505055555fffff0f000000000fffff0f000000000
  | 6, 1 => 0xfffffffffcfcfcfc0000000000000000fafaaaaa00000000fafaaaaa00000000aabbaabbaabbaabbaabbaabbaabbaabbffff0000ffff0000ffcc0000ffcc0000ff55ff55ff00ff00ff55ff55ff00ff00ff05ff05ff05ff05ff05ff05ff05ff05ff00ff00ff00aa00ff00ff00ff00aa00333333333f3f3f3f333333333f3f3f3f
  | 6, 2 => 0xfffcfffcfffcfffc0000000000000000f0f0f0f0f0f0f0f000f000f000f000f0ffffcccc00000000ffffcccc00000000ffffffffffffff000000000000000000fff0fff0fff0fff000000000000000005555555544444444555555554444444400ff00ff00ff00ff00ff000000ff0000ccccccccccccffffccccccccccccffff
  | 6, 3 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffff00ffffff00ffff0000ffff00008888888888888888888888880000000000ff00ff00ff00ff00cc00cc00cc00cc33333333222222223333333322222222ffaaaaaa00000000ffaaaaaa00000000f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4f4ffffffffcccccccccccccccccccccccc
  | 6, 4 => 0xf0f0f0f0f0f0f0f0f0f0fffff0f0ffff5454545454545454545454545454545433333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa00ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f
  | 6, 5 => 0xfcfcfcfc00000000fcfcfcfc0000000000000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00ccccccccccccccccffffffffffffffff0000000000000000ccccccccccccccccf0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 6, 6 => 0xfffff000fffff000fffff000fffffffaaffaaffaaaaaaffaaffaaffaaaaaafffffffff000f000fffffffff000f0000000000000ff00ff0000000000ff00fff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5cc88cc88cc88cc888888888888888888abababababababababababababababab0000ffff0000ffff00ffffff00ffffff
  | 6, 7 => 0xc888c888c888c888c888c888c888c888ffaaffaaffaaffaaffaa0000ffaa0000fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffaacc88ffaacc88ffaacc88ffaacc8888888888888888888888000088880000ffffffffccccccccffffffff0000000000000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 6, 8 => 0xffffffff00000000ffffffff33333333ffffffffffffcccc0000000000000000373737373737373737373737373737370000ffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff00000000cccccccccccccccccccccccccccc00000000ffff0f0fffff0000ffff0f0ffffff0f0f0f0f0f0f0f00000f0f00000f0f0
  | 6, 9 => 0xffaaffaaf0a0f0a0ffaaffaaf0a0f0a00000000000000000ffffffffffff0000ff00ff00ff33ff33ff00ff00ff33ff33000000000f0f0f0fffffffffffffffffffaaaaaaffaaaaaa0000000000000000ff00ff00ff00ff00ff00ff00f000f000aaaaaaaaaaaaaaaa00000000aaaaaaaa0000ffff0000ffff0000cccc0000cccc
  | 6, 10 => 0x33333333303030303333333330303030faaafaaa00000000faaafaaa00000000fafafafaaaaaaaaaf0f0f0f000000000ffffffffffffffff333333333333333333333333333333330000000000000000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffff888888ff888888ff888888ff888888
  | 6, 11 => 0xfeaafeaafeaafeaafeaafeaafeaafeaaaaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000fffffffffffffffffafafafafafafafaaafaaafaaafaaafaaafaaafaaafaaafaaaaaaaaaaaffaaffaaaaaaaaaaffaaffaaaaaaaa00000000aaaaaaaaaaaaaaaa
  | 6, 12 => 0xfcfcfcfcfcfcfcfcccccccccccccccccaaaaffffaaaaffffaaaaffffaaaafffff0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f300ff00ff00ff00ff33ff33ff33ff33fff5f5f5f5f0f0f0f0f5f5f5f5f0f0f0f0ffffffffffffffff0000ffff0000ffff0000ffff0000ffff0000000000000000ffeaffeaffeaffeaffeaffeaffeaffea
  | 6, 13 => 0xf0f0f0f000000000f0f0f0f000000000000000055555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccfcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffeeeeeeeeffffffffeeeeeeeefffcfffcfffcfffcfffcfffcfffcfffcfcccfcccfcccfcccfcccfcccfcccfccc
  | 6, 14 => 0xeeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffccccccffccccccffccccccffccccccff000000ff0000000000000000000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffccccccccccccffffccccccccccccfffff000fffff000fffff000fffff000ffffffffffffffffc0c0c0c0c0c0c0c0
  | 6, 15 => 0xeeee0000eeee0000eeee0000eeee0000ffffffffffccffccffffffffffccffccffff0000ffff0000f0f00000f0f00000fffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff0000000f000f000f000f000f000f000f000f00cc000000cc000000cc000000cc000000
  | 7, 0 => 0xff00f000ff00f000ff00f000ff00f000ffff0000cccc0000ffff0000cccc0000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ceeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaffffaaaaffffaaaa0000000000000000
  | 7, 1 => 0xfffffcfcfffffcfcfffffcfcfffffcfcffffaaaa00000000ffffaaaa00000000fffff0f0ffff0000fffff0f0ffff0000fffff0f0fffff0f0ffff0000ffff0000ffffffffffffccccffffffffffffccccfcfcfcfcccccccccfcfcfcfcccccccccffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaa
  | 7, 2 => 0xffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f00000fcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0cccccc00cccccc00cccccc00cccccc00cccc8888cccc8888cccc8888cccc8888eeeeeeeeeeeeeeee0000000000000000
  | 7, 3 => 0xffccff00ffccff00ffccff00ffccff00ccccccccccccccccc0c0c0c0c0c0c0c0ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00aaffaaffaaffaaffaaffaaffaaffaaffffffc0c0ffffc0c0ffffc0c0ffffc0c000005555000055550000555500005555ffff0000aaaa0000ffff0000aaaa0000
  | 7, 4 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffff0000ffff0000aaaa0000aaaa0000ffffff00ff00ff00ffffff00ff00ff0011111111111111111111111111111111fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000000000000000000000000000fffffff0fffffff0fffffff0fffffff0
  | 7, 5 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeecc00cc00cc00cc000000000000000000ffffcc00ffffcc00ffffcc00ffffcc00ff00ff00ff00ff00f000f000f000f000
  | 7, 6 => 0xffcc0000ffcc0000ffcc0000ffcc0000fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0fffff0f00000000000000000fc00fc00fc00fc00fc00fc00fc00fc00fffffffffffffffff000f000f000f000fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfcfcfcfcfc0000000000000000cccccccccccccccc8888888888888888
  | 7, 7 => 0xcccc0000cccc00000000000000000000ffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc020140940080801c0040180201404400c02004004
  | 5, 0, 0 => 0x180202c0502541f00c0f038005018020580500141e02c1d0701b50181a0080500140600805000135040030080e02541003c0806400501802060050014060080505c005018160141500140603c050501350401203c1100141000c0f03809500c02034050014060300b028005
  | 5, 0, 1 => 0x18020ac070014220180205805500c020a80e0014060a40b0a00050180202c0509d4060080b00400509803008050014060940b090005040030082000140608c020140950400f020070014220401203c1150180202c2100141000c0f080005008080340500141f00c02038005
  | 5, 0, 2 => 0x18020143a0bd402058050e40050180f01417051406008050e00050400f0dc360014060940b0d400501802014340bd4060cc160140050183202c2c0014100180f038045018020c40500140603c050c02f5018250600a00140608c02004005018020582e00140603c2d0b0005
  | 5, 0, 3 => 0x18020143d0f14060ec0b038005
  | 6, 0, 0 => 0x6144020381c05180008806008050702f6000061400202c0500180013c0202c05070006000060080b1381c0018001300f02c0e1283c60003e1340b0381c0518001304b02c0e0704a6000061240f02c4800180003c0b014470701460000608c02014460018000400f1140b1100060000610c0f1080e001800018410080b0b80060004003c0d02c0e06d8000fc3e03c0b0381c6
  | 6, 0, 1 => 0x603c05118140bd80001802038140bc3c6000060080b1701c0018000180f02c1c16c006000100180f0585a0018000180202c1d0700060000607c230080e0018000f80f02c0e050596000060cc0b014580018000181f03c0b15c006000100180f038340bd8000400600816014006000061585502c0e0018000180b014151500060003e03c0b14c1c0518000400602c52070006
  | 6, 0, 2 => 0x60082a02c0e0018000180202c0e1a0006000060cc0d02c05001800018490080b0140060000619c020141c0018000180202c05198006000060080b014650018000181f02c0e190006000060086302c0500180003c0b0381c1881b60003e03c0b070570518001300f02c0e0704a60000607c611800e0018000f85f03c0b038146000101780f02c0e09d8000180202c0e1744a6
  | 6, 0, 3 => 0x60087002c0e001800018020381c0502f6000100186f02c280018000180b1201c054006000060080b1742e001800040061b80b0900060004003c0b0705706d8000400f0200d0140060004017c0f02c0e06d8001000f02c1d0701b6000060080b0146d0018000f80b0381c190146000100182303c200018001b00f1ac0e0706a60000603c0b014690018000400f0dc0b064006
  | 6, 0, 4 => 0x603c790702f1d18000187803c0b0140060000603c0d02c2c0018000400603c0b15c2760000603c0b03877001800018020702e0002f600010018761d41c1d180001802014730002f6000100180f038300bd8000180f1c853070146000060080b014190018001000b0381c1901b6000100180f02c210018000184d1c80e0701460000603c0b0b0580018000180b01471070006
  | 6, 0, 5 => 0x603c0b20480001800018021fc0b0140060003e03c0b0385d0518000180202c051f800600006008051607d0018000187c03c0b038006000100180b0386409d8000185f0cc0b014006000220180202c1c0b98000400618460038276000220180202c051cd8000187b02c0e0700060002300805070390018000182502c76070006000060080b1e80e0018000083702c05070006
  | 6, 0, 6 => 0x4003c0b0385d06d8000f80f0381c0502f60000f0141c0e4140bd8000180b0b00a070006000062240f1ac0e001800040062200b038006000060080b014870018000400603c0b218006000060080d0147d0018000400f2140b210006000060080b120650018000400603c0e0e82f60000603c6b1681c1a9800018830080b0140060000607c0f038000bd8002080f02c0e070146
  | 6, 0, 7 => 0x4003c0e0701b0bd8000180202c920140060000617c0f02c2c0018000080d02c050e4006000062440b0141c0018000f80f02c0e240146000060940b028580018000180202c0e0508f6000100180f238360018001300f02c8d0704a6000101588c02c0e001800040060080e0d02f6000060080b0148b0018000880607c0f02c0e6000100180f02c0e2298000080b014580e4006
  | 6, 0, 8 => 0x62640b0141c0018000180202c730b8006000060082a2600e0018000080b01447070006000060cc0b0145d0018000400608c020800060000603c0b0b0970018000180b0b01c1900060000603c0b014000c18002580603c95038006000060940d02c0a0018000400603c0b2500060000608c0f0a80e0018001300202c0e0704a6000060080b0141c12980001802014930002f6
  | 6, 0, 9 => 0x100180f02c010018000180202c8d174006000060080b27c1c0018000189e0080b014006000060080b0149d0018000400603c0e0f43c6000060cc05070000bd8000088c02c0507000600006104020147d0018000400f02c1c270006000060982300805001800018021080b0140060000626c0b0141c001800018550381c2682f60000617c020147d0018000400603c0e09c2f6
  | 6, 0, 10 => 0x220180202c05119800018022880b014006000060945f02c0a0018000180f02c2c174006000060080b0141c001800284100180f0388f6000060080b014000d18001040202c050e4006000220183302c050718000181f03c0b0140060000608c05070150018000180202c052800060005f0080b014390018000400303c0d0380060000600805118000bd800018780080b014006
  | 6, 0, 11 => 0x60080b014540018000181f03c0b0040060000602c0516015001800018ab03c0e0002f6000062a80b0141c2a58000180f0b01c0002f6000060080b014a80018000180229c0507000600010018020383a0bd8000400603ca6038346000100180f02c110018000400f02c0e070a56000400780b0381c06d8000f80f02c0507014600006008a40141c0018000180228c0b014006
  | 6, 0, 12 => 0x603c53070140bd8000180202c480003c6000060340b014150018000000600816014005000060080b014b30018000400f0dcb22c4006000220180f02c2c07180004006058051900060001003cb0210af001800018020145d1f4006000061340e070140bd8000182902c0a07000600006124ae02c0e0018001000f02c050701b60000603c05070ad0bd8000400603c0b2b0006
  | 6, 0, 13 => 0x4c03c0b038581298000180f1c80507014600022018020141c1f58000182502c0a174006000060082b034050018000183302c1c0b8006000060cc0b01473001800018b61ac0e0706a600010018760702f1d18000080b0145d0e4006000060080b2d4050018000184902c051900060000603c0b2d02e0018000400603c0b014276000060080e070140f5800018230082a038006
  | 6, 0, 14 => 0x617c0b014150018000180202c0e000bd6000220080b0141c0e5800018250281c0002f6000060080b014bc0018000400603c0b2ec006000060080b014000e9800040060080e0f43c60004c03c0d02c0e129800040062e80b0381c6000b90400603c0e0bd8000180f2e00e070006000062dc020141c00180000805070390002f6000060080b1182e0018000180202c48070006
  | 6, 0, 15 => 0x60080d038140bd8002840600805070006000060080b014c30018000180b0b0760700060000603c0b014c20018000406c03ca2038006000220182502c0a0718000182502c0a304006000061040b014150018000400603cc00382f6000060080b014b10018000400603c0b204006000060080e160140bd800018020381c2fc2f60001000c020340e0018002f8220180202c056
  | 6, 1, 0 => 0x4003c0b0384606d8000fc060080e0702f60000602c05070ca0018000400603cc90002f6000060940b3200a0018000400603cc70382f6000100180f15c340bd800018022540b038006000061240f014000bd800284100180f044006000220400603c16015800018022c0050700060000f3180b0381c0518000180202c0e070c5600010018c402c0e2698000f80f02c0e118146
  | 6, 1, 1 => 0x60080b014d00018000400603c2b01c006000060082a02c5700180033c02260050700060004c03c0b070571298003380603c0b0381c6000100180e190340bd8001305f03c0b0384a600010018cd0381c0018000181f03c0b20400600006008cc0381c0bd800088061240f02c056000060081c0b87d0018000400603c0b32c00600006008160380500180001802014731f4006
  | 6, 1, 2 => 0x60cc0b014460018000408c02cd30709a6000060081c15c140bd8000185f0080e0502f6000060080b014280018000181f03c0e1f40060002503c0b3481c0018000f80202c05070006000100180f2885a0018000180b0145d054006000060080b014d100180001802038140bc5960000202c1c0b8390018000080b014730e40060004c02c0e0706412981003c98038840008f7
  | 6, 1, 3 => 0x100181a03c0e0018000880602c05070156000100180f2880e1a98001000f03498038006000100180f0582e00180007c0f02c0e0e400600010018d502c0a0018000400f2c084118006000061240f02c0e12980001805070150002f6000060780b0741c0018000f80f0381c1f4146000d40400603c0e0d180001823008050003c60000610402038140bd80000c0202c05070006
  | 6, 1, 4 => 0x63680f02c280018000180f02c2c118006000060080b36405001800040061b80b0d400600006008051d41c0018000182502c0a360006000061240f02c2e0018001300f02c0e1744a600010018a734c1c269800040060080b2040060000608c020141c0018000180f014140bc3c6000060080b014d70018000180202c053580060004003c0e0707d06d8000400603c0b204276
  | 6, 1, 5 => 0x60080b038e0001800018330141c1f400600010018df02cd30018000180f0141c0502f6000060082a038000bd800378dd02c05070006000060080e174140bd80001802038680002f60000f02c0e070dc0018001300f0381c1282f600006008720141c0018000400603c0e1f4276000023180b0381c0518000181f36c0b038006000d4018020381c0518000400603c98204006
  | 6, 1, 6 => 0x60080b3a01c0018000400603c310140060000600805070e7001800018023980e070146000060080b01407001800018020340b0140060004c03ce50381c129800018020141c39000600022018020a80b0398000400603c0b038e3600006008051187d0018000400603c0e3882f60000f02c793481c1d18000400f02c0e0e4276000100480f0340e001800018e10a80b038006
  | 6, 1, 7 => 0x608c021201c0018000180202c483c0006000063bc2a02c0e0018000180202cee0700060000202c05118390018000180b0702e0540060001003c0b3b41c0018000180b014730540060005e0080b0141c001800018ec0381c0502f60003302c05070390018000180f02c79064006000100183202ceb0018000400603c0b3a8006000e90400603c0b0398000400603c0b038096
  | 6, 1, 8 => 0x100180f014340bd800018023ec050702f6000103e80f02c810018002080f0381c0502f600006008f90141c0018000180202cf8070006000100180f3dc0e09d8001300f0381c128f66000060080b014f50018000180202c053d00060004003c0b3cc1c06d80603c0b0b01c000f27000063c40f02c0e0018000182502c0a118006000061580202c050018000180f0b01c1f4006
  | 6, 1, 9 => 0x61240f02c8d001800008050707d0e4006000100180f02cff001800100fe02c0e0701b6000060080d02c48001800018020a80b0140060004c03c0b0141c129800018410080b0140060001003cfd02c1900180003c0b0384707014600006008e50385d0018003f00603c16014006000060080b120580018000185f0080b0140060000603c0b0141423d80003c0b0b01c0e4006
  | 6, 1, 10 => 0x61240b0390600180001802014000bc3c6000101780f02c81001800040060080b038096000060780b0141c0018000400603c0e4142f6000060940a0707d0018000400603c050e00060000603c054101c051800088062440b0141c60001003d030381c001800018020141c0502f60010203c0b0381c00180001851008050700060004c03c0b0384a4058000180f02c2c400006
  | 6, 1, 11 => 0x60080b0150c001800018050701542c0060002300c020141c0018000185f0080b120006000220180202c050f18000182503c180380060000602c05118150018000180202c05428006000100180f2c028001800019090cc0b0140060002502c0a070390018000180202c1c420006000060080d2600500180041c100480f0380060001003c080340e0018000180f02c0e200276
  | 6, 1, 12 => 0x220180202c05071800018021ac0e0706a6000060080b014c10018000180202c05240006000060940b071120018001240f02c050e4006000060080b0151100180001802038930502f6000064400b0141c001800018020141c0002f60010f0080b0141c0018000400f058050e4006000060080b4381c001800018410080b120006000061240f0147d0018000180202c05434006
  | 6, 1, 13 => 0x60080b320050018000182346005070006000100185602cd30018000400603ca70383460000645c0202c050018000400b34876070746000100180b204640018004580202d150700060004c03c0b038461298000400618460204006000220400603c0b04580001802450050700060001003c0d260f300180001802394050700060000603c0b0b1130018000400f0dc42038006
  | 6, 1, 14 => 0x60080b0151b0018000400f26084064006000060080b0140023d8000400608c0f0380960000610c0f0381c1a9800018230080d014006000103f80d2600e0018000180b0151a070006000060080e118140bd8000180202d19070006000060080b0b8000f18000180202c481740060000608c0201458001800018050707d054006000100180b1d8190018000180202c052bc006
  | 6, 1, 15 => 0x4c03c0b0381c3158000180f02c05070c560000603c0d014140bd8000f80f02c0e0503c6000062d82a02c0e0018001300f0381c1f44a6000060943202c0e0018000400603c0b0711f6000220180202c480718004780202c050701b6000060080b0702e0018000180f014580502f6000100180f4741c0018000191c03c0b0140060000600848070000bd80002c05070150e4006
  | 6, 2, 0 => 0x603ccc0141c0bd8000182317c02014006000220400603c0b2058001000f02c0e06c3c6000060c80202c050018000fc0603c050702f60000603c16014800018000181f03c0b03800600006008054101c001800018024880b014006000100980303c0e0018000192102c05070006000060082a0387d0018000400f038390d02f6000100180f204000bd8004804003c0b0381c6
  | 6, 2, 1 => 0x6c0080b0141c00180003c0b0381c49c4a6000020381c0e4140bd8000400f261261180060000603c050502f1658000400637c0b494746000a1088100180f0458004904c03c0b0381c60001003c372c8460018000400603c0505c006000a1088060080507180001823104020140060003e03c0b0381c0518000082a02c0e0e4006000100180b0381c48d8000180202c05360006
  | 6, 2, 2 => 0x603c02058050018000180f02d2d0700060180f02c05070003c9c000182502d2c070006000020200b0141c001800040fe02cf30701b60000603d2b070140bd8000183302c050003c6000552300b0381c2698001000f02c0e4a81b60004003ca40381c06d8000185f03c050502f6000100180f02d290718000180202c0524c0060004003c0b0381c06d80003c0b0381c4a0146
  | 6, 2, 3 => 0x61240f038140bd8000193302c2c0709a600006154a70381c269800018020141c0003d60000608c020145d0018000183302c050700060001002c0e071320018000180f02c052d000600010018230080e0258000182503c0b0a00060000f4c40b0381c06d800018024c005070006000100180f02c0e09d81003d2f2600e0008f7000060141c190140bd8000184903c0b4b8006
  | 6, 2, 4 => 0x60300f02c0e0018000402600c02038006000060080b0153b0018000181f03c0b038276000100180f4e8b2001800019390080b038006000100180f02d38001800018020ad37070006000d40180f0141c051800018020141c42c0060000602c2c1c41c0018000180f02c2c0003c6000100180b07136001800019350080b0140060000f02c0e4d01c06d8000400634c1c2682f6
  | 6, 2, 5 => 0x60080b0141c1a98000f80202c0e0701460000617c2902c0e001800018020147d0003c6000060a80b038150018000181f03c98038006000062ac0f02c0e0018000400603c0e23d3d60000603c0b0b01c0018000183302c052cc0060002201823008050718000180f038800d02f60000607c0202c0e0018000180f0145d0502f600010018320389a0bd8000400603c0e0713c6
  | 6, 2, 6 => 0x6008050707d0018000180f02c1c508006000220401203c0d0398000184903c0b504006000100180f02c0e501800088060080b014586000060080d014000bd8001000202c0e0701b60000202c050e4000f18000400603c05000136000060381c054140bd800018024fc0b0140060000603c16014000518000400603c0b0800060000600805160000bd8000193e03c0b038006
  | 6, 2, 7 => 0x100180f2600e09d8002f8060080b014006000060080b35c2e0018001300f02c0e1b44a60000202c0507039001800040060080b038276000100180f038e40d18000180202c055140060180202c05070003c9c000180f02c0e0714460000650c0f02c05001800088060080d02c056000060080b120460018000184903ce5038006000060081602c050018000182502c0a0003c6
  | 6, 2, 8 => 0x607c2303c0e00180001841008050002f6000220180202cf807180007cfa03c0b038006000100180f058050018000185f008050002f6000100180a071480bd8001000f02c0e3441b60000603c510381c0518000180b0381c51c006000105180b0381c0018000180f1e475070746000060940b0281c001800018021c80e0701460000608c020702e00180001823008051cc006
  | 6, 2, 9 => 0x65300202c05001800018020340b0b8006000100180f02cc90018000180202c2c07000600006008480707d0018000184903c0b01400600022018410080b0158000180f52c0b014006000060080b0154a0018000400f02cd2064006000220185f0080b0158000180202d49038006000060080b1602e0018000180f0702e0502f6000060080b015000018000180f014730502f6
  | 6, 2, 10 => 0x202c053481c0018000180f02c05540006000060080b0154f0018000f80f02c0e160146000023180b0141c0018000400603c811f4006000d4018020141c0018000180b014150003c6000105380f02c0e0718000080b1201c0e40060003e03c720381c051800018021086b0380060000602c0a0714d001800040060080b08000600006008051f4bc001800018020141c0013d6
  | 6, 2, 11 => 0x1003c0b3481c5218000180f5480b0380060004003c0b0385806d8000400f02c810e40060000603c0524c140bd8000f80f0340b0381460000650c0202c05001800040064cc0b038e260001f1780f02c0e0018000400603c2b0640060000600805174000bd8000400603c31038006000060080b03807001800040fa03c0b038276000060080b01400545800018260080b014006
  | 6, 2, 12 => 0x405e03c420380060000617c0202c2e0018000180202d5507154600006008e60141c0018000180f1ac050706a6000220180202c051758000180b0141c054006000060080b0155300180041c220401203c0e6
  | 7, 0, 0 => 0x100180b14c1c1900070001056c0b0381c568007000100180f02c0e5640070000603c0b1e41c15c0070000603c0b039580700070000617c0f02c0e1e4007000100180f3ec1c15c2f7001570f80f02c0e070147000100180f2540b038007000220400603c0b038d67000100185f03cfb0382f70000602c05070642000070001003cfd0340b03800700010018024880b038007000100185602c0e190007000100195603c0e070007
  | 7, 0, 1 => 0x100180f0580e014007000100180f014731f4007000100185f03c0b15c007000100185f02c0e57c007000100180f02d5e07000700010019330381c1f49a70001003c0b0381c0e44a7000100180f02cd3574007000100180b038f5190007000100180e1907e0002f70001003c0e24c390002f7000100180f02d5c07000700010018320080b038007000060080b0141c0009a70003f0400603c0e0702f7000220400608c0f0381c7
  | 7, 0, 2 => 0x100184103c0b15c007000100180f02d25071487000100184b0381c1f4007000060080d0a80b03800700010018230081c15c007000060945f03c0b038007000100180202d64070007000100180f3300e0702f7000100182317c020380070000603c0b3ac2c070007000100180f0702e1f4007000100180f02d63070007000100180b01562070007000220400603c0e1d41c7001610180f0a80b038007000100180f0381c580007
  | 7, 0, 3 => 0x400603c0e0d02f6000a108810018020381c7000960180f1ac0e1180070001001823104020380070001033c0f26005070007000100185f03c0b4b8007000100180f02c0e0016770000602c0e1e41c190007000100180f22c570002f7000100180f02c1c598007000060080b0140a0700070000617c0f02d64200007000100180f02c0e59400700010018fb0381c1902f7000100180f1080e1f4007000060940f02c1c15c007
  | 7, 0, 4 => 0x61240f02c0e200007001240400603c0b0381c7000100196b03c0b038007000105a80f1140b0380070000603c0b038662000070000603c0b038652000070000603c6302c0e200007000220400602c0e1907e700010018611801c15c007000100180f02c0e0706a7000100186117c60038007000100180f5a40b038007000060080b03846000147000061000202c0e070007000100180f5a00b038007000100180f02c81070007
  | 7, 0, 5 => 0x105c52f02c0e118007000960180f1ac5a070007000101780f02c0e174007000100180f02c053400070001003c0b5c01c0e4007000220400603c720381c7000100180f02c1c5bc007000100180f1c80e2400070016e0180202c05070007000100180b07057190007000100180f0a80b15c007000100180f5b40b0380070001003c8c0381c1f40070016c0180f02c0e070007000100185f02c0e190007000062b80202c0e070007
  | 7, 0, 6 => 0x100180f02c1c5d4007000100180f038140bc597001740180f02c0e0700070001003c0b0702e0e4007000103f80b2600e0700070000610c0f02c0e174007000100180f02c0e5cc0070000602d6407064200007000220400603c0b22c577000104780f02c0e3441b70001003c0b014730e4007000100180f02c0e5c8007000104cc0b0381c0e49a7000061240f02c0e014007000060940b0381c190007000100184102c0e190007
  | 7, 0, 7 => 0x100180f02c0e5e8007000100180202c0e24c0070001003d7902c0e0700070001003c0b039780e40070000603c0b0386d2000070001003c4202c0e0e40070001003c1c15c7d0e4007000101b00202c0e0700070001012c0b0381c0e4007000100197703c0b0380070000603c0b039762000070001017c0f0387d0e40070000608c0202c050700070000617c0f0080b014007000001300f02c0e0704a6000100180f02c05344007
  | 7, 0, 8 => 0x100180f070570502f7000100184d02c0e17400700000018020a80b038006000100185f03c0e0502f7000100180f0387d0003470000603c0b6001c2000070000603c2902c0e070007000100197f02c0e070007000100180f02c0e5f8007000100180f02c050a0007000100180f02d7d070007000061040f0080b014007000100182a02c0e190007000100180f02d7c0700070017b1300f02c0e1b4007000100f80f02c05070007
  | 7, 0, 9 => 0x100180f02c282c8007000220400603c0e1187d7000100180f2880e1f40070000603c0b0145d200007000100180f60c0b038007000101780f0381c0002f7000100183302c0e0003c7000100180f3940e160007000100180f03582038007000100180f02d550707470000603c0b0381c604007000100180202c5815c007000100185f03c0e0d02f70000603c0b01458000147000de0180202c05070007000100186e02c0a118007
  | 7, 0, 10 => 0x60080b0141c0007470001003c0e118390002f70000617d8903c0b038007000100180b6200e1d8007000100180f02c0e61c3470400603c0b0381c000f28000100180f02c531740070001003d860381c0e4007001850180202c05070007000220400603c0d02c0e7000100180202c48070007000100180f0340b504007000220400603c0e070e47000100381c1f4640e4007000100180f02c0e610007000060080b0141c190007
  | 7, 0, 11 => 0x100180f02c0e0718e70400603c0b0141c0018d8000100184d0381c0002f7000220405e03c0b0381c7000100180f02d8c038007001570180f1c80e07014700000018020381c0502f6000060080b46005070007000100180f038a81f40070000603c0b03819200007000100198b02c0a07000700010018020340b15c007000960180f1ac0e0706a70000603c0d02c05000147000100180e070640502f7000100180f02d8a5bc007
  | 7, 0, 12 => 0x100180f6440b0640070001003c8e2c81c0e4007000fc0180f02c051180070001003c0b0381c0e4007000100185603c0e0002f7000100180f02c1c6400070000603c0b03879174007000100180f02c0e2d0007000100180f02ceb1180070001003c0b038d221c007000100193303c0b0383470000603c0b0141c0502f7000100180f3ec0e1742f7000100180f02c0e0018f70001003c0b03839000347000100180f15c000bc3c7
  | 7, 0, 13 => 0x100180f02c8d118007000100180f02c0535c007000061000f02c0e344007000061b80202c050700070001003ca40381c0e4007000100180f14c1c0002f70001003ca302c0e0e4007000100180f02c05358007001570180f02c0e160147000be0400603c0b038007000220400f02c0e1183970001003ca202c0e0e4007000100180f0349815c0070000f0dc0b0381c2000070000603c05070800002f7000100193302c0e4009a7
  | 7, 0, 14 => 0x10018020381c0003d7000100180f02c0e001957000220400603c0b15c3c7000060940f02c0e174007000100182303c05070007000100180e190000bc3c7001940400603c0b0380070003f0180f02c0507000700022040061340b0381c700010018230080e174007000100183302c0e070007000100184d02c0e240007000100180f038f50002f700010019930381c648007000100180f02c57428007000100186103c0e0706a7
  | 7, 0, 15 => 0x603c0b330050700070000603c0b0387e2000070000603c0e1607d2000070001003c0b6681c664007000100180f01475070007000220180f02c050708070001003c0b038a80e4007000100180e1d875070007000100180f038b31f400700022040061580f02c0e7000100180b0381c660007000100180f0381c65c0070000603c0b5905d2000070001003ca70381c0e40070000602c0e070152000070001003c0b039960e4007
  | 7, 1, 0 => 0x60080b1ac05070007000100180f6740b0380070019c0180f02c0e070007000100180f02d2521c747000220400603c0b14c1c7001570180f0340b038147000100180f02c532400070000602c0e0141c05400700010018611800e1740070000603c0e1e41c0002f7000100180d2600e190007000100180f02d9b070007000100180f02cd901400700010019350080b038007000060080e0707d0001470000603c7f02c0e200007
  | 7, 1, 1 => 0x100180f02c0e001a07000100180b014641f8007000100180f02c0e67c007000100180f038000f13d7000220400602c0e1903c7000100180f070570002f7000105c52f0381c1f4007000100185f03c0e0002f70000620c0f02c0e200007000d40400603c0e070147000220400603c0b038f5700010018020381c42c007000a10400603c0e1180070000603c0b11857200007000100180b03864428007000106780f02c0e0701b7
  | 7, 1, 2 => 0x220180f02c0e1e41c70000603d64070800002f7000100180f02c0e6900070001003c0e1747d0e40070000603c0b038872000070000603c0202c05174007000100180f1c805070007000100180f02c0e071a37000100180b6881c1900070000603c0d0387d200007000060940f0381c0002f7000100184103c0e0002f7000100180f2c00e118007000105c40b0381c6840070016e0180202c48070007000100180202c5a070007
  | 7, 1, 3 => 0x100180f02c1c69c007000100185f03c0b5040070000202c0e070390001470003f55c0603c0b0381c70000603c0b014000505970000f02c0e16039200007000100180f02cf30003c70000602c0e11864200007000100180f038680002f70009603c6b0381c0e4007001a60400603c0b038007000100180f02c0e4000070001003c0b038b30e400700010019a503c0e1f4007000100180b03846418007000100180202c0e4ec007
  | 7, 1, 4 => 0x220400608c020381c7000d40400603c0e0003c700010019aa2b80b038007000100180b039066a4007001a80400603c0b0381c7000100180b03876160007000220400603c0b070577000100180e070640002f7000100180f0a80e0002f7000100180f02cc115c0070000603c0b0388b200007000100186e0281c1f4007000104780f02c0e1601b7000100180f02c9015c007000220400617c0f02c0e7000100180f0385d0502f7
  | 7, 1, 5 => 0x100185f03ce5038007000220180f02d64070807000106b00f02c0e070007000100185f0080b15c007000100183302c0e2cc0070000617c0f02c05000147000100180f02cd3160007000cf0180202c05070007000220182503c0b0381c700022040061040f02c0e7000100180f02c0e380007000060940f02c0e30400700006008dd02c05070007001570184d02c0e07014700010019ab02c0e07000700010018b602c0e0003c7
  | 7, 1, 6 => 0x1003c0b2d40e0e4007000100180b0389019000700010019b202c0e070007000106c40603c0e070007000100180f02d251d1b07000100180f014461f400700010018020387d0003c700010018410080b15c0070002204006184600381c7001af0180f02c0e070007001ae0180f02c0e0701470000f0340b03839200007000106b40f02c840003c70001003c0b038d20003c70000603c020141c0002f7000100180f3941c15c007
  | 7, 1, 7 => 0x100180f02ce80700070000603c0e24c800002f7000100180f02c0501c007000100180f0340b0140070400603c0b038840008f8000100180f0141c390007000100180d02c0e1d8007000100180f0381c0013d7000220400602c0e070647000220400603c2a02c0e70001033c0f2600e118007000100180b038c1190007001570180f02c53070147000100180b5041c190007000100180f5300b038007000104780f0340b0381b7
  | 7, 1, 8 => 0x16e0180202c0e11800700010019b602c0e0700070000602c0507064000147000101b80b0281c0e400700010019b502c0e190007000100180f3ac1c1f4007000062a80202c05070007000100180f0340b34c007000100180f02db40380070001001802038580002f7000100180202c0e0706a70017b1300f02c0e0704a7000066a80f02c0e200007000106cc0f2600e0700070000603c5502d0e0700070000603c0b0381c2004a7
  | 7, 1, 9 => 0x100180f2341c1f400700010018024fc0b038007000100180f02c576ec007001ba0400603c0b0380070000603c0b0381c6e4007000220400f0381c1f4397000101780f02c05070007000100180f02cf3070007000220180f0080b0141c7000100180f02cc815c007001570180f02c0e050597000100180f02c57001b8700010018e50381c1900070001003d820381c6dc007000100180202c1c5bc007000fc0180f0141c1f4007
  | 7, 1, 10 => 0x22040060080b038587001570180f02c1c15c14700010018020340e0002f7001bc0400603c0b038007000100180f02d251d03c70001003c0b014460e4007000100080b038390003c700010018fe02c0e0003c7000100180f02d6416000700010018b602c0e070007001570185f03c0b038147000100180f290f3070007000be088100180f0387d70000610c0f02c0507000700010018ae02c0e0003c7000100180f02caf15c007
  | 7, 1, 11 => 0x603c0b01473200007000100180b3200e190007000100180f02c483c0007000100180f4fc98038007000064cc0b0381c2009a7000a1088100180f0385870000602c0e070154180070001003c0d2600e210007000100180f02c0e6fc0070001003cc602c0e070007001be0400603c0b038007000a10400603dbd0381c7000100180f038b11f4007000060080b0381c0501b7000100180f02cee070007000100f80f02c0e118007
  | 7, 1, 12 => 0x1003c0b038bc0e40070000617c0f0387d200007000100180b038af190007000100180f038c31f400700010019c203c0b0380070001003c0b3ac1c0e40070000603c0b0702e200007000100180f02c0e704007000100180f02c0e70000700010018020381c1f4007000100182603c0b038007000100184d02c05070007000106b40f02c8407000700010018e10340b0380070001003c0b038d2070007000061000f02c0e160007
  | 7, 1, 13 => 0x1003dc402c0e0701b7000100194303c0b038007000100180f0390a0002f700022040060080d02c0e7001570180b0381c190147000100180f0340b590007000100180b34c1c0009a70017b1300f02c0e0003c70000603c4202c0e2000070017b1304b02c0e0700070000603c1c15c7d20000700010019c302d2c070007000061240f02c0e000147000100185603c0b0140070000612c0b0381c200007000fc03c0b0141c0e4007
  | 7, 1, 14 => 0x100180f02c053d4007000100180f02c053d0007000fc0183302c05070007000a1088100180f0340e7000100185f02dca038007000220400603c0e0bc3c7000107240f02c0e070007000be0881003c0b038397000100180202c0e514007000100180f02c0e0d4007000100180b039c80709a7000100180f02dc7070007000100180f02c1c718007000100180f02c570008f700010019c50381c1900070001003c0b2341c0e4007
  | 7, 1, 15 => 0x180202c050003c6000100180f02cf8070007000220400603c0d2600e700010018ae02c0e070007000100180f02c0e73c007000100180f02c0e7380070001003c0b038b10e4007000100180b014640003c7000100180e0707d418007000101b00f02c0e16000700022041cd0180f02c0e7001cc088100180f02c0e7000100186e02c1c448007000100180f0381c72c007000061000f0340b0380070000f2300b0381c200007
  | 7, 2, 0 => 0x603c0e118800002f7000220400603c0b0390a7000100180f02c0e74c0070000603c0b1e405070007000100180f02d25070747000100080b0381c0e40070000602c0e1e47607000700010018fe02c0e070007000100180f3ec050702f7000100180f02c0e001d27000100180f02dd1070007000100180f02c0e54c007000100180f3e405070007000060080d02c05070007000100180b0381c740007000060381c1f464200007
  | 7, 2, 1 => 0x100185f03c0b01400700010018fe2900e070007000100185f02c0e1d80070000603c0b0145d000147000104780f02c1c15c1b700107088100180f02c0e7000100183202c0e0009a7000be040060080b038007000104785f03c0b0381b7000a10400f0381c0e40070000f02c1c15c39200007000100180b038640008f7000100190903c0b0380070005f03c0b03839200007000100180f02c0e1b44a70001003c0b038c30e4007
  | 7, 2, 2 => 0x100182303c0e1180070001003cb00381c0e4007000100185f03c0b34c007000100180f02c0e071d7700010018ef0340b0380070000603c0b03880000347000100180f02c0e758007000a12f8100180f038007000100180f3940e174007000100180f02c48160007000101b00f0340b03800700096018b61ac0e070007000100180b1d81c15c007000100180f02c0e754007000100180f02dd4070007000100180202c5d15c007
  | 7, 2, 3 => 0x101b00f1ac0e070007000220180f02c0e1188070000603ca202c0e200007000060080b0381c0015470001002c0e071060e4007000060940f02c05070007000100184103c0b014007000100180f02d2b0700070017b1300f02c0e0700070000603c8e2c81c20000700010018ae02c0e2a0007000100180f02dd9070007000100180b0381c7609a70000603c0b0381c2000070001001823008050700070017b0180202c0e174007
  | 7, 2, 4 => 0x100186118005070007000220400603c0e0702f7000100180f038c10002f7000060080b0381c774007000100180f5041c0002f70000b0381c190392000070000603ca40381c200007000100180f038900002f7000100180f02ddc070007000100180f76c0b0380070000603ca302c0e200007000100180f02dda038007000100185003c0b038007000100180f02ceb4000070001013c0f02c0e070007000100180f03875118007
  | 7, 2, 5 => 0x100180b34c1c1900070001001802070570002f7000107852f02c0e070007000000180202c050700060000603ca70381c2000070000603c05070000502f7000100185f0080e0002f7000100180f7801c77c007000100180f0340b120007000100180b0141c190007000100180f0a80b0140070016e018020381c1f400700010018612d80e07000700010019de03c0e0002f700010018d503c0b038007000104780b0381c1901b7
  | 7, 2, 6 => 0x100180f02c0e790007001570180f02c0e174147000100183203c0b15c007000220400603c0b038c17000220400603c0b5041c7000220400603c0b038907000100180f02c0e78c007000100180f1c80e118007000100180f038d11f400700010018410080e0002f7000100184b02c0e1b40070000603c0202c1c0b80070000603c0b0381c1880070000603c0b038a82000070000603c0202c051cc007000100180f02de2038007
  | 7, 2, 7 => 0x10019e703c0b03800700022040060080b070577000100180f0141c0502f7000064cc5502c0e0709a7000220180f02c05070147000220400617c0202c0e7000100185f03c0b5900070000602c0e07015000147000100180f038281f4007000100180f038bc0013d7000100180202c0e400007000100180f02c0e798007000100f80f0381c1f40070001003c050707d0e4007000062b80b03858200007000100180f02c0e794007
  | 7, 2, 8 => 0x100184903c0b038007000101b00f02c0e3d4007000061005f03c0b038007000061000f02c1d07000700022040061040202c0e7000a1088100180f0705770000603c0e1747d200007000100180f52c0b0380070000603c0b03955070147000060940f02c0e3600070016e0080b0381c0e4007000a1088100185f03c0e7000100180f3200e0002f70001003c0b038397a0007000220400603ce50381c7000100180202c05160007
  | 7, 2, 9 => 0x1003c0b038d10e4007000220401203c0b0381c7000100180f02c5a160007000100180f02c0e7b40070000617c0202c05070007000100180f02dec070007000062b80d02c0e200007000100183202c0e190007000100180f038af0002f70000603c0b038b3200007000100180f02c0e7ac007000100180f7a80b038007000060080b0141c0002f70000603c5502c0e0003c7000061000f02c1c15c007000100180f7a40b038007
  | 7, 2, 10 => 0x220400603c0b3200e7001f20180f02c050700070001003c0b038280e4007000100180f0381c7c4007000100180f02c0e5d8007000061040202c0507000700010018020340b0140070000f1548c02c0e07000700010018020381c0013d7000100194c0080b038007000100180f02df015c007000100180b5901c190007000061401f03c0b038007000100180f2c81c7bc007000100180b0381c7b8007001570180f0381c0502f7
  | 7, 2, 11 => 0x100180f02d80070007000100185f3bc0b038007000100180f02c9315c00700010018020387d2f0007000100180f02c0e7d4007000220400603c0b038af7000101b00f02c1c15c007000220400603c0b039f470001003c3702c0e0003c7000101b05f03c0b038007000061000b0381c190007000100180f014000bc3c7000100180f0381c7cc007000a1088100180e0706470001003c37038b2070007001714bc0b0381c200007
  | 7, 2, 12 => 0x100180b0387617400700010018413bc0b038007000104780f02c0e1741b7000100180f0387d358007000100180f02c1c420007000101300f03498038007000100180f03498014007000100180202cf307000700010019f702c0e070007001570180f02c0e240147000101780f02c0e1180070000f02c0e174392000070000603c0b2d40e200007000100180f0340b16800700010019f603c0b03800700010018ef02c1c15c007
  | 7, 2, 13 => 0x10008c602c0e0700070000603c5502c0e070007001fc0180202c1c15c007000220400603c0b0143c7000100180f02cd3174007000100180f7ec0b038007000d4040060080e070007000061b80b0281c200007000100180b038150003c7000100180f02c05428007000100180b0381c7e80070000603c0b0381c7e4007000100186e0c80b0380070001003c9803926070007000100180f7e00b038007000100180f0380023c2f7
  | 7, 2, 14 => 0x106b40202c84070007000100180f02c0e804007000100184d02c0e118007000100080b038d20700070001001a0003c0b038007000100180f02c0e540007000100180f02c05434007000220180f0381c1f4807000100180f02dff15c007000100180b03893190007000100180f02dfe070007000100180202c0e53c007000100180f02c05430007000107f40f02c0e070007000101b00b0381c190007000100185f03c0b120007
  | 7, 2, 15 => 0x104780f0381c06c2f70001043c0f02c050700070000603c0b01446200007000100180f02c585bc007000060080b038800003c700204088100180f02c0e7000100180b160571900070000f0381c0e4800002f7000100180f02c0e80c007000220400603c0b0388f7000100180202c0e001517000100180f02e02070007000100180f02d0e07000700010018260080b038007000100180f02c0e064007000100180f02c0e1606a7
  | 7, 3, 0 => 0x1003c8e0dcb2070007000100180f02c531180070001003c3702c0e070007000100180f02c0e8240070016e0184903c0b03800700010019430080b0380070000603c5529c0e070007000100180e1f4641f8007000100180f0141c0002f70001003c0b038d60e40070000603c0b59208200007000060080b0141c0b80070020703c0b0381c818007000100180e1d81c0002f700010018020385d0002f70001003c0b0381c814007
  | 7, 3, 1 => 0x108300f02c0e070007000100180f22c571f40070001003c0b03a0b0701b7000100180f02c0e0020a70000603c0b038bc200007000100180f038930502f7000100180f0340b0386a70001008c0f0381c0e4007000000180202c48070006000100180b0281c0014870000603c0b3ac1c200007000100180f0340b204007000100180f34c1c0002f7000106b40f2c084070007000100180b1201c190007000060080b038050003c7
  | 7, 3, 2 => 0x220400602c0e1d81c7000062b80b0705720000700022040060080b0385d7000100180f02c052400070000603c0b2341c200007000100180f02d641740070000617cae02c0e200007000100180f3ec0e1182f7000100180f02c0e838007000100180b0381c054007000100180202c0e54c007000100180f0340b5bc007000108340f02c0e0700070001003c0e1d41c0e40070002203c0b0381c0e4807000100180d02c57190007
  | 7, 3, 3 => 0xa1088100180f0385d70000603c0b0702e000147000100180f84c0b15c0070021203c0b0381c84400700010018023980e070007000be0880603c0b0388070000603c0b01473000147000220400603c0b0141c7000100180f1ac0e0706a7000100180f02e10070007000100180f02c5a3d4007000100180202d25070747000100180f02c053040070017b1300f02c8d0700070001083c0f1140b0380070000603c0b03879118007
  | 7, 3, 4 => 0x101300f3940e070007000100180f394050700070001003e1802c0e070007000100188303c0b0380070001002c0e1907e0e4007000100185f85c0b038007000100185f03ca6038007000100185f0080b014007000100185003c0b038277000100180f02c0e8580070000603c5502c0e854007002140180f02c05070007000100193503c0b15c0070000603c0b038b1200007000061000f02c0e174007000220400603c0b34c1c7
  | 7, 3, 5 => 0x10018410080b0140070017b1300202c0e0700070017b0180202c050700070001001a1b03c0b0a0007000060940f02c0e1180070001003c720381c0e4007000100180202dd907000700010018ec0381c0002f7000060080b0381c200007000100183203c0e0002f70021a0880603c0b0141c700010018230080e118007000100180f2380b06400700107284220400603c0e70001001a1903c0b03800700010019c302c0a070007
  | 7, 3, 6 => 0x1003c0b22c570e400700010018500080b038007000100185f03c0b168007000a10180f0381c2000070001013c0202c0e070007000104580f02d15070007000100180f02cf3344007000100180f02c0e8780070000603c0b590462000070000603c0b038c3200007000100180f02c0e1283c7001850184903c0b0380070001003c0b2101c874007000100184b02c0e0704a7000060940202c05070007000100180f02c5a870007
  | 7, 3, 7 => 0x100180b03815150007000100180f02e230700070000603cb00381c200007000100180f02d3b15c007000101b00f02c0e1740070001001a2203c0b038007000100193502c0e19000700010018611800e1180070000603c0b0141c002217000000400603c0b20400600022040060080e0702f7000100185f1bc0b038007000100180f5901c0002f7000108800f02c0e070007000060080b038050700070001001a1f02c0e070007
  | 7, 3, 8 => 0x603c0b0702e5bc007000100180f02c28000747002270400603c0b4941c7000060080b038a8200007000100185003c980380070000602c0e0710620000700022040060c80f02c0e7000100180f02c0e898007000100180f02cc8014007000101780f0381c1f4007000100180f02c0e22c007002251300f02c0e070007002250180f02c05070007000061000f0381c0002f70000603e2402c0e2000070000603c3302c05070007
  | 7, 3, 9 => 0x1003c0e070e40e4007000100193302c0e2683c70001003c0b0381c8ac007001570180f02c05070147000960400603ca20380070001003c0e1187d0e40070000603c0202c05118007000220400603c0b5901c7000100183302c0e160007000100180b1681c190007000100180f02e2a070007000100180f02c0e8a4007000100180f02c0e3d46a7000100186e02d2c070007000100180f02c052bc007000100180b03a28190007
  | 7, 3, 10 => 0x100180f15c7d0003c7000061300f0381c0502f7000100184b02c0e0003c7000220400603c0b8b80e7000101b00f0381c0002f7000100184d0381c1f4007000100180f038460502f70001001a2d02c0e070007000220184003c0b0381c7000100180f02c92038007000100180f02d19070007000100180f02c2e0003c70001003c0d02c0e0e4007000100180b0393b190007000100180f02c48174007000100180b038640022c7
  | 7, 3, 11 => 0x10018490080b0380070000603c050707d20000700010018670080e070007000100180202c0e198007000100180202c0e194007000100180218c0b038007000100185f03c0b2040070001003c0b8c01c0e4007000100185603c0e1f4007000104cc8c02c0e0709a7000100186e03c0b0a000700010019aa03c0b03800700010018ef0381c0002f7000100180f02c0e0704a7000108bc0f02c0e0700070016e0180b0381c054007
  | 7, 3, 12 => 0x100180f02c0e8d0007000108cc0f02c0e070007000100180f14c1c1f40070001003c8c02c0e0003c7000108c80f0381c1f4007000100185f02c57190007000060088e02c05070007000061240f02c6b038007000100180f160570002f7002310180f02c0e070147000100180f02c1c15c6a7000cf03c980381c200007000100180f02c8d1b4007000102080f0381c0002f700010018330340b038007000100185f03c0b0386a7
  | 7, 3, 13 => 0x22040063bc0b0381c7000100180f02c0e00236700010018ef02d41070007000105c4834bc0b038007000a1088100480f0381c7000220400603c0b038937000068d40b0381c200007000100180e1f4640003c7000100180f1201c0002f7000220406c03c0b0381c7000100180f02c0e1a4007000100180f038f51f4007000100180f02c0546c00700010018fe02c0e344007000100180f02c050008f7000100185f03c0b5bc007
  | 7, 3, 14 => 0x603c0b038d1200007000220400603c0b160577000100180f034570002f7000100180e160640002f7000100180f8e40b0380070000603c0e1e41c1f40070001003c0b15c390003c7000062b80b0385d200007000100180b0381c1906a7000101340b0381c0e4007000100180f02d700700070001001a3803c0b0380070001003c0b0384707000700022042370180f02c0e7000100180202c0e1b4007000100180f4fc0b15c007
  | 7, 3, 15 => 0x100184b02c0e0700070001003c0b0381c8fc007000100180f02c1c8f8747000100185f03c0e1f4007000104780f02c050701b7000100180f02e3d038007000100180f02e3c15c007000100180f02c1c0b80070003e03c0b0381c2000070000f02c0507039200007000100180b0716f190007000063680f02c0e07000700010018232d80e070007000101580f02c0e0e40070001001a3b02c1c8e8007000100193302c0e0709a7
  | 7, 4, 0 => 0x100184103c0e1f4007000060080b0381c908007000100182608c0f038007000100180b9040e070007000100193f02c0e190007000100180f3ec0e5142f7000100180f2880e2c8007000100180f02c0e1aa4070001003c0b14c1c0e4007000100180f238b20003c7000100180b03871070007000100180b01476070007000100180f070571f4007000100180202c05174007000220400603c0b1201c70000603c0b03828200007
  | 7, 4, 1 => 0x100180202dfe070007000100180f038580013d7000220400603c0d02c577000220400602c0e160647000100180d038640002f70000603c5502c0e30c0070000603d640707d2000070001003c0e348750700070001002c0e190390003c7000100180f2900e0003c7000060080b0381c418007000100180f02d8415c007000100180f02c1c90c007000061540202c0e0700070001003c0b038f50e4007000060940f0381c1f4007
  | 7, 4, 2 => 0x100180e0707d190007000100180f0a80e1f4007000100180f29c0e0003c7000106b00f0340b0380070000f02c0e1e41c0e40070182503c0b0381c000f280001003cfb0381c0e42f70001091e4603c0b038007000100180202c0e064007000109140603c0e0702f7000062b80e070800002f7000100180f02d4515c007000100180f02c5a1740070001003c8c02c0e070007000100193329c0e0709a7000060080b9100e070007
  | 7, 4, 3 => 0x100180f2600e0640070001003c0b070570e4007000100083702c0e070007000100180f02cb415c0070001017c0f02c0e0e4007000061001e02c0e07000700010018020141c0002f7000100180f02cf31600070016e0180202c0e194007000220180202c05070007000100193503c0e0002f7000100187803c0b038007000060080b03848070007000100180f6180e070007000100180f9200b0380070001003c3702c0e2c4007
  | 7, 4, 4 => 0x100183203c0b014007000be0400603c0b15c0070002503c0b0381c0e4007000101040f02c0e0e400700010018b602c0e16000700022018ae02c0e070807000100180b03945190007000d40400603c0e1600070000603c020141c1f40070001008c020381c0e4007000100180f03a490002f70001003c8c29c0e070007000100180f02c0e280007000100180f01504070007000100180f0340e0013d700022040060340b038647
  | 7, 4, 5 => 0x100180f0340b3cc007000106b40f02c8416000700010184600381c0e4007000100180f0393b0002f70001003c0b038d21600070000607c6103c0b03800700022040064d40f02c0e7000100183302c1c15c0070000603c0b038d6200007000100185f0cc0b038007000100180f49475070747000109300f02c1c92c007000069280f02c0e0700070000f02d6407039200007000100180f1681c0002f7000100180f02c0e000347
  | 7, 4, 6 => 0x61000f02c05070007000100180f02c0e1746a7000060080b038000503c7000060940f02d25070007000a1088100180f0141c7000960180f1ac0e0003c7000100180f02c0e9340070011e1000f02c0e0701b70000608c0f0381c2000070001002c0e070640e40070001003c2a02c0e0e400700010018021fc0b03800700010140fa03c0b038007000100180202c0e1f80070001001802038581f400700022040060080b0141c7
  | 7, 4, 7 => 0x22940100180f0381c7000100180f02c5d5bc007000100180f02c0e2040070001003c0b03a4f0e4007000100180b17457190007000220400603c0b1681c7000100180f02e4e0700070000603c0b038c2200007000100180f02c0e658007000100180f3940e11800700010018830080b0380070000603c0e1d41c200007000be0400602c0e190007000100180202c4615c00700010018b60340b0380070000603c0b01446000147
  | 7, 4, 8 => 0x100186103c4203800700010018ae02c0e160007000100185f36c0b03800700000018230080507000600022040065580f0381c7000100180202c0e21c007000100180b039061f800700010018020340e1f4007000106b40f0340b210007000105c52f02c0e0003c7000220400603c0b0393b70001003c0d02c0e3480070000f0080b0141c0e4007000100185f03c570002f7000100180f02c0e2a00070001001a5103c0b038007
  | 7, 4, 9 => 0x109580f02c0e07000700010018ef02c050700070000603c720381c200007000108c80f0381c0013d7000100180f02c0524c007000100180f02e550700070000603c0b03879950007000100180f02d25160747000100080b038580e4007000101b00f02c050700070182503c0b0381c00014800010018fe02c0e160007000100180f02da415c0070001003c0e070390502f70001094c0b0381c9480070000602c0e1907e200007
  | 7, 4, 10 => 0x1001a5a02c0e0700070000603c0b0381c964147000100180f02c8d0704a7000100180f0716f0002f7000100181c15c640002f70000603c0b22c57200007000100186e02c0a0003c7000220400617c0f02c577000100185f038640002f7000100180f02c0e628007000100180f0340e960007000100180b0386495c007000060940f02c0a070007000100180f0381c1a82f7000100180202c0e22c007000100180f02d0015c007
  | 7, 4, 11 => 0x100180f0340b494747000100080d02c0e0e400700010018fe0340b038007000100189102c0e070007000100180f02c0e974007000100180f4fc0e0002f7000060080b0381c0001470017b1300f02c0e1600070001003c0802c050700070000607c0f02c0e070007001570180f02c0e118147000220400603c0e1f43c700010018ae0340b0380070000603c0b03a5c200007000100180f0387d4280070001001a5b02c0e070007
  | 7, 4, 12 => 0x603c0e072612002f7000100180f02c84064007000100185f03c0e0013d7000220400617c0b038647000100180f0381c980007000100180202c0e0704a70001001802038930002f7000220400603c0e1602f70001003d790381c0002f70001003c0e0e4000bc3c7000100180b03900190007000100180202c920380070000670c0202c0e070007000100180f02c0e97c0070001003c0b0381c978007000066780f02c0e070147
  | 7, 4, 13 => 0x180202c051600060000603c0e070e42000070001003c0d2600e0e4007000100180f0340b039d77000100180f4c005070007000000180f0141c0502f60001003e632600e0700070001001a6203c0b03800700010018b602c0e3d40070000603c0e1187d200007000100180b01458190007000220400603c0b0716f7000105c52f02c0e070007000100180f070570013d7000220400602c1c15c647000100193302ceb0709a7
  | 7, 4, 14 => 0x100186103c0b038277000220400f02c0e0e43c70000603c0b1e41c000747000100185f03c0b3cc0070001003c980381c998007000100180f02c0e9940070001003c0b99084070007000fc0180f02c050003c70001003c0b0390a0e4007000100180f15c7d2f0007000220400603d3f02c0e7000100180f02ceb0003c7000100180f02c0e0003070017b1300f0340b0380070000603c0d02c0e200007000100180f02e0b070747
  | 7, 4, 15 => 0xf02c0e1e4d2070007000d40400603c1c15c007000100180f0ac0d038007000100185f2d80b038007000100180f02c0e9a0007000100183302c0e174007000d40400617c0f038007000100180d02c05190007000100180f039450002f70005e03c0b0381c200007000100180b0381c99c007000100180f02c8d0003c7000100180e070640013d7000100186e02c0a070007000100184b02c8d070007000220400603c0d0382f7
  | 7, 5, 0 => 0xf02c0e11839200007000100193302c0e30c9a7000100180e1f4bc190007000100180202c051cc007000220400603c0b03a6b7000101405e03c0b038007000062b80b0141c2000070026a0180f02c0e070007000220400603c0e0707d700000018020340b014006000100180f038c11f4007002690180202c0e070007000100180f5041c1f400700010018b602c1c15c007000100189902c0e070007000100180f038901f4007
  | 7, 5, 1 => 0x1001802070571f4007000100180b03876118007000100189b02c0e0700070001003c0e070390002f7000100180b3cc1c190007000061b80f02c79070007000100193503c0b0140070000603c050707d0001470001003c0b3481c15c007000100185f0080e1f4007000104780f02c0e1181b7000106b45f03c0b2100070001017c0f02c0e348007000100180f02c0e9b4007000100180f02c1c9b0007000100180202c1c0b8007
  | 7, 5, 2 => 0x1003c0b0381c9c40070001003c0b0381c9c0007000100180f02cd3118007000a10400603c0e0003c700010018410080e1f4007000be0400603c0e0002f70000603c0b15c800003c700010018b703c0e070007000220400603c0b039457000100182608c02038007000100180f02d64820007000100180f9bc0b0380070001001a6e03c0b038007000061340b0381c200007000100180f02c5700151700010018021080b038007
  | 7, 5, 3 => 0x100180f10898038007000fc0180f02c05070007000100180f02c0e0003a7000100193903c0b03800700010018330381c0002f7000100088c02c0e070007000100180f02ceb070007001fc0180f02c1c5bc007000100180f02c1c9d40070001001a7402c0e070007000061580f02c0e2000070001001a733f80b038007000100180f0ad37070007000100180f174570002f7000100180f02c0e002727000d4040060381c190007
  | 7, 5, 4 => 0x100180b039060003c7000100180f02c054ec0070000603c0b49479070747000220400f02c0e0703970001003c0b038c10e4007000106b40b2101c1900070001003c0b5041c0e40070001002c0e3481c190007001570180202c050700070001003c0b038900e40070000603c0b14c1c200007000100180f02c0e9d8007000100180202c0e274007000060080b01484070007000100180f2c00e0003c70001003c8c02c0e30c007
  | 7, 5, 5 => 0x3e03c0b0381c0001470000f02c05070390001470001017c0202c0e0e4007000100180f02c0e070277000100185f3f80b038007000be088100180f02c0e70001001802038460002f70000602c0e190800003c7002770180f02c0507000700010018ae02c1c15c007000100180f3200e1f4007000100180f02c8d070007000100185f2b80b038007001160180202c050700070000603c0b038f5200007000100180b03864001517
  | 7, 5, 6 => 0x100180f238b22c40070000603cfb0381c2002f700022040060cc0b0381c7000100181f03c0b0380070001003ce50381c0e400700010018230381c054007000100180202c0e2800070000603caa02c0e070147000100180f038af1f4007000109e00f02c0e070007000100080b070570e4007000220400603c0b17457700010018fe02c1c15c007000100180e174640002f7000060080b0141c1f4007000100185f03c0b494747
  | 7, 5, 7 => 0x100180f02d641180070000617c0f02c0e2000070001001802238b2070007000100180202c0e070007000100180f02e7d070007000100180f02e7c0700070000603c5502c0e160007000100180f9ec0e070007000100180202c0e000347001570180f0381c1f41470000603c0b9e81c200007000100180f0399f0002f7000101040202c0e0e4007000062b80b5901c2000070001001a7902c0e070007000960180f0a80b038007
  | 7, 5, 8 => 0x100180b4941c190747000100f80f02c0e0701470001033c0f2600e0003c7000100180f039000002f7000100180f9f80b03800700010018022900e070007000100180f0385d0013d7000220400602c0e174647000100180228c0b038007000100180f0147d0003c70017b1300f02c1c15c007000a10400603c0e07000700022040060080b03846700010018022880b0380070000603c0b070572000070017b1305f03c0b038007
  | 7, 5, 9 => 0x100180f8900b038007000220400603c1c15c2f7000100180f02c050706a70004003c0b0381c0001b7002820428103c0b0381c70021a0180202c0e070007000220400617c0f0382f70001003c0b3200e0e4007000061000f02c0e118007000100185003c0b15c00700010a000f2600e070007000a1088100180f038467000069fc0b0381c200007000061040f02c0e2000070000608c020381c200007000103792f02c0e070007
  | 7, 5, 10 => 0x603c0b0141c05400700006184600381c200007000100180b0381c4180070016e0180202c0e0003c7000100180b0381ca10007000100180b03a83190007000100180f28898038007000100180f0387d0008f7000100180229c0e0700070001003c0b038af0e4007000100180f02d261180070001003c3702c0e160007000100185f02c051900070000608c02038050700070000603c550340b038007000100180f014580002f7
  | 7, 5, 11 => 0x17b1300b0381c1900070015703c0b0381c0e41470000602c0e070642000070000603c2a02c0e200007000100180f02e8a064007000100180f02cf3174007000fc0180f02c052cc007000100180f0387521c007000100180f02c0e072897000100180f02c1ca20007000000185f0080b014006000100180f02c0ea1c007000100180f29c0e30c007000100180f02c44070007000100180ba181ca14007000100180202c0e2a0007
  | 7, 5, 12 => 0x19c303c0b0141c000148000100180f02c0e072917000100185002c0e1900070001001a9002c0e070007001ae0180f0381c0502f700000018410080b014006000100180f07057a3c007000100180f02c8da38007000100180f4fc0b014007000220400603c0b0390070001001a8d02c0e0700070001003c0b03a8c07000700010018aa02c0e070a970001001850184600380070000603c0b2a0572000070001003c0b2101c0028b7
  | 7, 5, 13 => 0x10019f61340b038007000220400603c0b014587000100180f034050002f700293040064cc0b0381c7000100f80f02c0e0003c7000101000f02c0e0701b70001003c0b014390003c7000100180f02c0e61c8f7000100180f0381c2b42f7000101b00f02c0e11800700022040060381c1902f7002921300f02c0e070007000100180202c0e15000700010018b602c0e174007000100180b03858054007000d40400603c0e174007
  | 7, 5, 14 => 0x100180f0141c1f40070000602c0e2a064200007000100180fa580b038007000100180e1d81c1f400700010018020385d1f4007000106b40f02c84174007000100180fa540e0700070001003c0b038d2174007000104780f0381c1f41b7000100180f02c0ea50007000100180b039620700070000f0381c1f439200007000104780f034980380070001003c370340b0380070004c03c0b0381c0501b70000603c0b0141c0501b7
  | 7, 5, 15 => 0x60080b03858200007000100180f02c6615c0070400603d2f02c0e0008f8000100180f02c6515c00700096018021ac0e070007000100180f18c0b15c007000100180fa680e070007000100180f3cc1c0002f7000100180202c0e2cc0070000603c0e070800502f70001003c0b038390008f7002990184903c0b03800700010a600f02c0e0700070001001a9702c0e070007000101b00f02c5a070007000100180f02c0e000277
  | 7, 6, 0 => 0x16e0180202c0e07000700010018b60381c0002f7000060080b038051600070017b0184903c0b0380070000603c0e0141c0502f7000100180f02c0e0029c7000220400603c0d02c0570001001a9b03c0b038007000100180f02c48118007000220400603c0e0713d7000100180f0580b014007000061540b0381c0009a700022041b10180f0381c7000100180d02c0e054007000100184903c0b15c007000100180f34c1c1f4007
  | 7, 6, 1 => 0x60080d02c0e200007000100180b03866190007000100180b0386519000700010a7c0f02c0e070007000100186302c0e190007000220400603c0b3cc1c7000100180f02c6d15c007000106b40f2101c0002f70001003c0e3481c0002f700010018ae02c0e174007000106b40f02c1ca78007000220400603c0e1f4bc7000100180f02c0e340007000100180b0381ca74007000100180f02c055140070001001a3502c0e070007
  | 7, 6, 2 => 0x100180f02cd70b8007000060080d02c0e014007000d4088100180f0381c7000220400603ea002c0e7000060080ba28050700070000603c0e200000bc3c7000100f80f02c0e0700070001003c0b0141c0e4007000100180f02d251747470001002c0e1d81c0e4007000100080b0385d0e4007000100180202cb503800700010018fe02c0e174007000226e8100180f02c0e7000100180f038000bd517000100184902c0e190007
  | 7, 6, 3 => 0x10a900f02c0e0700070001000c0f02c0e070007000101b00f02c0e0706a7000100183302c0507000700010a8c0f02c840700070000603c0d2600e200007002a20180f02c05070007000be0400603c0b014007001bc088100180f02c0e7000100183203c0e1f40070001003c0b34c1c0e4007000100180f02ea1038007000100180f2900e344007000100180f02c0e0a00070001003d2f0349803800700022040062d80b0381c7
  | 7, 6, 4 => 0x220400603c0b0395170000603c5502c1c15c0070000603c0b0390a2000070017b1300f02c0e174007000100180f1c80e0701470000617c0f1540b03800700022040060080e0707d7000062b80b0384620000700010a9c0f02c0e070007000100182303c0e0003c700022041ad03c0b2101c7000100180b0386d190007000100180f02c0ea98007000100180f5901c1f4007000220400f02c0e3481c70000603c6b0381ca94007
  | 7, 6, 5 => 0x60080b01537070007000100080e070390002f7000220400603c0e1742f700010018fe0381c0002f7000100180f02d88038007000061000f0381c1f4007000100180f038750003c7000220180f02c0e2003c7000100180faa80e07000700010018ae0381c0002f7000100180b038647d40070400603c0b0141c00148800010aa40f02c0e070007000100180f02c0e1604a7000100180f02c0eaa00070000603c020a80b038007
  | 7, 6, 6 => 0x100185f03c050002f70000603c0b0141c000a97000100180b03aae190007000000180202c05174006000100180fab40e0700070000662c0f02c0507000700010018b70080e070007000100180b0145d190007000100180f02c0e072ac7000061300202c050700070001003c0b0381c4a0007000100180202c05118007000100180f4941c0bc747000100180f02c1915c0070001003c0baac0e0700070000603c0b0141c774007
  | 7, 6, 7 => 0x17b1300f0381c0002f7000960184303c0e0700070000603c0e070800002f7000fc0180202c05070007000220400603c0b3e01c7000100180202c0e2f000700022040062b80b0381c7000100180f02c5a118007000100180202c0e0003a7000100180f0340b0384a70001003c3702c1c15c007000100180202ceb070007000061540b0381c190007000100180f02c0eabc0070001017c0f0dc0b038007000100c80f02c0e0e4007
  | 7, 6, 8 => 0x10018ef0381c1f4007000100180f02c0e35c007000100193302c0e1609a7000100185003c0e0002f7000100180f02c0e35800700006ac40b0381c200007000103e80f02c0e070007000100180b03819190007000101b00f0381c1f4007000220400202c0e07039700022040063f80b0381c7000100180f02eb00700070001003c0b5901c0e4007000100180f1c80e0003c70000603c020381c0502f7000100180f4ac1c0002f7
  | 7, 6, 9 => 0x100184b02c0e160007000062a80202c0e0701470000603c0b0141c000ad7000100182303c0e070007000220400617c0f02c057000106b40f02c842bc0070004003c0b0381c0e4007000100180f02d49038007000100180b07057054007000100180f02c580b8007000be088100180202c0e700010018564cc0b038007000100185f02c0e054007000a10881003c0e070397000100180f02c05400007000100180202c8d070007
  | 7, 6, 10 => 0x100180f02c05528007000100180f02c0ead00070000603c0b038c120000700000018020141c0002f60000603c0b5041c2000070000603c0b03890200007000100180f02c0e072b37000100184102c0e054007000100180f1fc0b15c007000100dc0b0381c190007000100180202c0e2c4007000a12f8220400603c0e7000100180f02c0e002b27000100180f02c571f8007000100180f160571f40070001001805070640002f7
  | 7, 6, 11 => 0x617c0202c0e2000070001003c8c02c0e160007000100180202c0e30c0070000603c0b0387921c007000100180f02c2c07000700010019330340b0389a7000100188303c0b15c00700022040061400f02c0e7000100180f1201c1f40070001001ab603c0b038007000100180f02c1cad4007000100180f02c0e3080070000603c0e2a0800002f7000061340b0381c000147000225ec4c03c0b0381c7000220180f02c0e070807
  | 7, 6, 12 => 0x61040202c0e200007000100180f034571f4007000100180e1607d1900070001003c0b038930e40070000603c0b14c1c000147000100180f0141c0013d7000220400602c05070647000100184b0340b038007000060f80f02c0e0701470017b1300f3940e0700070000603c0b0381cadc0070000603ce50381c2000070020f0180202c05070007000100180f0340b0b8007000a1040060080e070007000060080b07057200007
  | 7, 6, 13 => 0x100185f03c0b88c007000061040202c0e014007002140180b0141c190007000220180f02c0e2a08070000603c0b03abb20000700010018022c00e070007000100180b0281cae8007000100180f02c0e1186a700000088060080b0141c60001001ab902c0e070007000100180b03ab8190007000060080b0141c15c007000100180f02c8715c007000103bc0b0381c0e4007000100187f02c0e1900070000617c0202c0e014007
  | 7, 6, 14 => 0x100180f02c5a0706a7000100180f02c0e970007000101780f02c0e0003c7000100180f02c8b15c0070001003c8c0340b038007000104780f02cf30701b7000100184903c0e0002f7000100180f1086b038007000100188302c0e190007000100180f038660002f7000060080b0141c054007000100180f02c465bc007000100180f038650002f7000100180f0147d2f00070001003c0b160570e4007000100180b11857190007
  | 7, 6, 15 => 0x603c5502c0e174007000062b80e0707d20000700010018b602c050700070000603c0b038af200007000100180f0381cafc007000d40400603c05070007002be0180f02c0e070007000100180b1d81c000747000100180b0381c328007000100180b03887190007000100180f238b2160007000100180f0387d002bd7000100180d0387d1900070001003c0b1201c0e40070000603c0b3200e200007000100180b0381caf0007
  | 7, 7, 0 => 0x100180b0388b19000700022040061240f02c0e70000608c020381c000147000060080b01587070007000220400603c0b038667000220400603c0b038657000220400603c6302c0e7000100180f0386d0002f70001003c0d02c570e40070001002c0e160640e4007000100180f2900e160007000100188903c0b038007000100180f02ec1070007000100180f02c1cb000070000603c0b0b01c0009a7000061000f02c0e0701b7
  | 7, 7, 1 => 0x10b112f02c0e070007000100180f29c0e1600070001033c022600e070007002c30180f02c05070007000100180f02c05001517000100180f02dc8070747000100180f02c1c15c4a700010018020141c1f4007000100180f24c570002f7000100185f03c0b0384a70001003c0b03ac20e40070001003c0b014d2070007000100184d02c0e0003c70001002c0e34876070007000100193503c0e1f4007000100180f0381c9842f7
  | 7, 7, 2 => 0x61240f02c050700070001003c3702c0e17400700010a480f02c0e0701b70001001ac902c0e07000700006b200f02c0e070007000064cc0202c05070007000100180f02ec7070007000100180f0145d0002f7000100180f02c0e0d02f7000100186e02c76070007000100180f0381cb182f70001001ac503c0b0380070000603c0b014800003c7000100180f0381c39c007000060082b02c05070007000100180f02c0e01c007
  | 7, 7, 3 => 0x100180b0381c1904a7000100180e24c640002f7000100180f0393b1f4007000b90400603c0b038007000ae02c0e070392000070000603c0b038800008f7000101780f02c0e0700070000603c550381c0002f7000100180f02e64118007000100180f02e30070007000220400603c0b0386d7000100340b038640e4007000100180f02c0eb28007000102300b0381c0009a7000100180f1681c1f4007000100180f02c530003c7
  | 7, 7, 4 => 0x10018fe02c05070007000100180b4947607074700010b400f02c0e070007000100180f3ec0e0bc3c7000104d40f02c0e0e4007000100180f02ecf070007000100180f3940e1b400700010478fe02c0e0701b7000100180f02c0eb380070001001acd03c0b038007000100180b0385d054007000100180202c0e344007000100180f038190002f700010018ae02c05070007000100180f02c0eb30007000100180f02ecb070007
  | 7, 7, 5 => 0x100185f12c0b038007000220180f1540b0381c7000060080b0381c000bf7000960180f1ac0e160007000100185f03c0b0b8007000100180202c0e0a0007000100180f02d55071547000061000f02cf3070007000063685f03c0b038007000100193302c1c15c9a70000602c0e1e471070007000100f80202c0e070007000100080b0141c0e4007000100185f4cc0b0389a7000220400603c0b0145d70000603c0b038790003c7
  | 7, 7, 6 => 0x104bc0b0381cb500070001000c0202c0e0700070000603c0b0381c986217000100183302c0e1180070011e03c0b0381c2001b70001003c0b1681c0e4007000100180f02cc00380070001001ad303c0b038007000100180f02ed2070007000100180f1080b15c0070000603c0b0141cb44007000100184b02c1c15c007000100184d02c0e070007000060080b03858000147000100185f03c571f40070001003c370381c0002f7
  | 7, 7, 7 => 0x603c0b34c1c200007000060080b0141c0015470001017c0f2300b038007000105c52f02c0e1600070000603c0b590800003c7000100180f02c4e0700070001003c0b0393b0e4007000100180f039651f40070017b1300f02c05070007000100182502c0a070007000060940f02c0e0003c70000603c0b0141c200007000220400603c0b03819700010018230080e0003c70000602c0e1d81c200007000060080b0385d200007
  | 7, 7, 8 => 0x180202c051cc006000100180f0387e0002f700010018611800e0003c7000220400603c050702f7000100180b0702e1900070000603c0b03ad5200007000100180f0381c1f46a7001ad0180202c05070007000060080b03805174007000100180f02c53070007000100180b01473190007000108c80f02c0e0700070001003c8c02c1c15c007000100180e070150002f7000100185003c0b0140070186e03c0b0141c000148
  | 7, 7, 9 => 0x60080b0141c000a97000101b0b602c0e070007000100180b03ad8070007000100180f0716f1f4007000100180f02c0eb5c0070000662c0202c050700070001001a7303c0b038007000100184202c0e190007000000180202c1c0b8006000100181c15c7d190007000100180f02c0eb58007000060080b0141c0001b7000060080d02c0e000147000100185f0387d190007000220400f0dc0b0381c70000607c0f0340b038007
  | 7, 7, 10 => 0x603c0bb680e070007000220400602c0e070157000102300b0381c1900070001001ad903c0b038347000060080e070800002f7000105c52f0340b0380070000603c0b03879070007000100186e02c0a160007000100180f4fc0e1f400700010018ae02d640700070001017c0f02c570e40070000603c0b014a8200007000100188303c0e0002f7000060080b0381c0502f7000100180f3e40e070007000100180f118570002f7
  | 7, 7, 11 => 0x6100fe02c0e070007000060c80f02c0e200007000100180f02c1c15c007000100185f03c8e2c8007000060080e0141c0002f7000100180f31c0b038007000100180f038870002f7000100180f02c1d070007000220400603c7f02c0e7000100180f02c57000347000220400603c0b0387e7000100180202c0e358007000220400603c0e1607d70001003c0e1f4390003c7000100180f0acb20700070000603c0202c050003c7
  | 7, 7, 12 => 0x100180f28c0b15c0070001017c0b038640e4007000220400620c0f02c0e7000100185f03ca4038007000100180f02c0e1744a7000060940f02c0e070007000100184103c0b0380070001003c0e160390002f7000220400603c0b118577000100180e118640002f7000100180f2880b15c00700010018230080e070007000100180f038140bc3c70003f0180202c0e0700070001003c0b0381c0e46a7000100180f02c5c070007
  | 7, 7, 13 => 0x100180f18c0b014007000100180f02d2e070007000100186f02c0a070007000100180203875070007000220180202c0e0708070000603c0b55405070147000100180b0381cb72db70001003c0b0716f0e4007000100180f2600e358007000100180f038004f6bd70000603c0b5901c200007000100180f0388b0002f7000100186e0340b0280070001002c1c15c640e4007000100180f2901c15c00700022040068640f02c0e7
  | 7, 7, 14 => 0x220180202c0e0141c7000220400603c0b038877000100180f02ceb1600070001003d3f02c0e0e40070000603c0b59005070007000100185f03ca7038007000a10880603c0e070807000100180b03864000347000220400603c0d0387d7000000181f03c0b038006000100180f02c0e1a00070001003edd02c84070007000100184903c0b014007000060080b3300e070007000100180f02c05198007000100180f02c05194007
  | 7, 7, 15 => 0x10018a302c0e190007000220400f02c0e1603970001003c0d038390002f7000100180f038460013d7000220400602c0e11864700010018a202c0e190007002df0180f02c0e070007000100180f0381c5202f7000100180f02ca815c007000fc0180f02c05160007000100180f039451f4007000100188e2c81c1900070001001ade02c0e070007000100180b0381c190007000100180f0a80b038007000100180f29c1c15c007
  | 7, 8, 0 => 0x100193302c0e1749a70001003c0d6080e0e40070000603c0bb841c2000070001003c0e0707d0e40070000603c0202c05070007000000f80f02c0e070146000100180f0381c1282f700010018021c80e070007000100180f02c0e0d8007000100180f02c051b40070000603c0b590a8200007000100180f02c8d160007000220400603c0b0388b70001001ae002c0e07000700010018a40381c190007000960180f1ac0e3d4007
  | 7, 8, 1 => 0x1003c0b3cc1c0001b7002e60180f02c0e0700070000603c0b03893200007000be0400603c0e1f4007000100180b038a8190007000100180f02c5d0b8007000fc0180f0340b014007000100180f02cf3118007000060080b038000505970006c03c0b0381c200007000100180202c8b15c00700010018a70381c190007000100180f02ee5118007000100180f0340b3ac007000100180f02c0eb90007002e304006b880b0381c7
  | 7, 8, 2 => 0x100180f02cb315c007000960185f03c6b03800700010018330381c1f4007000100180f0381c0d02f70001001a5b02c1c15c007000100180f1c00b038007000220400f0340b038397000100180f174571f4007000104bc0b0381c002e87000100180f0381c0502f7000100184b02c0e17400700010378dd02c0e0700070001003ee702c0e070007000063bc0b0381c200007000100180f1440e070007000100180f02d8a15c007
  | 7, 8, 3 => 0x1003c8c02c0e174007000100180f02c0e002ea70000603c0e07080ba40070000603c5502c05070007000100180f0340b038277000060080b07057000147000a10400603c0e160007000220400603c0e24c2f70000617c0202c0e0001470000603c0b16057200007000960180f1ac1c15c0070000607c5f03c0b03800700010018b602c0e1180070001003c0b039450e4007000d40400603c0e118007000100180f0340b234007
  | 7, 8, 4 => 0x100180f02c0e002ee700010019330381c2682f70001003c0b03aed070007000100180f02c050640070001001802038461f4007000100180f2c00e160007000066240f02c0e0700070000603c0b1201c200007000106b40f02c84118007000001000f02c0e0701b60001003c0b038d2118007000100180fbb00b0380070001003cfd02c0e070007000061040202c0e0001470000603c5502cd30700070000603c0b03880002eb7
  | 7, 8, 5 => 0x100180f02ef1070007000100180f02c0ebc00070001001aef02c0e07000700010018020381c39c007000100180f0702e0002f70000603c0b03a08200007000100180b0385841800700010018020340b038007000100180f3940e0704a700010018020381c390007000105c52f02c1c15c007000100180e1747d1900070016e018230080e070007000100180f014730002f700010018b602c5a070007000105c45f4bc0b038007
  | 7, 8, 6 => 0x107340603c0b038007002f40180202c0e070007001cc0400603c0b0380070001003c3702c050700070001003c0b174570e4007000100180f02cb515c00700010018600381cbcc007000a10400603c0d0380070001001af203c0b038007000100180f1080e0002f70000603c0d02c572000070000602c0e16064200007000be0400f02c0e0e4007000960186b0381c190007000100184b0381c0002f7000100180b038b3190007
  | 7, 8, 7 => 0x100180f039001f40070000603c0b03af8200007000220400603c0b014737000100180f02c0ebdc0070001003c8c0381c0002f7000100186e17c0b028007000a10400603c0e0702f7000060082a02c0e070007000101780202c0e070007000100180f02c0ebd80070000603c0b0381cbd4007000100cc0b0381c0e40070000603c0b0381c534007000100180f02c7a038007000100180f3ec0b0388f7000960180202c05070007
  | 7, 8, 8 => 0x220400612c0b0381c7000100180f02c0ebf4007000100180f03afc0002f7000061b82502c0a0700070000603efb02c0e070007000220400617c0f0387d7000100180b0141c054007000100180f0340b110007000220400603c0b0702e7000100180b3ac0a070007000100180f02c0e428007000100180d02c0e4180070001001afa03c0b038007000100180f238b217400700010018ae02c0e1180070000603c0b03af9200007
  | 7, 8, 9 => 0x100180f2900e174007000100180b2d40e1900070001008c0303c0e070007001070400603c0b038007000100180f02c051f8007000100180f014581f4007000000400603c0b038276000103f80b0381c0001b7000060080b0141c0e4007000220400603c4202c0e7000100180f02d25118747000060340b03864200007000220400603c1c15c7d7000100080b038460e400700006bf80f02c0e07000700010018fe02c0e118007
  | 7, 8, 10 => 0x100180f3940e0003c7000220400f2300b0381c7000100184b3940e070007000100180202c570003c7000100180f02c0e002ff70001003c1c15c390002f70000603c0b014000503c7000100180f02da20700070001017c0f038390002f7000100180f02e6d15c007000100180f02c0e4340070001033c0f2600e1600070000603c0b5901c9080070004003c0b2600e070007000100180f1fc0b0140070001002c0e174640e4007
  | 7, 8, 11 => 0x100180f02c0ec04007000100f80f1c80e0700070017b1300f02c0e118007000100180f038000d02f70001043c0f02c0e070007000060080b0141c200007000060080b038051cc007000100196b2d80b038007000100180f02c481940070016e0180202c0e16000700010018560080b03800700010c000f2600e07000700010018b602c0e0706a7000064d40f02c0e200007000100180f29c0e174007000100188303c0b014007
  | 7, 8, 12 => 0x220400603c0e1182f7000100180f2880e0002f7001850180f0a80b038007000100180f02c572f0007000100180f02c0521c0070001003c0b039000e4007000fc0185f03c0b014007000100180b0387621c007000100180202c53070007000100180f02f03070007000000183302c05070006000100180f034051f4007000100180f02f02038007000100185f03c0b3ac00700022040060381c1f4647000060080b0381c0b8007
  | 7, 8, 13 => 0x100180f3cc1c1f40070016e018020340b038007000000180202c05118006000100180f02c0522c007000100180f02c0e444007000100185f03c0b234007000100f80f02c0e1600070001003c0b014580e4007000100180b01446190007000100180f0381c128f67000220400f02c1c15c397000100381c190390002f70000603c0b1681c200007000220405f03c0b038397000100180202c0e3d40070001001ab102c0e070007
  | 7, 8, 14 => 0x100180fc1c0e070007000060080b03879070007000100180fc180b038007000100180f02c0ec140070000603c0202c4807000700010018c403c0b03800700010018023ec0e0702f70004c03c0b0381c0004a7000220400603c0b038347000100180f02c0ec10007000100180f0389a0bc3c7000100185f03c0b038277000be088100180f02c57700010018023e40e070007000060080b014b20700070000603c0b0393b200007
  | 7, 8, 15 => 0x1001b0a03c0b03800700010018b60381c1f4007000960180f1ac0e17400700010a6c5e03c0b038007000fc0180b0141c19000700010019de03c0b038007000100180b038bc1900070001001b0902c0e070007000100180f02ceb25c007000100180f02c0e0508f7000100180f02c1cc20007000100180f02cb115c007000100180b3ac1c190007000100180f038a80002f7000220400603c8e2c81c7000220400603c0b0381c7
  | 7, 9, 0 => 0x10018df02c0e000747000100f80f0340b0380070001003c0d02c050e4007000100180f02c0e090007000100180202c1c15c0070001003c0e070390013d7000220400b0381c190397000220400603ca40381c70000603c0b0141c000147000100185f0080b038007000220400603ca302c0e7000060080b0385d00014700010c300f02c0e070007001570180f02c0e0503c70001001b0b03c0b038007000220400603ca202c0e7
  | 7, 9, 1 => 0x100180fc380b038007000100180f014930002f7000060940202c0e07000700010018410080b038007000100180f02c0ec34007000a10400603c1c15c007000be088100180b038647000100180f4500e070007000106b40f2101c1f40070001003c0e3481c1f4007000a10400617c0f0380070000617c0f02c57200007000100180f02c92014007000100180f02e8a0a0007000100180b2341c190007000100180f02cc315c007
  | 7, 9, 2 => 0x1003c0b3cc1c0e4007000100180f02c0e000e27000100185f03cb0038007000100180b038b1190007000220400603c0b038a870000603c0e1f4800003c7000100180f02c0eaec007000100180f02c0e0730f70001003c0e1f4bc0e4007000060080b5901c200007000106d80b0381c0e4007000220400603ca70381c7000105c52f02c0e174007000101300f02c0e0704a7000100180f02c050704a7000100180f0387d001517
  | 7, 9, 3 => 0x1200411e03c0b0381c7000100180b038c31900070000603c0e160800002f7000100180b07057418007000100180f2140b0380070000603c0b0381c2006a700010018020a80b038007000100180f038b30002f7000060080b01515070007000100185f02c0e418007000100180f02c0ec48007000100191703c0b038007000100180b0381cc44007000100180f02f10070007000100480f02c0e070007000100180f2c01c15c007
  | 7, 9, 4 => 0x100180f02c0e7d0007003150180202c0e070007000100186e02c0a174007000000180f02c2c0700060000603c0b0716f200007000100180f02c0e073147000a1040060381c1900070000602c1c15c64200007000100180f02cc8038007000102d80b0381c0e4007000100180f02c0e001b87000100185003c0b2040070000617c0b03864200007000d40400f0381c0e4007000060080e070000502f7000100180f02c0ec4c3c7
  | 7, 9, 5 => 0x220400603c0e1747d7000105c52f0381c0002f700010018b00381c19000700010018fe0381c1f4007000100f84d02c0e0700070000603c0b0141c5bc0070000603d3f02c0e200007000100180f02c730b8007000100180f0a8980380070001003c0b01447070007000100180fc640b0380070000603c0bc600507000700010018564bc0b038007000100180f02c0e07317700010018ae0381c1f4007000100180e07064c58007
  | 7, 9, 6 => 0x603c0d038800002f700010c792f02c0e070007000100180f02c53c74007000222580603c6b0381c70000f02c0e0e4800003c7000100180b0381cc70007000220400603c0b038b37000100180f02c1cc6c00700010018aa02c0e0709a7000100193302c050709a70001001b1a03c0b0380070001003c0b03839001517001570180f02c0e070147000100180f4941c1f4747000100182303c0e160007000100080e0707d0e4007
  | 7, 9, 7 => 0x603c0b0397e200007000100180f03a650002f7000103e80f0340b038007000100184b02c05070007000100180b038760003c700022040062440b0381c7000100185f03c051f400700010018020381c0502f70001003c0e174390002f7000104780f02c0e06c3c7000220180202c0e070147000100193302cd30709a700010018510080e070007000100180f02c0e129017000100180f03875160007000220180f02c0e160807
  | 7, 9, 8 => 0x10019c402c0e0709a7000100185003c0e1f4007000100180f02ceb174007000100182303c0d03800700022041714bc0b0381c7000100180f0381cc802f7000100186e0281c0002f70000603c5502c0e1180070017b1300f0381c1f4007000100180f02cd30003c70000603c0e0707d2000070001001b1f02c0e0700070001033c0f2601c15c007000100f80f02c530700070001033c5f03c98038007000100180f1080b014007
  | 7, 9, 9 => 0x100189e03c0b01400700006c900202c0e070007000100180f1c80e1600070001001b2302c0e070007000220180f0340b038807002040400603c0b0380070011e0180202c050700070016e0180202c1c15c007000060080bc8805070007000100181e02c0e070007000fc0180f02c05174007000102b80b0381c0e4007000100180f02c0e0008f70001003c8c02c05070007000100180b0381cc840070016e0185f0080b038007
  | 7, 9, 10 => 0x18020141c1f40060001017e9f03c0b038007001f20180202c0e0700070001033c980381c190007000100180f02c8d174007000100180f02c0ec98007000100180f02c9f07000700010018050707d190007000100180f02c1cc940070000603c0b039452000070016e018410080b0380070001003c0b4941c0e4747000220400f02c0e174397000220400603c0b2d40e7000103f80b0381c0e40070001003c8c02cd3070007
  | 7, 9, 11 => 0x100180f02c2815c007000060080b55405070007000100180f02c0eca0007000100f80f02c1c15c00700010018231800e070007000100180f23842038007000100f85f03c0b0380070001017c0f02c050e400700022040061b80b0281c70001003c3702c0e118007000100186e02c0a3040070000603c0e2a07d200007000100180fc9c0e070007000100180f014460002f70001001802038000bc3c7000100180f02cd115c007
  | 7, 9, 12 => 0x1001b2d02c0e070007000101400f02c0e0e4007000100180202c0e4280070032c0400603c0bcac1c7000100180f02c05070007000fc0180f0141c0002f7000100180b038760700070000603f2a0381cca4007000104780f02c0e0701b7000100180f3ac1c0002f7000100180f02c0500034700006008fb02c05070007002311300f02c0e07000700010019090cc0b0380070000f02c0e07039200007000100180203498038007
  | 7, 9, 13 => 0x100180f28c0b0140070001008c030080e070007000060cc0b0381c200007000104780f2900e0701b7000220400603c0b014467000100180f2880b014007000100180f02cd307000700022040060080b0383c7000100180b038d1190007000a10400603c0e174007000220400f0381c0e42f7000100180f02d640003c70000603c0b17457200007000100180b03846054007000be0180f02c0e2000070000603c0b0141ccb8007
  | 7, 9, 14 => 0x61840202c05070007000061000f02c0e0003c700107284100180f038007000100184903c0e1f4007000100180f038661f4007000a1088100180f0383c7000100180f038651f4007000be088100180f0382f7000100f80b0381c1900070000600b2f02c0e0700070001002c05070640e4007000060080b0152c070007000100180f29005070007000100180e0701542c007000100180f2341c0002f7000060940f02c84070007
  | 7, 9, 15 => 0x100180f02c0ecc8007000100180f02c0ecc4007000223f00603c0b0141c7000100180f29c05070007000220400603c0b038bc7000100180b0385d418007000220400603c0b3ac1c7000100180f038b10002f7000060092f02c05070007000060cc0b038050700070000f02c0e2a0392000070021a0180f02c05070007000100180f2c00e174007000000080b0141c0e4006000100180b038281900070001003c0b0381ccc0007
  | 7, 10, 0 => 0x617c0f038800002f7000220400603c0b2341c7000100191002c0e0700070001003c0b0381ccdc007000100180f038c30002f70001001b3612c0b038007003350180202c0e07000700010018020381c0002f7000100180f29cd3070007000101780f02c0e1600070000602c0e17464200007000060080b0381ccd0007000100180fccc0b038007000100186e02cc8028007000100180f02c052a0007000060080b03846200007
  | 7, 10, 1 => 0x101b00f02c0e0003c7000103e85f03c0b03800700010018e102c0e0700070017b03c0b0381c49c0070001001b3c03c0b038007000100180f02cf3cec007000100184d1c80e0700070033a0180f02c05070007000000182502c0a070006000100180f0386d1f40070000603c1c15c800002f70001003c0b0381cce41b70001003cb003884070007000100180f02c0e2688f7000060080b03805118007000100180f02c0ece0007
  | 7, 10, 2 => 0x100185036c0b038007000100182317c0f038007000220400603e7b0381c7000101240f02c0e0e4007000100180f3948d0700070001003c0b038660e40070001003c0b038650e4007000100180f02c0ecfc0070000603c0e1e4750700070001003c6302c0e0e40070001001b3e03c0b038007000100180fcf40e0702f7000100180202c0e444007000220400603c0b038b17000100180f02c5735800700010018ec02c0e070007
  | 7, 10, 3 => 0x1033c0f2600e174007000220400603c0b038c37000100180f03a870002f70001003c0e07039d00007000100180f0145d1f4007000100180e071060002f700022040060080b0381c7000100184d02c0e160007000100180202c0e304007000100180f1c853070007000101780f0340b038007000100180202d410700070000603c0b03900200007000100182303c1c15c007000100180f02d64070007000100180202c0e240007
  | 7, 10, 4 => 0x61000f02c0e0700070001003c0ea301c0002f70000603c550381c1f40070001003c0b0381cd040070000603c0b01458200007000960180f1ac05070007000a1088100180f0381c7000000400603c16014006000100180f1d41c15c00700010018231040f038007000220180f02c1c15c807000060381c190800002f7000100180f02c052cc007000100185f03c0e1d4007000220185f03c0b0388070001003c0b3481c000747
  | 7, 10, 5 => 0x21a088060080b0381c70001003c0b0386d0e40070016e0180202c0e174007000100180f02c531600070000670c0202c050700070001003c0b0381cd1000700010018023940e070007000100180b038d6190007000100180f02c480003c7000066ac0b0381c200007000100180b0381cd0c007000100180f02f42070007000100180f02e2e038007000060080b0141c000147000066a8ae02c0e200007000100180bac01c190007
  | 7, 10, 6 => 0x100185003cf7038007000100180b15c641f8007000220400602c0e071067000100180f02d642a0007000105c52f02c05070007000100180f02c0e073467000100184d0340b038007000061300f02c0e0704a700010018230381c190007000100180f02c0e1184a7000061000f02c0e4a8007000061000f2900e070007000100180f02c0ed14007000100180f038191f4007000220400603cb00381c700010018024500e070007
  | 7, 10, 7 => 0x603c0d02c052000070000603c0b0382c070007000060080b0381c002217000100180f02ee1070007000100185f03c72038007000100180e1d41c1900070000603c0e070800013d70001003c0b0381cd20007000220180b0381c19080700010018fe02cf3070007003470180f02c0e070007000101b80f02cd20700070001001b3603c0b038007000100198b02d2c070007000100180f02c0e001057000100180f0340bb48007
  | 7, 10, 8 => 0x2250180202c0e070007000100180f02c0e0034b7000000184903c0b014006000a10401203c0e0700070000603c0b03879160007000100f80f02c0e1740070001001b4a02c0e0700070001003c0b0145d0e4007000100180f02cb5014007000101b00f02c0e0700070000603c0b03880d240070001003c370381c1f4007000100180f3ec0e1602f7002140180b0381c41800700010019170080b038007000100180f1c81c15c007
  | 7, 10, 9 => 0x100180f0ac0d014007000100180e0707d0540070034c0400603c0b0381c70000603d3102c0e0700070000603c0b3cc1c2000070016e018020381c0002f7000100180202c0e2bc007000102080f02c0e0700070000f1540b0381c0e4007000108dc0603c0b0380070000603c0e1f4bc200007000106b40603c0b0a0007000100180202cc80380070000608c0f00805070007000100180f0340b14c00700010018234600e070007
  | 7, 10, 10 => 0x22040cf03c980381c70001001b4d02c0e070007000100180f02c0e002eb7000100193302c0e1189a7000060940f02c0e160007000100180f0387d1f8007001fc0180202c0e07000700010018720381c1900070001003c0802c0e070007000220400603c050707d7001570180202c0e070147000062b80b038800003c700010018230080e1600070001003c0b038190e40070001003c0b494d2070747000100180f4e80b038007
  | 7, 10, 11 => 0x100180f118571f40070001003c05070390002f7000100184b02c0e118007000100180f02c8b5bc007000100180f2c00e2bc0070034e0400603c0b0381c7000100180b22c57190007000060080b26005070007000100180f02c460b8007000100180f038d10002f7000100180f02c0e7fc0070000603c0d02c0e1e40070000603c0b59058200007000100180f02c48070007000062d80b0381c200007000d40180f0381c200007
  | 7, 10, 12 => 0x60080e0707d200007000100180b0391a0700070000603c0b0381cd44007000100180f0340b15c007001ad03c0b2101c200007000225b8060080b0381c7000100180f038280002f70000f02c0e3481c200007000100180f070e415c0070001001b5003c0b038007000100185f03c0e390007000100188303c0e1f400700010018611800e160007000100180202c050003c70001001b4f03c0b038007000100f80f0381c0002f7
  | 7, 10, 13 => 0x60080e0141c1f4007000100180202c0e0008f7000100180f02c5a0003c7000100180f038871f40070001003c8c02c0e118007000100180b3ac76070007000100184d02c53070007000060940f0340b0380070000617c4903c0b014007000fc0180f02c1c0b800700010018230080d038007000104580f02c84070007000100180f02d250640070000603c0b03880001517000fc0180f02c051cc0070001001b5202c0e070007
  | 7, 10, 14 => 0x100180e1187d1900070000603c0202c05160007000100180f02c0ebe4007000100f80f02c0e240007000101780f02c1c15c007000100180f02c0ebe0007000100180f03aa80002f7000100180f02c1cd53537000100185602c0e028007000101785f03c0b0380070001002c0e070150e4007000220400603c0b038d170000603c0b03934070007000100180f02c052f00070000603c0e174800002f70000603c0d02d64200007
  | 7, 10, 15 => 0x100180f02c1cd5c007000100180d02c0e190007000961b00f1ac0e070007000220400603c0b038287000100180f0388b1f4007000062b80b0381cb44007000100180f02c0e000bd7000100180e070e4190007000100191c03c0b0380070001003c7f02c0e0e4007000100180fd580b038007000100180f02f550380070001003c0b0387e0e40070001003c0e1607d0e4007000220403e03c0b0381c7000220400f02c05070397
  | 7, 11, 0 => 0x100180f02c052c4007000100180f0387d8a4007000100180f0381c0003d7000100180fd6c0b0388f70001020c0f02c0e0e4007000100180b03b5a190007000062b80b0381c2000070001003c0b118570e4007000100180f038580502f7000100180f02c0ed64007000100182303c0e174007000100180f0381c2fc2f7000100180f2600e0008f7000220400603c0b03b587000be088100180f02c057000100180f02ece15c007
  | 7, 11, 1 => 0x100180f02c0ed700070001003c0d0387d0e40070000603c020340b014007000100184d02c1c15c007000101780b0381c190007001710180202c05070007000104780202c0e0701b7000100185f1340b0380070000603c0b4941c2007470000202c0e07039200007000101845e1800e070007000100180f03875174007000220180f02c0e174807000063f80b0381c200007000100180f02c0a064007000100180f84c0b038007
  | 7, 11, 2 => 0x100180202cd30700070021a9140603c0b0381c7000100180f02c0ed780070000603c0b7501c200007000101b06103c0e070007000100186103c0b2040070000617c0f02c052000070004c03c0b0381cd74007000100185603c0b15c007000100180f02c0530c007000060080b1ac0e1740070000202c0e0141c0e40070001003c0b038870e40070001001ad303c0b15c007000100180f238b2118007000100180202c05070007
  | 7, 11, 3 => 0x100180f02c5a0700070001003c0b0388b0e4007000000180b0141c054006000062b80b038a8200007000100185f03c0b14c0070001003c0b0381cd8b617000100180f02c0e070c570001001b6003c0b0380070001002c0e118640e4007000100180f0340e0502f7000100180f2900e118007000100180f02cd330c007000100180fd7c0b038007000100180f0381c1f44a7000a10400603c05070007000100180f038d60002f7
  | 7, 11, 4 => 0x220180f0381c2002f70001083e4603c0b038007000100180fd940e070007000100192102c0e070007000100180b15c640003c7000060940b0380a070007000060080b18005070007000100180f29c0e118007000100180b0381cd90007000061400f02c0e200007000100180f02cf515c007000100180f1c80e174007000100180fd8c0b038007000100180f2c005070007002500400603c0e070007000100180f02c0e1a83c7
  | 7, 11, 5 => 0x100180f02d6f0003c7000100180b0141c418007000060080b494050700070001003c0b260f3070007
  | 8, 0, 0 => 0x100180f02c0e07000b1a0000400620c0f02c0e070008000000400617c0f02c57001c000400603c0b0381c874008000104780603c0b038000f20003f0100180f02c0e160008000100180f02c0e4541c0020000400603c8e02c05070008000100180f02d640381c0020000400f02c0ed981c0e4008000100180f02c0e118000be0000400603c7f02c0e070008000100180f02c0e072610020000180f02c0e0281c200008000100184c03c0b038580020000400602c0e0707d190008
  | 8, 0, 1 => 0x1001a3b03c0b07057002000000100180f02c1c5bc007000100180f02c0e22c1c002000000100180b07057190007000100180f3ec0b038000f2000000100185f02c0e190007000000400603c0e160000bdc003f0100180f0340b038008000000400603c0b0381c1a9c000400603c0202c0e070008000100180f02c0e4981c0020000400603c0d0381c1f4008000000400603c0e1f4000f1c00040061300f0340b0380080016e0180f02c0e070800020000400603f670381c0002f8
  | 8, 0, 2 => 0x1003c0d02c0e070390020000411e0180f02c0e070008000100180f02c0e2105d002000000220400603c0b038587000000400603c0d038000bdc000001003c0b038390003c7000100180f02c0e160570020000400603c0bc880e070008000100186103c0b038000f20000180f02c0e07064200008000100180fda00b0381c0020000400603c0b9100e070008000100180f02c0e071060020000400603c5502c0e070008000000400603d3f02c0e001c000400603c0b0381c908008
  | 8, 0, 3 => 0x100180f02c0e1747d0020000420f0180f0340b0380080016e0400603c0b03865002000088100180f02c050700080001001b6903c0b0381c002000000100180f0381c1f4007000104780603ca40381c0020000400603c0b038480700080000603c0b0381c200001d20000400603c0e24c1c0002f80001003c0b0381c0e61100200055c100180f02c0e174008000100180f4bc0b038000f20006140603c0b0381c200008000106b40603c0b2101c0020000400603c0b038d2070008
  | 8, 0, 4 => 0x100180f02c0e07339002000040060080b0381c0e4008000061b80f02c0e0708000200055c100180f0381c0002f80036a0400603c0b0381c0020000400603c0e2101c0002f8000100180f02c0ecac1c0020000400603cfb02c0e070008000100180f02c0e0729e0020000400617c0f02cf703800800000088100180f0340b039c000400603c0d02c0e15c008000100180f02e8a070570020000400603c0b03955070008000100185f03c0ba280e002000258100180202c0e070008
  | 8, 0, 5 => 0x2f8100180f02c0e001c000400617c0f0381c1f4008000100184c03c0b070570020000400603d2f02c0e070008000100193303c0b03858002000040061305f03c0b038008000100180f02c0e000140f20000001003c0b0381c0e400700010db00603c0b0381c0020000400603c0b0735415c008000100186103c0b0381c0020000400602e8a0381c190008000100180fdac0b0381c002000cb0100180f02c0e070008000100180f02c0e4b01c0020005b80603c0202c0e070008
  | 8, 0, 6 => 0xfc0400603c0b07057002000040060080b03805070008000100180f02c0e072a50020003f0100185f03c0b03800800000040060cc0b0381c001c000180f02c6b0381c200008000000400603c0b17457001c00089570400603c0b0381c80017b0184c03c0b0381c0020000400603c0b0381cdb4008000100180f0340b039870020005ec100180f02c0e118008001570400603c0b03890002000040060080b0381c200008000220400603c0b038840720000400603c0e61c1c390008
  | 8, 0, 7 => 0x100180f02c0e07362002000000100180f070570002f7000fc0400602c0e070640020000400603c0b4940e21c0080001017c0f02c0e07039002000000100185f03c0e0002f7000000400602c0e17464001c000400f02c0e070390002f8000100180f02c0e0700012a0000400603c0b0385a070008000100180202c0e2c81c002000000100180202c0e118007000100184c02c0e07064002000040064cc0f0340b038008000220400603c0b0381c1f60000400603c0b0381c001488
  | 8, 0, 8 => 0x100180f28c0b0381c002000000220400617c0f02c0e7000100185f03c0b038570020000400603c0b038580001b8000000400603c0b03900001c000420f0180f02c1c15c0080001083c0617c0f02c0e002000041ad0180f02c0e16000800010019c303c0b0381c0020000400603c0b2600e0003c8000100180f02c0e070000d200033c0603c0b0381c200008000100180f02c0e070000520000400f6080b0381c0e4008000100180f02c0e0736e0020000400603d9302c0e070008
  | 8, 0, 9 => 0xa10400603c0b0381c002000000220400602c0e070647000100180b0381c15c640020000400603c0bc600e070008000100180f0340b0380006e0000400603c0b038a80700080001083c0602c0e070640020000400603ee202c0e070008000100180f02c0e0736f002000041ad0180f0340b038008000100180f2380b03846002000040064cc0b0381c0009a8000000400603c0b01458001c000400603c0b0381cbcc00800000088100180f02c1c15dc00000100180e070640002f7
  | 8, 0, 10 => 0x100185f4cc0f02c0e0020005ec100180f0381c1f4008000000400603c0b3cc1c001c000400603c0b0381cb70008000100180fa280e070000be000040061300f02c0e174008000109300603c0b070570020000400603c0b038641f8008000000400603c0e1f4bc001c00041710180f02c0e0003c8000100180f02d87070570020000400617c0f02c0e61c008000000400603c0d02c05001c009a4100180f02c0e070008000100180f02c0e0716f002000000100180f0381c0013d7
  | 8, 0, 11 => 0x400f02c0e3481c001c00041160180f02c05070008000220400603c0ba280e0720000400603c0b4940e0003c8000100180f02c60038000f200055c100180f02c05070008000100180f02c052101c002000043710180f02c0e070008000100180b03987070640020000400603c0b03b7007000800010478060080b0381c002000088109140603c0b0381c8000fc0400603c0b0385d00200000010018b602c0e07000700000350100180f0381c001c00040064cc0f02c1c15c008
  | 8, 0, 12 => 0x100180f02c0e0009a0f2000043720180f02c0e070008000100180f02cb50381c002000000100180f0385d0002f70001094c0f02c0e070390020000180f0340b0381c200008000000180f02c0e200000f1c00040064cc0b0381c190008000100180f02e640381c0020000400603c3702c0e070008000100180f02c050707d002000040061300f0381c0002f8000000400603c0b03800545c00088100180f02c0e11800800000040060080e0707d001c00000106b40f02c84070007
  | 8, 0, 13 => 0x40062b80b0381c001c000400603c0b0380a0003c800022040061300f02c0e07200004006dd80f02c0e0700080001091c0603c0b0381c0020000400603c0b0381c00375800282088100180f02c0e0720000400603c0b0381ccb8008000fc0400603c0e070000be000043740180f02c0e070008000105c40603c0b0381c002000040061400f0340b03800800010018023ec0b0381c0020000400603c0bdcc0e070008002310400603c0b0381c0020005ec1003c0b0381c0e4008
  | 8, 0, 14 => 0x960400603c0b03858002000088fc0400603c0b0381c8000100180f02c1c15c0006e0000400603c8e0381c1f4008000100185f03c0b0380006e000040060092f02c0e0700080021a0400603c0b0381c002000000100180f02d25070747000000400202c0e07039001c00000220400603c0b0385d700000040063f80b0381c001c00040061840202c0e070008000106b40603c0b070570020000400603c0b0385d15c008000106b40617c0f02c0e002000040060080b0392c070008
  | 8, 0, 15 => 0x100180f02c0e16039002000000100185003c0b0380070001001a4603c0b0381c0020000400603c0b0381c0009a8000100180f02c0e000746c20000400603c0bddc0e070008000106b40602c0e070640020000400603c4d02c0e0700080001083c0603c0e070000be0000017b1300f02c0e0700070033a0400603c0b0381c0020000000603c0b0381c200007000100186103c980381c002000000100185f03c0b0140070016e0400603c0b038000f20000400603c0b4940e070008
  | 8, 1, 0 => 0x100180202c0e070000520000881083c0603c0b0381c8000100180f02c0e16080002000258100180f1ac0e070008000000180f02c0e2a080001c00000000180202c05070006000100180f02c0e0281c0020000400f2380b0381c0e4008000be088100180f02c0e0720000411e0180f02c0e344008000000400602c0507064001c000881001a8103c0b0381c8000960400603c0d02c0e002000000220400603c0e0702f7000100180f0381c15c000be0000400602c0e070640001b8
  | 8, 1, 1 => 0x220400603c0e0707d0020000400603c0e61c1c0002f8000100180f02c0e072660020000400603c0b03b780700080000617c0f02c0e070800020000400603c0b038001d03c8000100180f02c0e073200020005b8100180f02c0e070008000100180f02c0e014580020000180f02c0e070800002f8000220400603c0b0381c15e000088100180f02dbd0381c8000100180f0340b038390020000400603e6302c0e070008000100193303c0b0385d0020000400603c0b038640003c8
  | 8, 1, 2 => 0x100186e03c0b038000f20000400686c0f02c0e070008000100193303c0e070000be0000400603c0b0381c0028b8000100180f0340b038050020000400608c0f0080e070008000100180f02e8a0141c002000000100184903c0b038007000000400603c0b03866001c00000100180f18c0b038007000100180f02c0e0715f0020000180f02c0e07080818008000100182303c0b0381c0020000400603c0d02c0e200008000100180f02c0e2c858002000040061405f03c0b038008
  | 8, 1, 3 => 0x100180f02c0e070001d20000400603c0b0153707000800022040064cc0f02c0e0720000400603c0b0381c002db8000220400f02c0e07039002000041ad0180f02c0e174008000100180202c980381c0020000400603c0b038f3070008000100180f02c0e070640020000400603c0b03ae5070008000960400603c0b038f5002000040061840f1800e070008000100180f02c0e07379002000088100180f02c0e61c1c8000100180f0340b03819002000040de0180f02c0e070008
  | 8, 1, 4 => 0xfc0400603c0b0141c002000258100180f02c1c15c008000100180f2300b0381c0020000400603c0b0381c964008000106b40f02c0e2101c002000258100185f03c0b038008000100185f1240f02c0e002000df0100180f02c0e070008000000400603c0b0145d001c000400603c0b0705792c008000be088100180f02c0e0020000400603c0b1ac0e0003c80001001b7b03c0b0381c00200004006de80f02c0e070008000100184c03c0b0141c0020000400603c0b0385d0001b8
  | 8, 1, 5 => 0x100180f02c0e07000e020000400617c0f02c0e0e4008000100180f02c0e1187d0020000400603c0e0700006c2f8000000400603c0b03819001c00041ad0180f0381c0002f8000100186e03c0b0381c002000040066780f02c0e070008000100180f0080b038580020000400603c0bdfc0e070008001570400603c0b038460020000400f02c0e2101c0001b80037e0400603c0b0381c0020000000603c5502c0e070007000100180f02c0e210460020000400603c0bdf40e070008
  | 8, 1, 6 => 0x100180f02d250381c1d2000088106b40603c0b0381c8000100180f0381c1f782002000042a30180f02c0e070008000100180f02c0e0a01c0020000400603c0b03b81070008000100180f0080d02c0e00200004006a000f02c0e070008000105c4060080b0381c0020000400603f5b02c0e070008000000400f0dc0b0381c001c00040cf0180f02c0e0003c8000000400603c05070000bdc00258100180b0381c190008000100180fcf40b0381c0020000400603c0b070570e4008
  | 8, 1, 7 => 0x400603c7f02c0e001c00000100180f038581f400700000088100180f02c05071c000400603c0b0141c15c008000100185f03c0b038050020005ec0603c0b0381c200008000000400602c0e07015001c000400602c0e070640e4008002e30400603c0b0381c002000088100180f02c0e0701b80001083c0603c0b0141c0020000400603c0b3ac1c0009a8000104780603c0b038580020000400603c0b07057200008000100185f03c0b038800020000400603c0b0381cd74008
  | 8, 1, 8 => 0x400603c0d0387d001c00040060080b0381c0009a8000100180b03805070640020000400f02c0e070396dc008000000180202c0e07080001c000400603d9102c0e070008000100180f3ec0b03858002000000100188303c0b038007000104780603c0d02c0e0020000400602c0e07064200008000100180f02cb207057002000000100180f02c4615c007000100185f03c0b038b2002000040060080b4940e070008000100180202c600381c00200004006e0c0f02c0e070008
  | 8, 1, 9 => 0x400603c0b0388b001c00e14100180f02c0e070008000100180202c0e0281c0020000400603c0d3ec0b038008000100180f4bc0b038580020000400602c0e2c81c190008000000400f02c0e16039001c00000100180b03846190007000100186103c0b03858002000e10100180f02c0e070008000106b40603c0b038af0020000400603c0b01587070008000100180f02c0e070d6002000000060080b038050700070001033c0603c0b0381c0020000400603cdd02c0e070008
  | 8, 1, 10 => 0x100180f02c0ed981c0020000400603d2f0340b038008000105c4064bc0b0381c0020000001003c0d02c0e0e4007000100186103c0d02c0e00200055c100180f0381c1f4008000100180ba180e070640020000180f2380b0381c200008000100180f038840707d002000040064cc0f02cd30700080016e040060080b0381c002000258100180f02c0e1740080001003c0b6680e070390020000400603caa02c0e070008000100193303c0b0141c0020000400603c2b02c05070008
  | 8, 1, 11 => 0x960400603c0e070000be0000400603c0b03858000148000100180f02c8b07057002000040de0180202c0e0700080001001b8603c0b0381c0020000400603c0b0381c000bf8000100184103c0202c0e002000040611780f02c0e0700080017b0400603c0b0386d0020000400603dc402c0e070008000100180f02c0e174390020000400603c0202c1c15c00800010018230080b0381c0020000400617c0f0080b038008000000400603c0b0381c129c00000100180f038930002f7
  | 8, 1, 12 => 0x100184c03c0b03846002000000100180f02c051cc007000100192f02c0e0700026a000000100193302c0e0709a7000100180f0381c0e4000be0000411e0180f02c1c15c008000106b40603c0b0141c0020000411e0185f03c0b038008000100180f02c0e0145d0020006b8100180f0381c0002f8000100180f02c0507000552000614100180202c0e070008000100180202c0e0706400200055c1003c0b0381c0e40080001003c0b03884070390020000400603c0b0385d200008
  | 8, 1, 13 => 0x10e200603c0b0381c0020000400603c0b0381c0502f8000000400603c4202c0e001c00000100180f070571f4007000100180f02c0e2c85d002000000100184b02c0e070007000000400617c0f0387d001c00040060080b4600e070008000000400603c0b0702e001c00088960400603c0b0381c8000101300f02c0e0700006e0000400603c0b0141c0001b8000100180f0340b038000520000400f02c0e0707d0e4008000100180202c0e070001d20000400603f8702c0e070008
  | 8, 1, 14 => 0x1001ac403c0b0381c002000e24100180f02c0e070008000100186e0080b0381c0020000001003c8c02c0e070007000100180f3ec0b07057002000088100180f02c0e070398000100185f03cfb02c0e0020000411e0180b0381c190008002930400603c0b0381c0020000400603c0b0381c7bc008000100180f0381c200000be0003f0100180f02c0e118008000220180f02c0e070800020000400603c0b0381c8f8008000100180f02c0e072110020000400602c0e07064418008
  | 8, 1, 15 => 0x100180f02c0e0002f0f20000001003c0b070570e4007000100186103c0b070570020000400603c0b3300e070008000000405f03c0b03839001c000400603c0b7280e070008000100186117c0f02c0e002000088100180f02c0e07080800010e300603c0e070000be000000100180f038460002f70038b0400603c0b0381c0020000fc100180f02c0e07000800000040060381c1f464001c000400603c0b2600e160008000100180fe280b0381c0020000400603c0e0141c0002f8
  | 8, 2, 0 => 0x1056c0603c0b0381c002000000100180f28c0b038007000100180f4940e1d41c002000088100180f02c0e2c81c800000088100180f02c0e119c00000100180f2880b038007000100180f02c0e118570020000438d0180f02c0e070008000000400603c8e2c81c001c00000100180f02c0e000347000100180202c6b0381c002000088100180f02c0e0141c800010018fb02c0e070640020000400603d2f02c1c15c008000100185f03d2f02c0e00200089c100180f02c0e070008
  | 8, 2, 1 => 0x10018023740b0381c0020000400603c0b0381c568008000000400603c0b038a8001c000400f2383702c0e070008000105c40603c0b03858002000000100180f29c0e070007000100180f02c0e000141660000400603c0b0381cb50008000100180fa280e0707d0020000180f02c0e07080002218000100192f02c0e070640020000400603c0b03876070008000000400b0381c19039001c00000100180f2900e070007000100180f0080b0385d002000040061840b0381c190008
  | 8, 2, 2 => 0x100180f02c84070001d2000040cf0180f2600e070008000100180f02c6003858002000041710180f0340b038008000100180f6080b0381c002000040061300f0381c1f4008000104780603c0b0385d0020000400603c020381c0002f800010e3c0603c0b0381c0020000400617c0f02c0e0003480001003c0b0381c0e6520020000400603c0b07057000148000100180f0381c1f4004f60000400617c0f02c0e0001480001033c060080b0381c0020000438e0180f02c0e070008
  | 8, 2, 3 => 0xfc0400603c0e0707d002000bd0100180f02c0e070008000002580603c6b0381c001c000400603c0b0381c003908000100180b0381c19000052000040062a80202c0e070008000100193303c0b038460020000400664c0b0381c190008000100180f02c0e072ba002000000100180f0385d1f40070017b0400603c0b0381c12a0000400603c0b0381c818008000100180fb740b0381c0020000400f02e8a0381c0e4008000100180f02d2503858002000040061040f02c0e070008
  | 8, 2, 4 => 0x100183e03c0b0381c0020000404c03c0b0381c0e4008000100180f02c05070390020000400603c0b070575bc00800000041714bc0b0381c001c000400603c0d02d25038008000100184303c0b0381c002000040061b80f02c84070008000104780603c0e070000be0000400603cfb02c0e174008000100180f02c0e1600026a0000400603c2a02c0e070008000220400603c0202c0e072000000060080b0381c000147000000180f02c0e16080001c00258100180f02c05070008
  | 8, 2, 5 => 0x100180f02c0ee441c0020005b8100180f02c0e1600080017b0400612c0b0381c002000088104780603c0b0381c8000100180f0381c1f6580020003f01003c0b0381c0e4008000100180f02c0e82c1c0020000400603d2f02c0e174008000100180f0340b0380026a0000001003c0b0385d0e4007000000400603c0b2d40e001c00040061840f02c0e174008000100180f02c98070570020000400617c0f02c98038008000000180f0340b03880001c000400603c0b0380a160008
  | 8, 2, 6 => 0xfc040060cc0b0381c0020000400602c980381c19000800000088100180f0381c1f5c0004006b640f02c0e070008000106b40603c0b038460020000400603c0e070571f4008000100180f0340b0380a0020000400603c0b0381c003538000100180f3bc0b0381c0020000400603c0b0381c0b800800000040061b80b0281c001c000420f0180f0381c1f4008000100180f3ec0e070000be0005ec100180f02c0e0003c8000100180f02c05070800020000400603c0b038051cc008
  | 8, 2, 7 => 0x220400603cfb02c0e0720000400603d2f0381c0002f8000100180f02c052c81c002000040060080d02c0e0700080016e0400603c0d02c0e002000000100180f02c0511800700000040060080b038000f1c000001003c0e070390002f7000100186103c0e070000be00055c0603c0b0381c200008000100180b0381cb7064002000584100180f02c0e0700080000603c0b03884070800020000400603c0b03b92070008000100180f02c0e1180006e0000400603c0b0381c002e88
  | 8, 2, 8 => 0x100180f039870707d002000042470185f03c0b038008000100180f034980381c002000cb0220400603c0b0381c8000003f00603c0b0141c001c000400603c0b03858190008000105c40603c0b070570020000400603c0b0385d000148000000400603c0b3ac1c001c00041710185f03c0b0380080001083c0f02c0e07039002000a64100180f02c0e0700080000603c0b0381c1f4800020000400603c0b03879070008000220400603c0b03b2b0720000400603c0b0381c49c008
  | 8, 2, 9 => 0x603c0b4940e1e41c0020000400603c0b5901c200008000960406c03c0b0381c0020000400602c0e0281c0009a8000100180f02c0e160001d2000000100180f02c8d070007000100182503c0b0381c0020005ec100180f02c0e070008000220400603d2f02c0e0720000400603c0b0381c428008000100180f1140b0381c0020000400694c0f02c0e070008000000881003c0b0381c0e5c000400603f9302c0e07000800022040061840f02c0e0720000400f02c0e070570e4008
  | 8, 2, 10 => 0x62b80f02c0e070800020000400603c0e070000502f8001850400603c0d02c0e0020000400603c0b4941c15c008000100180f02c054541c0020000400603c0b1801c15c008000100185f03c0b4940e0020000400603c0d02c0e190008000100180fe540b0381c002000041710180b0381c190008000100180f02f940381c0020000400603c8e02c0e0003c8000100185f03c0b1800e002000040064cc0f0381c1f4008000100180f2380e2c81c002000000be088100180f02c0e7
  | 8, 2, 11 => 0x400603cb00381c001c000400602c600381c190008000100180f85c0b0381c0020000400603c0b070570009a8000100180f0080b0141c0020000400617e4603c0b038008000100185f03c0b0380026a0000400f02c0e070396640080001003c0b0398707039002000000a10400603c0e070007000000180f02c1c15c80001c00043150180f02c0e070008000100186e03c0b038580020000400603c0d02c0e000748000000185f03c0b03880001c00000100180202c0e070007
  | 8, 2, 12 => 0x16e0400617c0f02c0e0020000400603c8e02c0e0700080001003c0b2600e2101c0020000400602c0e070640009a8000100180202c0e070000be000040061bc0f02c0e070008000100180f02c6b038580020000000602c0e07064200007000100186e03c0d02c0e0020000400603c0b0281c15c008000100185f03c0b0380a0020000413303c0b0381c0e4008000000400602c0e07106001c00088100180f02c0e070148000100180f02c980385d0020000400602d250381c190008
  | 8, 2, 13 => 0x220400603ee202c0e072000088100180f02c0e0003c8001f20400603c0b0381c0020000400602c0e0281c19000800010018410080b0381c002000e5c100180f02c0e070008000100180f02c0e072850020000400603c0e0707d0001b80001001b2403c0b0381c0020000400603f5b0340b038008000104780603c0b0141c002000043960180f02c0e0700080016e0400603c0b070570020000400603c0bc8805070008000106b40603c0e0707d0020000400617c0202c0e070008
  | 8, 2, 14 => 0x220400603c0b2600e0720000400603c0b3200e070008000005b8060080b0381c001c000400603cfb02c050700080000603c0ba280e07080002000041710180f02c0e1740080001033c0603c0b03858002000040061780f02c0e0700080016e0400602c0e07064002000284220400603c0b0381c80001001a1b17c0f02c0e0020000400603c0b55405070008000960400603c0b038460020000416a0180f02c0e07000800000040cf03c980381c001c00000100180f0141c1f4007
  | 8, 2, 15 => 0x400f02c0507039001c00040061840f02c05070008000100186e02c0e0281c002000614100180f02c1c15c008000100180fcbc0b0381c0020000400603c0b0152c070008001850400617c0f02c0e0020000400603d910340b038008000100180f02c1c15c640020000400f02c0e070390001b8000100185f03c0b038640020000400603c0b038460e400800010c000603c0b0381c00200004006e600f02c0e070008000106b40f02c0e07039002000258100180f02c5a070008
  | 8, 3, 0 => 0x3350400603c0b0381c002000088100180f02c0e070008000100180f02c0e07334002000041710180f0381c0002f8000061300f02c0e070800020000400603c0d02c0e358008000100180f02c0e118800020000400603c0b0381ce64008000100180f02d250385d002000000100180f02c0e0a0007000100180f02c600385d0020000400603c0b07057000748000100180f4bc0b0141c002000040cf0180f0340b038008000100185f03c0b038001d2000000100f80f02c0e070007
  | 8, 3, 1 => 0xfc0180f02c0e0141c0020000400603c0b3ac0e070008000100180f02c0e2c846002000040061b80f02c1c15c008000100180b0381c190001d2000040061b85f03c0b03800800010e680603c0b0381c0020003f00603c0b0381c200008000100180f02c0e0700023e0000400602c0e07064002db8000100180f02c0e1740026a000614100180b0381c190008000100180f02c0e014460020000431e0180f02c0e070008000000180f02c0e17480001c00478061000f02c0e070008
  | 8, 3, 2 => 0x100180f02c6b070570020000400670c0f02c05070008000100185f03c0b1ac0e002000040061b80b0381c190008000000180f0381c200000bdc000400603c0b0141c000148002140400603c0b0381c0020000400617c0f02c0e0a0008000100180f02c0e2341c0020000400603c0b03b9b070008000100180f02c0e0285d0020000400603d250381c0002f80017b0400603c0b2341c0020000186e0940f02c0e070008000960400603c0b0381c1aa000088105c40603c0b0381c8
  | 8, 3, 3 => 0x880603c0b0381c201c0004006e740f02c0e0700080000603c0b0381c15c800020000400603c0e0281c0002f8000100180f02c0e0700088600055c0603c0b0381c000148000000400608c0f0381c001c0083c0603c0b0381c200008000220400603c0b4940e072000088100180f02c600381c80017b040060080b0381c002000000100180f02c0e3580070021a088100180f02c0e0720000400603c0e070002682f80039c0400603c0b0381c0020005b8100180f02c0e174008
  | 8, 3, 4 => 0x603c0b0381c2032900200055c100180f02c0e070148000100180f0381c1f439002000040cf0180f02c1c15c008000000400602c0e1907e001c000400603c0202c0e1180080001033c0617c0f02c0e0020000400f02c0e070390036180016e0400603c0e070000be0000400603c0b03b9e070008000220400603c0b0381c26a0000400602c6b0381c190008002250400603c0b0381c0020000400603c3302c0e070008000960400603c0e0707d002000000100180f03875070007
  | 8, 3, 5 => 0x100180f36c0b0381c0020000896e0400603c0b0381c8000100180f2380b038b10020002581003c0b0381c0e4008000000400603c0b22c57001c000400603c0b0385d0007480000603c0b03987070800020000404c03c0b2600e070008000100180f02c980141c0020000400603c0b0381ce08008000100180f02c0e07000c4e000000100180f1c80e070007000100180f02f670381c0020000400603c0b0385d190008000220400603c0b0380a0720007f0100180f02c0e070008
  | 8, 3, 6 => 0x100180f02d9a0381c0020000400603de002c0e070008000100186e03c0b0385d002000614100180f0381c0002f800010e800603c0b0381c00200055c100180f02c0e0003c8000100180f0381c190000be0000411e03c0b0381c0001b8000100180f02c0e210000f20000411e0180f02c0e118008000064cc0f02c0e070800020000400603c0e0141c1f400800010018022380b0381c002000040cf0180b0381c1900080001001b9f03c0b0381c0020000400603c0e0707d200008
  | 8, 3, 7 => 0x1850400603c0b5041c002000041710180f02c05070008000100180f02c0e160000be000088100180f02c0e070648000100180f3ec0b038460020000400603c0b038930700080001003c0b0381c0e4800020000400603c0b039c8070008000100180f02c0e0723a002000000100180f0340b0380070001001b7b03c0e070000be0000400603c0b0387d0003c8000000400603c0e070e4001c000400603c0e070000bc748000100180f02cc80380a002000000100180f038461f4007
  | 8, 3, 8 => 0x100180f02c0e07000e8600055c100180f02c0e070008000100180f4bc0b038460020000400603c0b038840700080001003c0b038b2070390020000001003c0b038460e4007000100186103c0b038460020008481003c0b0381c0e4008000100186e03c0e070000be000088100180f02c0e0707480400603d2f02c0e0141c0024000400603c0b1ac0e1740080001003c0b0380507039002000000101780f02c0e0700070000603f2a02c0e07080002000089850400603c0b0381c8
  | 8, 3, 9 => 0x22040061b80f02c0e072000040061b80f02c0e304008000100180f0340b07057002000088100180202c0e070008000000400603c0b15c000f1c000400617c0f0340b038008000100180f02c0e071d80020000180f02c0e070800001b800000040061340b0381c001c000400603cb602c0e070008000104580603c0b0381c0020000400603c0b49405070008000100180b4940e1d81c0020000400603c0b18005070008001ad0180f02c0e070800020000400f4bc0b0381c0001b8
  | 8, 3, 10 => 0x100184003c0b0381c002000000100180f3ec0e0702f7000220400603c0b1ac0e0720000400603c0b0140a070008000100180d02c0e070640020000400603c0d0a80b038008000000400602c0e190000f1c000400603c0b0381ce8c008000000400603c0b14c1c001c000400603c0b0141c0009a8000100180fe880b0381c002000040cf0180f02c0e174008000100180f0080e0707d002000284220400603c0e070008000000180f02c0507080001c00000100185603c0b038007
  | 8, 3, 11 => 0x2070180f02c0e07080002000000100180f02c1c15c00700096040062d80b0381c0020000400f0080b0381c0e4008000100180f3f80b0381c002000000100185f03c0b038007000064cc0f1540b0381c002000043a40180f02c0e0700080001033c0603c0e070000be0005b8100180f02c05070008000104780603c0e0707d002000040062b80f02c0e070008000061300f02c0e07000052000b8c220400603c0b0381c8000000180f02c0e1e41c001c000400603c0b03846000148
  | 8, 3, 12 => 0x100185f03c0b038000be0000411e03c0b0381c0e40080001001a3b03c0b0381c002000584100180f0340b03800800010e9c0603c0b0381c002000000100180b0381c190007000000400603c2a02c0e001c000400603cfb0381c1f400800022040cf0180f02c0e07200000010018611800e0700070001001ba603c0b0381c0020000000603c0b5901c200007000100180f02c0e073a5002000000060940f02c0e07000700000040061040f02c0e001c0000010018230080e070007
  | 8, 3, 13 => 0x100180f02c05070001d2000040061300f02c0e0003c8000100180f4bc0e0707d0020000400603c0bea00e070008000000400f0381c1f439001c00040061840f0381c1f4008000100185f03c0b070570020000000603c0202c05070007000100180f02c98038460020000400603cfb02c0e514008001850400603c0b0141c0020000400603c0b0141c190008000100180f02c1c15c000be0000400603c0b0388b15c0080017b0400603c0b038580020000415b0180b0381c190008
  | 8, 3, 14 => 0x100180f02c0e07000eaa000040061b80f02c05070008000960180f02c0e070800020000400617c0b0381c19000800010ea40603c0b0381c0020003f0100180f02c0e0003c8000100180b0381c190000be0005ec100180f0340b0380080001003cfb02c0e070390020000400603c0d1140b03800800000040060080b03858001c00042450180f02c0e070008000100180b0381c1915a002000000100180f0381c0502f7000100180f02c0e071a10020000400603c0b0381c948008
  | 8, 3, 15 => 0x400603c0d2600e001c000400603c8e02c0e160008000100184c03c0b0381c0020000411e0180f02c0e0701b8000100180f0381c1f400052000041710180f02c0e118008000100180f02c0e07354002000a08100180f02c0e0700080000603c0b0381c0e4800020000400603c0d0381c0002f8000000400603c0e0002f0f1c000400603c0b0381c0013d80001003d2f02c0e07039002000040062b80b0381c20000800000040060080d02c0e001c000406103c0b0381c0e4008
  | 8, 4, 0 => 0x100180f02c60038460020000180f02c0e0141c20000800157040060080b0381c002000040060080b03884070008000220400603c0d02c0e0720005b8100180f02c4807000800000088100180f02c0e0f1c003f0100180f02c0e070008000100180f02c0e15c000f200004006b645f03c0b038008000100180f02c1c15c00d4e000eb0100180f02c0e070008000000400603c0b0390a001c000180f02c0e07080b44008000100180f02c6b0141c002000043ab0180f02c0e070008
  | 8, 4, 1 => 0x100180f02c0e1180026a0000400603c0beb40e070008002990400617c0f02c0e002000000100180f0381c0002f7000100180f02c0e070001aa00061410018ef02c0e0700080000603c0b038b2070800020000000603c0b03846200007000100180202c0e0707d0020000400f02c0e07039000148000100180f02c0e14c1c0020000400603c0e0707ddbc008000109dc0603c0b0381c0020000400f02c0e073620e4008000100180f2380d02c0e0020000400603c0b4940e118008
  | 8, 4, 2 => 0x400603c0b5041c001c000400603c0b0381c15c008000100180f02c0e073b00020000400603c0b0380a1180080017b0400603c0b070570020000400603c0b0381c9600080017b0400617c0f02c0e0020000400617c0f02c0e428008000100180f02c0eebc1c0020002f8100180f02c0e0700080001001bae03c0b0381c0020000411e0180f02cf3070008000105a80603c0d02c0e00200004006a040f02c0e070008000100180f02c0e174000be000040cf0180f02c05070008
  | 8, 4, 3 => 0x40061040202c0e001c000400617c0f0381c0002f8000104cc0f2300b0381c002000000100180f3940e0700070017b0400602c0e07064002000000100180202c1c15c007000fc0400603c0b038b30020000000603c0b0141c0001470000603c0b5900e07080002000000100185f0080b038007000100180f02c0e070150020005b8100180f02c0e1180080000603c0b0381c98480002000040064cc0f02c0e0003c8000220400603c0b03858002000000220400603c0b0381c7
  | 8, 4, 4 => 0x220400617c0f02c0e072000000100180f02cc80380070000603c0202c0e0141c0020000424c0180f02c0e070008000100180f0340b0380023e0000400603c0b03900070008000105c40603c0e0707d002000088100180f02c0e0702f8001200400603c0b0381c0020000400603c0b0381c6640080000603c0202c0e070800020000400603c0b0381c0501b8000100186c03c0b0381c002000088100180f0340b03800800010a480603c0b0381c0020000400f02c980381c0e4008
  | 8, 4, 5 => 0x100180f4940e0707d0020004780603c0b0381c200008003b20400603c0b0381c0020000400603c0b0380006c3c8000100180f02c0e118001d2000001570180f02c0e070147000106b40603c0b038000f20000400603c8e02c1c15c0080000603c0b0381c202420020000400617c0f2380b038008000100193303c0b0381c0020000400603c0b03846190008001570403e03c0b0381c0020000400603c0b0381c003b18000100180f0ac0b0381c0020000411e018fe02c0e070008
  | 8, 4, 6 => 0x17b0400603c0b0385d0020000180f3ec0b0381c200008000100180b0381c19285002000a88100180f02c0e070008000100186e03c0b03846002000000100180f02c0e0008f7000100180fca80b0381c0020000400603c0e0707d0009a8000100180202e8a0381c002000040062380b0381c190008000000180f0381c1f480001c00040064cc0f29c0e070008000105c40f02c0e070390020000400602c0e07064648008000100180f0340b0141c002000000100180f02c050003c7
  | 8, 4, 7 => 0x411e03c0b0381c06dc000180f4bc0b0381c2000080016e0400603c0e0707d0020000400662c0f02c0e070008000100180f02c6b038460020000000f02c0e07039200007000061840f02c0e070800020000400603c0b0381c0001b8000100184c0080b0381c0020000400603c0b0381c774008000106b40603c0b0381c0020000400603c0becc0e070008000100180f02c0e070005520000400f02d250381c0e40080001003c0b1800e070390020000400603c0e0281c1f4008
  | 8, 4, 8 => 0x100180fed00b0381c0020000400f02c0e0281c0e4008000100180f12c0b0381c0020005ec100180f0381c0002f8000100180f034db02c0e002000000100180f02cd3070007000fc040060080b0381c002000040064cc0f02c0e0709a8000000400603c0b0141c001c00040061406103c0b038008000220400603c0b070570020000400f02c0e070390009a8000000400602c0e1d81c001c000400603c0b0381c000a9800000040060080b0385d001c00088100185f03c0b038008
  | 8, 4, 9 => 0x100180f02c0e5041c002000614100180f0381c1f4008000100180f2380b0385d0020000411e03c0b2600e070008000106cc0603c0b0381c0020000400603c0b0141c0002f8000100180f0381c1f4640020000400603c0b0381c003b58000225ec100180f02c0e072000040cf0180f02c0e118008001570400603c720381c0020005b81003c0b0381c0e400800000040060080e070000bdc000400603c0e0707dde4008000100180f02c0e070002b6000088100180b0381c190008
  | 8, 4, 10 => 0x100185003c0b0381c0020000400602c0ee6c1c19000800000088100180202c0e071c00040060080b0381c15c008000000400603c0b5901c001c000180f02c0e0141c000148001570400603c0b038580020005ec100180f3940e070008000100180fed80b0381c0020000400603c0e0707d0007480001083c060080b0381c0020000400603c0b0388416000800000040060c80f02c0e001c000400617c0f02c050700080001081c0603c0b0381c0020000180f02c0e07080000148
  | 8, 4, 11 => 0x603c0b038a8070800020006141003c0b0381c0e4008000100186e03c0e0707d00200055c100180f0340b038008000100180f02c0e071120020000400f02c0e070640e4008000100180f2380e070000be0000400603c0d02c0e210008000000184003c0b0381c001c00040060080b0381c05400800000284220400603c0e071c00258100180f02c0e0003c8000100180f02c0e1607d0020000400603c0b039000009a80001001bb703c0b0381c002000850100180b0381c190008
  | 8, 4, 12 => 0x220400603c0b0385d0020000400603c0b0381c92c008000100180f02c0e200000f2000b0c100180f02c0e0700080000603c0b2600e07080002000088100180f2380b0381c800000040063bc0b0381c001c00000100180f02c0e24c00700010019e103c0b0381c002000000101b00f02c0e070007000100180f02c0e07000d860000400f4bc0b2600e070008000100180202c0e61c1c0020000400f02c0e07039000748001fc0400603c0b070570020000400603c0b038390003c8
  | 8, 4, 13 => 0x100180f02c0e2c8000f20000400603de002c1c15c008003b80400603c0b0381c0020000400f02d25038d2070008000000400603c0b1201c001c0055c100184d02c0e070008000100180f02c0e014000f2000258100180f02c0e070008000100193303c0b038c3002000040061240f02c0e070008000101b80f02c0e070390020000400603c6302c0e070008000100180f02c050702e002000040064cc0202c0e070008000100180f02d25070001d2000000100180f02c5815c007
  | 8, 4, 14 => 0x1710180f02c0e070800020000400603c0b0381cb44008000105c40f4bc0b0381c0020000400603c0b0281c0007480001033c0603c0e0707d002000043b90180f02c0e070008000220400603c0e070000be0000400f02c6b0381c0e4008000100180f02c1c15e3a0020000400603c0b0381c0e4008001570400603c0b14c1c002000040061b80f02d25070008000000400603c0d02c57001c00000100180b03858190007001ae0400603c0b0381c0020000180f0080b0381c000148
  | 8, 4, 15 => 0x100180202c0e0700006e0000400620c0f4bc0b038008001570400603c0b07057002000040061b80f02c0a070008001570400617c0f02c0e0020000400603c0b2101c15c008000100180f02c0e0141c002000000062b80b0381c200007000100185f03c0b03884002000041ad0180202c0e070008000100180fee80b0381c0020100186e03c0b0381c00014900000040060340b03864001c005ec101300f02c0e0700080017b0400603c0b0141c0020000400603c0b0381c200008
  | 8, 5, 0 => 0x3bb0400603c0b0381c002000041ad0180f2c00e070008000100180f02c1c15c7d0020000400603c0b038a8200008000100185f03c0b0387d0020000180f02d250381c2000080001033c0f02c0e07039002000000100180202c0507000700010e300603c0b0381c0020000180f02c600381c200008000100180202c0e070002a6000000100193503c0b038007002120400603c0b0381c0020000400603c0b03819070008000100198b0080b0381c0020000400603c0b038d3070008
  | 8, 5, 1 => 0x96040061840f0381c002000000100180f02c0e4ec007000100180f02c0e07000ef60000400603c0ba180e070008000100180f0340ba280e0020000180f02c0e070800009a8000000400603c0b1681c001c0055c100180b0381c190008000100180f02c0eef01c0020000400603c0b0705777c008000100180b03884070640020000400603c0202c0e0003c8
  | 9, 0, 0 => 0x5b8100180f02c0e0700080400603c0b0380a0700080400603c0b0381c0009a80000603c0b0381c2000070400603c0b4940e0700080400603c0b1800e070008041710180f02c0e0700080400603c0b2600e0700080400603c0b0381c0001480400603d2f02c0e0700080001003c0b0381c0e4007040061840f02c0e0700080400603cfb02c0e070008000100180f0381c1f40070411e0180f02c0e0700080400603c0202c0e070008
  | 9, 0, 1 => 0x100180f02c0e160007088100180f02c0e0700080400603c8e02c0e070008000100180202c0e0700075ec100180f02c0e0700080400617c0f02c0e0700080400603c0b0381c0002f8000100180f02c0e0700070400603c0d02c0e070008000100180f02c0e0003c7040cf0180f02c0e0700080400603c0b1ac0e070008040061b80f02c0e0700080400603c0b0381c000748614100180f02c0e0700080400603c0b0381c190008
  | 9, 0, 2 => 0x400603c0b03987070008000220400603c0b0381c70400603c0b0381c15c0080420f0180f02c0e070008000100180f0381c0002f73f0100180f02c0e070008000100180f02c0e174007040061300f02c0e0700080400603c0ba280e070008000100180b0381c190007000100180f02c1c15c007000100185f03c0b0380070400603c0b0381c1f400855c100180f02c0e0700080400603c0b03884070008000100180f0340b038007
  | 9, 0, 3 => 0x400603c0b038b2070008000100180f02c0e1180070400603c0b038050700080400603c0b0381c2000080400603c0b0381c0e4008258100180f02c0e070008000100180f02c050700070400603c0b0381c0001b8041ad0180f02c0e070008040064cc0f02c0e070008
  | 10, 0, 0 => 0x100180f02c0e070007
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
  | 0, 0 => 0xf37987000ff000fff80000ffff8000fffe00380000000000f3f9e700000fc00007f87e000000000000000000000000fffc0000fcf0000000000000ff007ff8000000000000000000f379e7000fffffffffffff00000000000
  | 0, 1 => 0xff07ff80ff007ff8ff0e0038f0e7867900f3f9e7f3c1cfc6ccd7fd7ffcff7f97fef0000000000000fff37fff00000fc00007f87ef0fc7e06fcf00000f0078600000079e0f301cfc6ccd7fd7f00000000000e000000000000f0ff8000fcf
  | 0, 2 => 0xfc00007f87e00c3618500000fc00007f87ef0ff7f87fcffffffffffffff00ff8007ffffffff000000000000000000000fc00007f87e000000000000000000000000ffff8000fff00000c0c7847900f3f9e7f3cfffff00000000ffffffff000
  | 0, 3 => 0x1cfc600000000ffff7fff0000000000000000ff000000000e00380000000000f380000001ce06ccd66565cccb6595caaff000fff800000000000000000fc00007f87effff7ffffcf00000c0c7847900f37987f2c00fc00007f87efcff7f97fcf
  | 0, 4 => 0x1cfc6ffd7ffff000000000001cfc6ccd7fd7fffff7ffffefe003800000000fff3ffff0001ce06fcd7e765000079e0f3000fc00007f87efffc7ffefcf0000000000000fffffffffff00000f007860000f379e7f3000000c0c7847900f379e7f2c
  | 0, 5 => 0xfc00007f87e000000000001ffc7ffffffffff0c0618fff00fc00007f87ef0ff7f87fcfe00380000000000f3f9e7000e0ff80007f87ef0ffffe7fcf1cfc600000000fcff7f97000e003800000000ff007ff800000000f0c7866100c379e5f38
  | 0, 6 => 0xe0000f0e00000f0ff8000fff000000007807800f37987f0c00000f0c78661000079e0f301ce06ffd7ffe50000000000000000f0078600ff007ff8f301ce06ffd7ffe5ff007ff8ff000fc00007f87ef0ff7fe7fcf1ce060000000000000000000
  | 0, 7 => 0xfffffffffffffffffffff000fff80000ffff800000000fc00007f87e000000000001ce06ccd66565000000000000000000000000ff007ff80001ce06ccd665650000000000000fff0007ffff00007fff000ff03ffff807810f008078030
  | 0, 8 => 0xff000fff8000000f3800000000000c0c6046100c36185c281c000ccd00000fcff0000fefe0000f0e7847900f3f987f3c00fc000000000fffc7ffe0001cfc60007f87efcff7f97fcf1ce06ccd66565ffcb7ffdcaafffff00000000ffff8000000
  | 0, 9 => 0xff000fff80000ffff8000fffe0038f000000000f3f9e7f3000000ff07ff80ff007ff8000ff00000000000ffff800000000000ff000000ff007ff8ff0ffffffff80000000000000001ce0600000000ffcb7ffd000e0038f007860000f3f9e7f30
  | 0, 10 => 0x1ffc70f187986ff0c06180c300000ffc7ffe1ffc37ffdff8fffff00000000ff007ff80001ce06ccd6656500cb0005caae0038f0e7867900f3f9e70001ffc7f01f8606000c79e0f3300fc00007f87eff007ff80001cfc6ffd7ffffffff7ffffff
  | 0, 11 => 0x1ce06ffd7ffe5ffcb7ffdffa00000ff000000fffc0000fff1ce0600000000cccb6595000e00380000000000f3f9e7f0c1ffc7f0e78679ff0c0618f3ce00380007807800f3f9e7f0c1ce060000000000000000000e31f933299a9a33349a6a355
  | 0, 12 => 0xff03ffff80781ff03fff9030e003830218218003098623141ce06cc066500cccb6595ca0fffff00f8007f00ff800700f1ce06ccd66565fcff6595fef00000ffffffff00007ffffff00fc0ff07fffefffc7ffefff000000007f800f0007e00fc0
  | 0, 13 => 0xe0038ffe7fff9ff007ff8ff0e0038ffe7fff9fff3ffffffc1ce06ccd00000cccb6595caaff00000000000ffff8000fcf00fc000000000f0fc7e06000fffff0007f87e000000000001ce0600000000cccb65950001cfc600000000cccb6595000
  | 0, 14 => 0xe3039ffffffff00008000fff00000ff07ff80000079e0f3000fc00007f87e00f07806f0ce0038f0e7867900000000000000000000000000c3618500000fc00007f87ef0fc7e060000000000000000000079e00001cfc6cc07fd00fcff7f97fe0
  | 0, 15 => 0x1cfc6ccd66565fcff7f97caa1ce0600d0006500cb000500aff03ffff807810f0381f90301ce0600000000fffb7fff0000000000f8007fff007ff800f1ce0600000000ccfb7d97000fffff0000000000f3f9e70000000000000000ffc37ffd000
  | 1, 0 => 0x1ce06ccd6656500c36185c2800000f007867800f379e7f3c1c000ccd78479fcff7987fefe0000f0e0000000f38000f3c1ce06ffd66565ffcb6595ffaff00000000000ffff800000000000f0c7867900f379e7f3c00000ffffffff00000000fff
  | 1, 1 => 0x1cfc6ccd7fd7f00000000000e0ff8f0e7fe7ff0ffffe7fffe0038f0e0000000f3f9e7f3cff000fff80000ff000000ff01ffc7cfde7de7ffcf679dceb1cfc6ff07fffe000000000001cfc60007f87effff7ffffcf00000ffc7fff9ff007ff8ff0
  | 1, 2 => 0xccc6656100c36185c28fffff0007f87efffffffffcf00fc000000000f0ff7f8700000000f0c7866100f379e7f381cfc6ccd7fd7fcccb6595caa1ce06ccd66565cccb7df5caa0000000000000ff007ff8ff01ce06ccd66565cccb6595000
  | 1, 3 => 0xe0038f007860000f3f9e700000000ff07ff80ffc37ffdff000000c0c60461ccc36595c281f0380f1f8679ff0c79e70c300000f0078600ff007ff800000000ff07ff800000000000000000f0000000ff007ff8f300000000000000f0fc0000fcf
  | 1, 4 => 0xfc00007f87ef0007e00fc000fc00007f87ef0c87e04fcaff000fff8000000007fff00000fc00007f87ef0fc0000fcf1ce06ccd7fd65fccb7f95fea00fc0c0c7fc7ff0ff7f87fef00fc00007f87efffffffffff1ce06ccd66565cccb6595caa
  | 1, 5 => 0x1c000ccd60461cccb6185caa00000ffffffffff007ff8fffffffff0e7867900000000000000000007807800f379e7f0c1cfc600000000ffcb7ffd000fffffffffffffff007ff80000000000000000000000000001ce06ffffffffcccb6595fff
  | 1, 6 => 0xfc00007f87efffc7e06fcf000000007f800ff007ff8fc01ce06ccd7e57dccfb7d97fae1ffc700000000ffcf679d0001ce06c0c60461cccb6595c28000000007807800f07806f0c00e00c0c66465c0cb6585caa0000000078078f0fc7806fcf
  | 1, 7 => 0xfffffff07ff80000000000001ce06ccd66565fffffffffff1cfc600000000000000000001c006ccd005010c03019102000000f0c7847900f37987f3cfffff00f8007fff007ff8ff0e31f90028001afffffffffff00fc0fff80781f0fc7e06030
  | 1, 8 => 0x1cfc6ffd7fffff0fc7e06fcfff000fff80000ff000000000fffff00000000000000000001cfc6ffd7ffffff007ff8ff01ce06ccd66565cc006590ca000000ffffffff00c36185fff00000ccc66561ccc36595ca81ce06ffd7ffe5f0c87e04fca
  | 1, 9 => 0xfffc0fffff87efffffe06fff00000ffffffffffffffff000ff03f00fff801f003fe01fc0fffff00000000f0fc7e0600000000c0c6046100f379e7c28fffff0ff879ff00ff80070cf00000f0c7867900c379e5f381ce06fcd7e765cccb7df5fba
  | 1, 10 => 0x1ffc7ffffffffffcf679dfffe3039332802800300806801000000ffc7fff9fff37fffffcff03ffff80781fffffffffffe0038f0e78679000079e0f30ff000fff8000000f38000f3c1ce06ccd66565cccb0000caa000000000000000c379e5000
  | 1, 11 => 0xffc7ffe1ff007ff8ff0ff000fff80000fffffff8fff0000000000000ff00000000000ffffff8000000007ffffff00000cc07fd00fc007f90fe0fce3e00000000fffbffff0001ce06ccd66565ccfb7d97caa0000000000000ccc36595000
  | 1, 12 => 0xff03ffff807810003800103000fc00007f87ef0007e0000000fc000000000f0fc7e06fcf00fc00007f87ec0c86404c8a1cfc60007f87e0000000000000000ffc7ffe10000000000000000cc07fd00ff007ff8fe0e3039ffffffff03008068fff
  | 1, 13 => 0xcc066500ff007ff8ca0e00380007800000f3f9e7f00e0fc7f0e0798600f38618f3c000000007f800ff007ff8000e0038ffe7fff900f3f9e7f3cfffff0f387986ff0c86180c3e303900280000fffffffffffe0038ff07ff8000f3f9e7000
  | 1, 14 => 0xe000007f864f0c87e04fca00fc000000000000000000001ce0600066064cccb6595c8a1c000ccd00000cccb6185caae0038f0e7867900f38000f3ce003800000000000000000001cfc600000000fffc7ffe00000000c006040000c36185c20
  | 1, 15 => 0xf0c7867900f079e6f3c00000ff07ff80ff000000ff0fc000fcf00000fcff8000fffffffff0e78679fffffffff3cffffffffffffff0fc7e06fcf1c000ffd00000ffff0000fff00fc00007f87ef0fc7fe6fcfe00380000000000f3f9e7f3c
  | 2, 0 => 0x1cfc6ccd7fd7fffffffffffffffff0000000000ff80070001ce06ff07ff800000000000000fc00007f87e00f078060000003f00000781f0fc01f9fcfff0000007ffffffff80000001ce06ccd00000000000000001ce06ffd7ffe5cccb6595caa
  | 2, 1 => 0xff038fff80000ffff8000fffe003800000000000079e0000e0038000000000030986200000e0000066064c0cb6585c8a00fc00007f87e00fc0006fcfe31f90028001a003480020051ce06fcd7e765ffcb7ffdfba1ffc70ff879ffff0c06180cf
  | 2, 2 => 0x1ce06ccd66565ffcb6595caaff038fff80000fffff9e7fffe00000000000000f3800000000fc00007f87ef0fc7e06fcf000000000000000c36185000fffff0ff879ffffff861f0cfe31f933299a9a003480023550000000000000ff007ff8fc0
  | 2, 3 => 0xe0038f0e78679ff0c06180c3fffffffffffffffff8000fff1f0070f1f81f80ff0781ef0c1ce06f0c78661ffcb7ffdf3800000cc066500ccc36595ca000000f0078600000079e0f30e0038f0078600000079e0f300000000000000f0007e00000
  | 2, 4 => 0xfffffffffff00007ffffffe0000f0e7807800f3f806f3cfffffffffffff00f3f9e7f3c000000007fffffffffffffff00000ff07ff8000ff800700f1ce06ccd66565fccb7f95caa0000000078000ff007ff8f0000fff0007fffffffffffffff
  | 2, 5 => 0xff000000ff000000ff0e0038f0c7866100f3f9e7f38e00380f18798600f3f9e70c30000000000000000079e0000e00380007807800f3f9e70001ce0600000000cccb00000001ffc70f18798600f3f9e7f3c00fff0007ffff00007ffffff
  | 2, 6 => 0xf07806000e00380fe079f9fff3861f0cc1ce06ff07ff80ffcb7ffdff0fffff0000000000f38000000fffffffffffffff007ff8ff0ff00000ffff8000fffff800ffffff00000000ff0000000000000000000000f0fc7806fcf
  | 2, 7 => 0x1cfc6ccd7fd7ff0fc7e06fcf00fc000000000ffff7fff000ff03ffff807810000000000000fc00007f87e0f0381f9030e31f90000000033349a6a00000fc0f0c7fe7ff0ff7fe7fff1cfc6ff07ff80ffff7fffff000000f0c78679000079e0f30
  | 2, 8 => 0xfffffff07ff8000ff8007ff000fffff00007fff000007ff01ce06ccd66565c0c86404c8afffff0000000000000000fff00000c0c60461ffc37ffdc281ffc7ffffffffff0c0618fffe0038c0c6046100f3f9e7c2800fc0ffc7ffff00000000000
  | 2, 9 => 0x1ce06ccd66565cc00659000000fff0007ffffffff8000fff1ffc7ffffffff000c0000fff1ce06ccd66565ff007ff80001ce0600000000ff007ff80001ce06ccd6656500c361850001cfc600000000f0fc7e06000e0038ffe7fff900000000000
  | 2, 10 => 0xfffffffffffffffffffff00000fc00007f87efffc7ffeffffffffffffffff00f3f9e7000e0038000000000000000000000000c0c6046100c379e5c281cfc600000000ff007ff8000e31f933299a9a00000000000e31f9ffffffff00348002fff
  | 2, 11 => 0xff07ff80cc006590ca0e0038f0e6046100f3f9e7f3c00000c0c6046100006180c20e0038f0e7867900f3f9e0f3cffffffff8007fffff8007fffff00000f8000000ff800000ffffff0f38799eff3c861a0c7fffff00000000000079e0000
  | 2, 12 => 0x1cfc6ccd66565000000000001ffc70f187986ffff861f0cf1ce06ffd667e5cfcb65fdcbae0038ffffffff00f3f9e7fffe0038f0e7867900f3800000000000ff07ff80000079e0000fffffccd7fd7ffffffffffefff03ffff807810c030191020
  | 2, 13 => 0x1ffc700000000ff0c0618000fffffff07ff80ffffffffff01ce060007f800fccb7f95fc0fffff00000000ffffffff0001ce06ccd7fd65ffcb7ffdfeafffc6fffffd7fffffff97fff1cfc6c0c78479fcff7f97f2c00fc0c0c60461f0ff7f87c28
  | 2, 14 => 0x1cfc6ffd7fd7fffff7f97fff1ce06ffd7ffe5cccb6595ffa1ffc70f180000ff0c06180c3fffff00180006ffffffff0031cfc6ffd7ffffcccb6595caa1ce06fffe67e5cccb6595cbaff000ffffff80fffffff8fffe0038f0e7fff900f3fffff3c
  | 2, 15 => 0xff000000ff000000ff000000f0e7867900c36185f3ce0038f0e7867900f3f9e7fffe0038f0e7867900000000f30ffffffff80000fffffffffff1ce06ffd7ffe500c379e5f3800000ff000000ff000000ff000e06c0c6656500c36595c28
  | 3, 0 => 0xfffffffffffffcccb6595caa00fc00007fffef0fc7ffefcffffffccd66565ffffffffcaa1ffc7cfde7de7ff0c06180c31cfc6ccd7fd7ffcff7f9700000fff0007fffff0fc7ffffcf00000ffe7fff900000000ffce0038ffff867900f3f9e7fff
  | 3, 1 => 0x1ce06fcd7e76500000000000fffffffffffff00000000000e0038ff07ff80000000000001ce06fcd66565cccb6595fbae0038f0e78679fff3fffff3c1ffc7ccd66565ffcf679dcaafffff00000000ffcb7ffd0001ce06ffd7ffe5cccb7df5fba
  | 3, 2 => 0xff03ffff807810f0381f90001ce06ccd7ffe5cccb7ffdcaa1ce06ccd66565000000000001ffc7cfde7de7ffffffffffffffff00fff87ff0fffe07fcf00fc00000007e00fc000600ffcffefcf7ff7ffcfffff7fff1ffc70f187986ff0c0618fff
  | 3, 3 => 0x1cfc60007f87ecccb6595000fffffffffffffffff80000001cfc6ccd00000fcff7f97fefff03800000000ffffffff000e0038f0e7867900f3e185f3ce0ffff0e7ffff00f3fffff3c0003800078679000079e7000fffff00f8007f00ffffff00f
  | 3, 4 => 0x1ffc70f187986ff0c7fff0c3e303933280280fffffffffff1c006ffd7ff81ff037ff9ff01fe06cfde6565ffcf6595cebffffffffff87e00000000000e0038f0e0007900f38007f3cfffff00ffffff00ffffff00fe30393328028000000000000
  | 3, 5 => 0xfffff00000000fffffff8000fffff0007f87effffffff000ff038ffff8679fffff9e7fffff000ccd00000ffff8000fef00000ffffff80ff007ff8fff1ce06ffffffffffcb7ffdfff1ce060000000000cb00050000000000000000fffffffffcf
  | 3, 6 => 0xfc00007f87e00007e06000000000007ff80ff007ff80001cfc600d7f87ff0ff7e07fcf1ce0600078078ccfb7d97f0cfffc00007f87efffffe06fcf00000ff07ff80ff0079e0ff000fc00007f87efffffe06fff00000c0c6046100000000000
  | 3, 7 => 0xe303833298218333498623551ce06fffffffffffffffffff0000000000000f0fc7e06fcf1ce06ffd7ffe5fffffffffff1ce06ccd66565cc0804100821ce06ccd66565ffffffffcaa00000ffffffff00000000f3c1ffc7cfde7de700000000000
  | 3, 8 => 0xe0038f3ef9efb00f3f9e7f7d1ffc7ff1fff86ff0c06180c300fc00000007ef0fc0006fcffffffffffffffff000000ff0e0038ff07ff80fff3ffffff01ce06ff000000ffcb6595ff0e30390028000000008000000e3039fff8078103008068030
  | 3, 9 => 0xe303933299a9a03008068355ff03f3f3803800f0080780101ce0600000000ffffffff00000000c0c60461fffffffffffff03ffff807810f03800003000000fc07e700cc007df0fb0ff000fff80000fffc0000ffffffffffffffff000079e0f30
  | 3, 10 => 0xfffffccd7fd7f0000000000000000c0c6046100f36185f2ce00380020001800308002004e0038ffe7fff900f3f9e7ffce31f90001981a33349a6a3451ce06ccd7fd6500000000000e0038f0e7867900f079e6f3cfffff00ffffff00ff800700f
  | 3, 11 => 0xfc000007806f00c06000c31cfc6ffd7ffffffcb7ffdffafffff00000000cccb6595000e0038f0e7867900f3f9e7f0c1cfc6ffd7fffffcff7f97fef1ce06ccd66565f0fc0000fcfe0038f0e78679000079e0000000000000000000ff800700f
  | 3, 12 => 0x1ce06ffd7fd65ffcb7f95ffa1ce06ccd7e57d00f07806f0ce31f90328189a3334820a045e31f933299a9a33001a68350e31f933019a8033349a6a3501ce06ccd7fd65f0007e00fc000000ff07ff80fffc7ff8fff1ffc70f1ff9fefffc7e1efcf
  | 3, 13 => 0x1f0070f1801800f000018000fffff33f99aff00ff800735fe00383020020000008060010e0038f0e7867900f3fffff3ce31f90028001a33349a6a3551cfc6fcd7ff7ffcff7ff7fff00e00f0c7fe65f0cb7fe5ffa1ce06ccd6656500006595000
  | 3, 14 => 0xff07ffffff007ff8ff01ce06ffd7ffe5ffcb7ffdcaa1cfc600d0007f00ff000700f00000c0c6046100f3f9e7f3cff03ffff800000f0381f9030ffffff0078600fffffffff30ff038fff806010f0381e10301cfc6ccd67d67fccf6795ceb
  | 3, 15 => 0x1ffc7cfde7de7cccb6595caae0038f0e7867900f3f9e7f3cff000fff80781ffff8000ffffffff0f187986ffffffff0c31cfc6ccd7fd7ffcff0000fefffffffff807ff00ff800703f00000ffffffff00000000fff1ce0600000000fcff6595fcf
  | 4, 0 => 0xff000ffffffffffff8000fff00000fff8000000000000fff00ff80007fe7f00007fe70001ce0600000000fffffffffffe3039332802800f0381f9030e0038f0e7807800f3f9e7f3c1ce06ccd66565ccffe597caf1cfc6ff07fffeffff7ffffff
  | 4, 1 => 0xffe06fffe6565ffffe595fff1ce06ff07ff80cccb6595000ff000fff80000ffff8000caaff000ff000000ffff8000ffffffffffffffff00f38000f3ce31f900000000000000000001ce06fcd7e765cccb6595caa00000ccd6656500c36185caa
  | 4, 2 => 0xff066500ff006590ff000000ffc7ffe100c36185c281ce0600000000cc006590000fffff00f8007fffffffff00f1ffc7cfdffdffffff7f9ffeffffff0007ffffffffffff00000fff0000000000007fff000e0038f0ff867f00f3f9e7f3f
  | 4, 3 => 0xff07f800ff007ff8ff000000c0c7847900f07806f0c00fc70000798600000618000000000006006000c36185c08fce3efff7fffdfffbffffffefffff00000000fffffffffff1ce06ccd66565ffcb7ffdffaff000fff80000f0ff8000fff
  | 4, 4 => 0x1ffc70f187986fffffffffffe31f900299a9a00349a6a005fffff00000000fffffffffcf1cfc6fffffffffcff7f97fffe0038f0e7867900c379e5f3800fc0ffc7ffffffff7ffffff00000ffffffff00000000000ff000fff80000ffff8000fcf
  | 4, 5 => 0xe0000ffe00000ffff8000fff1ce06ccd66565ccfbfdf7fbe00000f007fe00ff007ff8ff01ce0600d000650000000000000fff0007ffffff0c7fff0c3e0038f0e7867900f3f9e7c281c006ffd007810f0301f90301ce06ccd00065cccb0005caa
  | 4, 6 => 0x1ce06ccd66565ffffe595fff00000f0c786610000000000000000ffe7fff9ff007ff8ffc1ce06cfde7de7cccb6595cebff000fff80000ffff8000f3cff03ffff80781ffff8000fffffffffff80000ffffffff000e00380007867900f3f9e7000
  | 4, 7 => 0x1ffff0f1fffff0f007fff0000000000000000ff0c06180c31ce0600000000cccb7df50001ce060c106104cccb65950821ffc7ff1fff86ff0c7ff8ff3000000f007980ff0006180c01cfc6ccd7fd7ffc007f90fe0e31f9ff2fff9aff007ff8ff0
  | 4, 8 => 0xffe06ffffffe5fffffffdfff1c000ffd00000ffcb0000ffa0000000000000ffffffff000fce3e00000000ccfbfdf70001ffc70f1fffffff0c06180c300000f0e7867900000000f3c00000ff07ff80cc007df0fb01ce060006606400000000000
  | 4, 9 => 0x1ce0600066565cccb6595000e0038f0e7860000f3f9e7f3ce31f933299a9a00309862314fffc7fff87986ffff8618fff1f0000f180000ff0c00000c3fffff00000000fff3ffff00000e00c0c6646500c36185c2800000c0c7fc61f0c37f85fe8
  | 4, 10 => 0x1ce06ccd6656500cb000500aff000fff80000ffff8000ff0e0038f0e7867900fff9e7f3f1ce060000000000c3618500000fffff07ffffff007fffff0000000007ff8000007ff80001ce06ffd00000ffcb7ffdffa00fc00007f87efffffffffcf
  | 4, 11 => 0xf0c6046100c36185f3800fff0007ffff00007ff80001ce06ccd66565cccb7fffcaa1ce06fcf7e77dcccb6595fbe000000f007980ff007ff80c000000ff07ff80ff006590ff0000000000000000000000fffff000fff800000f038000030
  | 4, 12 => 0xfffff00f8007f00ff8007fff0003f00000781000001f900000000c0c7847900c36185c28ff038ffff867900f3f9e7f3ce0fc0f0e7f87ef0fffe06fff1cfc6ffd7ffe5ffff7fffffafffffffffffff00000000fffff03ffff807810f0001f8030
  | 4, 13 => 0xe3ff9332ffafef0fc7e06fcf1cfc6ccd66565ffff7fffcaa1ffc70f187986ffcf679d0c31ffc70f187986ff0c00000c300000c0c60461cccb6595caafffff00000000ffffe595000fffffff000000ffffffffff0e31f93328000033349a6a355
  | 4, 14 => 0xff00000000000fffffff8000fffff0038001e003c80020071ffc70f187986ff0006180c000000ff07ff80f0007fe0ff01ce06ffd7ffe5ffcb6595ffa00fc0c0c7fc7f0000000000000fc00007fffe00007ffe00000fff0007f87e00007fff000
  | 4, 15 => 0xff07fffeff007ff8fff1ce06ffd7ffe5fccb7f95feae0038f0e0000000f38000f3ce0038f0e7867900f3f9e7f3000fc00007f87ef0ffffe7fffe0038f0e7fe7f00f3f9e7fff00000ff07ff80ff0c7ff8ff3ff007fff80180ffff8018fff
  | 5, 0 => 0xfc0c0c7fc7f00c36185c28ffffff0ff867f00fff9e7f3fe003800e0007900f3800700cfffff00e0007900ff800700c1ce0600d00065cccb659500aff000fff80000fffffffffff0000000000000ffff8000fff00fc0ff07f87efffc7e06fff
  | 5, 1 => 0xfc00007f87ef00c06000c300000c0c0000000c36185c2800000ff2fff9aff007ff8ff5e0000f0e0000000f38000f3cff038ffff867900000000000fce3efcf7e77dccfbfdf7fbeff038fffffff9000000000001ffc700180006ff0c06180c3
  | 5, 2 => 0xfc07e700ff007ff8fb000000ccc7fd79fcf37f97fec00fc00007f87ef0fffe07fcf1ce06ffd66565cccb6595caafffff00f8007ffffffffffffffffffff80000ffff8000fffffffffffe65650000000000000000ff07ff80ff000000000
  | 5, 3 => 0xff000fff80000ffcb0000ffa1ffff0f1fffffff0c7fff0c3fffff00d0006500ff800700a1cfc60007f87e000000000001ce06ffd66565ffff6595fff00fc00007f87efffc7e1efcffffffffd7ffe5ffffffffffaff000fff80000ffff8007fff
  | 5, 4 => 0xff000f0e00000ffff8000fffe3039000000000300806800000000fff8078100000000030ff000fff80000ffff8618fffff038ffff8679ffff8000fffffffff0e00000fffffffff3c1ce06f0078600cccb7df5f301ce06ccd66565fcff7f97fef
  | 5, 5 => 0xe31f90028001a00ff800700f1ce06c0d6046500cb6185c2a00fc00007f87ef3fcfe6efdffffffffffffff00000000030ff000fff80000ccfb8000fbe00fc00007fffff0fc7e06fcfff000fff80000ffff8000fffe30393328028033349a6a355
  | 5, 6 => 0xffffffff00000000ff0e0038ff27ff98ff30fffaff41ffc70f007980ff0c06180c0e31f900f8007f0034800200ffffffff07fffe00000000000e31f90028001a0000000000000000ffffffffff007ff8ff0e003800e0007900f3f9e700c
  | 5, 7 => 0xff03ffff80781000381e1030fffff00000000fffffe060001c006ccd0050100000000000fffff0000007e00ff800700f1ce06fffe6565cccb6595fff1ffc700180006000c000000300000ff07ff80ff007ff8f301ce0600d66065c0cb6405c8a
  | 5, 8 => 0xe0038ffff87f900f3f9e7f3cfffffccd66565000000000001ce06ffd7ffe5ffff7ffdfffff000ffffff80ff007ff8ff0fffff00078078fffffffff0c1cfc6ccd7fd7fcccb7f97caae003800e0007900f3f9e7f3c1ffc73f39fb9eff0c06183d7
  | 5, 9 => 0xe0038f0e0000000f3f9e70001ce06cfd67de5ffcb679dcea1cfc6ffd7fffffffc7ffefff1cfc6ccd7fd7f00f37987f2ce0038f007867800f3f9e7f3c00000c0c6046100f37987c2800000ff000000ff007ff8000e0ff800000000ffffffff000
  | 5, 10 => 0xe003833219a9833309a6a354e31f933299a9a30341a023451ce06ccd7fd7fcccb6595fef00fff0000007f000000070001ffc7ffdfffe7ffcf7ffdffbe0038c0c7847900f3f9e7f2c00000ff07ff8000000000ff0ff03ffff80001ffff8001fff
  | 5, 11 => 0xfffff00000000ffffffff00f00000ff07ff80ff007e00ff0e0038f0e78679f0fff9e7ffffffffffffffff00ff800700ffffff00f8007f00000000000fffff00000000ccfbfdf7000fffffffffffffffcb7ffdffa00000ff07ff8000000000f30
  | 5, 12 => 0xf0000000f0fc0000ffffffff00000000fffff9e700000000f007867800f079e6f3ce31f9000000000034800200000000ff07ff80fffffffffff0000000000000ff007ff8ff0e0038ffffffff00f3f9e7f3c00000ff07ff80ff007fffff0
  | 5, 13 => 0xff07ff80ff007ff8fff00000c0c7847900000000000ff000fff8000000000000f301ce06ffd66565ff000000ff01ce06ffffffff000000000001ce06ccd7e57d0000000000000fc00007f87e00000000fcfff000ffffff8000000000000
  | 5, 14 => 0xe31f93328029a0334806a0151ce06ccd66565ffcf679dceb00000ffffffffff0c0618ffffffffff07ff80ffffffff000ff03f00f80001000380010001ce06ffd7e765ffcb7df5ffae0038f0e7867900f3f806f3c00000f007860000c379e5f30
  | 5, 15 => 0xe00383021821800000000000fffff00000000fffc7ffe0001ce06ccd7ffffcccb6595caa1ce0600066064cccb6595000fffff00000000f0ffffe70001ce06ffd7ffe5ffcb7ffd0001ce06ffffffff00000000fff1ce06ffffffffcccb6595caa
  | 6, 0 => 0xfc00007f87ef0fc7e06fff00000c0c60461f0ff6185fefe31f933281a8233048268051e31f933299a9a33349a6a000e0038ffe7867900f3f9e7f3c1ce06fcd7e77dccfb7df7fbee31f933299a9a03009a6a010fffc000000000fffffe06000
  | 6, 1 => 0xffffff0e7fe7f000000000001ce0600000000fcff65950001ffc7ccde6567cccf6595cabff000fff80000fff38000ffce31f9ff07ff80ff34fffaff0e3039ff2fff80ff00fff8ff000000ff066500ff007ff8ff01ffc7fff87f87ff0c06180f3
  | 6, 2 => 0xe0ff8ffe7ffff0000000000000fc00007f87e00fc000600fff03800000000fffff9e7000fffffffffff800000000000000fc0ff07fffe00000000000e31f93021821833349a6a314fffff00f8007f00ff800000fe0038f0e7ffff00f3f9e7f3c
  | 6, 3 => 0xff07ff80ff007ff8ca0ff000ffffff80ffff8000fff00000c0c6046100c36185000fffff00f8007f00f3800700c1ffc70c106104ff0c06180821ce0600000000ffcb6595000e0ff83027fa7ef0fcfe66fdfffffff0e7867900f3f9e7f3c
  | 6, 4 => 0xfc00007f87ef0fc7ffffcfe01f830219a1a30349a623551ffc70f187986ff0c0618000fffffff07ff80ff007ff8ff000000ff07ff80ff007ff8ff0fce3eccd66565ccfbfdf7caafffff00f8000000ff800700f00000000000000f0381f9030
  | 6, 5 => 0xe0ff800000000f0ffffe7000000000f187986000000000c300000ff078600ff007ff8ff0e0038f0e78679fffffffffff000000000000000f3f9e7f3c00fc0fffffffff0fc7e06fff000000007f87e00000000fcf1ce06ccd66565cccb6595fff
  | 6, 6 => 0xfffff00ffffff0003ffff0001ce06ffd66565ffcb7ffdffafffff0007f800fffffffffc00000000f8007f0000000000fe3ff9002ff87ef0fcfe06fcf00000f0c7866100c36185c281fe07cfde65e5cfcb659dcaa00fff0007ffff00ffffff00f
  | 6, 7 => 0xc0c7846100c37985f281ce06ffd7ffe5ffcb0000ffafffff0007f87ef0fc7e06fcf1c000ffd78661ffcb79e5ffa00000c0c6046100c30000c28ffffff0e78679ffffffff000000000000000000007fff0001ce06ccd66565cfcbe5fdcba
  | 6, 8 => 0xfffff00000000ffffffff0c3fffffffff867900000000000fffff3f387b86ff0c86780d300fff0007ffff00007fff000fffff00f8007f00ff8007000e0038f0e7867900f3f9e7f3c00fffffffffff00007fff03000fc00007f87e00007e06000
  | 6, 9 => 0x1ce060007f864ffcb7ffdfca0000000000000fffffffffff00000ff1fff86ff007ff8ff300000fff80781fffffffffff1ce06ffd665650000000000000000ff07ff80ff007ff8fc01ce06ccd6656500000000caa00fff0007ffff000079e7000
  | 6, 10 => 0x1ffc700007806ff0c06180c31ce0600000000fccb7f950001cfc6ccd66565f0fc7e06000fffffffffffffff0c06180c31ffc70f1879860000000000000000ffffff81ff007ff8ff000000ffffffff00ff8007fff00000ffc60461ffc36185ff8
  | 6, 11 => 0x1ce06fcd7ff65fccb7ff5ffa1cfc7ccd67de7cccb679dcaa000000007ffff00000000000e31f933299a9a33348000355ffffffffffffffcff7f97fef1cfc6ccd6657fccff6597caf1ce06ccfe657fcccb6595caf1ce0600000000cccb6595caa
  | 6, 12 => 0xe0ff8f0e7fe7f00f3f9e7f3c1cfffccd7ffffcccb7fffcaa00fc70007f9fef0fc7e1efcffffff00f8007fffff861f0cfe3ff90007f87ef3fcfe6efcffffffffffffff00007fff00000fff0007ffff000000000001ce06ffd7fffdfffb7fffffe
  | 6, 13 => 0xff03f000000000f0381f90000000033299a9a00000000355000000000000033349a6a355ff038fffffff9fffffffffffe0ff8f0e7fe7ff0fc7e06fcfffffffcf7e77dfffffffffbee0ff8ffe7fffffffffffffffe0038f0e7fe79f0f3ffe7ffc
  | 6, 14 => 0xfce06fcf66565ccfbe595fbee0038ffe78679fff3f9e7ffc00000ff00000000000000000fffffffffffffffffe595ffffffffffffffffccfbfdf7fbeff038f0e78679fffff9e7f3cff000fffff800fffffe00ffffffffffffffff00f07806f0c
  | 6, 15 => 0xfc000fcf00000ccfb8000fbefffffffe7fff9ffffffffffcff000fff80000f0fc0000fcffffffff07fffefffffffffff00fc0ff07fffeff007ff8ff0ff000ff000000ffff8000ff000000ff0007800f0001f803000000f000000000000000f30
  | 7, 0 => 0xff07f800ff007e00ff0ff000f0e00000ffff8000f3cffffffffffffffffffffffcffffffffffffffffffffffff000000ff07fff8fff07ffeffce0038f0e00601000381e1030fce3efcf7e77dcccb6595caaffe06fffe656500000000000
  | 7, 1 => 0xffff8fffffe7fffffffe7fffffe0600000000ffffe595000fffc0fff80000fffffe06ffffffc0fffff87effff8000ffffffffffff8679fffffffffffe0ff8f0e78679f0ffffe7f3cffffffffe6565fffffffffffffe06ccd66565ffffe595caa
  | 7, 2 => 0xfffffffffffffffffffffcaaffffffffffffffffff9e7fffffffffffffffff0ffffe7fffffffffffffffff0fc0000fcf00fc0f007fe7ef0fc7fe6fffe0000f0e7860000f3f9e0f3ce0000f0e6046100f3e185f3cfce3efcf7e77d00000000000
  | 7, 3 => 0xe0000ffe7ff80fff3fff8ffce0038f0e7867900f07806f0cffffffffffffffff3ffffffcfffffffffff80ffffffffffffffffccfe657fccffe597cafff000ffff8078fffff806fff001f900019a9a00001a6a000ff000ccd00000ffff8000caa
  | 7, 4 => 0xffffffffffffffffffe06fff00fc0ff07ff80fffc7ffeff0ff000fff80000cccb0000caaff000ff07ff80fffffff8ff0031c1030818823304020804100fc0ff07fffef0fc7e06fcfff0000000000000000000000fffc0fffffffefffffffefff
  | 7, 5 => 0xfffffccd66565cccb6595caaffffffffffffffffc7ffefffffffffffffffff0fc7e06000ffffffffffffffffffffffffffe3effffe77dfffffdf7fff00000f007860000000000000ff000ffff8600fffff9e0fff00000ff07ff80f0007e00fc0
  | 7, 6 => 0xe0000ffe00000fff38000ffcfffc0fffff87ef0fc7e06fcffffc0fffff87e0000000000000000f007fe00f0007fe0ff0ffffffffffffff0007e00fc0ffffff0e7fe7ffffffffffffe0ff8f0e7fe7f00000000000e0038f0e7867900c36185c28
  | 7, 7 => 0xe0000f0e0000000000000000ffe06fffe6565cccb6595caaffffffffffffffffffffff3c00000ff078600ff0079e0ff0ffffffffffffffffffff8fffffffffffff87efffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6425a8085045154f37987520ff900fffaa82effffa8a0fffe427aa085065155f3f9e7530fffffffffffffaaae575facfdb900ff7aa82efffda8a0fff924a5aa055780ff51fff8530e427aa085065155f3f9e7530fffffffffffffaaae575facf
  | 0, 1 => 0x924a5ff07ff80ff51fff8ff0e427af0e7867955f3f9e7f3c7dfdeddfffd7ffcff7f97feff66ffaa8557d1fff3ffff53049fd0557ff87ef0fc7e06fcf80020f00786005551f9e0f30fffffffffffffaaae575facfed900f5faa82ef5ffa8a0fff
  | 0, 2 => 0x6dfdad5fffc7fe4ef7787eef6dfdad5fffc7ff4ff7f87fef6db5a55faa87f00ae0007acffffffaa8557d1aaae575f0006dfdad5fffc7fa0ae5707acf49900557aa82ef5fda8a0fff6425ad0e7847955f3f9a7f3cfffffaa8557d1ffffffff530
  | 0, 3 => 0xfffffaa8557d1ffffffff530924a5aa055780ff51fff8530e427aa085065155f3f9e75303ce0eccd66565cccb6595caaff900fffaa82eaaae0000acfffffffffffffffffffffffff6425ad0e7847954f37987f2c7dfdeddfffd7ffcff7f97fef
  | 0, 4 => 0xfffffffffffffaaae575facffffffffffffffffffffffffff66ffaa8557d1fff3ffff530bce2efcd7e765dddbfdf5fbadbff5ff7ffffefffdfffefff00000000000005551a8a0530e427af087865155f3f9e7f30e427af0e7867955f3f9e7f3c
  | 0, 5 => 0x49fd0557ff87ea0ac5606acf1bd855f7af9aeaa0c0618acf7dfdeddfffd7ffcff7f97feff66ffaa8557d1fff3ffff530edffaf5fffe7ff5ffffe7fff7dfde88855551fcff7f97520f66ffaa8557d1fff3ffff530a422af0c7866155d3f9e5f38
  | 0, 6 => 0xed900f5faa82ef5ffa8a0fff6425ad0e7847954f37987f2ca422af0c7866155d3f9e5f38beeafffd7ffe5aa8a575daca924a5fa07d780ff51fff8f30beeafffd7ffe5ffdbfffdffaedffaf5fffe7ff5ffffe7fffbeeafaa8557c1aa8a575d000
  | 0, 7 => 0x557aa82e5551a8a0fffff900fffaa82effffa8a0fffdbff5ff7ffffeaaac575eacf3ce0eccd66565888a451588af66ffaa8557d1fff3ffff530beeafeed777e5aa8a575d88a006ff000557d10000575f000920252a0003800b008078010
  | 0, 8 => 0xff900fffaa82effffa8a0fff2420ac0c6046144c36185c287d900ddfaa82efcff2880fefe425af0e7847955f3f9a7f3cdbff5aa0557d0fffdfffe5307dfdeddfffd7ffcff7f97fefbeeafeed777e5ffdbfffddbafffffaa8557d1ffffffff530
  | 0, 9 => 0xffda5ffffffaefffffff8fffe427af087865155f3f9e7f30924a5ff07ff80ff51fff8ff0ff900aa800000ffffa8a0530924a5ff07ff80ff51fff8ff0fffffffffffffaaae575facfbeeafaa8557c1ffdbfffd530e427af087865155f3f9e7f30
  | 0, 10 => 0x1bd850f187986aa0c06180c3b66afffc7ffe1ffd3fffdff8fffffaa8557d1ffffffff5302ca0a44d22065008a000588ae427af0e7867955f3f9e7f3c89920f01f8606555df9e0f33dbff5ff7ffffefffdfffefffffffffffffffffffffffffff
  | 0, 11 => 0xbeeafffd7ffe5ffdbfffdffadb900ff7aa82efffda8a0fff3ce0e88844541cccb6595420e427af0e7867955f3f9e7f3c1bd855a62d1a8aa0c0618a0ce427af0e7867955f3f9e7f3c3ce0e88844541888a4515000c31f133299a9a33349a6a355
  | 0, 12 => 0xb64afaa855781ff53fff9530c007030218218113098623143ce0ecc866541cccb6595ca06db5a00f8007f00ae000700f7df0eddfeed6ffcff6d95fef00000557aa82e00000000acfdbff5ff7ffffefffdfffefff004805507f800f0507e00fc0
  | 0, 13 => 0xf66ffffe7fff9fff3ffffffcf66ffffe7fff9fff3ffffffc3ce0eccd66565cccb6595caaff900fffaa82effffa8a0fff49fd000055050f0fc7e06500fffffffffffffaaae575facfbeeafaa8557c1eecb77dd4207dfde88855551ecef7797420
  | 0, 14 => 0x557aa82e00000000acf924a5ff07ff80ff51fff8ff049fd0557ff87ef0fc7e06fcfe427af0e7867900a25147a0c2420a8084044144c3618542049fd0557ff87ef0fc7e06fcf924a5aa055780ff51fff85307dfdedd87fd51fcff7f97fe0
  | 0, 15 => 0x7dfdeccd77575fcff7f97daa2ca0a00d00065008a000500ab602faa8007810f0381f9030feeffaa8557d1fffbffff530924a5aa7d57aeff51fff853f7ce5e88854551dcfb7d97520fffffaa8557d1ffffffff530b66afaa8557c1ffd3fffd530
  | 1, 0 => 0x3ce0eccd66565cccb6595caae427af0e7867955f3f9e7f3c7db5addffac7ffcff7987fefe4000f0e2802855f3a8a0f3cbee0effd6ed65ffdbedb5ffaff900fffaa82effffa8a0fffe427af0e7867955f3f9e7f3c00000557aa82e00000000acf
  | 1, 1 => 0x7dfdeddfffd7fa8ae5717acfedffaf5fffe7ff5ffffe7fffe427af0e7867955f3f9e7f3cff900fffaa82effffa8a0fff3ff8fcfde7de7eecf679dcebfffffffffffffaaae575facffffffffffffffffffffffffff66ffffe7fff9fff3ffffffc
  | 1, 2 => 0x3460eccc66561ccc36595ca8ffffffffffffffffffffffff6dfda80855451f4ff7f87520e427af0c7867155f3f9e7f387dfdeddfffd7fecef7797eefbce2eecd76765dddbfdf5dba924a5aa055780ff51fff85303ce0eccd66565cccb6595caa
  | 1, 3 => 0xe427af087865155f3f9e7f30b66afff87ffc1ffd3fffdff03460ec8c64561ccc36595c281bb7a0f1d2e57aa0c51470c3924a5fa07d780ff51fff8f30924a5ff07ff80aa005758ac0924a5fa07d780ff51fff8f3049900557aa82ef0fc2800fcf
  | 1, 4 => 0x49fd0557ff87ef0fc7e06fcf49fd0557ff87ef0fc7e06fcfff900fffaa82eaaae0000acf49fd0557ff87ef0fc7e06fcf3ce8eddd7fd65fcdb7f95fea6dfdad5fffc7ff4ff7f87fef49fd0557ff87ef5fdfea6fffbeeafeed777e5eecb77ddcaa
  | 1, 5 => 0x3ca0accd62465cccb6185caa924a5ff7fffaeff51fff8fffffffffae7d7f9aaae575fa0ce427af0e7867955f3f9e7f3cfffffaa8557d1ffffffff530ffffffffffffffffffffffff924a5aa055780aa0057580003ce0eddfeed6fcccb6595eef
  | 1, 6 => 0xdbfd0ff7ff87efffdfea6fff924a5ff07ff80ff51fff8ff07ce5edcf7e57ddcfb7d97fae3ff8f8a8455c1eecf679d4203ce0ec8c64561cccb6595c28402505067807850f07806f0c2ce0ac4d66465c4cb6585caa49b50557fa87ef0fc7806fcf
  | 1, 7 => 0xfffffff87ffd1aaae575fac03ce0eccd66565dddbedb5dba7dfde88855551a8ae57170003400e888005010c030191020e425af0e7847955f3f9a7f3c6db5a00f8007f55ffa8a753f411500028001a5575a8a253549fd000055050f0fc7e06500
  | 1, 8 => 0xffffffffffffffafe7f5ffcfff900fffaa82effffa8a0ffffffffffffffffaaae575facfffffffffffffffffffffffff3ce0eccd66565cccb6595caa2420ad5feac6f44c36185eef3460eccc66561ccc36595ca8beeafffd7ffe5fada7f5dfca
  | 1, 9 => 0xfffd0fffff87efffffea6fff00000557aa82e5551a8a0fff2448a5587f801f0527e01fc0fffffaa8557d1fafe7f5f500e427ae0c7067155f3f9e7d386db5a05f8287f00ae00070cfe427af0e7867955f3f9e7f3cbce2efcd7e765dddbfdf5fba
  | 1, 10 => 0x3ff8fdffefdefeecf679deef820212200028003008068010f66ffffe7fff9fff3ffffffcb602faa8007815f53a9f9530e427af0e7867955f3f9e7f3cff900fffaa82effffa8a0fff3ce0eccd66565cccb6595caaa422aa085064155d3f9e5530
  | 1, 11 => 0xb66afffc7ffe1ffd3fffdff8ffda5ffffffaefffffff8fff92000aa000000ff51a8a0530006ff557fffff0000575facf10484dd07fd00fc517f90fe0feeffaa8557d1fffbffff5307ce5eccd76575dcfb7d97daa3460e88844541ccc36595420
  | 1, 12 => 0x2400a008000010002000100049fd0557ff87ef0fc7e06fcf49fd0557ff87ef0fc7e06fcf49fd0557ff87ee0ec7606ecffffffffffffffaaae575facfb66afffc7ffe1aa82575dac8924a5ff07ff80ff51fff8ff082021777aaaae03008068adf
  | 1, 13 => 0x924a5ee077780ff51fff8db0e427af087865155f3f9e7f30e4485f0e2d1a855f3aeb8f3c924a5ff07ff80ff51fff8ff0f66ffffe7fff9fff3ffffffc1bd850f187986aa0c06180c300000000000005551a8a0530f66ffff87ffd1fff3ffffff0
  | 1, 14 => 0x8e805557f864f0d87e04fca49fd0557ff87ea0ac5606acf3ce0eccd66565cccb6595caa3ca0accd62465cccb6185caae427af0e7867955f3f9e7f3cf66ffaa8557d1aaa2575f000fffffaa8557d1ffffffff5302420ac086044144c36185c20
  | 1, 15 => 0xe427af0e7867955f3f9e7f3c924a5ff07ff80ff51fff8ff0fd900fdfaa82efdffa8a0fffffffffae7d7f9fffffffff3cffffffffffffffafe7f5ffcfff900fffaa82effffa8a0fffc9ff0f57ffe7ef5fdffe6fffe427aa085065155f3f9e7530
  | 2, 0 => 0x7dfdeddfffd7ffdffffb7fff6db5a0080005100ae0007000beeafff87ffc1aa8a575dac049fd0557ff87ef0fc7e06fcf4992f557aafaff0fc2959fcfff900aa800000ffffa8a05303ce0eccd66565888a451588abeeafffd7ffe5eecb77ddeea
  | 2, 1 => 0xffb7affffae7ffffff9e7fffe427aa085065155f3f9e7530c007020010210113098621102ce0ac4d66465c4cb6585caa49b50557aa87e00ac0006acf411500028001a00240002005beeaffed7f7e5ffdbfffdfba1bd850f7879aeaa0c06180cf
  | 2, 2 => 0xbee0eeed66565ffdbedb5dbaffb7affffae7ffffff9e7fffe4000a080000055f3a8a0530dbff5ff7ffffefafc7f5efcf3460e88844541ccc365954207ffdf0ff879ffaaae061f0cf411501128881a00240002245924a5ff07ff80ff51fff8ff0
  | 2, 3 => 0xe427af0e7867900a25147a0cffffffffffffffffffffffff522555a6781f85af0781ef0cbeeaffac7d7e1ffdbfffdf383460ecc866541ccc36595ca0924a5fa07d780ff51fff8f30e427af087865155f3f9e7f300048000055000f0507e00500
  | 2, 4 => 0x6ff557fffff0000575facfe4250f0e7807855f3f8a6f3cffffffffffffffffffffffff00000000000005551a8a0530924a5ff07ff80aa005758ac03ce8eccd77565fcdb7f95daa924a5fa07d780ff51fff8f30006ff000557d15551ffff530
  | 2, 5 => 0x92000ff02a800ff51a8a0ff0e427af0c7867155f3f9e7f38e427aa59d2e5755f3f9e75f380020a00506005551f9e0530e427af0e7867955f3f9e7f3c3ce0e88844541cccb65954201bd850f187986ff5daeb85f3006ff000557d10000575f000
  | 2, 6 => 0x402500005005050f07806500766df0fe079f9aaa2061f0ccbeeafff87ffc1ffdbfffdff0fffffaa8557d1ffffffff530ffffffffffffffffffffffff6dda500fd57ae00ae575800ffffffaa8557d1ffffffff53049b50557fa87ef0fc7806fcf
  | 2, 7 => 0x7dfdeddfffd7ff8fe7f17fcffffffaa8557d1ffffffff530b602faa8007810a02015900049fd0557ff87ea5add6a6affc31f12201129033349a6a110edffaf5fffe7ff5ffffe7ffffffffff87ffd1ffffffffff0e427af0e7867955f3f9e7f3c
  | 2, 8 => 0x6db5a5582a85100ae0007ac09225aff02a851ff51a8a7ff03ce0eccd66565c8ca6515c8afffffaa8557d1aaae575f000b66afeac757e1ffd3fffdd3809900557aa82e000c0000acfe427ae0c7067155f3f9e7d38fffffffffffffaaae575facf
  | 2, 9 => 0x3ce0eccd66565cccb6595caa006ff000557d15551ffff53009900557aa82e000c0000acfbeeafeed777e5ffdbfffddbabeeafaa8557c1ffdbfffd5303ce0eccd66565cccb6595caa7dfde88855551f8fe7f17500f66ffffe7fff9aaa2575facc
  | 2, 10 => 0xffffffffffffffffffffffff49fd0557ff87ef5fdfea6fffffffffffffffffffffffffffe427aa085065100a25147000a422ae0c7066155d3f9e5d38fffffaa8557d1ffffffff530c31f133299a9a2224124a24541150557aa83e00240002acf
  | 2, 11 => 0x924a5ff07ff80ee4177d8ee0e427af0e7867955f3f9e7f3c2420ac0c6046144c36185c28e427af0e7867955f3f9e7f3cffb5afffaa87fffffa8a7fff6d90000f8002e00ae000000f5bdd50f38799eaa2c061a0c7fffffaa8557d1ffffffff530
  | 2, 12 => 0x7dfdeccd77575a8ae571788a1bd850f187986aa0c06180c3bee2feed667e5cfcbe5fdcbae427af5ffae7f55f3f9e7fffe427af0e7867955f3f9e7f3c924a5ff07ff80ff51fff8ff0ffffffffffffffffffffffffb602faa8007810e0301d9020
  | 2, 13 => 0x1bd850a005180aa0c0618000fffffff87ffd1ffffffffff03ce8edd87fd41fcdb7f95fe0fffffaa8557d1ffffffff530beeafffd7ffe5ffdbfffdffafffdefffffd7fffffffb7fff7dfded8e7d579fcff7f97f2c6dfdac0c75471f4ff7f87d28
  | 2, 14 => 0xfffdefffffd7fffffffb7fff3ce0eddd6ed65cccb6595eea1bd850f187986aa0c06180c3fffffaa9d57d7ffffffff533fffffffffffffeeef77dfeef3ce0eccd66565cccb6595caaffda5ffffffaefffffff8fffe46fff0e7d7f955f3fffff3c
  | 2, 15 => 0x924a5ff07ff80ff51fff8ff02420ad0e6846944c36185e2ce427af0e7867955f3f9e7f3ce427af0e7867955f3f9e7f3cffffffffffffffffffffffffbeeafffd7ffe5ffdbfffdffadb900ff7aa82efffda8a0fff2460ec0c6456144c36595c28
  | 3, 0 => 0xfffffffffffffeeef77dfeef49ff5557ffffef0fc7f5efcffffffeed777f5ffffffffdba3ff8fcfde7de7aa8e471d8cb7dfdeddfffd7ffcff7f97fef49fff557ffffff0fc7f5ffcf000005562a82800000000acce427af5ffae7f55f3f9e7fff
  | 3, 1 => 0xbce2efcd7e765888a5555a8afffffffffffffaaae575facff66ffff87ffd1aaa2575fac0bce0efcd6e565dddbedb5fbaf66fffae7d7f9fff3fffff3c3ff8fced675e5eecf679dcaafffffaa8557d1ffffffff530beeafffd7ffe5ffdbfffdffa
  | 3, 2 => 0xb602faa8007810f0381f90303ceafccd777e5cccb77ddcaa7df0eddfeed6fa8ae4515acf3ff8fcfde7de7ffdfefbddfb6dfda55fff87ff0fe7e07fcf49b500078007e00ac000600ffdffefdffff7ffdfffff7fff1bd850f187986aa0c06180c3
  | 3, 3 => 0x7dfdeddfffd7fecef7797eefffffffffffffffffffffffff7dfdeddfffd7ffcff7f97feffffffaa8557d1ffffffff530e427af0e7867955f3f9e7f3ce46fff0e7d7f955f3fffff3c0027a00050651000051470006db5a00f8007f00ae000700f
  | 3, 4 => 0x1bd850f187986aa0c06180c382021220002805751a8e8530b64afff87ff81ff53fff9ff03ff0ecfde6d67eecf6595cebfffffffffffffaaae575facfe425af0e2807955f3a8a7f3c6dfff00fd57ff00ae575f00f820212200028002000048000
  | 3, 5 => 0xfffffaa8557d1ffffffff530ffffffffffffffffffffffffffb7affffae7ffffff9e7fffff900fffaa82effffa8a0fff924a5ff7fffaeff51fff8fffbeeafffffffefffdbfffdfff2ca0a00800041008a000500000000000000005551a8a0530
  | 3, 6 => 0x6d00005505000005606000924a5aa055780ff51fff85306dfda55fff87ff0fe7e07fcf7ce5ed8e7c579dcfb7d97f2cfffd0fffff87efffffea6fff924a5ff07ff80ff51fff8ff049fd0557ff87ef5fdfea6fff2420ac0c6046100824105808
  | 3, 7 => 0xc317033298a1a333498623553ce0eddfeed6fdddbedb5fff000000000000050502800500beeafffd7ffe5ffdbfffdffa3ce0eccd66565888a451588a3ce0eccd66565dddbedb5dba00000557aa82e00000000acf3ff8fcfde7de7aa8e471d8cb
  | 3, 8 => 0xe427af1ef8e7b55f3f9e7f7d9bda5ff1fff86aa0c5758ac349b50557aa87ef0fc2806fcffffffffffffffffffffffffff66ffff87ffd1fff3ffffff0bee0eff86ed41ffdbedb5ff0000000000000000000000000820212200028003008068010
  | 3, 9 => 0x8202133288a8a03008068255920252a0003800b0080780103ce0e88844541dddbedb55302420ac0c6046155d3e9a5d38b602faa8007810f0381f903090424fc07e700dd51fdf0fb0ff900fffaa82effffa8a0fffffffffffffffffffffffffff
  | 3, 10 => 0xfffffffffffffaaae575facf6420ad0e6846954f36985f2c400500020001800200002004e427af5e7ae7955f3f9e7ffcc31f133299a9a33349a6a3553ce8eddd7fd65a88a5715acae427af0e7867955f3f9e7f3c6db5a00f8007f00ae000700f
  | 3, 11 => 0x9d8005187806a00c06000c3fffffffffffffffffffffffffffffaa8557d1eeef77df420e427af0e7867955f3f9e7f3cffffffffffffffeff7fdffef7df0eddfeed6ff8fe6d15fcfe427af0e7867955f3f9e7f3c000000000000000000000000
  | 3, 12 => 0xbee8effd7fd65ffdbffb5ffa7ce5edcf7e57dd8fa7d17f8e431d10328189a2224020a045c31f133299a9a33349a6a355c31f133019a9033349a6a3503ce8eddd7fd65f8da7f15fcadbda5ff7fffaefffdfff8fff5bfd55f7ff9fefafc7e1efcf
  | 3, 13 => 0x120050a0001800a0000180006db5a11f8887f00ae000724f800202000020001008060010e427af0e7867955f3f9e7f3c411500028001a11348822115fdffefdffff7ffdfffff7fffaceaaf5d7fe65f5dbffe5ffa3ce0eccd66565888a451588a
  | 3, 14 => 0x924a5ff07ff80ff51fff8ff0beeafffd7ffe5ffdbfffdffa6db5a00f8007f00ae000700f2420ac0c6046155d3e9a5d38b602faa8007810f0381f9030ffffffa87d7d1fffffffff30b602aaa8006010f0381e10303df8ecdde7d67eccf6795ceb
  | 3, 15 => 0x3ff8fcfde7de7eecf679dcebf66fffae7d7f9fff3fffff3cff900fffaa82effffa8a0ffffffffaf9d7fd7ffffffff5f37dfdeddfffd7ffcff7f97fef6db5a00f8007f00ae000700f00000557aa82e00000000acf7df0eddfeed6ffcff6d95fef
  | 4, 0 => 0xff900fffaa82effffa8a0fff00000557aa82e00000000acf006fa00055651000057470003ce0e88844541dddbedb55308202122000280070180e8030e427af0e7867955f3f9e7f3c3ce0eccd66565cccb6595caaffffffffffffffffffffffff
  | 4, 1 => 0xfff0efffeed6fffffedb5fffbeeafff87ffc1eecb77ddee0ff900fffaa82effffa8a0fffff900fffaa82effffa8a0fffffffffffffffffffffffffffc31f1220112902224124a000bce2efcd7e765cccb75d5eaa2420ac4d6246544c36185caa
  | 4, 2 => 0x92404ff06ed00ff51edb0ff0b66afffc7ffe1eec377ddee83ce0e88844541cccb6595420fffffaafd57ffffffffff53f7ffdfdffffdfffeff7f9ffeffffffaa8557d1ffffffff530006ff000557d10000575f000e427af0ff867f55f3f9e7f3f
  | 4, 3 => 0x924a5ff07ff80ff51fff8ff06425ad0e7847950f27907f0c0048500005180000006180002420ac0c6046144c36185c28feefffff7fffdfffbffffffefffffaa8557d1ffffffff5303ce0eccd66565dddbedb5dbaff900fffaa82effffa8a0fff
  | 4, 4 => 0x1bd850f187986ff5daeb85f3411f10029129a0024124a005ffffffffffffffffffffffff7dfdeddfffd7ffcff7f97fefe427af0e7867955f3f9e7f3cffffffffffffffffffffffff00000557aa82e00000000acfff900fffaa82effffa8a0fff
  | 4, 5 => 0xff900fffaa82effffa8a0fff3ce0eccd66565dddbedb5dba924a5ff07ff80ff51fff8ff02ca0a00d00065008a000500a006ff000557d10000575f000e427af0e7867955f3f9e7f3cb602faa8007810f0381f90303ca0accd22065cccb2085caa
  | 4, 6 => 0x3ce0eccd66565dddbedb5dbaa422af0c7866100825145a08924a5ff67ffa8ff51fff8ffc3ce0ecdde6d67cccb6595cebff900fffaa82effffa8a0fffff92ffffaafafffffa9f9fffffffffffffffffffffffffffe427aa085065155f3f9e7530
  | 4, 7 => 0x126ff0a0557d10a00575f000000000000000000000000000bce2ea8854741dddbfdf55303ce0e8c946545cccb65954a29bda5ff1fff86ff5dfff8ff3124850f007980aa0006180c07dfdeddfffd7ffcff7f97fefd35f5ff2fff9aff75fffaff5
  | 4, 8 => 0xfffafffffffeffffffffdfffbe800ffd2a824ffdba8a0ffa00000000000005551a8a0530fce7ea8854751ddfbfdf75301bd850f187986aa0c06180c3000005062802800000000a0c924a5ff07ff80ff51fff8ff03ce0eccd66565888a451588a
  | 4, 9 => 0x3ce0e88844541cccb6595420e427af0e7867955f3f9e7f3cc31f133299a9a33349a6a355ffd85fffaf9aeffffaeb8fff1b9000f182806aa0c00000c3fffffaa8557d1ffffffff5302ce0ac4d66465c4cb6585caa2468ad5c7fc61f4d37f85fe8
  | 4, 10 => 0x3ce0eccd66565888a451588aff900fffaa82effffa8a0fffe427af0e7867955f3f9e7f3c3ce0e88844541cccb6595420926ffff07ffd1ff51ffffff0004a50005578000005758000beeafffd7ffe5ffdbfffdffa49fd0557ff87ef5fdfea6fff
  | 4, 11 => 0xa420af0c6846155d3e9a5f38006ff000557d10000575f0003ce0eccd66565cccb6595caa3ce0edcf6e56dcccb6595eae924a5af057f80ff51fff85f0924a5ff07ff80ff51fff8ff0000000000000000000000000b6000aa8000000f0380a0030
  | 4, 12 => 0x6db5a00f8007f00ae000700f0002f00000781000001590006425ad0e7847944e37187e2cffb7affffae7ffffff9e7fffedfd0f5fff87ef5fffea6ffffffffffd7fff5ffffffffffafffffffffffffaaae575facfb602faa8007810f0381f9030
  | 4, 13 => 0xcbff1777ffafef2fc7e4efcffffffeed777f5ffffffffdba3ff8f8f9c7dc7eecf679d4e31bd850f187986aa0c06180c32420ac0c6046144c36185c28fffffaa8557d1ffffffff530fffffff87ffd1ffffffffff0c31f133299a9a33349a6a355
  | 4, 14 => 0xffda5aa855780fffffff8530499500038001e002c00020071bd850f187986aa0c06180c3924a5ff07ff80ff51fff8ff0beeafffd7ffe5ffdbfffdffa6dfdad5fffc7fa0ae5707acf006f5000557d00000575e000006ff000557d10000575f000
  | 4, 15 => 0x924a5ff7fffaeff51fff8fffbeeafffd7ffe5fedb7fddfeae427af0e7867955f3f9e7f3ce427af0e7867955f3f9e7f3c49fd0557ff87ef5fdfea6fffe427af5ffae7f55f3f9e7fff924a5ff07ff80ff51fff8ff0ff905fffaa9aeffffa8b8fff
  | 5, 0 => 0x6dfdad5fffc7fe4ef7787eefedb7af0ff867f55fff9e7f3f6425a00e0007900a2000700c6db5a00e0007900ae000700c3ce0e88d44565cccb659542aff900fffaa82effffa8a0fff00000000000005551a8a0530dbfd0ff7ff87efffdfea6fff
  | 5, 1 => 0x49fd0557ff87ea0ac5606acf2420ac0c6046144c36185c28924a5ff2fff8aff51fff8ff5ed900f5faa82ef5ffa8a0fffffb7affffae7faaae5147acffce7efcf7e77dddfbfdf7fbefffffffffffffaaae575facf0990000180006000c0000003
  | 5, 2 => 0x924a5fe07f780ff51fff8fb0746dedde7fd79fcf37f97fec49fd0557ff87ef0fc7e06fcfbee0effd6ed65eecb6595eea6db5a00f8007f55ffa8a753ffffffffffffffffffffffffffffffffffffffaaae575facf924a5ff07ff80ff51fff8ff0
  | 5, 3 => 0xff900fffaa82effffa8a0fff1bfff0f1d7fd7aa0c575f0c36db5a00d0007500ae000700a7dfdeddfffd7fa8ae5717acffff0efffeed6fffffedb5fff49fd0557ff87ef0fc7e06fcffffffffd7fff5ffffffffffaff900fffaa82effffa8a0fff
  | 5, 4 => 0xff900fffaa82effffa8a0fff820212200028003008068010000000000000000000000000ff900fffaa82effffa8a0fffffb7affffae7ffffff9e7fffffffffae7d7f9fffffffff3cbce2ef887c741dddbfdf5f303ce0eccd66565dcdb6d95daa
  | 5, 5 => 0x411500028001a002400020052ca0ac0d6046544cb6185c2a49fd0557ff87ef1fcfe26fdffffffffffffffaaae575facfff900fffaa82effffa8a0fff49fd0557ff87ef0fc7e06fcfff900fffaa82effffa8a0fff820212200028013108868110
  | 5, 6 => 0x557aa82e00000000acfd24f5ff27ff98ff71fffaff41bd850f007980aa0c06180c0411500078003e0024000200ffffffffffffffaaae575facf411500028001a00240002005924a5ff7fffaeff51fff8fffe427aa0e5067955f3f9e753c
  | 5, 7 => 0xb602faa8007810f0381f9030fffffaa8557d1ffffffff5303400e88800501080201110006db5a00f8007f00ae000700f3ce0eddfeed6fcccb6595eef0990000180006000c0000003924a5ff07ff80ff51fff8ff02ce0a44d66065c0ca6405c8a
  | 5, 8 => 0xe427af0e7867955f3f9e7f3cfffffeed777f5aaae575f88afffafffffffeffffffffdfffffda5ffffffaefffffff8fffffffffae7d7f9fffffffff3c3cedeccd77575cccb7797caa6425a00e0007955f3a8a753c1bd851f38f98eaa0c06182c7
  | 5, 9 => 0xe427af0e7867955f3f9e7f3c3ee8fcfd67de5eecb679dceaffffffffffffffffffffffff7dfdeddfffd7ffcff7f97fefe427af0e7867955f3f9e7f3c6425ac0c7047154f37987d28924a5ff07ff80ff51fff8ff0fffffaa8557d1ffffffff530
  | 5, 10 => 0xc20f133219a9833309a6a354c31f133299a9a32341a4a3453ce0eddfeed6fcccb6595eef0025a0000005100000007000bffafffdfffe7ffdffffdffbe427af0e7867955f3f9e7f3c000005502a80000000000ac0ff90afffaa82fffffa8a1fff
  | 5, 11 => 0xfffffaa8557d1ffffffff530924a5ff07ff80ff51fff8ff0edb7af5ffae7ff5fff9e7ffffffffffffffffaaae575facf6db5a00f8007f00ae000700ffffffaa8557d1ffffffff530ffffffffffffffffffffffff924a5ff07ff80ff51fff8ff0
  | 5, 12 => 0xc9900f57aa82ef5fda8a0ffffffffaa8557d1ffffffff530c0270f067867855f1f9e6f3c411500000001000240002000924a5ff07ff80ff51fff8ff000000000000005551a8a0530e427af5ffae7f55f3f9e7fff924a5ff07ff80ff51fff8ff0
  | 5, 13 => 0x924a5ff07ff80ff51fff8ff06425ad0e7847900a25107a0cff900fffaa82effffa8a0fffbee0effd6ed65ffdbedb5ffa3ce0eddfeed6f888a4515acf7ce5edcf7e57d88aa5517a8e49fd0557ff87ea0ac5606acfffda5ffffffaeaaae5758acf
  | 5, 14 => 0xc31712228029a0324806a0153ce0eccd66565cccb6595caa00000557aa82e00000000acffffffff87ffd1ffffffffff02400a0080000100020001000bee2effd7ef65ffdbfdf5ffae427af0e7867955f3f9e7f3ca422af087864155d3f9e5f30
  | 5, 15 => 0xc00703021821800201042204fffffaa8557d1ffffffff5303ce0eccd66565cccb6595caa3ce0eccd66565cccb6595caafffffaa8557d1ffffffff530beeafffd7ffe5ffdbfffdffa3ce0eddfeed6f888a4515acf3ce0eddfeed6fcccb6595eef
  | 6, 0 => 0x49fd0557ff87ef0fc7e06fcf6db0ad5feac6ff4ff6985fef831a123081a8223048268051c31f133299a9a33349a6a355f627affe7ae79fff3f9e7ffcfce7efcf7e77dddfbfdf7fbe820f1220112900300926a010fffd0aa855050fffffea6530
  | 6, 1 => 0xfffffffffffffaaae575facf7df0e88844541fcff6d955203df0eccde6567cccf6595cabff900fffaa82effffa8a0fffd35f5ff07ff90ff75fffaff0924a5ff07ff80ff51fff8ff0924a5ff07ff80ff51fff8ff01bd850f187986aa0c06180c3
  | 6, 2 => 0xfffffffffffffaaae575facf49fd0557ff87ea0ac5606acfffb7aaa850651fffff9e7530fffffffffffffaaae575facfdbff5ff7ffffeaaac575eacfc31f13221929833349a6a3146db5a00f8007f00ae000700fe427af0e7867955f3f9e7f3c
  | 6, 3 => 0x924a5ff07ff80ff51fff8ff0ffda5ffffffaefffffff8fff2420ac0c6046144c36185c286db5a00f8007f00ae000700f1bd850e107184aa0c0618082bee0eaa844541ffdbedb5530c9ff0757ffa7ef1fcfe66fdfffffffae7d7f9fffffffff3c
  | 6, 4 => 0x49fd0557ff87ef0fc7e06fcfc11f031299a1a31349a623551bd850f187986aa0c06180c3fffffff87ffd1ffffffffff0924a5ff07ff80ff51fff8ff0fce7eecd76775ddfbfdf7dba6db5a00f8007f00ae000700f0000000000000050180a0030
  | 6, 5 => 0xedffaa0855651f5ffffe75300000005182806000000000c3924a5ff07ff80ff51fff8ff0e427af0e7867955f3f9e7f3c00000000000005551a8a053049fd0557ff87ef0fc7e06fcf00000557aa82e00000000acf3ce0eccd66565cccb6595caa
  | 6, 6 => 0x246ff008557d10002575f000beeafffd7ffe5ffdbfffdffafffffff87ffd1ffffffffff0000000078002e0000000000f49fd0557ff87ef0fc7e06fcfa422af0c7866144c371c5e283ee0fced665e5cecb659dcaa006ff000557d10000575f000
  | 6, 7 => 0x2420ad0c7846154d37985f28beeafffd7ffe5ffdbfffdffaffffffffffffffafe7f5ffcfbea2affd7ae65ffdbf9e5ffa2420ac0c6046144c36185c28ffffffae7d7f9fffffffff3c0000000000000000000000003ce0eccd66565cdcbe5b5cba
  | 6, 8 => 0xfffffaa8557d1ffffffff530fffffffffffffaaae575facf9bda52f187b86ab0c86780d3006ff000557d10000575f0006db5a00f8007f00ae000700fe427af0e7867955f3f9e7f3c006ff000557d10000575f00049fd0557ff87ea0ac5606acf
  | 6, 9 => 0xbeeafffd7ffe5ffdbfffdffa00000000000005551a8a0530924a5ff1fff86ff51fff8ff300000000000005551a8a0530bee0effd6ed65aa8a4515aca924a5ff07ff80ff51fff8ff03ce0eccd66565888a451588a006ff000557d10000575f000
  | 6, 10 => 0x1bd850f187986aa0c06180c33ce8e88855541fcdb7f955207dfdeccd77575f8fe7f17d8afffffffffffffaaae575facf1bd850f187986aa0c06180c3924a5ff07ff80ff51fff8ff000000557aa82e00000000acfb620affc6ac61ffd3e9a5ff8
  | 6, 11 => 0xbceaefdd7ff65fddbfff5ffa3ce8fccd675e5cccb679dcaa000000000000000000000000c31f133299a9a33349a6a355ffffffffffffffeff7fdffef7df5eccfe657fccef6597caf3ce0eccfe656fcccb6595caf3ce0e88844541cccb6595420
  | 6, 12 => 0xedffaf5fffe7ff5ffffe7fff3ceffccd777f5cccb77dfcaa49fd5557ff9fef0fc7e1efcf6db5a00f8007f00ae000700fcbff1777ffafef3fcfe6efdffffffffffffffaaae575facf006ff000557d10000575f000feefffff7fffdfffbffffffe
  | 6, 13 => 0xb602faa8007810f0381f9030000001128880a00000000245000000000000011108820110ffffffffffffffffffffffffedffaf5fffe7ff0fe7f47fcfffffffef7f7fdfffffffffbeffffffffffffffffffffffffe46faf5e7fe79f5f3ffe7ffc
  | 6, 14 => 0xfce0efcf6e56dddfbedb5fbef627affe7ae79fff3f9e7ffc92000ff02a800aa000000ac0ffffffffffffffffffffffffffffffffffffffffffffffffffb7afae78679fffff9e7f3cffd80fffff82efffffea0fffffffffffffffffafe7f5ffcf
  | 6, 15 => 0xfc800fcf2a02cddfba8a0fbefffffffe7fff9ffffffffffcff900fffaa82efafe2800fcfffffffffffffffffffffffffdbff5ff7ffffefffdfffefffff900ff82a800ffffa8a0ff092025aa0007800f0181f803080000f00280005551a8a0f30
  | 7, 0 => 0x92480ff07f800ff51fea0ff0ff900fae28028ffffa8a0f3cffffffffffffffffffffffffffffffffffffffffffffffffd26f5ff67fff8fff1fffeffca402aa0800601050381e1030fce7efcf7e77dcceb75d7eaefff0efffeed6faaae4515acf
  | 7, 1 => 0xffffafffffe7fffffffe7ffffff0eaa844541ffffedb5530fffd0fffff87efffffea6ffffffd0fffff87efffffea6fffffffffffffffffffffffffffedffaf0e7d679f5ffffe7f3cfffffffffffffffffffffffffff0eeed66565ffffedb5dba
  | 7, 2 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffafe7f5ffcfc9ff0f57ffe7ef5fdffe6fffe4020f0e7862855f3f9e0f3ce420af0e6846955f3e9a5f3cfce7efcf7e77d88aa5557a8e
  | 7, 3 => 0xf64a5ffe7ffa8fff3fff8ffce427af0e7867950f27947f0cffffffffffffffffffffffffffffffffffffffffffffffff7df5eccfe657fccef6597cafffb50ffffa87efffff8a6fff000f1000112900000124a000ff900eed22024ffffa8a0dba
  | 7, 4 => 0xffffffffffffffffffffffffdbff5ff07ffd0fffdfffeff0ff900fffaa82eeeef2080eefffda5ff87ff80fffffff8ff0031810308188222040208041dbff5ff7ffffefafc7f5efcfff900aa800000aaae0000000ffff5fffffffefffffffefff
  | 7, 5 => 0xfffffeed777f5eeef77dfcaaffffffffffffffffffffffffffffffffffffffafe7f5ffcffffffffffffffffffffffffffff7effffef7ffffffdf7fff80020f007860000005140a00ff920ffffae2efffff9e0fff924a5ff07ff80fa507f58fc0
  | 7, 6 => 0xf6000ffe2a828fff3a8a0ffcfffd0fffff87efafe7e06fcffffd0fffff87eaaae5606acf804a0f507fe00f551ffe0ff0ffffffffffffffafe7f5ffcfffffffffffffffffffffffffedffaf5fffe7fa0ae5747acfe427af0e7867944e371c7e2c
  | 7, 7 => 0xe4000f0e2802800a20000a0cfff0efffeed6feeef6595eefffffffffffffffffffffffff92020ff07ae00ff51f9e0ff0ffffffffffffffffffffffffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 96 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 96 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 958 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 958 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 958 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 958 then wireAt i else 0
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
  | 7 => 518
  | 8 => 322
  | 9 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xf42f9dc3f19eeec4dc67c65ad86b72edcdb4410ecc3e4f03bfc5e326af1ad6b3a89e82ef9b141ac794e048fe8c928cfc8946083781daf97481c71bf47c0c0a7671b813667041237a6dabdd01416a8b3e2cc074d62720667f1b363e010d51607109d6f25304a43e4e03b6573c039e2798
  | 7, 0 => 0x1e9c7e4d1e12f9cd1dd37b561d5ce7251d48f2521bd202661ad303bf1a7d1fc81a1cd7b019a37236195e111b193520121931313f18a5756f18780cfb17d0b1b8172f836416db87d516940d8a14c20e4a13f1825713a9910b12344f22122445001221086010d8fc0c10b7f35f0fd0eae90f3ad1d20dcbec5d0db22c3a0d69f8b30d4096dc0cbe7aec0c51f0e90c3670f10b9cd77b0b9916730b20270b0a6e173a0a6775ad0a4627ff0a43a2c8098867910975d7d209380fd4090035de08ff991c08d2564308574190068504fc060df97305d2cba3057547160562d82e05154b0104bc783904b784ae04a619a8048b09aa04597f0c02df34f900ddacaa00d8554d
  | 7, 1 => 0x414c2a24407127ea4062af3140383abf3da1925e3d7fd1de3d79f0be3caadeff3c799cf33c7351063c3132a73abf5c3539c351b339c157c739b5888339a231d3399a680e393070e1391876fc38236be837235dc335ab76f534d6e723347febe2343e2e1c330fd5ca320b3f6d31e429142fc206492fab20bf2f2ce4cc2e51cea52e44bd4a2e2c100c2df7d7e62d964cd22d6bd8602d57fae02c6d3d172b6264c42a9d141729ad3a9429135dcf28f77bf6283e1289279ce96226cf67d326bde4b626256a52260f2fa52592bbe8254d36b023f41423235ca74e23576d9f22e2f89f220049b521fc0c0b21aab8b821811b9d213bcf5820e552502095c4821f370ef2
  | 7, 2 => 0x63e0daa3638280e962ccf2c462c968e26261d50e61109d0b610b40995fd8f5d75fc444005f58cc9f5f4ccf1d5ec9c80b5e5e75555d81b6995d2738d75cbea7345c35b7855c240b335c19f3645bac8a5f5ba40c035b5bdba75aabb59f5991bd9f5991b0c858abd5f6584294d257f23d15577cac465679e50d55919f6c54c826b45459f5dc542f61db53f4d42853d69f4a53ba1c82533d8a49517586c74f9572af4f3dc68f4f2eb7bd4ea78b9d4e8f5bf94ddd2f934d6518eb4c76b6584c3b93674b4f885c4ad4bf8d4ac1297b4a9105ab4a1cc89e49d14abc498803884982a83a48eba98648d1af4748a074f047d0da8744e89d09449cab7f43e7c84941ac3231
  | 7, 3 => 0x85820d04857d0f5785325e86846045eb83fc51d983b60a8a8399996c82c7909582b9ab5582af60f18269d18281eee4a5817ed133800163fe7fefb15a7f7740317e36f1407dfe23147ddf8e827cea26557bfd909a7b35cfc17a9013887a71e2597843119678273e6277cf2def77b1a9377752afe973c13bb27378819a728c1df77265fc277261ed7972119ae0705096566def1a866dc9ac696d9071996d3864836d0f56f16cf6ca2c6caaddd26c15e9156bc734426b56c2126a9dabb868cf74db6889e073682b5ec467bc2ba9679e9220679d2e7c66cbbb6066a5e3ea6676211c6627726265cee4de65a07173655ad61764f452d764e74fd264c9de65640b0b21
  | 7, 4 => 0xa408e3d7a28cf627a21e5207a20951b7a1cdfa4aa11191f4a00816c69f15a4db9ee8402f9ea3e3e99e57715f9d693aad9d1eedb49cf576d99c6c5b109c542b6c9b69b2ca9a9a9c9d9a8f70539a3a2cdd9a1f044199e8769b98a1d40c988348d297acbdb19757991a97457b0a93b70d16928f374991a0000091607a009117501e9113b1af90c31ddf90bc01819085ce4d9041c92b8ff1716e8fcb74758faa386b8df3f5888deb1aab8da15e9c8d6196138cd57b3f8cc75b0d8ca089dc8c6299ca8c5bbf9f8b41cc588afb01f28a6c67b389aeb17089a81592890870db88e82bac887a3a6287f8a54687e6404786f378b486e56b8786a6bff6868e905285966c7e
  | 7, 5 => 0xc37cf984c34e16adc28dedf6c18d666cc1816788c16ce0f6c07bc497c03691f8bfd66a53bfc0ef26bebb03bdbdb64b1ebd0f724abca947c7bbed5815bbacd4a2ba28122bb98de3f4b8e23f5db89f86c5b89c9b0fb8326cf4b7a087e6b7599c14b6b87180b678c9cab5f12616b567d13fb3a760c3b34acaf8b2de4f3db2547671b14d27d4b12b8a76b1209a82b0986419b03607c1affadb47afb0dd90af473628af44bdc4af2f0684af18598aaf12edf9aedcd46bac928002ac52b293abd1ae2fab658904ab51ddd3aaab4b85aa10cf39a9c4022ca8b0567ea8a488f4a6b39975a6319fd8a6076445a5b70c88a51e3323a4f402a5a4bc5e18a48c7509a454e127
  | 7, 6 => 0xe1a18727e182da1be13cfe9de13c4d92e13c0a65e123dac1e0f0d7fcdfd17d5fdf6a9961dedfcd84de745541de6f68a2dc4ef789dc1e7956db92802fdb89aee9db80ec10db640746db4e918ddb322c43db126aabda925f1dda208f12d9d9559ed97dce5fd85153c2d7f8017dd7d56081d7494f29d6dac6d3d6377cd4d4faffb6d4f9c91cd4d75b0cd4a27a0dd4373c98d2b1456bd2a1eb78cffe75a4cfa4cb5dcf1008b0cddc2cc9cdb430fbcd88a925cd221a8ccd12eb77ccf611f9ccb85055cbcd89eecace491fca82e4d1ca1b98ddc9544dabc952a32ec8f25432c8844109c8755623c6fd3ed7c62dc337c57678aac54c0438c45af3f8c439c78cc3cfae4f
  | 7, 7 => 0xfefc7330feeafb53fdde9c9bfd9364acfd0dbf9cfcef2995fcd99326fcd4e632fbb3eaeffb97cd91fb7b65c8fb48ea22fb28c0b0fb1d43cffa0c0b14f9ff19d6f905cab7f8a2bf48f882ce78f7cb9982f72a3f4ff6819ca5f55246cef51d45bdf4a87c20f3cf99bdf29ddfbef2426102f23eb278f1558e16f0efa983f0c94cbff0af8180f01e2c64ef3c85c6eefdf988eee682d4ecfb6a2aeb908bbfeb5b6847ead7139aea86bbdde9608915e8d49d57e888e5d8e804970ae7759e87e75ca57ce6e25abfe6d02b6de67c1493e6264571e6054f28e5cf861ae5ba54d6e53c10bfe51bf545e4cb9d88e489a12de43165f4e41bbf3fe3d1af63e2134819e1ed1569
  | 7, 8 => 0xffed5e5cffdf9f6affd52eb8ffa51c9eff6babe3ff5e4a71
  | 8, 0 => 0x2dbc729b2d8692982d4e2c012c1b908a2b44983c2aa02e0c2a709c1529c14690298a64c92946da27281f5435254a64ef24ebbc022406283b22a83ace227957f721bca9591f521a9e1e6c691a1dedaf2f1cca14431c4f9d401b5837d81b23c1681aea0a4d1a0a904718668b0216bebe4f165c071915d5932113753dcd12dcf802120700081203cd3d0fccaf800fc3b1df0f3ad1d20f3808bd0f1efb710f0eb80d0e5a47ce0e0815b50dd52f760d82bce40c773f860a318f1509d68ccf08f35af2088e2d4807db97c807c4f17b069910f8068a02260611f02b060e483705dedabf053879fc0449746d03b7b65302aad2c5025d084f00e490f200e34df100ddf2a3
  | 8, 1 => 0x60b4fdac5f0070025d9313835c4f4d0e5c19f3645b642e40586cdc5d56f6dacc56e8bb235679e50d563eb45255ca6f1f548865cf547a381d53a138d55169f3c25146eedb4ddd2f934b8bd0864988038848729a87475dbbe8455186bb4518904744fac76444bce07c43baff444319324343007ac441063c8740fbaa51404f1c0b3ff68f7c3ef803273e95daab3dd5d1c13dd234a33d79f0be3d5b38783cc3a4413caadeff3c5a87423b7a38d33a93fdb63a5d6d8d39b58883393070e1375cae673681c02036749073360eea8235758c3a353ad8eb330fd5ca32f7a62632ebe77731cd2cc2316d48f430290db42f2a78582f0cf3a02eaf12402eada9342e4d5981
  | 8, 2 => 0x9501a0859422854892e93b1e9222e770920cf37f90bdf7528fac9e2b8e6174548d6196138c564a1f8bbd1c568870e3ea87eccaff86ca8c4985096e75847d64f584515c62800163fe7fd0a08c7f3218677df89e587ddf8e827cd1c3137b9511f57b4906297b42f7367b0689127a73dcc57a71e25978e8b0d575835276757c98e97404923073d8428570c409cc6ff842d26fe334a96fdeeb236fc23a426dbc6b376d9071996aa615616a49ed7c6992b6f7696c7d4d687be4eb686b79bd6820446d67fd978d670c27f96673a3f365b7cff0658d4dec653f837664fe0ced63e0daa3638c7ff96379968f632cf89862df2e22628e8b8f6123ef47611f4c9560e28372
  | 8, 3 => 0xcacc134fc8d4d1d4c6961c3bc5d12534c439c78cc401c7bcc3fbbc62c3c94e1ec32161ebc319c056c28895cfc2838668c1c961a3c1a17268bffa6377bf203be4bf043721beb27013beaa9bedbe46a967be137c31bde04f65bca839f7bc493651bbe65413b8d96746b89f86c5b893fc46b873dd03b64c94f2b5f3d32ab3f98d29b2f317fab1c03c6db1209a82af18598aaec60e88ae13f666adba9d43ad2b887facd12ef0ac905a35ac03c689ab658904aaa5def9a873edcca854886da8249728a7d6ccb2a787170ba58c2264a4219285a31aba40a11191f49f665d639e6b37349e2ebeaa9be8037b9980045f988a940b972cc7c896d0746a9676bde995cf9faa
  | 8, 4 => 0xfba4bd59fb97cd91fb7f6cb6fb443382f83aaf27f7cc7253f7965a78f6b1a46cf6288c93f4d53b27f4985f28f4063ffcf3f7ad9df3b5d1abf2d2750bf284aa95f2721ab8f110d2ecf0cb414aefced22eedd61869eda38237ea52f08fe79942e3e5b9d19ce4f1973be42de242e2b31bb3e2a438f4e1daa23be18cd7c5e10884fde052c65fdf752a01de745541dccf8335da3e4308d9ce1a0cd8a178c2d85ec19bd7202886d70629ebd6d9413cd58cc4afd5785759d4faffb6d4a43cbbd3360f72d2ef6187d292fa8ed20732cdd12c9509d0a04b2cd037d80ccf2bfc21ce8acdcdcd221a8cccf611f9ccaea0ebcbc2a3a1cb4cccc0caff024acaea6e3dcad798a1
  | 8, 5 => 0xff1600c5fbb07c3f
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d15d5932113753dcd
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21020000058400008008000012100000a8200000284000007080000061000000000200008400000000042100200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 6, 0 => 0x1000000000000000001000000000
  | 7, 0 => 0x3136111a359838313278133716543112
  | 7, 1 => 0x1711993a13343b16b37a221317311313
  | 7, 2 => 0x322a99ba6708191211343b841a117131
  | 7, 3 => 0x19a98111773331131119339511613121
  | 7, 4 => 0x3914396b56bb131026631314aa7a7171
  | 7, 5 => 0x1310b473115313131119369543bb217b
  | 7, 6 => 0x53b383171143391713133530b133a193
  | 7, 7 => 0x185194023234313438173331839b1033
  | 7, 8 => 0x1131663133511652b1111132994b4662
  | 7, 9 => 0x4a737133173167aa3811311713333318
  | 7, 10 => 0x1313416939113182183653132aa31733
  | 7, 11 => 0x33471321a3311b711191831135591181
  | 7, 12 => 0x118b91133313191b931333138b1a9613
  | 7, 13 => 0x413155bb33133131411313a319131371
  | 7, 14 => 0x61b33901553311b51103b33344130137
  | 7, 15 => 0x64111131313112b33133136361b33312
  | 7, 16 => 0x8a8111
  | 8, 0 => 0x933111159313a3317315611313321114
  | 8, 1 => 0x113131851318143339131a3313713111
  | 8, 2 => 0x3131313311343111b11111111b39b311
  | 8, 3 => 0x18111413113116135141833131113135
  | 8, 4 => 0xb1183131111361313613211131211351
  | 8, 5 => 0x1311929111133131118a11a171131713
  | 8, 6 => 0x111113b1336133a2131311331713b111
  | 8, 7 => 0x111315133131a5313b14171343113131
  | 8, 8 => 0x81114113311131911113316b11312131
  | 8, 9 => 0x11a1397611311121113313116a181217
  | 8, 10 => 0x33
  | 9, 0 => 0x1111111
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 7 s ws hint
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
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 50 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 48 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 50 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48))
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
private theorem z6_704 : ∀ i, 704 ≤ i → i < 713 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 704 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 713 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336))))) (range_split (range_split (range_split (range_split z6_352 z6_368) (range_split z6_384 (range_split z6_400 z6_416))) (range_split (range_split z6_432 (range_split z6_448 z6_464)) (range_split z6_480 (range_split z6_496 z6_512)))) (range_split (range_split (range_split z6_528 (range_split z6_544 z6_560)) (range_split z6_576 (range_split z6_592 z6_608))) (range_split (range_split z6_624 (range_split z6_640 z6_656)) (range_split z6_672 (range_split z6_688 z6_704))))))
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
private theorem z7_2608 : ∀ i, 2608 ≤ i → i < 2624 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2608 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2624 : ∀ i, 2624 ≤ i → i < 2640 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2624 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2640 : ∀ i, 2640 ≤ i → i < 2656 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2656 : ∀ i, 2656 ≤ i → i < 2672 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2656 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2672 : ∀ i, 2672 ≤ i → i < 2688 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2672 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2688 : ∀ i, 2688 ≤ i → i < 2704 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2688 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2704 : ∀ i, 2704 ≤ i → i < 2720 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2720 : ∀ i, 2720 ≤ i → i < 2736 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2720 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2736 : ∀ i, 2736 ≤ i → i < 2752 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2736 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2752 : ∀ i, 2752 ≤ i → i < 2768 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2752 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2768 : ∀ i, 2768 ≤ i → i < 2784 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2784 : ∀ i, 2784 ≤ i → i < 2800 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2784 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2800 : ∀ i, 2800 ≤ i → i < 2816 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2800 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2816 : ∀ i, 2816 ≤ i → i < 2832 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2816 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2832 : ∀ i, 2832 ≤ i → i < 2848 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2848 : ∀ i, 2848 ≤ i → i < 2864 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2864 : ∀ i, 2864 ≤ i → i < 2880 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2880 : ∀ i, 2880 ≤ i → i < 2896 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 2880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_2896 : ∀ i, 2896 ≤ i → i < 2900 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 2896 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 2900 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 (range_split z7_544 z7_560)) (range_split z7_576 (range_split z7_592 z7_608))) (range_split (range_split z7_624 (range_split z7_640 z7_656)) (range_split z7_672 (range_split z7_688 z7_704)))))) (range_split (range_split (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 (range_split z7_768 z7_784))) (range_split (range_split z7_800 (range_split z7_816 z7_832)) (range_split z7_848 (range_split z7_864 z7_880)))) (range_split (range_split (range_split z7_896 (range_split z7_912 z7_928)) (range_split z7_944 (range_split z7_960 z7_976))) (range_split (range_split z7_992 (range_split z7_1008 z7_1024)) (range_split z7_1040 (range_split z7_1056 z7_1072))))) (range_split (range_split (range_split (range_split z7_1088 z7_1104) (range_split z7_1120 (range_split z7_1136 z7_1152))) (range_split (range_split z7_1168 (range_split z7_1184 z7_1200)) (range_split z7_1216 (range_split z7_1232 z7_1248)))) (range_split (range_split (range_split z7_1264 (range_split z7_1280 z7_1296)) (range_split z7_1312 (range_split z7_1328 z7_1344))) (range_split (range_split z7_1360 (range_split z7_1376 z7_1392)) (range_split z7_1408 (range_split z7_1424 z7_1440))))))) (range_split (range_split (range_split (range_split (range_split (range_split z7_1456 z7_1472) (range_split z7_1488 (range_split z7_1504 z7_1520))) (range_split (range_split z7_1536 (range_split z7_1552 z7_1568)) (range_split z7_1584 (range_split z7_1600 z7_1616)))) (range_split (range_split (range_split z7_1632 z7_1648) (range_split z7_1664 (range_split z7_1680 z7_1696))) (range_split (range_split z7_1712 (range_split z7_1728 z7_1744)) (range_split z7_1760 (range_split z7_1776 z7_1792))))) (range_split (range_split (range_split (range_split z7_1808 z7_1824) (range_split z7_1840 (range_split z7_1856 z7_1872))) (range_split (range_split z7_1888 (range_split z7_1904 z7_1920)) (range_split z7_1936 (range_split z7_1952 z7_1968)))) (range_split (range_split (range_split z7_1984 (range_split z7_2000 z7_2016)) (range_split z7_2032 (range_split z7_2048 z7_2064))) (range_split (range_split z7_2080 (range_split z7_2096 z7_2112)) (range_split z7_2128 (range_split z7_2144 z7_2160)))))) (range_split (range_split (range_split (range_split (range_split z7_2176 z7_2192) (range_split z7_2208 (range_split z7_2224 z7_2240))) (range_split (range_split z7_2256 (range_split z7_2272 z7_2288)) (range_split z7_2304 (range_split z7_2320 z7_2336)))) (range_split (range_split (range_split z7_2352 (range_split z7_2368 z7_2384)) (range_split z7_2400 (range_split z7_2416 z7_2432))) (range_split (range_split z7_2448 (range_split z7_2464 z7_2480)) (range_split z7_2496 (range_split z7_2512 z7_2528))))) (range_split (range_split (range_split (range_split z7_2544 z7_2560) (range_split z7_2576 (range_split z7_2592 z7_2608))) (range_split (range_split z7_2624 (range_split z7_2640 z7_2656)) (range_split z7_2672 (range_split z7_2688 z7_2704)))) (range_split (range_split (range_split z7_2720 (range_split z7_2736 z7_2752)) (range_split z7_2768 (range_split z7_2784 z7_2800))) (range_split (range_split z7_2816 (range_split z7_2832 z7_2848)) (range_split z7_2864 (range_split z7_2880 z7_2896))))))))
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
private theorem z8_1296 : ∀ i, 1296 ≤ i → i < 1308 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 12 1296 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 1308 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 (range_split z8_576 z8_592)) (range_split z8_608 (range_split z8_624 z8_640)))))) (range_split (range_split (range_split (range_split (range_split z8_656 z8_672) (range_split z8_688 (range_split z8_704 z8_720))) (range_split (range_split z8_736 z8_752) (range_split z8_768 (range_split z8_784 z8_800)))) (range_split (range_split (range_split z8_816 z8_832) (range_split z8_848 (range_split z8_864 z8_880))) (range_split (range_split z8_896 z8_912) (range_split z8_928 (range_split z8_944 z8_960))))) (range_split (range_split (range_split (range_split z8_976 z8_992) (range_split z8_1008 (range_split z8_1024 z8_1040))) (range_split (range_split z8_1056 z8_1072) (range_split z8_1088 (range_split z8_1104 z8_1120)))) (range_split (range_split (range_split z8_1136 z8_1152) (range_split z8_1168 (range_split z8_1184 z8_1200))) (range_split (range_split z8_1216 (range_split z8_1232 z8_1248)) (range_split z8_1264 (range_split z8_1280 z8_1296)))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 58 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 10 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 58 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (340246016480718163439702065398616686592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 11]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.and, [1, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102032__k11_aux

theorem PEqualNP.Outside.V_meta_102032__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246016480718163439702065398616686592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340246016480718163439702065398616686592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102032__k11_aux.upper, PEqualNP.Outside.V_meta_102032__k11_aux.lower⟩
