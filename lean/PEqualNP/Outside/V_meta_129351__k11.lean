import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129351__k11_aux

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

def dom_42 : Nat := 0x50500000505
def goal_42 : Nat := 0xff33ff3300330033ff33ff3300330033ff33ff3300330033ff33ff3300330033
def roots_42 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_56 : Nat := 0x101010101010101
def goal_56 : Nat := 0xffff00ff00ff0000ffff00ff00ff0000ffff00ff00ff0000ffff00ff00ff
def roots_56 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8383333383833333838333338383333383833333838333338383333383833333
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa00ffff00ff00ffaa00ffff00ff00ffaa00ffff00ff00ffaa00ffff00ff00ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0xff33003300330000ff33003300330000ff33003300330000ff3300330033
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xffff000f00ff0000ffff000f00ff0000ffff000f00ff0000ffff000f00ff
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa00f00ffa00f00ffa00f00ffa00f00ffa00f00ffa00f00ffa00f00ffa00f00ff
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x8888333333333333888833333333333388883333333333338888333333333333
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0xa0830033a0830033a0830033a0830033a0830033a0830033a0830033a0830033
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0x8888333383833333888833338383333388883333838333338888333383833333
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa88ff3300330033aa88ff3300330033aa88ff3300330033aa88ff3300330033
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaa00ffffa00f00ffaa00ffffa00f00ffaa00ffffa00f00ffaa00ffffa00f00ff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0xff33000300330000ff33000300330000ff33000300330000ff3300030033
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaa88ff33a0830033aa88ff33a0830033aa88ff33a0830033aa88ff33a0830033
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_42
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (8, 40), (10, 42), (34, 32), (34, 42)]
def r1sG : List Nat := [2, 8, 8, 10, 34, 34]
def r2sG : List Nat := [0, 0, 40, 42, 32, 42]
def mpG : Nat := 0x3f
def pool6G : List Nat := [11038233722880]
def xsM : List Nat := roots_42.map (· &&& dom_42)
def goalM : Nat := goal_42 &&& dom_42
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x47202343
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x141400000002800000028040400000404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 43 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x303b9
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3cb28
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_42 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_42 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_42 goalM u ys) : RunD dom_42 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_42 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_42 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_42 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_42 roots_42 goal_42 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_42 goal_42 := by
    have h0 : isConstB dom_42 goal_42 = false := by decide +kernel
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

end S_42

theorem low_42 : Lower dom_42 roots_42 goal_42 4 := S_42.noCircuit

namespace S_56
def pairsG : List (Nat × Nat) := [(8, 0), (8, 40), (24, 16), (48, 16), (48, 32), (56, 40)]
def r1sG : List Nat := [8, 8, 24, 48, 48, 56]
def r2sG : List Nat := [0, 40, 16, 16, 32, 40]
def mpG : Nat := 0x3f
def pool6G : List Nat := [61814108848128]
def xsM : List Nat := roots_56.map (· &&& dom_56)
def goalM : Nat := goal_56 &&& dom_56
def NN : Nat → Nat
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1167d0e90edfe5c6b68f5ef68ca775857235c532cfdbef8
  | 4, 0 => 0x6b68f5ef
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x808080804000400040006020000000000010001000100010000008080000080c040404040004020202020000000101000001010000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x4e64632219b0cc66883
  | 4, 0, 0 => 0x443
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 57 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1d8e270ffe3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35d022cf2c8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 6 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 6 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_56 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_56 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_56 goalM u ys) : RunD dom_56 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_56 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 6 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 6 0 = true)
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
  scr dom_56 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_56 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_56 roots_56 goal_56 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_56 goal_56 := by
    have h0 : isConstB dom_56 goal_56 = false := by decide +kernel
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

end S_56

theorem low_56 : Lower dom_56 roots_56 goal_56 5 := S_56.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 0), (3, 1), (6, 4), (20, 4), (7, 5), (21, 5), (7, 23), (18, 16), (20, 16), (19, 17), (21, 17), (19, 23), (21, 23), (22, 23)]
def r1sG : List Nat := [2, 3, 6, 20, 7, 21, 7, 18, 20, 19, 21, 19, 21, 22]
def r2sG : List Nat := [0, 1, 4, 4, 5, 5, 23, 16, 16, 17, 17, 23, 23, 23]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xe4dc8c6cc864f419c352055e5053c3713e9597811ec32cd808989250
  | 4, 0 => 0xb98739f5a7c90e0587f6a35c5f451fac5adfae015053c371435130c22c857be2
  | 5, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00ff880088aa00aa330033550055f00000cc00ccaa0000
  | 0, 1 => 0xa000a00000ffff0000f000f0a00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x2183157321632153254321332103
  | 4, 0, 0 => 0xa9154a9544a913492154a91c402153915b4a9164
  | 5, 0, 0 => 0xa9154
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x2b5ca5279c95288637528ab5de20
  | 0, 1 => 0x1470015ffa8d5f1420
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1eff840f9c87bf0637840e103e40
  | 0, 1 => 0x387000fffc0e1f3840
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 6 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 6 := S_23.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (8, 40), (9, 41), (24, 16), (48, 16), (25, 17), (49, 17), (25, 57), (48, 32), (49, 33), (56, 40), (49, 57), (56, 57)]
def r1sG : List Nat := [8, 9, 8, 9, 24, 48, 25, 49, 25, 48, 49, 56, 49, 56]
def r2sG : List Nat := [0, 1, 40, 41, 16, 16, 17, 17, 57, 32, 33, 40, 57, 57]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 2
  | 4 => 21
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf69c41b34433e608
  | 4, 0 => 0xfc4e1f84ed84f5dbed15e3d2d01b7e88c5cb340abb010b4ab515dee3b1b3c85db0c84e92acae4402a48872ad9fed51869311466975daf61a5d8aa8a054bb97404ef337a14a9a5e2a37c131f61c45d1fc015b934c
  | 5, 0 => 0xfda35008e0a8eabec7c704b3b301d67ba81ab3c3a2533b95861926d86d2d5b4b4c0dfc713aad88273511aa232f6cb8212a9cc669
  | 6, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc000c000c000e03020302030203c000c000c000c020202020303030300000000c0c0c0f03030300000000c0c00000c0c000200020003000300
  | 0, 1 => 0xc0c00000c0f03000003030303c0c0c0c0c0c000303030000000000c0c0c0c0c000c0300030000000000c0c00000000000202020202020202
  | 0, 2 => 0xc0c0c0c0c0f03030003030300c0000000c000003030000030000000000c0c0000000202030302020303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x201988203
  | 4, 0, 0 => 0x148a84104b04104c744954841151141160f47150340a0e346a4a84604a84495034104a44585484125074104a64094834
  | 4, 0, 1 => 0x115154138a842a1e34120ef4152684
  | 5, 0, 0 => 0x95034008283a082543d4540950a209548500925422c412a15a20950a2095035008a87a08259a14414950a2095075
  | 6, 0, 0 => 0x104a84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5a817eaa57d5df057fea0ffc015f
  | 0, 1 => 0x3ffffffc3ea0fffe800fa815ca
  | 0, 2 => 0x57ffffa543ff000015cf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1bcf7fbe4335fb03cff0cc7c3108
  | 0, 1 => 0x383f1f3fff390cfc3390cc4035ca
  | 0, 2 => 0x3bff9fcc4031003833fcf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 6 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 25
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xedec9a3aec606c5fcf660715bb7d273ab739c330af96eb11abf3c296aa59ede3911057ec8e6c36107a2f8b116ee98a77624f16045ee6b0f45d3525c75341a6ab51ef252d4b3af45d47f137a32ae26784296aa47e1edf769e139976040e890e650ae6ff84
  | 5, 0 => 0xed8a1f23e4690f30e2441e89c7c72f66bc812ecc7e4193965ffe5a235fbb0071587ea3d94b3af45d39f810b40b8640c6
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2100811000610084100000000a100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x514b4d220134d2e3488
  | 5, 0 => 0x249249249
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 13 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 13 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_57 goal_57 := by
    have h0 : isConstB dom_57 goal_57 = false := by decide +kernel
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

end S_57

theorem low_57 : Lower dom_57 roots_57 goal_57 7 := S_57.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (8, 40), (10, 42), (18, 16), (24, 16), (48, 16), (34, 32), (48, 32), (34, 42), (56, 40), (58, 42)]
def r1sG : List Nat := [2, 8, 8, 10, 18, 24, 48, 34, 48, 34, 56, 58]
def r2sG : List Nat := [0, 0, 40, 42, 16, 16, 16, 32, 32, 42, 40, 42]
def mpG : Nat := 0xfff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 2
  | 4 => 19
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x97386813266b19ac
  | 4, 0 => 0xf87ad106ef5aaad0edd1c9e6d918fdd9d2873bd4cc2d45b6c14c49f5793326ac7873479177aa45c2695a2d5969481f6d66383af157e82288565f419e499cb3532946cb6020bb389000ccb5a1
  | 5, 0 => 0xfb5682bab6f26b97a4f8c782a03615264b42de063c1b89622ed1435e1d5f388d1bd657a31bac6aad0d863f3a
  | 6, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x200020002000341414140000000280028002800280505000000000000a000a000000000141414000000000282800002828000504050405040504
  | 0, 1 => 0xa0a0a0a0a000a000001414000000028280000282828280500050005000580808080808080800014140000141400000002828282d05050005050500
  | 0, 2 => 0x282828282828000504050404040404
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x801988203
  | 4, 0, 0 => 0x3060547846b43156e46956943040c4334ab4080a94300aa42146b40ad89432d8a42ad494304034320204304a74310054
  | 4, 0, 1 => 0x104ab43116c4215694
  | 5, 0, 0 => 0x19012ad6260956a0310ab4304ab4a98255b15e60956a03040540182b6200255a50c128d6a03156a4
  | 6, 0, 0 => 0x304ab4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x140fc0c2ed40c00d40d70ebf
  | 0, 1 => 0xfee280d7f3d1a9928f03fd7e
  | 0, 2 => 0xff0e99
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f3f8ce0c000e0ce0c070e0c
  | 0, 1 => 0xf8cf8c0731f3a08f8f073e7c
  | 0, 2 => 0xffce0c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 18 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 18 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 18 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 18 then wireAt i else 0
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
  | 4 => 13
  | 5 => 12
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xee87c83be6c81b6ae1dc9ff4d2fd553fd2613793d0d856a9c2883e40731f151059fac68839a8a7db3129feb81a9bd5af048e2057
  | 5, 0 => 0xe3ab8e9fd2fd553fc94cecabba082a5b87ff544581e5101973562fac6a067f6b5ed914ca4c3906572736583c10d86e84
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa10006100841000210000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0xa298c2040
  | 5, 0 => 0x16db6d02d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_56 roots_56 5 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 3 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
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
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 19 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 19 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 7 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 7 := S_58.noCircuit

theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x1010101010101010, 16, 20)] (by decide +kernel) (by decide +kernel) low_56

def isoMv_29 : List (Nat × Nat) := [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_29 : Lower dom_29 roots_29 goal_29 6 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_51 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_51 : Lower dom_51 roots_51 goal_51 6 :=
  lower_iso isoMv_51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

theorem low_31 : Lower dom_31 roots_31 goal_31 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccc, 0, 2)] (by decide +kernel) (by decide +kernel) low_29

theorem low_55 : Lower dom_55 roots_55 goal_55 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf000f000f000f0, 16, 20)] (by decide +kernel) (by decide +kernel) low_51

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (8, 40), (9, 41), (10, 42), (11, 43), (18, 16), (24, 16), (48, 16), (19, 17), (25, 17), (49, 17), (19, 51), (25, 57), (27, 59), (34, 32), (48, 32), (35, 33), (49, 33), (34, 42), (35, 43), (35, 51), (56, 40), (58, 42), (49, 51), (49, 57), (50, 51), (56, 57), (58, 59)]
def r1sG : List Nat := [2, 8, 3, 9, 8, 9, 10, 11, 18, 24, 48, 19, 25, 49, 19, 25, 27, 34, 48, 35, 49, 34, 35, 35, 56, 58, 49, 49, 50, 56, 58]
def r2sG : List Nat := [0, 0, 1, 1, 40, 41, 42, 43, 16, 16, 16, 17, 17, 17, 51, 57, 59, 32, 32, 33, 33, 42, 43, 51, 40, 42, 51, 57, 51, 57, 59]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [29803231051776]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 3 => 1
  | 4 => 7
  | 5 => 81
  | 6 => 65
  | 7 => 11
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4259353
  | 4, 0 => 0x921bd9597d4b2ee17c06e19b749740c15b7454a833bb6f47198bce98
  | 5, 0 => 0xc6d5942dc2b16a26c28dc01ec11a98cdc04268c7b5153884b50b8a3fb45ff816b0aa61b6ad7f440aab392767a9a95316a955602ba898d697a3af7e86a361f5e0a3140e60a0da8fed9a4b2d53989f6a7b980613a592cd01848e622ab68614932b81b5ce9c8192d85a7c0c1cbb6d70c05d6c870a786aa099fc68876cac64b71dab60791b3e602b92985f7cd83b5e8a125a5dc760b156048a125569073353aa12874db5f681462b7d4e43a8503143936d3740fa42333b4174e73a81dfca3a308e583575399c3320d0332e98dd2d2c490d8b2aab7c152a3a5d151c4674f31b007af71aeb56ac1a8787331429459f1073af3f0a0bf7750499f0360378cc0f0355a2f0
  | 5, 1 => 0xfdfe1328fd4cf349fbe60216f9fe3df3f84b9bccf4139e07f3e0c4fef23ed654f0e3b80de97dba26e2b61e50e1405b6ede1a0e0fd3b0f1b5d35782aacff69f54c7fbe8e7
  | 6, 0 => 0xfe78a72afb02aea3f0dd32ccee82f3c0ecb908c5e63fe7e1e3a77b58e35629e6de6796b5de1a0e0fd8ba77a3d58f6e51d3d117a3d35782aacdf7ec3ecbef1430cae22e8cc84a408cc4261685c3ad22c1c1a9de74b5871bcfb3ac1a97aa42a9eca828d88ca4e31380a3f04d9f9a34f06a92590b098e622ab68902944a7f95e64c702d51cb7010d409670c46a465cf387661acb0385affdcdf545ec2f551be7225519c681a4b7aca9c4a002b7b44c40fa44398a8574370c8e13f6479383e3911eb3e30e43e341396143303b3fb2e98dd2d2c72e1272adb6a2a293946c121c98ad11c311d64159df1fe14ecd21f11740e1f0cbdbcef0b80a3d4092d8ebb0062450f
  | 6, 1 => 0xffee85a9
  | 7, 0 => 0xebb17d13e4fac21bdf9b2bafd44a488b9113e5437e50c08678f12a1a7407ca1a6ecbae434638bc0310478680
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f000000000f0ff000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0000f0f00000f0ff0f0f0000000000f0c0f0c0f0c0f0ca0a0f0f0a0a0f0f
  | 0, 1 => 0xa0a0a0a0f0f0f0f00000000f0f0f0f000000f0f0f0f0ff0f00000f0f0000003000300030003f0c00000f0c0000f0f0f0f00000000f0f0f000f0f0f00
  | 0, 2 => 0xf0f00000000f0f00000f0c0000f0f0f0f0f0f0000a0a0f0f00000000f0f0f000f000f00f0f000000000000f0f00000f0f0f0f00f000f000f000f
  | 0, 3 => 0xa0b0a0b0a0b0a0ba0a0a0a0a0f0a0f0000f0f00000f00f0f0f0c0f0f0f0ca0a0a0a0a0a0f0ff0f00000f0f000ff0f0f0f0000000ff000f000f0f0f0f
  | 0, 4 => 0xa0a0a0f0a0a0a0f00000000f0f0f00f0c0f0c00000000a0a0f0f0a0a0a0a0000f0f0f0f0f0ff0f0f0c00000000000000f0000000ff0f00000f000000
  | 0, 5 => 0xf000ff0f0f0f0f000f00f0f0f0f0f0f0f0000000000f0f0000a0a00000f0f0000000000000000f0fa0a0a0a0f0f0a0af0f0f0f0f0c0f0c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20403
  | 4, 0, 0 => 0x30110d4086140408c10b4081284424804041c614440811034
  | 5, 0, 0 => 0x2411800d461445ce52511851149581184520c0443955485110524c140414908c044524c18551494d204451853c3395114440e50461033949206140530118f394920c10b5
  | 5, 0, 1 => 0x24c14f415214440e524c0460149185017544614f394970a18452451105d5104610e52521853d4930615b525a185114008c044464c185114c18510d524c05811492120445
  | 5, 0, 2 => 0x24c19f2d492011035301604394904611752461645d461448ce54461443962301184524c044856018510e52521842d55481184530610b394930119f524c185794918511d5
  | 5, 0, 3 => 0x1444033942185103524c1859d5148614453053d03949144423530614499491853c3525114441521853ce525330111491859035481946114808c044524c0463d5204610e5
  | 5, 0, 4 => 0x446144b14920128453061403949046123530616b394944118452450100d491855035486144a9491842c35306169395218510e524c1859149185117518500339683251845
  | 5, 0, 5 => 0x944614f5
  | 6, 0, 0 => 0xc1853ce500c04610e500918512350094461445b49306144624c1851216251306144600980614452461440ce624c1853ce63061443ac624c065184600930610b524c04610e6a0930118460094851105
  | 6, 0, 1 => 0x9185003554c18510e6009144403525118510e624c1444036b8948614462533061446202306144624c18512a6b8c18510e624818510360061440ce5009481184531818510e63061440ce624c4811846
  | 6, 0, 2 => 0x920c044524c14440e624230614462534861446b89185103625218510e624c04610b60090461035015486144524c04610362461440d760093061405549305110601118510e544c18510e65494861446
  | 6, 0, 3 => 0xb89806144624c485110600c14440e524c18512f60023061445549185103624c6061446248486144600930614f501218510e531218510e6549301184620c18510e6009185117524c185117625c3011846
  | 6, 0, 4 => 0x24c04a1846
  | 7, 0, 0 => 0xb893061446009185103524c185103600930118450093051105009486144524c4861446248306144600c18510e524c18510e65493061446
  | 8, 0, 0 => 0x93061445
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 22
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe2849ff8c064bea975a4e28cd9f8ac01d401fffc5090039f5edff8cfbf8ff
  | 0, 1 => 0x19b3f7fe00076ffc075edffff15ff0018284801cc076c03fff12007f15fffa
  | 0, 2 => 0x1d40001fc57fc03fffff800cfa2000fe2b6df5fc509003f8affff9cfe6d05
  | 0, 3 => 0x19bbf9583367e6b4075007d7fffffff19b3f1fffc57fc17fff1202e301dbff
  | 0, 4 => 0x19f7f15a00076feb9f500000cfbf8ac01d7b7fffff890000750002ff15b600
  | 0, 5 => 0x920bfffedbebffffffd0001db001823f600000003fc66cfdd67fffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf903801fad8603c2b70a0607cd9f8ac06fc01ffff8703c3ff0e0787ffff8ff
  | 0, 1 => 0xf9b3ff5e0000fc3c00f1f87fc81ff00003c7e1ff2070003fffe0787fe1fff0
  | 0, 2 => 0x6fc01e1f2070003ffffff87fffc0f0ffc381e1f2070003e40ff87949e7f0f
  | 0, 3 => 0xf9bfff5ff367febc1bf00787fe1fff0f9b3f15ff207fc3ffffe07feb61bfff
  | 0, 4 => 0xf9bff15e0000fc03ff0e0787ffff8fc06fc7fffff8703c000f0007fc81c000
  | 0, 5 => 0x7e1fffff03c3ffffff800003f00f903fe000000003fe6cffd67fffc0f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 48 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 48 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 48 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 48 then wireAt i else 0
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
  | 4 => 14
  | 5 => 184
  | 6 => 217
  | 7 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd159f80db75e4501b2e1cd03b2cca8b893e2072a85b009c15b6e92c656fdba1143f4b30d43936d373c9434c324e2b97e1021863b040f528b
  | 5, 0 => 0x5a29449c599465ad58a8b962560efc5a53617b6d50c12a9d4ede100a4d0f90e1485b92eb4472092443f9ee2d407d5d443ec685b43ead06563e30e43e3d8a7e9e39665497380934c236cc990835ef636234ddc79f3474dbea3303b3fb32dba08631ebfe9b2ed5a54f2c542e752b14e2872ac759e129de22a227882bf82785fcb327175ea5266cba3826135beb2539e30e24e7f49e23568e4321c98ad1213b850b2004ce7c1c28b58c1a8c31bf19f1073c16e7a7f5164e919915f0b3511562e25b13b731681295909f0fe829740f0260ba0d1f02c50cfecb160983503608c5cb1b080328460658de2f064a7b960645ab6b053ff4f804148dab029cb2f60023559f
  | 5, 1 => 0xb860476bb6251a9db4a6cef1b3b99276b200f096b1591820b0e84acdb0153d82af9015a7ad34ee19ac317ad3aaa3efc2a80cf89fa6812e0da468d19ca3db0f5aa34730d3a243b188a046aacd9e95f3639cc8eb909a8447c59a34f06a9985a21b944a507e93d367fe91715b769113e5438ecf41788e28cfe58d16bbcd8b91f6338b5e13e08ade30108949f49d839c044c81a203fb7fb0ffcd7ea3bda27e50c0867b4628ff7a7f939b79c4e25a78142ae77739fa1872d5c74e702d51cb6fb176fd6ecbae436eca8d4e6e76d6a36dc4c34d6c34ad646be098e56abe8f4068a4bde065d93e4a611e0d8060d437a76083e08f6013d9b75cdbcc015c0768915b6e92c6
  | 5, 2 => 0xfc923919fc00b51ef51a150cf4d6245ef4d2d17af48f7b68f37f994ff34fedfbf051ad01eff3f632ef14c281ee0d0936ecb908c5e71172a2e6e23c3ce5b9d051e4fac21be2457025e1b19156de6796b5de0521c3dca45b1cdb830d30db0f7688d97fc8e3d5e64593d44a488bd3c0077ed2d3d01bd28a9a7ad22c7f13d15f332dce08550ccd39a243cb437462cb41fd06c9e58483c9dc1625c7790d20c5aa2ce0c58f67d3c38d40bac1da20eac0de2a63c0ca3ed1c06d5d10bfdd2740bf695a56bf1c6805bd54c5e6bcda9d9dbc5f6803bbbceac3baea3e38b94721c9b92c060f
  | 6, 0 => 0x42ab3da941a37f503ecca5da3e7591563e70bac73dffed743d45a29b3cfbeaba3c5aedf63983e33f396d0f6e394fb1eb385ec8e53483af6e31fac41931a80ded305ed37a2f4793972da41d8f2cc19fda2c4877812bb26c992bad960a2b7939922b11d46e2a827dde27a96b342788084a253f1e2e214ab4031f67255c1f65d2121eda70191e885fc91c69f4651c2d5a561c2883c71bc5544f1afd6b9b19fb94d119c45e5418b614d5170178b315ba0beb15862d3b134e83c40fb6f6d10f0260ba0e6d31dd0ca2ad550c174b5c0bbb60490a625f7c093102920913e4c406b7b4f006b4a15706a72c5f0657c98504942e540387678202c3087e02ba013b01ce54f0
  | 6, 1 => 0x912c7f738feb42498f97c61e8f8041d08be91fc3895ee1208715e09a864fd87f81a71e0f8114018c7f60166a7ebb14a77cbd1d13797807e97753fbaf7493c4e07361c2ea734caeea730a829272c14cf17263318a71f4eae16ecfc86e6e6252366dc3019c6daaec266d61b6856d380ad06acdbb5f696d0a13684203936210d3615fa23d215fa00ccd5f5742815f4ab62b5f4421ba5edd3ff35d38c3005d0e41fb5cf4d2525bf39d3a5a40766158f1d00358bc908356fd873c565bcd1455571661541ee3ac53660379518fca97511efd44501b7105501afa8a4ef1c3914ee98b7b4d0b67864c80fcfd495a244b48d48d6a4638bc0343e5a6ea437de34a42b589e9
  | 6, 2 => 0xdd36efa1dc502ae6dc013c14daf47542da90f8f0d9ec5d2dd6dc53aed579ca03d50c53cbd4ab8e61d3ff46d9d3a2dc2dd2d9e1aad0c36bd4d0b1d339ce1d5439cd00c95acc7c29d1cb4886e5cafe0c58c64a0e62c59e75ecc4c95073c45bda3bc38d40bac354cf67c18c7e91c0ea77f6c0b515ecbf67a6ecbb78fa15b71e5a6cb62466a4b59994d2b5238496b3e83135b32afe92b31a5cbfb2cc4316b0f964e4b0895a51af39fffdaea3e454ad6cacaaaca4822fac88a463ac2d6267a576a76fa3ff4a9ca3954a7ca2c94220a27a8502a01711039fad33469e0e11569d1f6fec9cf27d5b961dd61194c62ddf949eeb8493cd76c592e607d5925c6e2e9257979f
  | 6, 3 => 0xff8168a2ff7f26a1ff39a215ff3497e8fd1d9b12fc923919fba20aa8fab971d8f8f83b8cf6194ea3f33df63bf196d2c7ef6113a7ecbc01e4eac8395de9732949e9716f70e7d2a1e4e6a25b7be66165f1e59d0667e3671ea8e17805f1df9b2bafddc13115
  | 7, 0 => 0xff8168a2ff13f26af051ad01dd329d31cf7e460ebc640ccdbc5f363ebb341e12b5f0be62a967b5099d544d899cc8eb909374a8b289a9dbc07d6da2187a230fa4771306256cb2dc48638b81de5bafac8c43cbfcf33d5622630f0260ba0d6ebd47
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x881c40600c803880c000005080000180a20200488824040085028808018a641010034085203002099240400d002880c018a071010034441202002081c4040105320808019007101002440e20200090824040041214808000000001000000e100000001c204000000000c00140710100104c82020048082404000000000401900310000320c4203006499040000003204000024641004134085302
  | 1 => 0x190204000021440800000308000324c8203006480c404000031040c00246410100214c8202000881440600c9038808019007100000180a203004281c4040108314808001407101803140a2020000000000001232080c000c07101002440e203000000c206010831480c01a00510100320062030068082404000603880c008205101000000a102006499040400c80188080192051010034085202
  | 2 => 0x6488100000c51030000192206000031440800000508180000c8103000000c204000003840c0000208810000085103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 39 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x418280080c0020000080
  | 5, 0 => 0x346449810301172c403062a08a13244480d1e383081a3058a1220383
  | 5, 1 => 0x4747020408828389c40d14385a63095223444c3024280e9f3c74e1b
  | 5, 2 => 0x1c7d42f16b969158813085609210120952404452a30ca46a02018102
  | 5, 3 => 0x64314b404b598c6480725043468222088111a3d21d0ca58ad5689825
  | 5, 4 => 0x3a1898d1825688403c723640830244e89a272e08115e19b906c280b5
  | 5, 5 => 0x16f51bc384dc821ad080f0409ba012c910b768c12c
  | 6, 0 => 0x871030b171a12b49117c2871618d8511fc35f0a0bf17005025efcebe
  | 6, 1 => 0x3a29fc3863558b5f15faf90f97c51a2c32f8afdfab171050b88be3ab
  | 6, 2 => 0x48fc30c862e4a48e35faf830d7be1a9218d8a2e0863afd20d17206c1
  | 6, 3 => 0x8a2a1438a19202823228a7f19fbe1b157a486bc13f5ebd20b0c917c1
  | 6, 4 => 0x7d0430b48fdfaf0d1053f89023241a2c34148fe4c20d260af8d09224
  | 6, 5 => 0x171412f0d0861d49045c189262af8c305c449117c15f0a0a480ae10d
  | 6, 6 => 0x43871014216ae2bf5e2e4c27eac5c47cfc12b48bd22b
  | 7, 0 => 0x5e3468d1a3468a142850d1a3468a5ebc50a1a2868d
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 1 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 2 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z5_80 : ∀ i, 80 ≤ i → i < 81 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 80 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 81 → Z 5 i = true := (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80)))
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 65 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 65 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 11 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 11 0 = true)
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

namespace S_61
def pairsG : List (Nat × Nat) := [(8, 0), (9, 1), (12, 4), (20, 4), (13, 5), (21, 5), (8, 40), (9, 41), (12, 44), (13, 29), (13, 45), (20, 16), (24, 16), (48, 16), (21, 17), (25, 17), (49, 17), (21, 29), (25, 29), (25, 57), (28, 29), (48, 32), (49, 33), (52, 36), (53, 37), (56, 40), (60, 44), (49, 57), (53, 61), (56, 57), (60, 61)]
def r1sG : List Nat := [8, 9, 12, 20, 13, 21, 8, 9, 12, 13, 13, 20, 24, 48, 21, 25, 49, 21, 25, 25, 28, 48, 49, 52, 53, 56, 60, 49, 53, 56, 60]
def r2sG : List Nat := [0, 1, 4, 4, 5, 5, 40, 41, 44, 29, 45, 16, 16, 16, 17, 17, 17, 29, 29, 57, 29, 32, 33, 36, 37, 40, 44, 57, 61, 57, 61]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [58502638731264]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 3 => 3
  | 4 => 47
  | 5 => 186
  | 6 => 131
  | 7 => 16
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xfff3b6ced3298f438ac0b628
  | 4, 0 => 0xf7b10b53f66079e5f0239500dd694670dc804e87dbab65d2d61f8c7cd39648e9d327dfd3c705da81c53a72cac07ba6a4c0602cf6bd8c2af0bbd8068fbb1cccffb68d1e1eaab53604a75fd7618863d5cd85fedd9e81a09efe6f20ac466599a4d1652b3bbb6222f2825d333f6658b4371f527f028c4ce1eace491c613448907a0647138648449def943f460dbc3a6d73702a17b9d22885b3b8252435f82379882c1ca1ce671802398616fd178d105261230ea9cad20d0e8f0707736e44
  | 5, 0 => 0x62baaa5c60c210d260293c9f5e6348435df4df2d5c992ef859c738c857395e09525d6eb252210c64510f8aa44ef7eba94e8982934d6b76254b48a5fe4a69dd1949720cb545e1b6b245a9e69545267d22448d24da4394011043039db1415a1d7841392adb3fab61433f00cc063ea21b4e3e7e2b913bdd49643a9e9c54399e787d375cbffc36d714fc34bee6273440799831eec0de31ed082a31698784300a6cc22856860a2612b94023bbdd151dfb0b3b1b2549c318ba632d16fc0e5b1590659611d11360115e582410cbdcf80e47204e0b4ed20c0b48de8b0ae0e61d0a105bd407736e4403f026fd03a573ae0160805e01604986015338f000e87d7700dee5c3
  | 5, 1 => 0xb524fb9fb42169f5b2b0c195b28f63dbae95cdc0ae2c27c8adeb1307ad83384fad526f68acf3beb0a9df8752a8c2390fa2249b76a20be9a9a1d6247aa1c5eabea16961e6a12a3c9fa10ab12ea106c7b09f35ba289e30f3b59df1d37f9b3ed9d89a94785a99fbd4bb9976ca2c973bb41997183f2a962babb19592fca294bfa62a931375b2915051528ece00c98c88cb6a8a0b6d9287e83f2b84546dd481d7e4e381697bcd81690b7d812d793f7df9b6a57a2d45237906e0f77833f88f77e9ba2677ac95e074c9f84571c21ca56edb89db6ebd429e6ce30a5369e5654466ad73996689feaa6619035765b515f565b0464a659d345964ceba1864662551635817a3
  | 5, 2 => 0xfe1d05b6fd49ac74fceafbbcfbc39313fb5529fdfb19ee34f99701bdf80811aaf78a4b70f75ea2e8f52e8b6df40af799f36f6734f35b23eef2fc7336f2e4ae48efa354f4ef34ebdeec2ca2a5eac66b09e8a8f0cee89594d6e7fb4921e2ba68d6e1d7f0c0dfc1a299df8e139bdeba6848dc88b2afd7b95473d67029e7d611792fd5667d1ed5323613d4063ec3d3ac8ce1d3195e28d2ec615dd29a2a29d281026bd1bc72e2d0d20906ce8611cac94fbddfc90ba4ebc60e017fc5cb63dac55cfac4c3198f3ac2cce36ec26e32b6c06976eac04a595dbfc2c37bbceb66ccbc6c2163bc0d70abba09a4d0
  | 6, 0 => 0x82d51104827b89de8268ca7381357f0280b476ad7d0dd7437c198fe07bdf91897b80e0d177e3282076c5ee2772c4da7d6cb46a0c6b3e973e69cb52bc68d651f76711cf2a64c593d5648c8d735cf61180595dcf5f58b41099559928b0546d31604e2ffb6d4c65983e4c06e78648cb8ba947000220466987324637ada74607d76a44417414441354f343e2c35c43bf601d43bc545e42e5c3df428713273c194ee43848117737d9ef1634d6177a343d686b31953ae531368a2d2fa0b86e2f9ed8a72efcc05d2c9b71eb27a6b25f274801a723807a4f2229de4b21912f3c20355bd41f9cacc51d1d25d5183b55c517a2a6b60b8b0e6405cb228a04c36f20018aaa50
  | 6, 1 => 0xfb7e49c5fb534a36fb439ac1f9a88935f71871dff6b9c127f66afed4f4a6a8c5f022b37aebdda1e5ea3d2c9be9f311c7e86cf866e822043fe7fe8f50e7ad1545e7146636e6a2df1be4f948cde23bf65ce236a178e0a604e7e0048941dff5a6efdb02d8fad8b6a7a5d5525621d2cb44decee006cbcd133ccacb63cd9bc9f928a4c7a5af52c6cbd1a8c3198f3abf2a67beb6aeae2bb5b50a3eb5810d73b01c6963af7648c1ad526f68abd57362ab5134f3a91586b6a52ef9e6a18e9830a05639b79ff788ff9fbd8aa89f9a15b99ed5c8239de712ce9ad58d1b99fbd4bb97a00faa9360afdc92406d9e8ece00c98e12c7398cd8e3ec8b84ec7a8b7f2d76857113ac
  | 6, 2 => 0xff343c92fbf13dc3fbdcfa7d
  | 7, 0 => 0xe8865fd0e3c1d732c7ac3e4db9bca21d8cff9f0a788d0285782e51cd6921a5eb6888f6dc390efd9130ead9672f8f29321e3ea0381c4a1dc11944d73e145017b2
  | 8, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc022222222222222220000cccc0c0ccccf3333333003300338800880088008803333333300000000cccc0000c0c00002200330023003300
  | 0, 1 => 0xc0c0c0c0c0c0c0c00333300003333004444444444444446222000022220000cccc0000cccc0002233223320302030cccccccccccc0000033003300330033
  | 0, 2 => 0x8888880088808802222222222222020888888888c8c8c8e222333323233333cc00cc00cc0000033330000333000008888888880808080000000000003333
  | 0, 3 => 0x4400440044004401111111110101010444400004040000330000333300003388888888888800033333333303030308888880088888802222000020200000
  | 0, 4 => 0xc0c000330000003000000088888888888088811110000111100008888cccc8888cccf333333333000000cccccc00ccc0cc02233223322332233
  | 0, 5 => 0x888888888888ccce2003300220033000000cccc0000cccc0000000333333334444444444440003030333330303333cccccc0000000001111110011111100
  | 0, 6 => 0xccccccccccccc0c1111111111001100cc00cc00c000c003333330033333300cc000000cc00000220000002200000088cc888888cc888b030303330303033
  | 0, 7 => 0x888888cc888888cc000000000330033cccc8888c0c08083333000033330303000000000c0c0c0c0000000333333008888888888008802233003322330033
  | 0, 8 => 0xcccc8888cccc888b333000032320000cc88cc88cc88cc880003333000030304400000044000003333330030303000cc00cccccc00cccc000330000003300
  | 0, 9 => 0xc0c0c4c4c0c0c4c73332222323222228888888888cc88cf0303030303033338800cccc8800cccf130313031303130888800888888008a233000022330000
  | 0, 10 => 0xcc000000cc0000000003300000033ccccccccc8c8c8cb333333333003300cccccccc000000cf333333333303330ccccccccc0c0ccce200222222002222
  | 0, 11 => 0xcccccccc8888888b300330022002200cccccccccccccc0303033303030333000cccccc00ccccce2333333223333338888cc888888cc8b333003333330033
  | 0, 12 => 0xcc888888cc88888b333333333332222cccccccccc88cc8b3333333000033330000444400004444000000011111111cccc000088880003333332233333322
  | 0, 13 => 0xcc880000cc880000011001100110011cccc0000cc000003300220033002200
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x20014c201066080803
  | 4, 0, 0 => 0x1204383404043964042c38a404043954041ca05404048884021c986404483914021c3104043c30e4120438d404046084042c5084121c305404041884041c3054
  | 4, 0, 1 => 0x40439f4041c1854040439e40804308412043984041c6854040439d4047078641204391412043084120439b43410583404043994120438c40404c08404043974
  | 4, 0, 2 => 0x4853064041cc05404043a0404043a54040468840804386404043a44041c88540418405404043a3404043944041c6054440438640484083404050084
  | 5, 0, 0 => 0x4d198f64a0858f62214002021c6a02161d8065522c38f18a085871ebd41071eb96a871e356ac500083860a8085871ead410b0ea91a82160438d5522c38f06a085871ea1410b0e193a8934043865
  | 5, 0, 1 => 0x4f038676a24d070cb54d02161cf282161c6bb5042c08706a2c38f0ce94d0416184282163dc885042c38f70adc1010e19410b0e3db2a9163c308504043b50caa45871e654107548d6a82021c3085
  | 5, 0, 2 => 0x4043a60ca6810b4021410b0e3d8a9a042c39f50e3c62d58a0a10b0e1941411e1a028004043834041c79b5aa085871efd41071e656a8b0e3ccac5042c7837ca085810e31438f06b562827a2c3865
  | 5, 0, 3 => 0x42c39576a083aa1ab54d02161d2280040439140008086108080c50e19410b1e7c428f0c216ac5340838688a085871f0d4d02161d1a8216043915042c08610a0858754354002021c6222342c3865
  | 5, 0, 4 => 0x41c7b95aa0858f4821410b021cc29a041c3055042c38c76a0858f9221410b1f20428268cc78d5340858d10a0a3810e194d04161c3282163d1885521c7865aa0858706ed4d020e8d6a9a05183865
  | 5, 0, 5 => 0x40438676a083aa06b5410b1e804282161c7cd5122c0870ca085875431410b0f303282161c8bb5042c30876a085871f2d4002021cc202161d5035340858740a087a310b54d02021c6a82161e51f5
  | 5, 0, 6 => 0x41c79f5aa09a331e3145871e7d629a042c60853409a330ca085871f214d02781c32820ea862d5042d50610a085871e8d4009021c320268cc7835340858310a080870cb54134021c32820e3e5ad5
  | 5, 0, 7 => 0x41c7d05aa6810b22214d02021c629a161c986504d198f32a681071ab5412a0c216a9a161c3105041c7a35aa2c38f46b1410b0f3c329a04043835043d0085aa24d0b0e35414e021c328b1e8042c5
  | 5, 0, 8 => 0xa40858722a6810b0e5541070cb5da8242043865340808722a681010c21410b0e3d02821e3442d5163c68858a681120e19438f46b562d1042c3865122c38676a0838f48b545871e916282021d9865
  | 5, 0, 9 => 0x42c38fb2a6810706b5449a161c6282b03c3575041c7a05aa2c38f40b141010e182ab452cc786504cc786acb4810b6a1968820e196ad504043865126858706b5010f06b5698b0e3c32a9161c78d5
  | 5, 0, 10 => 0xea832d58a0858f70214202163c1a821e0c42d5163c18858a0838fb2b5449a161c8a89342c3085126858736a08587b8194d020e316a9a0404398504d0786b6a085871f694587541962d204043865
  | 5, 0, 11 => 0x107b8196a821e3042d5163c60858a6810722b54d020c216ab4663c32c5042c79b10a085870c15410b0e3d7282163cc885
  | 6, 0, 0 => 0x4d05871e65af820e3c32d6000838f06b5400b0e3c1ac50024d0b0e19410b0e3c62d604d05871e318d02161c32d63409a0b0e198d02161c33b6042c38f06b58134161c7836042c3b31e35810b0f787866051c58f0c21ae82161c7866
  | 6, 0, 1 => 0x878610b54d02161d9866002c78610b1410b0e3c310605805871e1981450e3c32d6171438f0cb1810b0ecc783612085871e35aa0216cc7866042c78610b58134163c3086000838f18b5400b0e3c62c500681070cb5410b0e3c3576
  | 6, 0, 2 => 0x42c38f1a21810bc21c7866042c38f0d01aa9a042c3866042c38f4619810b663c308668a45871e19810b0e3c3566042c7a00c2181470e3c32d68e2c38f0cb1810b0e4c7866042c38f0cf9810b0e3d0086a8085871e35810b0ecc78c6
  | 6, 0, 3 => 0x85810e19410b0e3d006612085871e6d8158163c3086a8085871e31810b0e3c3636161c7865ab181340e3c32d6682c38f0cb181071e196c06a8085871e0d8482161c78c6041c7a30cb5810b0e3c3626a46810b0e198482161c7836
  | 6, 0, 4 => 0x161d98f0cb181340ecc786634085870c21b2020e3c32d6042c38f46b5801a042c38d500085871e8d410b0e3c1886a80858f0c21800004043864000858f40214002161c79f5042c38f0d6d80071e196ac5c8085871e198482163c3086
  | 6, 0, 5 => 0x80858f0c21aa02161c7b9600085871e814054042c7835042c3b31ec98002161c33b505605871e199b9a042c3866000858f1a2140020e3d1ad5cc085871e19b282161c786600085871e914d02161da866042c38f18218107663c32d6
  | 6, 0, 6 => 0x4d05871e358d0217143866be0858f0c21810bd21c786600083aa0cb55102161c7866000858f0621410b0fa07866a80838f0cb5813416cc7866006810b0e31410b0ea832d60008587541944820e3c32d6006810b0e0d410bce1c7866
  | 6, 0, 7 => 0x161c78610b1810b1e184576042e28f0c21801a04043865000838f1ab5400b0e3c6ac5042f5871e19810b0e3c36a6340a38b0e19810b821c786634085810e198002163c6085006810b0e45400268cc7865006810b0c21410b0e3c6ad6
  | 6, 0, 8 => 0x1410e3c32d608085871e1981071e1842d6
  | 7, 0, 0 => 0x42c38f0c218002161c78d5a8085871e198482161c7866042c3b31e1980020e3c32d5002c38f0cb1410b0e3c32d604d05871e198147161c7866000858f0c21410b8a1c786600085871e31401a042c3865be085871e198002161c7835
  | 8, 0, 0 => 0x2161c7865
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
  | 0, 0 => 0xcc392fae653f1ac80064bebffe3682800190d25ff848003ff9b414000c97d7
  | 0, 1 => 0xab249e78678dbfff3581ca6994fc020fffff050678db8e3ffffc1419e36828
  | 0, 2 => 0x329f8d64653f18c0ca7eb79994fd7f7cc392001ffffe0a0ca1a318000007d7
  | 0, 3 => 0xcc20228b9ac0a4333581404661c9000329f8041ffcdbcf0ca7e35919434020
  | 0, 4 => 0x19200198400000ca7e35966b03808329f8feffff6c003fffffff99efeeba
  | 0, 5 => 0x329f8fee00321f5c00003eb801edfffcd60701156493fffff0900066b0394d
  | 0, 6 => 0xfffffe799ac0c517308038a7fffffffcc39200000320000cf7f75d55924f3c
  | 0, 7 => 0x329f8d64000920a3ff9b71c7ffff8eb00192186007b7ffcca6c34919efe828
  | 0, 8 => 0xfffffd75ffffa0a3fafebfb80000714cc202001ffcdbcf330e4beb800007d7
  | 0, 9 => 0xab249efbffffbae8ca7e75d55924fff00190fafde497df4ca7e01019efe828
  | 0, 10 => 0x33c6d05000000003ffff7df7ffdb7d7ffc24001ffffffffff9b7ff800c8692
  | 0, 11 => 0xffdfcd6598321a4bfffffffd5924fff33c6dffe67bfbffcca7e3fbfffff828
  | 0, 12 => 0xfebfad65fffffaebffffbfbffe127d70000028a00406537ff7f0107fffffff
  | 0, 13 => 0xfebfa0400280a023ffed800661c9692
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc3c0f81e57f1ac83f0feffffe9fdfff03c0d01ffa01703c0f01007e1e07c0
  | 0, 1 => 0xab2c0e781807f7003501ca6f81fc200f03ff401e7f81af3fffffe001e1f83f
  | 0, 2 => 0xf03c0d01e57f1ac3cafff59fffffffffc3c0f81e0780803caf03580000003f
  | 0, 3 => 0xc0002801a800530000000079fe023ff2bf8d01fff81ff3c0fe340781e0200
  | 0, 4 => 0x3f001e0780803caf035800003800ffff8ffffff81f03f0f03e079fffebf
  | 0, 5 => 0xf2bf8d7ff8781f003f002ff8017fa3f0d4072815fd81ffff0402e006003940
  | 0, 6 => 0xfffffff81a800503f0f03e07e1fffc0f03c0401e0780803cafff5955f6073f
  | 0, 7 => 0xf3ff8d7e0007e0ffcaf0358781ffa030003f006005fe803caf034079fffa3f
  | 0, 8 => 0xf2bffd65e07f0803fafe3f907e005fc00000001f8781f03fff03ff860005c0
  | 0, 9 => 0xaf6c0efbe57f1acbcafff5fd596073ffffc0fff5e581df3cafe119781ffa00
  | 0, 10 => 0x3f000078000fffffe3ff7ffe07c0ffd00bfffff81ff3fff03fff95e06b2
  | 0, 11 => 0xffff8fe5f8781f03fffffe0579607fc0fc3fbfffffffffffafe3f979fffa3f
  | 0, 12 => 0xf2bf8d65ffffffcbfffe3f97fe805ff0d40029a0000e037c0fe1007f5ffff2
  | 0, 13 => 0xf03f84000280e037c0f0100781e0680
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 108 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 108 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 108 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 108 then wireAt i else 0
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
  | 4 => 53
  | 5 => 207
  | 6 => 229
  | 7 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf624418feffdc429ec346d84e374c5f7e211a606d66dc292d1e625cac812d6b1c2d02141c0d3316bc0aa94fbc03c2be5be30a656bd33e2acbbef7cbfad8ff2b6a98f9e60a3a16a309e09006f9d9a9759943405f09425633492406d9e8cf2fe148aee5e2a83211191812d793f80ffd5a47f509f72731329b072763216715b323870ecc922678f338566e63c7c6056e0955fe8777f5e408ff35452076d54175869507195244d3c3e5047192670434db5ca3e822db4393702bb345c9dba23c3c6ed1a6b583912bf754a0967069607de550302120d77
  | 5, 0 => 0x45816c3d42f70c7242e490e54298a26341fb7eb641d7980d4118eb3540fdbce5408f73e33f360f1a3d29c3b93d06ba2c3ccd1dbf3c9d8fd83b304fb63a63ed503a053c9839bfc705395f422e394e416138e83da235b5602531953ae5319450c03141c73030ead967306431562d75a4bc2b51cb632a2f97ce2714e2b12594ed48255aeae324cec29b247011e323121716228ca40f21d164591f3603811e3ea0381e3db6131dc542e71c4a1dc117fb30b6147a7c801456cd29145017b213b69feb12e8b419117827ee1123e3911067a5ad0db01a610ccd5cc40ca0732a0c1223340b3729620aea80a90aaaa0a209844875095a4f9508fa2b9300bc181c00b386b0
  | 5, 1 => 0xa5a60e5aa5475da2a5385793a2cf5e64a23c11a6a1dd60eea1ce60f2a12e98c49d19367c9cc9256d98fdb2349833e73695ccfaf9957eb20395646c7b9520014b943405f091581409908fbf908ee576f98e12c73989c6920d84c8a9568485e9ff82d278d48273c81c7eeb74987d5789437a07744c79f9b34f78e3f04e788d028578853f96782e51cd771a58de763e1da775182e5b7517cdda74b91d227048c8576d2bd05868cda80b67f26dc26772f6936621603a653667d864b223c3607772b5601049855e03e53c5befd5ed5a99e8885552437f5552196354f392c7543e0cd84f08a767490df49b4855afce483a567947f6ff16464edd0445f92ce245f80ba5
  | 5, 2 => 0xeb3912aaea6090b8e9f227a2e84a4016e6c6a7e3e3e339b9e3c1d732e2bde742e28d6eb0e236a178e183e3a7e09cb756e00b3eb8e0048941dfdd0702df852577df500528de5bb790de21088cdd2c997ddcc22a69d86beb13d745ee73d22251b3d1e625cad1bce88ad168bb2bd11d366bd10a0a73d02dd79ccfe13581cee006cbcd5765edcd37041acc1476cdcb0c8896c9ca4074c8acf433c88bddd7c5f2acfbc56e2e5ec27ac930c240d00fc1e21f57c1b0d08ec11e0010bf2a67bebe664dddbcba5779bc5ba6c1bbfaae96b9683d9eb8964874b7a8a290b692f574b673a5c7af9496e0af79b518af35e628adcd7710ab7def33ab225252a963bccca91586b6
  | 5, 3 => 0xffaad520fe8fad57fc7fe239fb9c2187fb64e25bfb340f5afaf67945fa52c4a5f97b3602f4b64413f487ba56f288354af198e3a8efae5d51ec24d236
  | 6, 0 => 0x5f3e9b105a3787bf59e07bb956955d3e54a275ab524699ac4ecd458b4e47719d4c9261e14b29f2c94a751f1f499f19ae494068f645ab9a4844460e5c44099ede438ca30642a3d95b41fba8d24149bbcb3b801f0539c39dbf399ca66b393df5b337bbfe18358d480d3537f89934ff152133054d3b327c7d042f4207b62e2278742de2902e2d3836de2c3cc1332baa31592962e93a270d52a323b7f5d71fd043d51e3db6131a81b71a195f743018e97c3c1886e88917df674a16d8fd2115e1bb4f15d43e8b145db8a3121598db12045036117827ee0ef334200ce92d6f0afefb050af9e00c074fa9fd05304ddc03b5e5e901fcf0900182928b0060053e0047043e
  | 6, 1 => 0x9c3dfc3399574d219852f4fe9816f00697d046989744333994b450c592bc0a07928b0726924f73ad9132a11390b5a53b8ee576f98e72be008e58c91a8c7e9ded8ac5c83f8a4c3b8089e25af285a6bbcf856ec4e78228175681340b7880cc6721802e4f707f346c797ebff4367e8c62627e8667e47e096c0c7c91e56d7bc684d17bb833497aa3c0637a1ea62279bff56a79b80d74794d838576ade4857497df5e747577fd741ae38671d7fc4b70d0580670235e056f7bde276ed843656e66862c6d8216416b8d93ca6b5f37666a82152d6a00ee9669393e0e6921a5eb67f91058674d25b66685bbcb658d55a1653667d86455fb3363938dbb61c1332d5f542ded
  | 6, 2 => 0xde3cdcf9dc3232c3daa42842da226944d8d4ca31d857ce59d7f91da1d614e71ed5faf238d5b63666d55fbb98d3d4dffdd3d41627d24d0f9ed210ff83d1191397d0588d27d01a9b85ccb48c12cc003137cb54b5a7c9e58da1c9ca4074c99fd69fc96b8fbcc85e8718c7d0788ec72d62cfc57e2f84c1ca31ebc164af82c0e48d2fc0ca2c5ebe12207eba5ee3dab9c634cbb79a6cebb750cc4db70e598cb67a6c83b6446d66b61bbbcbb4e69fc1b2b79cd3b0b46aecaeea3562ae1a988cad8e852dac092051aaf972f6a9f02eb6a963bccca9550c6ba8c1066ea7cef30aa7305970a6e0c42ea6821376a5e25b97a4d17b18a3491945a323d1d69f9677639f6683e5
  | 6, 3 => 0xfffcab18fdf10938fd612177fc46faf1fa52787af908b37af68c5e80f62dadc8f3ab496ff3682546f34c98b7f258726bf2500e80f21735f1f1fa7d4df18ea2a4f0f73589f09884d1ed448ad2eb0c2bfdeaf3f0ade8976192e8865fd0e828ad6be72101e6e708ad03e702f0b4e6a9fc4be68852d7e6804f56e66f4d47e5537acfe2065f60dff51e1cdf4e441edea8d90cde767e47
  | 7, 0 => 0xe335c3d3e054aec2dda09adcd3b21256cc9e836fc57e2f84c50133acc2be4c71c2a4578bb673a5c7b479dde1a323d1d6938a298166c80b75653667d8433ec29136487f0126460bbe1acbddc7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x26080000500088080000182202000440620200014071010000000000000001002000000806202a888005181000c9320808008019040400400c92020019060101000c8018808006418840400410c82020019040101001001308000064080404004244c20000098409000004c100800002601440000320022020009860100000123208080026100400001300e200000980110000012130800006401440400420c1201
  | 1 => 0x1800910188080040814404000000a1020010207101000003244080001014404000080e202002106290100085008808004000c40400000c51010010a4210100000018404002000c404000180e2020019205101000900088080000014200000000e100000000508080000320408004001c40400000c4102000000000100011028808000001c202001000e20200000600800000000000400628804040020406202
  | 2 => 0x85102000002088100000304408000018a204000004010200000408810000000840800001082040000006102000004008100000100400006480c404002140a2020010a07101000c9200808000001c2040032440202002106090100000018400006810a404000180a202001920110100000008400004280c404004008520200100051010004002880800429004040021440202
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x1c1880f1c0068c102c50900005090e140080e1828000101820608080
  | 4, 1 => 0x150014a9700580002a4c90028007821a4c911
  | 5, 0 => 0x58ad2a746ad52950013a64a7121b4688ca14070f9e3a7001b3464018
  | 5, 1 => 0x569dbac4e9ce33009d0ac44d9aab4ad19aa44c95ac62c0d184cbd72d
  | 5, 2 => 0x486e09964e5c2a8071abf669df1d4ec53b27af1db464e9c9d707cea7
  | 5, 3 => 0x8490fb4569512239193a23f223b03eb63224514fc486a5c2b3aca11b
  | 5, 4 => 0x32c98237934ecc96aa4303a65a1a56952a93b2912786914c65725122
  | 5, 5 => 0x4d496a33eb1c3fa2f0fad38c9e143c64eb2371919954b283f9e0273c
  | 5, 6 => 0x9d31a3f48cad5d34fa73e74032
  | 6, 0 => 0x4494d22448915334b6b5978893d8ae6ab1a44b5155748939aa88a6d3
  | 6, 1 => 0xa874d2c3468d22a758d3c9b65146ad613d63551e4d749d1568d50d3c
  | 6, 2 => 0xb0ade4d3a6aa196562c1aaf4d9274669d5a4489e2c4552c274466b1a
  | 6, 3 => 0xa75aa5c4568e9a79616d445519543b5d153355115b5af0d34474cd53
  | 6, 4 => 0x4e9de5c448abab4496dd99b5115ba9511226488e9a7936d564f58d32
  | 6, 5 => 0xab4cd2758f26bc5736c3aa6893cd3560d224561e1a9a896279b1ae22
  | 6, 6 => 0x74f26bcb134ca74552aab4a89156455113c56892dca88ab1a794d122
  | 6, 7 => 0x1a448919a
  | 7, 0 => 0x9d3a2449cd274e8939a449d3a7349d3a7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 1 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 7 s ws hint
  | 3 => checkCutEntry dom_56 roots_56 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_56 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 3 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 47 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 15 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 47 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_176 : ∀ i, 176 ≤ i → i < 186 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 176 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 186 → Z 5 i = true := (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split z5_48 (range_split z5_64 z5_80))) (range_split (range_split z5_96 (range_split z5_112 z5_128)) (range_split z5_144 (range_split z5_160 z5_176))))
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
private theorem z6_128 : ∀ i, 128 ≤ i → i < 131 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 128 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 131 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128))))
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

theorem low_62 : Lower dom_62 roots_62 goal_62 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x5050505050505050, 16, 20)] (by decide +kernel) (by decide +kernel) low_58

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (3, 1), (9, 1), (6, 4), (12, 4), (20, 4), (7, 5), (13, 5), (21, 5), (7, 23), (8, 40), (9, 41), (10, 42), (11, 43), (12, 44), (13, 29), (13, 45), (14, 46), (15, 31), (15, 47), (18, 16), (20, 16), (24, 16), (48, 16), (19, 17), (21, 17), (25, 17), (49, 17), (19, 23), (19, 51), (21, 23), (21, 29), (22, 23), (25, 29), (25, 57), (27, 31), (27, 59), (28, 29), (30, 31), (34, 32), (48, 32), (35, 33), (49, 33), (34, 42), (35, 43), (35, 51), (38, 36), (52, 36), (39, 37), (53, 37), (38, 46), (39, 47), (39, 55), (56, 40), (58, 42), (60, 44), (62, 46), (49, 51), (49, 57), (50, 51), (53, 55), (53, 61), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [2, 8, 3, 9, 6, 12, 20, 7, 13, 21, 7, 8, 9, 10, 11, 12, 13, 13, 14, 15, 15, 18, 20, 24, 48, 19, 21, 25, 49, 19, 19, 21, 21, 22, 25, 25, 27, 27, 28, 30, 34, 48, 35, 49, 34, 35, 35, 38, 52, 39, 53, 38, 39, 39, 56, 58, 60, 62, 49, 49, 50, 53, 53, 54, 56, 58, 60, 62]
def r2sG : List Nat := [0, 0, 1, 1, 4, 4, 4, 5, 5, 5, 23, 40, 41, 42, 43, 44, 29, 45, 46, 31, 47, 16, 16, 16, 16, 17, 17, 17, 17, 23, 51, 23, 29, 23, 29, 57, 31, 59, 29, 31, 32, 32, 33, 33, 42, 43, 51, 36, 36, 37, 37, 46, 47, 55, 40, 42, 44, 46, 51, 57, 51, 55, 61, 55, 57, 59, 61, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 2 => 1
  | 3 => 7
  | 4 => 80
  | 5 => 335
  | 6 => 1043
  | 7 => 770
  | 8 => 178
  | 9 => 19
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x1aa02013
  | 3, 0 => 0xfc6e9cb8f9ea2303ec8fb072e81e124947f664161100885b08d87228
  | 4, 0 => 0xd36813abd20ced22ce5e2d17cd4dc864c89d4822c40ae2adc3f617f1b9a7fecab4f77e88b2ff0b2db07a9178ad887708ad44ac14ac3ead1ca92697afa6fa9122a279e08b9e55d2869dc1318399c099608c68ac988c3da7af8a41c1318a3ca60b83033018824ab449806cc0d67e52afd67dbaddc37bbc40947840e812749efb867498cc737191276f7127e7126a30219d5e5f3ac45bd7b9505a61b07959aeba82565d064c5598d8fd4f96e4f04f36727c4e9617b549cb534148cc7a74479f4cb43e974cd637104155338b52eb324d55ff3020347d2d73a0c62b3f5a7c29c4e0bb268eda3a14ce083913b6b0cf0b4a53150908027802b5dd6201c8b25f006b72a3
  | 4, 1 => 0xfe15402afafecfabf67dc50bf6453683f2cf0500f04a8b4bee55aed8eaa6eecde98c08b2e7600225e3e97ac6e0a85750dc280057daf8bc3bd91eaf3dd81893ed
  | 5, 0 => 0x31475b003001ba732e975c012e85ba872df42df02d7d40be2ccf02cf2c39a06e2bef4b452bcfef962ae4b1c32a9af71929c7edb62943d66c291353ef28a571852818d233280d85a32665fcdd243b6aaf235d05612283151d202aa0681fe51a421fbd1aff1ef707d11e1a046e1dbf97fb1c8d7e0519834e4219088f9b17ca92af14efa939144bd43113a3bb1f11eeb1221133f61b103f28f70f9e36d00f421d6b0ed5bfce0e1207740d3e30e00c89d5ef0c0c16ea0bcd900e0bbfe7870b12749209e1c5330926df6608f3e24507e3a49f0770ab1d06fc1bb206915ac105c6e0f105710c2204a7395f030eeffe01eaa3eb0102c485007362ba002013af00002a5d
  | 5, 1 => 0x5a1c38365959a260581cc37b57f831dc575132da570e641f56a523c2566d782b559849c654cd3c9c5462d1f854519ff8535fa414524f019f5139e4b6512fd21d4ff4ad484fd3d1e24fad5e4d4f9eafdb4d758f634c3425744befc55a4b29cf514add3a7d4a38d4174a265845487382ef47e11cdc47843616444a7b5b42f91b0d42be17184268e33942111c6e41587e864154f60040d22fa640cd148040b956ba3fdeed293f2bf7323d608c723d0403b23ca5fd333c46bfae3c302d1e3baf70263b1615ad3a8604153a79f6a638f63e0138b5d22636fd2f4b354a919034b3af2c344b4c383413546533de6c7c33abeb9232efa5f4324caf0931b0800631656195
  | 5, 2 => 0x8c77cdd28c76f2848bdc98b58bbe9cdb89f8822089d020fb8913b0cf87114ca08710e01986432f1885d7458f84ee9b8c848cd2eb83de36d983d30f368358c991833e6e3380d7298b7fccc1fc7f43568a7f2db6977e6fe6df7e40ba497da551767d1c6b237d174ffd7b78638f7a86866678d052d3777f3a2c75ddda0a73bcad8773476ac872e02f1e71bae45f709587b56ffb6f776eb652026c8a4b7567c7f0f9677376656660951c64cb9d2a641930ee6403262863cfec866338c6a462cf1b9162c4d3816298cb7761397d446020480f5fb706245ef4569d5eb1a4ef5e5445c05de481065dbe24c25d9bce5a5d8aff975c3334375c01b31c5bf454915b3b1487
  | 5, 3 => 0xb7c631d1b79dcc52b77bf83db6e58c9fb6d0c1e3b4a5ae9fb421bcf7b3db69c7b1aca4b8aeb120b6ad572a12acd5a4f8abc083b9abab1164ab354d4eaa56a22fa9881f5da97354a1a95f7375a9282ed3a864df9aa6fa9122a6daf9c0a653c067a575c82ea4c15fe8a46ae2d2a23ce633a1d22b5ca15c9c7fa1375d42a01c7727a00543789fb65ef79f4a109e9e87932b9e4168de9df0709a9dd869699dae94139b22cfc29a74bb38971623ca96c5fb2d9680bb5995b8abbf95548a7d950ceeb293e01d4993c7fbe29305b3b892def30a92c1e8c492b86ecc9235f445921436e5909bdb75908e48b1902aca418f56f3ad8f129f368ea902628e8a20018d857403
  | 5, 4 => 0xf3461c95f2f53686f2834308ee0008bbedd9799dead67f1deac33a5ae90d83a3e8331a12e745ef0fe71ac949e5e8af53e558309be53088ece4845a07e3c8d7a7e1faa3efe1cfc8f1e195f7f3e18c1412e109ff0fe0b56620e07c0c5be0554f30de709c6dde044e14dd8198bfdd2b88efdd1f48afdcdb93d0d969f5a7d92640c8d895a876d84c41b0d6d3cb4ad6c1e4ebd69f2daed5ec8d60d5c7c7fbd5b7dc6bd03d63e4d0242b7dcb21c1d7caf15361c966b776c80859d6c6fffd91c6259400c6186466c34aaa89c276d3f5c267fb0dc1dac18ac138d709c0287256bff38162befc78fdbd5d7596bc87b58bbc777041ba5ca113b9364ccbb8e5505bb8c8a579
  | 5, 5 => 0xfe4c7753fe475c2dfe24fd07fd41aa82fd399dcafce50378fba6c749faa32e88fa4b44e9f6636c88f579b03bf5231249f4f8f1ebf4e3c551f47776f8
  | 6, 0 => 0xe22ae350e1c7b980db6bb210d75c5a60d6907d50d3a3e030d2893920d0354550cfde6a00caebfee0c6c61f70c5df8340c484f9d0be3398d0b9a9e780b82c5ee0b523e9a0b29ac780b18e2f70b04ffa60ac386a90a9028b209f0128909449abe08df701408da4211080051cd07ca532b07c0928207843d8b077cdda3075a223106aba74406a2d7160680c67f067e6511066abb36063e3285062f1e50061ec7a905f50a8d05ca7de6055a56830550d71605250efe04ffcfc104f7ae4c0498fed304284d5804173e3c040ea00d03a4cf29033cd4ab0309eece0286dffe021951a701e272b901816f8c01770692012343ca00d8e5c500c9428c00885748005262f1
  | 6, 1 => 0x223f170821c3fc5e21ad69ce217205f32123d42720d3e93f2099f43d202215df20182ba12013107b1fb5c7861fa9acc11f144a601e737ab11de661951dcd6b9a1dc207701db336461d75a10b1d31115a1d13f04c1ca297a81c1e805e1c135da01bedfde11b663ed11af56c211af37c251aa99f631aa86d211a23d4d4197975cb195ba92c192939ec18e5850d18e3578118735c63186ce2a417ea2f76176307ee16f0a1b016dd7bd6166b3eee166adddb1474ef7b144bd4311413145e1402f73713716aa012f1e78d12c70b3d12c3a2ac12a9d6a21297c4f1121ca91611d1b1c311956f6f116c87f5109bea6b109681290fea10d50fc2aa950e90909f0e49b1c9
  | 6, 2 => 0x301a3b243001ba732fc817042fb610c72f61dba12f60c1482f3aa9432eff27c32e8a1a182df0bf9f2da6b89d2d6af56c2d60ae072d5e598c2d48d65b2ce07cd92cde67d22cbafd8b2cabab1c2c7ecd862c3b0a762c2570612bf9abf82b8be94d2b53e2722a626d192a2ff95629d7d93d29c7b80b28c7d000287fa259283b53c827e61fe927c492702799a5ed2797f19a278e591e276f03752725f62a26f38e16268bddec26869584262e4d852622c21925e59c7e25e17f1625a33409251774e024ca4f51248b29f8245b1905242204f223d65f7d2369c3652366bbb1231339cf22ddc92222dc646522b37cec22970b702295ad22228236272255fcb92244322e
  | 6, 3 => 0x41942cb64114f72f410a0d0940d7d71340d69b6940665925404f150a3f2c77f93e9ebe6f3e0479433de366f13dd67f2b3da14e8e3d2a46b13d137e093d0102373ccee62b3beab4db3bd98a393bcb6f1f3ba385243b7415ff3b6c5d693b3a4bdb3abc37383a7a02793a3a885b3906dc3d38f8299438dce0c4387800c237e0b8bf37cc3e4f379d03e03765603537471223373e2dd73724bfac36c4af713620038535d92fb935d3c4ff35ab039035a2b8ed356c5130354c5aef3539b691351bec8b34d128be3428f4f533d9d9ae33acd99833a7be723369a775330b5dca32a1713b3272b9ea324641b13157dac0309dc3b03095cfe130861569305a772d3046b35d
  | 6, 4 => 0x4e06a92f4d8589224d7847814d5669a24d1588cc4cc9953f4c9b14024c8baf304c491a344bcfdc944bc33eee4b219e1f4ad2dbce4a8ceab14a48d9da4a44775a4a1bf8b14a18112b49d91d8c49d2188249b55cd249966d9e498abe2349710d38496814764948221d4931e15349149a1f48b603544898d95c48421031482c3d224816082747d4ab0347a7e68e47a75bc14783b35b47492463472c49ea471eb72646b780cb45e7622245e6eb8545ade49045a3ad4345983b704554869144d26abf4471934d444ec96b4438d348442ee19f441327fa43d1827043cef3b34356e134433dd06f42cf573a42ae7bd4425bd43d424c63c741f020f541c9134c41b070e7
  | 6, 5 => 0x5cedf8dc5cd8060a5c87888b5c7cca105c6b614d5c0636a35bcfb6185bc281c45b494d705acd9b165ab50d465a8293565a48beed59d9ddb059d5ac8f599cb5235913cb6c59129f1c58d23583589e91c258403d0558147d6957f575fa578312b55746b801572d9bd356f3dae056cfdd175667bef856248aa85578ac275526f70d551d146254c84a9e54c7492e5468d7de5454517253f9f0f453f5ff4253c50ebf53af8e8853a8de07536560d25302a98252e2d417526ff0e451d59d1651cfd7bd51cf008f51b512e651aa7bcd51a4f4b65126ae80512464525105dfe650bf2af85010f8d5500fbbb75000043d4ffcc1364f6bae104f0dde294edc5d0e4ecefe83
  | 6, 6 => 0x6e56a0466e530d816e41a0c06e19d10b6d7156be6d6130586d47fe956d31631a6ca8eecb6c91eb596b9844356b3cb88e6abeca9d6a3646876a1490fb69cae5d4698731fb69407ab86900ca4f68e9e49e68d6064168c29935683f52c567f47197673815bc66c2f93766bdde116697577966609e14665c93176654663b65d09d31656dd22a656849086549feac6524942964e3c67e64cb3704647ed0226434978764348e8f63e7988763bdf6f9634f199a634be89b62e4217b62b7bff1623b7fd961a43c1e61a039b76190fbf460b95d39607fa4be606468715ff0ed035fd486175f64f5675e39ee665e2696f45e04f39f5e00cc885da156ee5d8aff975cfc76dc
  | 6, 7 => 0x7f519c767f20969b7e8c797a7e8b86557e47d1767e38bfc67de8fb6d7dceaf4b7d671cf77cd53d1a7ca8d2db7c4337dd7c185ff07c171ec67bfdf8097bf3a28b7b35e86f7a8f73ef79ebf69279e8569379bf6f6079b13327794538927920c7c07907426a7905f2a47869e4a377c9457e779173957733084276da20e776b8e0cb7683efd7766dd4d9764525547619182575e576d97564a8d37534e7ae74fc689a74d4305d74c305bb7475d7087452eaad7434d77773ede40b73b1d37d736c39197302b0b372f504e472ef6dca72c24f3172b31ff0728bef5b721360a07140c3fa711b643b707ffb68704a26f9700e3b2e6f76b4b06f5913ee6f4d5dab6e90ed7f
  | 6, 8 => 0x8cf8f5688ca438398c88f5dc8c7cfbd58c77cdd28c746e238c251ed48be8e1ed8bc342ba8bb543078b8a463d8b8912128b7d38558b0ee31f8af304de8ad01f478aa13e2d8a79c1498a17027989f0a0f689d34d9a8992964e890e74a68906a1d388f1259888aac3dc8874d7d587e8a54c87e798a487c5d91986f29cf18665b59d8602b45f85b310c1857b764a84f4fac484eee0d784e5202e84825c4683c764c283bc967083858d7e8379b3c18368f2a38355a619832bd0c38305743382e497aa82b758db82a95fca82763cb58272cb3d821e50e481d7e16081b812aa81b4b7bb81b2304c818c0c5c80a2987a807d593d800743687fabdad37f88803e7f74881b
  | 6, 9 => 0x9d1e0a119cf934ed9cd4c21b9c62c94f9c4dfe939bca52439bc0f7619bbf85be9bbf42b09b7318349b14c87c9ac5a1ca9a5a5c1e99ad7718999ef9a799408e5498f07d7997ccdc929745d49596e3c84d96d4086b96aad1d3966496fe96455a3196425d8996053d6d9593bf7f943746719412073493ec668193af8871939f8506935b241792f744e792d466c292a4c2c19257ad0b921a870d920dd702916609a191623d1d911c12d090cd066590ae4870909cc80690893e0590602a68901bdace9009edb88fd8dc358fd3dedf8f8b41958f4176b68f2616eb8ea56b838e61126a8e2272098dfd79b48df3f1f98de21c4a8da5671c8d5253608d0e9e818d0e1f19
  | 6, 10 => 0xaf625f7daf29750eaeea205baec878a4ae6fe38fae4cf411ae400576ad859686ad0b6baaaced1e92aca55a92ac9e26b9ac642eb2abff57a5abfd4371abb380beab95a116aadf651daac11805aa787644a9cf006aa981702da97f0ad7a913b17da8186439a8103a71a7f410a5a7caafa4a7642acfa6fc66e9a6c18d8ca6b613b9a6476753a4e4bbfca4c15fe8a49aa225a49586ffa382d3a0a34cc412a32797a6a2041f00a1fe4b3ba1f87377a1f76236a1f4acf1a1a66431a18fab41a17deb99a166ed92a153a8cfa12d60eca0d9b8f19fd9ddc39f9a5aa19f77e2a59f68bfda9f63a4b49ee2c32c9ec785f69eb3897b9ea5ad3b9e85bb569dc8dc759d436e81
  | 6, 11 => 0xbf9364efbf8450babf641216befc3462bea37d78be741314be647fd2be451225be12e526bdfc6bc9bd95fd99bd8fae35bd18a26fbceff2eabc5107fabc4fe7f5bc3f219bbc017a97bbd39be8bbc0a45bbbbb36a6bb6e8411bb69ca10bb46e15abb37a7d4bb0fbe37bafe038bbafdb843ba95af62ba787634b95ded86b8ef153eb8e4626bb8ad628fb8794ef5b846ae44b81313f9b811f102b7bd7581b79cc01ab78a1726b6dc76b8b6b08224b625547bb6218246b5baa094b5ad0b18b5400809b4ec6e56b4d13559b4b56b7cb4335ba2b389f620b37d4331b37571edb32723b0b1be044fb198c7a7b1536025b1339cfdb07e089ab06e9011afd4a318af869292
  | 6, 12 => 0xcbce224fcb9fc85acb7236c4cb4022ebcaf3e321ca782e4dca342994ca0196b7c9f06c15c9ae753cc9847746c979d7a0c968a564c966ef69c9461457c8dc60bac892865dc87f1f97c85f8551c84099e8c83ceedfc7f6f96fc7f16e3ac7e689f2c777e09fc7581aaac74d6610c743236cc72826d3c6caf810c6a5bb55c674f6e9c632a2d0c61f55b1c5945592c53ba188c531b877c4fb4d9bc4797ce1c4753ab7c4258db5c3ebe547c3ce9f55c3bebb3ac3b5f127c39f5da4c3800ab0c2fed56fc2bcc91cc2a8c59fc2902909c258d080c25055fcc24e4f50c249342ac180f2b2c180ae17c1651776c0b0e723c096c428c07233a8c0688484c0194c4dbfa044ae
  | 6, 13 => 0xdba84891db58af0fdae0771bdab18ee9da973417da866eaada7e7ac5da529e80da128688d9ef26a7d9ed73d6d9679a8cd9033d7dd901022bd8e9fccad8c35945d832da8dd823e710d810d737d81076e3d8007fb8d7b10178d7852006d777d3fbd7767eb2d74669c8d6cc459ed63820ced5492df2d534a9c2d4d98041d4c83d78d4c43a41d4c1f013d4aa72e3d466be04d3bc042ed3b8ecafd39a4cf7d3901012d356b64dd34f05cfd34e8affd347436dd3225edfd293af83d1b9b0b5d16a73fdd14c0bc3d115d342d0c94e23d0b83a58d045d41ad040770acfea0e86ce2b3af7cdcb02fbcd6846c8cd2849e4cd14be42cce45a2ecc9805f9cc449f99cc00eaba
  | 6, 14 => 0xec795862ebf98304eb91fd58eaee48d2e8b70e0be8aeec96e8a918d1e8545a2de84a610fe7f5d00ae7d39bdde7cb8b1be7a6a958e74c990fe747ed67e69e08c5e622b03be59d505fe58d90c2e57d670de4dd538be473406de3b7da64e38e78c4e3852bc0e35f7144e329e21ee304825fe2ca0ee3e2bee732e2b6da7ae27fb9bae27bf25ee2751fd9e274c70de2624028e219abc9e1ce3c1de1507c36e12b658ee0f6a923e0eed857e0eb5ba6e0dab2ade046dc7be0206b38dfa3c264df88a49adf600d85df4942a5df4468d3df1c1291de9df418de46d770ddb25578ddb04b6fdd8e95e3dd4cb286dd2b91e7dc5263dadbf4bbe1dbe3ee27dbd84787dbaa5c91
  | 6, 15 => 0xfc1770ccfc13b9a8fb7c02effb3c8dfafb210d04fb0f9e05fb066a3afaeeedb9fa5f3f73fa4b550ff9deee25f9b3559ff9a44774f8ec66ebf8de4afff8a18ae3f84bb614f829c2dcf7edafcff76bba1ff72bb195f6e0724ff6b132cbf64d8d76f6476a58f5e999f0f5e29066f5851674f570cbf4f52ebca3f51b7380f4c54dddf4a4b228f3e733c5f3dd6e77f3aa84aff38fbac5f30c1971f2c09b93f2bb6d90f2aa253bf2a5f8a3f24b706bf1c71d12f194cf3ff14accbef0ba929ff08cccf0f079f216f05b5a96f032fda3ef743514ef5f01e3ef0035faeea41c16eea18d59ee711ef5ee60c663ee23d08bedee30a0ed60e14fed1303fbecf234e9ece0d81f
  | 6, 16 => 0xfff15887ffec4dafffd00262ffcded76ff99e2d4ff8e8540ff647fe1ff57e576ff0316fafe37fa78fe14a48bfdfa89a6fdee809bfded1e84fd6ad2a4fd1a3f0cfd0d3a9cfcf815fefca836bc
  | 7, 0 => 0x1229b7271182c6e9117683c61132cee7112304db10cbe1500fad36060f5e8c8c0ed51c0e0eccc9520eabbbcd0de6999b0dc46a8a0dbe0a480d8449550d80b17a0d21590a0d186e1f0d152e4a0cba933c0be9eca30bd79f820bab8a350b5ebbc60a84e6480a82b9610a2632930a0ce86109de9be609bde616097f425509503ad508c04d1d08bad874084e74ff0830b99c0812e9d207666b69074f996d071c2f1f06d1977a067b1f67061ec7a905c0e5f6059e4c9e05948bf50573298d056af0ba0550d716050cdc2204a641cb0476d08904715e1604284d5803f8197003712b1b034aa84a032e4ff602c7e1c6016b3a9100fc8e2b00bcc8890072fa50006c8150
  | 7, 1 => 0x299f59632964de682890b9ae287d62df28775b922836668c28213519280835bf27dd803a27c44dd527abd2b027a7040627872db9270595fd260c96da23db531c23d99d5723786da22346209c22df0c1522dc64652299004d2290bab9223f1708213b8299211f0f8f20cb0c8a20182ba12013107b200439501fc1cba11fa4902b1f9138c41f6445561df53d721de93ccb1dd645d51d89c0f91d64beba1d1a40901cfb75151ce29ce51ca1fc5c1c824ef81c520f931bfbb1951af56c211a957bb919d3606618889a7a1880e9fc17ebe64817a4f94316d04de6165c8fbd16432b461571b56215613a2613f82d011395806b12f1e78d129ee5fd12863df5125ba482
  | 7, 2 => 0x41b2163d41a453f6413fbe74410447d340e1532140c06580409a68f44006d6f14005aaa13fffd0063fc1f5c23f4bc00b3e3a52983de322563cfe7c2e3cb7623b3caad8833c7117903c0c8b453c026b2a39f9611839f7320a39922abd3836f33c374c3d3f373e2dd73738c0223604f6903532e67c35140e9034b3dda7348b1ad934321a27342aec0b33efa121337098c033536a97331a49963292c57c3270e41431f3ad7631bf170d3185561a3069f7d22fc1b40a2f3aa9432eee49e82ec55ecd2e8c3ecf2e82a4b62e56b2672da979d22d9bba682d05800a2cfe434e2c6de4ae2bb7e6892b6d142c2b20e9f32b0ce97d2b041c0e2aef02c72abf74ef2a4fa76f
  | 7, 3 => 0x570395f05698a0eb564988745629f485558b77de551629cb533f12635302a982524b30b651ff788351ccfdab518fdc6150c6b76e50b9f53e506f73195055c56e4f5a6fd74f460b3f4ef28c544ebdb7684eaa1c204e9605f64e8e76284e1138ff4cf75ca14cc021bd4cb056814c7ff3d74bd9cfc74bd6d2034bacdf754b6fb9774b5a26174af0e0834a5dbca749ffafd249b1cb3f49aacb7648ff349a4887d501485240da4828eedb47f7be5447f0f690472efb644727e3c346f8474e46d49ae646928162458ce26344f3d80d44e478e5449462734489c9a34421a80f436c34e34364136e43288004431ab7f342ea65a942e4851042b58d494239b65741f60178
  | 7, 4 => 0x6b9476d46a6c1d876a6bed166a625cde69ff98f66944a1726914cfb96861d45a683f52c5670f81696709bfad66b69a0e66a3ea206646e30b66219e7b659cf923653adcfb64f1c4cb64db90ee64a1620b6489939664462e8d6434978763c50e2663bd00d1632432d462a78538629ec858628562b1627d29de6245d479621b924161db2acb61a039b761959ca0611fe20e608375a0605add07600f794c5f0c02405e86d97f5d99748f5ca58fc65c5e57655bc465f75bb9c0fe5b9d43275b68e28d5ac1f24f5a79a54a5a6ea6af5a4eb54a5a12bfae59f6299659f313b8599cb52359398c74592f102d58ab8d1058ab472358305ca0581cb860581447745737fc86
  | 7, 5 => 0x800599bc7eed37017ea3b1607e8fecf97e7211e27e69f06d7daac9397d6f894a7d4e9b737d1b47847d13eda47d0b23917cf4900e7cafc4267c34289a7c14733b7bbedc267adce7bd7a6b9abe7a465f9c79402f977901098278c9ddb3789e7b0c7856203c77c666a77797c3bd7791432477540ede770f810e7683f3b676067ab57603a2dd7599177e75872a68755c77a175319faa75106910748cda3e7452eaad73d47e0973a910e47322a3cc72929234728bdb3171faf6d871faf0d171ece1b871afb55271a25b847199d05d70fa750570c6591f70223ba46fc2e2136f6ddda66f508a4a6f0fd2fe6f0d44416e89a2ed6d96c7aa6d0f80b76bd82bb36bb879b1
  | 7, 6 => 0x95e3ceed955a7cc0953310fb94d31d6994c0b932947ecb469445b5549427350a940e413b9400e2b093eae5159367b8f29332c2259147bbcc90ba0e17902178088fcefffc8fb297d18f4ddcde8efc47878ee740ff8e7a064a8e6f71098e6302838e2272098dd9c8fa8d95a0e98d47ec548cd9cabb8c79a3998bcb276b8b90331e8b2f3d918aa53f268a85a9318a207e87893f40f0891d077b888b0dc68849f247882c496a88013b6787c5d919874a584a86b1a48786aa9d9c869ca762867596768641102585f68da18444c2a684108611838cae8a83365d70829b46c18285088f8265eb87825c2ade8232e664819b4b088147aab0813bbc5c80a2987a807d593d
  | 7, 7 => 0xadb48d43ad7136f2accc6c11ac9b3570ac614bdbac4834c0abbc5544ab9c9261aae729a5aadf651daab8f28eaab8de38aa6547cdaa64c118a9a7b32ca9a2ca65a927f774a91c9a54a8c65fd7a83a05cca7c7efcba7a2f9dda766904da72e4336a6e3ac5da6c2e021a680432ca63c8e4da5b5475aa496d994a4737199a38de0b0a3630873a3421beca3140ebda2af4d0aa26f432ea2613c84a2041f00a120bd85a1197445a0f982e0a09d1fd19edb2a369e2dbe589d185a189c7f14889c59b4c99c25bf0d9b8b23ae9a36237b9a030f409994f0d4995de954995d02aa99386a0698f5fe4c98999b3d989179c8979c09da97671cb196e3c84d96d694c396d1ba50
  | 7, 8 => 0xbff64902bfe054e1bfd051d1bfbf0420bf8fc338be4ce0b6bda123c0bd95fd99bd7b9c44bd2e3e28bd0ed386bc8d2832bc5f2138bc55608fbc41995bbbdea910bb37a523bacc182cba7f4b9fba606b29ba3a7919ba312632b9cec865b9a7955bb960f06db90d4cc2b8e3b7aab8c773f3b84c6fa7b8110090b78d2ce2b748f89bb70a572cb6b7d557b699652cb64d4868b6468ad3b60e6fd5b5b811d7b49b4dc0b464d06fb45b9ca4b451dbfbb39b3461b384f1aeb334208fb2eaae39b2e58378b2634747b1a60c98b17e276ab13f29c4b08d604ab045c333b03d8a60aff56afdaf2bb1ecaee5e214aedc2489ae95e098ae867ecfae448bcfae218b4cadd8ad7d
  | 7, 9 => 0xd637cf4fd5f72ec6d5a4b8d5d5920e95d51a3e9fd4f171c4d4cf5e84d4060f80d34e8affd32f5de1d2abfcb3d27e6c56d23ab777d23889ebd1f6bc83d1d61c66d176bfb4cf73c5f6cf586f77cef4bfddcec5b634ce4058d3cd5924b7cd197cd1ccc52a17cb8e8251cb275507ca2fa301c9026870c8c9026fc89ad6d0c881bf0fc8375860c81312a9c7e93d08c7e3d975c7581aaac653190ac603f258c55ae50bc54fa1fec4dd4a35c48380a3c47edee2c47ed87dc4451defc43c116bc3e22da4c3c6151ac2a1f723c29d6816c29ab1cac20805b5c1a3a769c180ae17c1558437c146ed24c1438dfbc115c4ecc105e4e9c105920dc0d2100dc0933a44c033d3cc
  | 7, 10 => 0xebe7f7e6eb72473deace13c6eaad0d2aea5425cfea38ae46e9bf2a3ce98bdcbde8c8a84de8aeec96e71abdcee6feac3ce6f44342e649397ae63c5419e5d3fff0e57aa2cbe54ede62e54b2a26e50bc1f0e4e7511ee4c24696e448243fe414a759e3b79f83e3b2c1dee398d376e27552aee2141889e194ad7ce17b1b18e15d6829e0fc3670e0eb5ba6e0b9caaae0addcd6e048c080df4942a5df3acee8df38302cde6ca74ade1a07a6ddc8f2c4ddb04b6fdd6aec7fdce85762dcd71835dcc79374dc71ed8bdc054a56dbcaca26db6e767fd97e5604d8e66b2ed8c0cba4d8b2ad0ad88d0844d7c8ad1bd7a22de9d7899138d734ab98d7120befd66922b6d63a1b36
  | 7, 11 => 0xff0316fafef73d3dfed51986fe62c1bdfdf3c631fdf38ce9fda3fbd5fd676c26fd563f8cfd44f826fd1a3481fc1ba1ebfbe87b9efbada986fb461b56fb2a38fffb06259ffac26b04fa2d097df990510ef97cb5c6f97661e3f8eb63a8f7813a1af75b3d8ef67f791bf60c94a5f53fe745f5314c65f52f2ce4f52ebca3f4d2a7daf4b303e2f46611c7f41c0488f3f3b763f3a3ec7ef3a1c7bcf363013af2f30256f2b77ab3f29309e1f2809105f1e99ea7f18080aef172dd4ff1630055f100029ef0ba83bff079f216ef93e75def7db586ef57b8faef37b997ef0000a9eef7c7d6ee6fe928ee0978d7ee091011eda6a622ed7e275fecc5cb2aec84afe3ec28e3f4
  | 7, 12 => 0xffd89092ffbe385c
  | 8, 0 => 0x603fd0126001d5a75ebd6c475e4f53365e471a6358871ddb55fdc57d537f76e652ea233e52b2351451e6ac3251a2f1b55111b3844f3901574924326648a30f48469d1ebe41817bd4409f8ab43d99f5103cc117773bb15d483b5dde5d3a9cdd1a37f8e3ca37bf22d7375c328c36fa74a835895b0434bd92e3339b920630ecf62730b17a1b30a941482fd926202fcf65772a136a14293216bf28a5bcb426ebfa142664b3212595651924c639ab23b78f481ddec6001b9b06e3186b8f5c147387c8141724b9131d3b54116979de108d2ef0108a262d0db3a33c0d4c5b2b0b54aaed09aaf7d80970372306acc70d0306fda902c7e1c601dd076b01a7734401737d88
  | 8, 1 => 0xad7136f2acd99b96aab832bfa8e919c7a8aceb64a88cec01a6ea9da8a304b735a06ff0389e60f45a9cee05e09bca85189b0132a198eb51299738ceb896f519d99613053595feb81b91e23aae90dec3a2907613238f75b67d8e6f71098e3118c78d8425078d452c7b8d29a2818a4a52ce88c8f860881c49d6861a5c81860042dd85a3bc0f84fccbd1824f20f681d6f17981a2fbbd81684513813e6f72801c3ae37c3a52057a98c0657a076bf279fc07f679e86cae78e4f5a276eb300376b73a4776374ac775aa92f9752fd48173f742fa70227bd66ea16f056da70e656cf066cb6bf2d3266afb3f026ad542766986998d690b81846271ccbe60f82c4760f5b642
  | 8, 2 => 0xfffdfc59ff0a3806fd76da79fcb945d8fab21684f9ef9b5ef8037aa5f6b00b97f3c7c4c5f08df28cee18b783ec663512ec43e29beb406b8feace13c6e892c0b4e50d18f3e2874929e27df1c3e18b98f6e03fa7b4d916fe0bd5f72ec6d51a3e9fcfb1c227cddc3d11cdc8ba32cbdb705fcad7f953c82a4e78c66da089c3d7ebcbc3cfca56c2d474bfc2a56d3fc2157f87c2100adec0716189c026c9e4bee9be5fbea60980be620e8cbd880469bc41653bba11faf3b7b7f427b45b5809b0b06ff8b0316723ae08364c
  | 9, 0 => 0xf61649e1ee12c54de92497e1c708d5a6bc1d1430b40748eeb158ad0fb03b1c5fa42346307d24fcc046d957713f5575473e51fe3b3ba45360358f846f242a74e01957081117a485a0167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff33ff3300330033aa88aa88aa88aa885555000050500000aaaaffffafafffffffccffccffccffcc5555000055550000ffffff00f0f00000aa88ffccaf8cffcc
  | 0, 1 => 0x5555555555555555aaaaaa00a0a00000ffffff00ffff0000aaaa0000aaaa0000ff00ff00000000000000ffff0f0fffffaaaaffffaaaaffffffff0000f0f00000
  | 0, 2 => 0xff0f0fffffff00ff00ff00ff00ccccccccccccccccaaaa0000aaaaffffaaaaaa88aaaaaa88ffcc0000f0c00000aaaaaaaaaaaaaaaaffff0000ffff0000
  | 0, 3 => 0xaaaa0000a0a00000ffccff00f0c00000aaaaaaaaafafafafffcc0000ffcc0000aaaa0000a0a0ffffaaaaaaaaa0a0a0a0fffffffff0f0f0f00033003300330033
  | 0, 4 => 0xaabbaabbaabbaabbffffaaaaffffaaaaaaaaaaaaaaa8aaa80000ffff0000ffffffccff00ffcc0000ffffaaaafafaaaaaaaaaaa00aaaa0000ffffaaaaf0f0a0a0
  | 0, 5 => 0xaabbaabba0b0a0b05555555550505050ffffffff00000000ffffffccfffcffccaaaaaaaaaaaaa0a0ffffff0000000000f0f00000f0f000005544554455445544
  | 0, 6 => 0xffffffffff00ffffff00f0f0f0f0f0f0f0f00000ffff0000f0f0ff00ff00ff0fff0faaaaaa88aaa8aa88000000ff0000ffffffff0000fffc0000
  | 0, 7 => 0xf0f0f0fffffff00f0f0f000fffffffff0f0ffffaaaaaaaaaaaaafaf5555550055555500fffffffffffff0f000000000ffffffff00ff00ff00ff00ff
  | 0, 8 => 0x5555550055505500aaaaaaaaaaaa00005555555555550000ffccffccf0c0f0c0000000ff000000ffffffff00fff0ff00ffff00000000ffffffffffffffff0000
  | 0, 9 => 0x5555555555505550ffffffccffffffccf0f0f0f0f0f0ffffffffffff000000ffff0000ffff0000ffaaaaff00aaaaff00fffff0f0f0f0ffffaaaaaa00aaaaaa00
  | 0, 10 => 0x5555555555555050aaaaffffaaaa0000ffff0000f0f0ffffaaaaaaffaaaaaafffffffffffafafafaaaaaaa00a0a0a000000000ff0f0f0fffaaaaaaffaaafaaff
  | 0, 11 => 0xffff0000fafa0000ffffffff00330033ff00ff000f0f0f0ffffffffffffcfffcffffffff005500550000ffff0f0ff0f0ffffffffffcc0000ffcc0033ffcc0033
  | 0, 12 => 0xaaaaaaaaaaafaaaff0f0fffff0f0ffffffeeffeeffeeffeeaaaaaaaaaaaaffffaaaaffffaaaafafaaaaa00ffaaaa00ffffff0000f0f00f0faaaa0000afaf0f0f
  | 0, 13 => 0xffffffccf0f0f0c0aaaaffffa0a0f0f0ffccffccffcc0000ffaaffaaffaa0000aaaaaa00aaa0aa00000000000f0f0000ffff0000ffff0f0ff0f0f0fff0f0f0ff
  | 0, 14 => 0xccccffccccccffccf000ff00f000ff00fffffffffff0fff0aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88000000ff000f00ff0000ffff0f0f00000033ffcc0033ffcc
  | 0, 15 => 0xaaaaffffaaaaaaaaf0f0fff0f0f0fff00000ff000000ff00aaaa0000aaaa0a0aff00ff00ff55ff55ffffffaaffffffaaaa88ffffaa88ffffffffffff0f0f0000
  | 1, 0 => 0x33ffff0033ffffffffffffff00ff00aaaa0000afaf0000f0f0fffff0f0000000000000f0f0ffffaabbbbbbaabbbbbb0033333300333333ffff0000fff00000
  | 1, 1 => 0xffaa0000ffaa0000aa88aaaaaa88aaaa0000000055555555ffffffcc00000000ffff000000000000ffee0000ffee000000000000ffffff00ff000000ff000000
  | 1, 2 => 0xfffffffffff00000ffff0000aaaa0000ffff0033ffff00330033000000330000fff0fff0f0f0f0f0aa88ffccaa88ffccffffff00aaaaaa00f0f0fffff0f0fafa
  | 1, 3 => 0x5555554455555544f0f0f0f5f0f0f0f5f0f0f5f5f0f0f5f555550000555555550000ffff00000000ffaaffaaf0a0f0a0aabb0033aabb0033aabb0000aabb0000
  | 1, 4 => 0xffccffffffccffff0000ffcc0000ffccf0f0fffaf0f0fffaf5f4f5f4f5f4f5f4fffffffff0f0f0ffffccffccccccccccaaaaffaaaaaaffaaf0f0fffff0f0f0f0
  | 1, 5 => 0xffffffffffffff00fffffffffffffff00000ffaa0000ffaaaaaaffeeaaaaffeeff00ff33ff00ff33ffffffff00000033ffffffffaaaaaaaaaa00ff00aa00ff00
  | 1, 6 => 0xaaaaffffa0a0fffff0f0f0fff0f0ffffaa880000aa8800000000ffff0000aaaaffccccccffcccccc0000000005050505ffaaffaaffaaffaa3333003333330033
  | 1, 7 => 0xaaaaaaaaafafaaaa00000000000f000fff55ff00ff55ff00aaaaaaffaaaaffff0f0f00000f0f0f0ffffffffffffafffaaaaa0022aaaa0022ffff0000ffcc0000
  | 1, 8 => 0xffffffffffffaaaaaaaaaabbaaaaaabbaaaaaaaaaabbaabbffffffff0000ffff000000000f0f0f00fafafffff0f0f0f00000ffff000fffffffff0000ffff0505
  | 1, 9 => 0xffff0505fffff0f0f0f3f0f0f0f3fcccffccfcccffccaaaaffff00000000fffff0f0f0f0f0f0f0f0fffcf0f0fffcaaaaaaaaaaaaaa00f0f0f0f0f0f0f0ff
  | 1, 10 => 0xffff0000fafa5544444455444444f0f0f0f0f0f0f5f5eeccffcceeccffccff33ff00ff33ff00aabbffffaabbffff00ff00cc00ff00cc5555555555445544
  | 1, 11 => 0x3300000033ffffffff000000555555555555555500ffffffffffaa00000000ffff0000fff0ffffffaa00000000fffffffffffffafaffffffaafffaffaa
  | 1, 12 => 0xff00ff00ff00ffffaabbaaaaaabbaaaaaaaaaaaaaaaaaaff00550055005500555555550055550000ffffffaaf0f0f0a00000000000000f0f5555005555550055
  | 1, 13 => 0xffff0000ffff000f00000000ffffffccffffff00ffaaff00ffff0000fffa000000000000ffffffaaaaaaaaaaa0a0aaaaaaaa0000aaa000005544000055440000
  | 1, 14 => 0xffffff0055ffff005500000000ffff0000ffffffaaffffaaaa0000555500005555f0f0ffff00000000aa888888aa888888ffffffff55550000
  | 1, 15 => 0xffccffccaa88aa8800ff000000ff0000ffccaa88ffccaa88ff00ffffff00ffffffffffffffccffccffffffffffffffaa000000000033003300000f0f0f0f0f0f
  | 2, 0 => 0xaaaaaaaaffffaaaa0000005500000055ffaaffaaaaaaaaaaffffffffffffffcc0055005555555555000000000000555500ff00aa00ff00aaaaffaaaaaaffaaaa
  | 2, 1 => 0xffffffffffeeffeeaaaaa0a0a0a0a0a00011001100110011ffffffeeffffffee0000000000550055ffeeeeeeffeeeeeeffeeaaaaffeeaaaa00000000ffffaaaa
  | 2, 2 => 0xffffaaaaaaaaaaaaffaaaaaaffaaaaaaffff0000ffff5555ffffffffffaaffaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x805800c1600051804060930401c0c60101814c020302180406023
  | 4, 0, 0 => 0x40582a1b400820060c406820061a40c834060940084022184008582a0540402c181840400c160540182c180a40800c22174040582a1440400c161340080c2411400840060f400820060e406820060c4
  | 4, 0, 1 => 0x400c461140088806114008400621400820061a40402c34184068800611400840061f40182c340a40400c3c11406820060f400840060640400c161d40c834060240401c221840080c381140400c0e114
  | 4, 0, 2 => 0x6820060640400c221740400c162b41500c520940402c4e18400820060f40400c162840400c16274068202218400898061140402c1e1840680c220a40400c162540182c1e0a400840060e40080c22244
  | 4, 0, 3 => 0x182c3e0a4008582a0940400c160940402c0c1840182c0c0a406820062140400c162e400820221840080c220a4168202c00416858000a400840060c406820061f4160201606405844300a40182c220a4
  | 4, 0, 4 => 0x400c163240400c22314008582a0441800c161a40400c160440182c080a4008582a0240400c160240802c5e1840800c162f400820061f400840061a416048161140c8400e06400820060640402c3e184
  | 5, 0, 0 => 0x800c161a1fa8b47c100183147a100182c22a190182c12245168202c151e28a820031a8ed432100b05428a2d0400c2c1d51d020060b08a864060b03091410160a8ac72a080a84470375168d810030328a8203513861432030584468a2d0800c661a5
  | 5, 0, 1 => 0x168202c1a0c28b42a111c029410032202c22a100402c2218516820061121a8b406160d02945a420400c18a080b02c2a055208586a150629002a111c029420030584414a400400c2c1a50b02c2a0c0528b46c080187d458080182c22a2d0405456385
  | 5, 0, 2 => 0x40582a1a1ba864100b088614320d0800c34a49208582a1150c80c16110528a806352409145a10038d40ca2d040582a475168202c1522a90010030b119432100583030a010802006115008202c1506290010160a91541a080b05434a19068582a095
  | 5, 0, 3 => 0x168202a2e1c28b410160a87548008018581ea0d0800c223f500004200308a0b42c150e829410030584430a4e0400c161150800c160f1fa9042c4d0a8454984b1a85422a080187016115200202c150ea8202c15170e5400080182c1882d018d494245
  | 5, 0, 4 => 0x68202c1507a8202c15230dd432100181c22a2a018d41e2450b0543e0a1ca8b410160786145a080b054a0a080b02c2a1d516820061612a8641a160a809432010400c22a080b054123951690820030fa8b406160782945a080b0549ea100400c16065
  | 5, 0, 5 => 0x1690810030d28a820031a825432100182c3aa2a080d40c185068802c1508a8b410030b0a145a08018584ea2d0a87c700a5008402c150fa85816150d02945a1001844a2a40040543e3850c8400e110c28b47c1001869420080182c3ea2d0405412385
  | 5, 0, 6 => 0x40582a021ca8b410160a95d402080b05434a3d0182c222451692c6a152a286420160a9594aa080b05422a0801858223751504006352a294c100305845410160a83c6ea1906840060f5168f8200324286410030581945a3e0800ca4a2d040584e185
  | 5, 0, 7 => 0x8582a1112284016110c0fd410160a81072a2d04054043852000c2c1105280444160a845402100b05442a080182c222450b054080a1ca96410030b045482161a8548ca2d0400c2c2b511020060b08a86410030587d432100586830a2d2c0586a115
  | 5, 0, 8 => 0x6804200308a864060b0609142c0b0a83c14a2d04054083851685822180528b46c080183145410018d404a2d1f040060f52e020060b08a80420160a83945a15020e014a2d01858220a500020060b0d21001016088614b6080b05422a2d0b054225a5
  | 5, 0, 9 => 0xc840160f0c28582a11050dd402080b0541ea190800c162550c97c060b08a9781016088614bc080185822a01130582a1150c840062308a8a86a110c09145a420400c1ea260400c16115208586a1507a8342c1508829420032e8447ea2d160202c065
  | 5, 0, 10 => 0x4058161515a8001a080184505a10018d4c4a190802c4e1851680c2c060528b4c2160a845400080182c1e82d040582a6050c840060b14286420030589d48008018580ca2d0400c2c2e50800c16061fa8b41a031a8254320d0804430a2d040582a3b5
  | 5, 0, 11 => 0xb02c2a110528202c15320dd42c150602872a2d1f040221851680c2c1f052900840801845454031a82448a2d040582a6352e040060b0d290010030b07d454031a81848a2d0400c2c095168582a630528b4101603061410160a8442ea401f04006115
  | 5, 0, 12 => 0x1685418380528b41a031a809402100b05418a190b054ac245068202c150fa8b458120b04545a420404430a2d1b020061a50c840060b15a820ca0305845480080a83070a100400c160c5040582a051ca8b410160f8614320d0187022a2d2100c220a5
  | 5, 0, 13 => 0x2a8582a111ba8b496350a831454101a83030a40040582a2e5168202c1533a8b420030b0bd4060b088907ea2d1b02006485200202c153228042c150882945a080a81470a080182c220a515040066608a864060b0d0914320d0800c0ca4c040582a115
  | 5, 0, 14 => 0x68202c1510a8202c0b0a8b945a080185808a2a0800cd01150c840065d08a800060b0882905a030b01014a410b0d42a6450c820060b0628b410160a8b945a3e0187022a2d0b0545c0a5040582a1f1ba8b410160a99145a080185804a2d080585e185
  | 5, 0, 15 => 0xc80c160f1228b410160a951400010400c2281906840062150c840060b1728b410030b0c945a360400c1ea080b02c2a095169081003032900aa160a8454d203058447ea2d1800c2c1a51692cd01508a800100b0886105a3e0800c0ca190084006115
  | 5, 1, 0 => 0x800c161135290010150d0e1420080182c34a102a8582a11516820061609a864200305825432100581830a191800c161150b054340a1ca97020440584545a080a87470a2d21020061f50c83406111228b484100186942c0b0a87c14a192707016115
  | 5, 1, 1 => 0xc820060b0d28202c0b0a81145a08018cc22a100182c183f5041b02c1508a80010030587d02c0b0a81014a40040548c385168f806111228202c0b0a809400080182c0c82d21020066b5008202c150fa8641a260184545a150d0e014a01080582a1a5
  | 5, 1, 2 => 0x1684006352528b410160606145a420184822a2d1b020221850b0541e0a1ca820060b088fd410160a84462a2d0400c2c0551692c6a152428a8203524061432100182c04a2a01998222451680c2c0c0528b46c0308829480080185818a401b02006115
  | 5, 1, 3 => 0xc83420030628b42c1537029432690182c22a08019b42c1150c840061118a820061205845440100182c22a2d0a83c700a5008402c1507a80410160a83941a100400c22a0d040582a0c5200202a0f1c286416110c091420080182c1ea2a018d418245
  | 5, 1, 4 => 0xa820031a8a145410018d44ea190800c161351682006113928641a080184542003058747ea400b054227150c820060b07a8402c150885d45a161a844e0a2d040582a6e537840060b08a8202c15060dd45a4b1a8541ea2a080d41e185
  | 6, 0, 0 => 0xc8b42c150882985a080a844700a60c8b420030890d80040040582a0c50084010160a8458322d0a868702463c0b420160a84585a161a9dc18246168d42a461c09185a1001998ec1161b0400635240e585a163304430246260406a15088e18a62d0400c2c1163a8b410160a9d185a030b0d4e6246
  | 6, 0, 1 => 0x3d0a820031a84585a100b0d48c186200402c15078fd83210019101611616840060b1a82585a030b0d4f22461e8b406160889185a100b1342a1160c8b47c10018458322d0b054123461684016350306185a36018d422246080586a15320e5820030b0d4043960c8b42c1501091854103280c6a116
  | 6, 0, 2 => 0x1680c38350890d85a15088e0483f6168202c150e84585a10040582a2e60c8202c15060e58002d040582a0551688810030b0458802d040582a1f60c8b410030b07d8321605854220a6150586a15240918322d0805834186168586a0c0c0918801001858223f6168d86a110c0918002d0b054180a5
  | 6, 0, 3 => 0x168586a152509185a100b1f82a0f6169a42c15060fd85a0333044487d60c8b4d2160a9f185a0d1300c6a116168406a15320e185a10018d4043861682006160889182c3508860483960c8b484080184588019080582a456000582a11050e54320d080582a1a61697c2c15088fd85a10019ec6a116
  | 6, 0, 4 => 0x420160a845420161a854123960c8b41015060e18002d0400c2c1a51d0b410160a87d8322d080582a4561684006350310d880190800c2c466168402c660a9fd82016058541e3f6168402c353b83d800400405422385168402c110c0fd800100400c16115000202c0b0a8314322d0b054e8246
  | 6, 0, 5 => 0xc80410160a8458322d01858182460c8b46c030889190c0b1a8541e2460c8b420160aa1585a42080582a1f61b0400635078e585a164205422246168582a111220d85a100b0d5048161b0a820031a9218322d400582a0c62e0b410030b0458002d0a844700a51680c6a0c121f581a100b054223f6
  | 6, 0, 6 => 0x458586a15060dd85a364500c6a1160c840061c0584585a100b1342a6460c8582a0f120e588019080582a1d60c8402c15170e5820161a8541889600064200305831420161a854a8396168406a15048e1832100b054343761689810030b04585a690a844703f6168d910350a8ed85a36018d422876
  | 6, 0, 7 => 0x168402c351386185a3e080582a1a6080202c0b0a87d880190800c2c0f60c8b410160a8b985a881a854904361680c2c66030918002d258d42a1151684006161a8a185a10018586a276000a8203508861432100182c221860c938200305845854161a8541e2464600c2c350889185a10018d4a8436
  | 6, 0, 8 => 0x2014c10160a8458322d080582a4f6168582a1d120fd8322d080545c3861680c2c660489185a101a854a83861680c2c3547091820160a8447e376168402c15089458322d080582a1d616840060b1a80985a080b054228d6168400635079f585a100b1a02a5464304016350a82585a100b0d450186
  | 6, 0, 9 => 0x150402c350a825820080b054343961680c2c354909185a910800c6a1160c8402c0b0a87585a100b2402a1160c8b420030b09585a36018d40c2460c8b4be030b045832100b05412396168d8068f1a84583278080582a1163a8b42c150d091800190400c161150800c2c35098e58322d0a83c70246
  | 6, 0, 10 => 0x1b0a820031a83d880194b0582a11616a542c3508a5185a161a84502246168402c15158fd806161a8184839616a4c2c15078918322d040582a096168402c15300fd85a0b1a84430246168d80635048918322d080581e186168f820160a94985a10018586a3b6298b42c150882985a42040582a1a6
  | 6, 0, 11 => 0x1684006161aa618002d040582a1d51684010150d0e18a6080b02c2a116018586a09120e585a10018580c3f6080586a15010e58322d0b054dc2460c8b42015048e18320d080582a0f6168400635098e192e19400582a1160c8402c15230dd85a3e080582a4860b1982a0c120e588019040582a1f6
  | 6, 0, 12 => 0xb410030b03d45a031a81870246169a42c150e8fd8322d0800c2c2860c8b420030b09d85a100a844706a6168400635088c5898100b0d42a486168402c354c86185a100b0d530186168582a1a120fd85a084d0582a1160c8b42c150f82985a4e0e0586a0f6150402c350a95185a10018586a996
  | 6, 0, 13 => 0xc8202c0b0a87d85a360800ccc1161680c6a091c09185a881a8541e436168406a15010e185a031a844484360010010160a86945a10018593a116168586a154e0918322d080584e1860c8582a091226d8ea2d040582a0c61684126160a82585a660a830702462006420160a92187a160585422246
  | 6, 0, 14 => 0x800c2c66088e581016058542224616858d0150889182016330541e3961684006161aa7d89836440d42a116168402c9e0a845800080b0543e395458589a15088dd8002d0b054340a5330542238120e591810018586a136168d820031a9cd844080b02c2a1161683420031a83185a1001858cc0c6
  | 6, 0, 15 => 0xc8b410160a9ad85a080b054183f616a882c660889186a15060e048396169a42c150d0fd85a36080d41818616858cc15508918002a0800c6a0654304016350a8098321001858223760c8202c150d0e585a16500541e2462e0b420030b069880190b0541824629864200305845832100b0541e376
  | 6, 1, 0 => 0x168d810160a83185a030b0d49024616a9c2c3508a99854100b0d42a026168402a0c1c0fd85a3e080582a0f616840cc15078e185a100182c6a136000b410150f8e1432100b054043960c8b420160a95d85a100b2942a1162022c2c350a91585a100185948286518b420160a845800080b02c2a1a5
  | 6, 1, 1 => 0xc8581615060918322d040582a0262c86420030b04585aa20b0d418246260d42a111c09185a100b2802a0960c8b420030b0ad85a083280c2c116169a410160a84585a100400c2c0c60c8b410150d0e185a161a8548a246168d8200801845820161a830303961b0406a110c0e585a100199822386
  | 6, 1, 2 => 0x200642a111c09189810018586a1161680c163503091820080b0541e3960c8402c150626d84c080b02c2a1160c8b500160a86985a10018d412a862022c2c4d0a845832100182c222460010010160a919498100b0d42a0f608058ba15088fd8002d040582a4850680420160a84585a03331d822246
  | 6, 1, 3 => 0x168202a111c0fd87a2d0b054223460c8b42c150202985a0801858220a61680c16350489185a162685422246168402c150e9a99464c080582a1160c8b406160d09182c350a99048396168402c350a85185a030b0d48c2460c8b42015010e1880192f8582a1161690810160a83d85a360800cd0116
  | 6, 1, 4 => 0xc8b46c100183185a10498582a02616a002c15088fd85a1001aac6a1160c8b410160a9d1832160a844149b65504006161a8458b8190800c16116100402c15088e5880a9040582a116168406a110c1f58322d040582a046000b410160a919400190800c161a5200642016088618325b080582a116
  | 6, 1, 5 => 0x5790010160a845820160a8447283616858fc150789185a030b044483f6168202c15088d195c2d040582a116168586a1504ab59522d0b054220a61684006161aab1832080b054229b6168582a0f120fd85a100b0d42a3b60c8b4d2160a83185a100b0545c3f6168401015078e185a160a84414346
  | 6, 1, 6 => 0x168d8063508a9985a36018706a0c60010010160a83d45a161a85412b4616858cc153f89185a2008054223861684166161aa0985a080b05422b26168586a7707891800100182c223f50c89820030584591810018586a0c61684006161a99188008588582a1160c97c2c0b0a84585a161a84560246
  | 6, 1, 7 => 0x168586a0f0c09185a100b054123f6000b42c15078294322d080582ab76200b410160a8318322d0400c2c0c6168402cb60a8458322d1b020061161693838161aad5820161a85490896168d896350a84585a100182ccc1161b0a820350886185ab10b054220a60010010030b04542c350a82448396
  | 6, 1, 8 => 0x168582a115d89185a350a824702460c97820160886185a100b0d4ee0960c8b42c15060d19742d040582a1160c8202c15078e58322d34854223860c97820030b04585a100b1f82a096168402c355c86185a36440d42a5461b00c3835088e585a365c00c6a116000b406160882945a0d0b0d42a096
  | 6, 1, 9 => 0xc8582a111a0e585a100b0d418816168402c350a98985a36080d422816168d92a350886186c10018d40c396168402c350aaf185a10018586a096000a806350889145a6901858223f6000202c0b0a83d516161a8548c3761684016350606185a690b0541e3f6168d92a031a8458002d0405822185
  | 6, 1, 10 => 0xc8b42c150e89185a031a83c487d64302c6a150489185a161a89c30246200f820160a8458ea2d040582a1a60c8402c15088dd8322d040541e386168202c150e8fd85a030b0d4502461680c2c35138918322d080582a3b6168402c350486185a1001af46a0260003410160a8454742d040582a0c6
  | 6, 1, 11 => 0xc8b4061607891880190800c2c0661e8402c15088e585a1648054222460c8b42a111c0d18322d0800c2c2e6262206a150890d832160a824483961684006161a95185a100b0557e3f60c8b500160a83d85a031a845502461d0202c15088e585a100a874703f6168d42a541c09185a080b05422be6
  | 6, 1, 12 => 0x169082c150882986c2a018706a116458586a15078dd8742d0405422386168400635049f5820160a84414396168402c153e0fd820161a8541e8960006420030583d4322d080582a606200642c150d09185a10018d418436168400635031f58322d270702c1162010810160a845854161a85412246
  | 6, 1, 13 => 0xc8b460030b04590c10059982a1161e8b42015088e1832100b02c2a2b60b0d42a02120e5800080b054223750c8b42a091c091820031a84486396080202c0b0a83185a100b1a02a0c6168d92c031a845898100b0d42a116168202c150d0fd8b82d081102c116000641a100184545a7a040582a116
  | 6, 1, 14 => 0xc85816150d09185a100a844700a60c8b420160a98d8322d600582a1161b0a820031a819820163405422396168342c350a80985a100b054043f61684010030b0698322d348582a1d6200582a11120fd8322d0800c2c096168d810160a86985a100a868703f6200401015088e18322d080580c186
  | 6, 1, 15 => 0xc8402c15320dd85a36080d490186000b410160a8ad45a030b19818246168d806660889185a100b05422c36168d42a021c09185a100b3082a0961693838161a819832100b054349b6168400616089a98101605854220a61684006680890d85a930b05412246150402c660a8458322d0b05422c16
  | 6, 2, 0 => 0x200642c152309185a100b0d4041860b1982a0f120e585a100b054e83f60c8b42c152409185a10038d4221861684006161ab1985a103405422386000b410030b019400400b054220a5168402c350a99185a10018586a0262006410160a83185a100181c6a1161684006161ab15988100182c6a116
  | 6, 2, 1 => 0xc8b4d2160a86985a100b1342a0c66390010160a845820160a845363f60c8b46c100186985a36018d418246168400633088fd85a360800c6a4660c8b42c1506029820161a8548a39601858cc11120e5832103280c161160b02c2a11120fd85a36040582a486200642015060e18322d2104006116
  | 6, 2, 2 => 0x80589a15088e585a660a83c70246018586a0c120e585410018d4224361b00c6a11120e58002d1f040061152006420160ab2585a1652854222460c8b42c1523091832160a84414396168402cc80a845880690b054223f60c93020160a8458002d0b054220a50c8b410160a81585a10258d42a116
  | 6, 2, 3 => 0x200641015088e1832100b05412cc61692c6a150890d8002d0400c2c1f50005816150882945ab11a855502460c840100305845820163305412396548586a156609198e2d040582a116658402c15088dd85a101a8548a3861680ccc111c09185a1001859941160c8202c0b0a8318ea2d040582a0f6
  | 6, 2, 4 => 0xb484080184545a881a854a84360c80420160a8458802d040582a1a6001042c350a8454322d0400c2c1a6150402c680a845800080b05418395169a42c15088fd88019080582a64616859401504891832100b1742a1161683420031a83d85a1001858183f6168d82003088fd85a1001858cc0f6
  | 6, 2, 5 => 0x2006406160889185a100b05434be6348581615088fd85a102685422386200642c150789185a031a830702461684006166704585a100b0d42a5662006420160a8b98322d080582a676168402ccd330458322d0a844700a62006500160a8458322d1b040064860c8582a0c1226d85a031a82550246
  | 6, 2, 6 => 0x1d0b410160a86985a36018706a486168200616088fd85a100b0d42a5461684006161ab4185a3508860487d6000b41015060e145a10040582a1d6168202c15078fd86a15078e048396168d82035078618322d080582a6460c8b420030b00985a1033054123860c8b42c1508b3d8322d0b05434346
  | 6, 2, 7 => 0xa820031a83140001040582a11516a882c35078918320d080582a2160c8402c0b0a8b988019080582a0960c8b42c110c09185a4e0b0d422876168582a111a0fd82c1508890728361684010030b03d820161a83c303961680c2c355609185a161a85476246168d810160a83d85a100a83c703f6
  | 6, 2, 8 => 0x1682006120b04585a200800c2c1161680c16660889185410018d4221860c8342c150889185a166105422246080d42a091c0e585a360800c6a286168d820031a89d832100b0541e9b61b0a806350889185a42080582a1a615040061c1a845800190802c2218516840063508b4583216058541e246
  | 6, 2, 9 => 0x1684144161a82585a163f05412246000b410160a8b9420030b0d4503960800c2c35138e585a160a824483f6168402c35098618322d0b0556e2460c8b420160a82585a100b2802a0c6200b410160a91985a10018586ad261690810160a87d898100b0d42a546168d8203513861820080b0543e396
  | 6, 2, 10 => 0x80581615089a985a030b0d4122461684006d31a8458322d080582a546168586a060c09185a10040543e386000001003058450322d3480c2c116168d820031a8ed8322d348582a0f6080202c0b0a86985a03058d418246168586a77048918322d1b040060f6080586a270c0e5832100b02c2a096
  | 6, 2, 11 => 0xc8b420150e8e18002d040582a0950c8582a11120dd85a10018d4904360c8582acc0889185a100b3542a116168d8061c1a83d8320d130582a116168586a090c09185a10698d4221861684006231a84585a10018d4503860c8b410160a87585a100b0d5a80964604006161a83d85a6f0800c2c116
  | 6, 2, 12 => 0x1e8582a11120e585a100b198ee1160c8b420030b04d8002d0b0543e0a53a8b42c150882985a100b1a02a4861684006160e8fd88019040582a1a60c8b420160aafd8802d040582a0f6200402c15060fd8322d0400c2c0f60010010160a87d45a42040582a6b6201d410160a8458a6080b05422396
  | 6, 2, 13 => 0x16b6010160a845844080b05422396168401635078618322d0b05422d762006420160a8098322d0b054562461684166161ab59832080b0543e396298b41015088e18322d0b054340a60c8b40616088d18801908054343861680c6a06121f585a3e0b054222460c8b42c15078d1916161a854c8376
  | 6, 2, 14 => 0x80581615060fd8742d0400c2c116168402c3539861820350a80870396040582a11120e585a100b0d4ee0c6000202c0b0a87d480080b054223f60c8b406160309185a0d080d4221861d0b410160a83d898161a85422246168402c3507a0585a100b198221861680c6a09121f585a100b1f82a0c6
  | 6, 2, 15 => 0x1684006161a9e587a2d0800c2c1166d0586a150889185a160a844143f6200d810160a8458322d01858122466c8b410160a845880100a844703f60c8202c0b0a869800190800c16065200642c150889185a4e0e0586a1364302ccc150889187a2d0a844702461682066160a84585a36441a02a116
  | 6, 3, 0 => 0x1b0400635060e58541633054222461684144161a80985a360b054220a6168b010030b04585a100182c6a28616840060b1a89d800080b05434395168202c15088fd88019080582a746168881015088e18322d0b054c62461684006160d0fd8322d0b05422db62004010030b0458322d040543e386
  | 6, 3, 1 => 0x40581615088fd98803058d4222462006410160a91985a10018d41e436000b410160a9ad4322d040582a4861685984150489185a10058d44e186168d87c10018458808b0b0d42a6461684006160882985a080a844702464302c6a150609185a36018d4902460c8582a1a1226d832100b02c2a026
  | 6, 3, 2 => 0x200642015230e185a100405822186169a02a111c09185a1c0b0d422df6169a42c153e0fd9bc100b0d42a116200202c15088dd832160a83048396168402c350a92985a161a85542246168586a153209185a100b0d42add61680c2c350109185a1001998227d66e06420160a8458322d080582a046
  | 6, 3, 3 => 0xc8b410160a91982c1508891363f6000b410160a80945a100b1342a4661684006163404585410018d4222461682006440b045820080b02c2a0f6168402c680a83d8322d0800c66116000b410150d0e143210360582a116260d820031a84584c080b05422396150586a150609185a161a855c0246
  | 6, 3, 4 => 0xb1342a11120e58002d0b054080a5168d820031ab2585a100b2102a116168402c1508a0d840100b02c2a1160c8b42a0c1c09185a080b05422376168586ad40889185a10018d4187d6000b500160a86948019348582a116168202c1508b8581a10040582a1162006420030b031880191b04006116
  | 6, 3, 5 => 0xb410160a9d1400160a844149b50c8b42016060618322d1b0402218616834061c1a84585a030b1981e246000b410160a811432100182c223f60c8402c15088c5832160a825982460c8b4d2160a84585a100b0550a3f6208586a15088dd82c660a824483961680c2cca0889185a260405422386
  | 6, 3, 6 => 0x200642015078e1854260800c6a116168586a152b09185a10598d4224360c9a42c0b0a84586c2a0800c6a0c6080586a151d8e585a166699822246200402c150e8fd800080b054229b516a4c2c1506091880190400c2c1160c97c2c15088e588019040582a0f61e8402c15088dd85a10018586a456
  | 6, 3, 7 => 0x80202c15088dd85a4e0e0586a0c6168402c4d0a83d880190b05422346169982a091c09185a0d0800c6a0661d0b410160a8ad8802d0b054220a6168d806350789185a1001858cc0660c8b4061608829918100b0d422186168d8061c1aad588075080582a1a60c8b42c15078298320d080582a0c6
  | 6, 3, 8 => 0xb46c080184545a161a854fe246018586a0f120e585a080b05422e460c8b41016088618322d0b0545c2460c8b42c15318d185a100b0543a3f6168586a152a0918322d2f854223861684006163302585a100b0d42ae3616b8820160a84585a10018589a116000a820031a92145a360e0d422186
  | 6, 3, 9 => 0x3a8b410160a87d880190b05412246168d820350306182016058543a3f616a206a150610d880410b0d42a1160c8b500160a9d185a08018702c1163c0402c15088fd85a10018586a9260c8b42c15088d183210019b42c116270702c35088e5832080b02c2a0f6000b410030b03145a101a85476386
  | 6, 3, 10 => 0x1a8541238120e58321605854223460c8582a0f1226d85a10198582a1a6080593a15088e5880100b054343f61d0b42c1508829800080b0541e395168d820031a82585a0801858221860b0d42a1112225800190182c222451693810030b04585a080b054227260c83410160a84585a10018581e3f6
  | 6, 3, 11 => 0x150402c350a8ed85a360800c6a546000b41015078e1474080b02c2a1160800c2c35048e58322d0b05412246168594015060918322d080582a6e6169383835088e185a100400c2c0660c8402c15060dd85a030b0d426246080586a060c0e585a100b0d42ae561680c6a0f1c091820163305418396
  | 6, 3, 12 => 0x1684006350890d8322d400582ae961684006161aba185a1001b9c6a1160805816150d0fd832100b054129b6168f820160a83185a1033054183861e8402c0b0a84585a10018586ae6616a20d0150890d85a080b0543e3f60c8581615048918322d1b00c3811616a882c350489185a104e85422386
  | 6, 3, 13 => 0x80202c15060e5898100b0d42a0c60c8b46c100181989c8c0e0586a116081982a111c0e582c350a920483961684010030b07d8201605854220a6168586ad40489185a101a84430436000a820031a83d432080b054223761b040063508a2585a36040582a1f6168400635048e185a100b0d5cc186
  | 6, 3, 14 => 0x1d064200305845820030b0d422ee616bb420031a8458322d760582a116168402ca00a83d880100b0548c3f6168202c150890d85a420802006116168402c15240fd832100b05456396080586a1508bad820410b0d42a1160c8b42c157509185a100b1a02a1161690810160a831832100a84470376
  | 6, 3, 15 => 0x1683420031a885810160a8441439616858cc770889189810018d422436168d8061c1a81985a350a920702460c8582a1a120e58322d040582a2b6168414416330458322d080582a3c60b0d42a46120e58322d778582a116168402c660aa858ea2d400582a1a64604006161a8198322d0800c2c1d6
  | 6, 4, 0 => 0x168d820031a80985a163f0541824616834063508891880190800c2c1a60cbc020160a80985a100b0d42a456168582a0c120fd8322d0400c2c06616938380b1a845880190b054220a60c8b42015158e18322d080582a056168402c15230fd85a690b054226a61680c16350789185a100405418386
  | 6, 4, 1 => 0x98100b1a02a116168402c3578a0585a100b0d490186
  | 7, 0, 0 => 0xb46c031a84448c2d0b0d42a1172091c5a104500c2c3508b8005a10018586a4660822c2c350a8446ee000c8b42c15088299522d080582a111fb80080190805422386168402c350a95086e0016840060b1a8198802d0b0d42a1112380032100b02c2a0c6000b420a20b0d418ca90b0d42a11120e5c00400c8202c1508b0b420030b0d422877
  | 7, 0, 1 => 0x548b46a15088e048e2d2700c2c3508891c5a16333c82a111238b42016058d42a027168402c350a83cfae00168402c660a8258b81916840061608b8b4061c0b0d422247588586a150889072e2d0b1982a11120e5c002d080589a1508b10020161a8548c397000645a100185834c001680c2c35060918002d1b2206a1507b0b46c101a8541e387
  | 7, 0, 2 => 0x16840068f0b0d422e2d0b0d42a0c120e5c5a91080586a1508b8005a100b0541e3f6168402c350886128edc168402c350a845c5a36478586a1508b80032080b02c2a1160c8b4d2160a8447ee00018586a11120e5820960b0d42a111cb8b420b10b054223f7000005a080b05418a2d0800c2c3508a51c00161a8541e241cb0b406161a84430247
  | 7, 0, 3 => 0x168412c350a84470e00168d42a0f1c0918802d0800c2c350639005a360800c6a1171684006161a82448e000c8582a111226d85a360b0d42a09123abc5a100b0d42a0f716ac46a15088e048e00000202c15088e545a10360586a1508b8b420030b0d40c247200b420350a91870e00168400616088fd8322d13040061608baa45a100b0d422187
  | 7, 0, 4 => 0x169e86c881a85422e2d080586a15088c5c5a161a85412cc1238b5e8100b0d42a1172014c32100b05422e00000b41015088e148019168582a111238005a100b0d41e1860c8b420160a8451ae40080586a15078e5c20163305422241cb8b420b10b0d422187000402c350a82472c19168402c1508bcdc002d018d422381230d854100b0d42a0f7
  | 7, 0, 5 => 0x430b42c350a82448e00168402c1508be185a0d080586a150638b420161a85422f7716bd820161a85422e00000a820031a8454802d080d42a0f1c38b46c100b1982a117000b420080b0543ec2d0b0d42a091c091c5a161a854222421b8402c350a83072f573a8b420080b05422e2d081982a111c091c002d080d42a091c30402c350a83048397
  | 7, 0, 6 => 0x2006420160a84448e191684134160a845c322d080582a11353bec5a10018586a737000645a100b0543ac2d080d42a0c1c091ca61908058161508b8005a100b0d44e1867d0b420161a85422e2d0800c2c3508be5d8e2d4b0586a1508b8005a10018586a286000b420030b0d44ec0016b2c20160a83187419168582a111238645a10040582a1a7
  | 7, 0, 7 => 0x10032100b05434c2d0800dfa161a845c5a10328586a110c39d4322d080582a0c7169e820030b0d422e001680c1635088919f62d0800c2c350638645afc0b054222477d8b46c10018d422e2d080202c15088fdc001916840061607b1005a161a85412247080d42a111c09072e191688820160a845c5a10019b42c3508b8b49c10018586a137
  | 7, 0, 8 => 0x1684006161a845bee2d0800dfe161a845c5a10510586a111238b42c663b05422247168402c350aa8448e2d080586a15060ddd0c2d08058cc1508b800808b0b0d42a0c6168d42a111c3f848ec40b0d42a11120e5c5a36080202c1508b8b46c10018d4224370014c5a080b05422c2d0829c06161a845c5a161a8541e244db8b420163305422387
  | 7, 0, 9 => 0x168402c350a82536e001688810160a8458322d080582a0c1fbb105a350a844702476d09820161a85422e000c8b410160a87d85a16058d42a091239d4322d040582a117080586a15088e46ee00200402c15088fd88019130402c1508b8007a2d0b05422246168d820163405422e00080586a15010e585a100b0d42a0954386420160585422247
  | 7, 0, 10 => 0x402c0b0a8447ec19130402c0b0a845c00400c8402c152330b44c10510586a1170c8b420650185822e2d080d42a111c0ddc322d348402c1508b8b46c10018586a4870c8b46c100b05418e00168406a15010e18002d040582a111233105a10018586a117130406a15088e072e40168402c660a845c2c350a82422241cb80032100b02c2a1a6
  | 7, 0, 11 => 0xc8b420080b0541ee2d2704006161a831c322d1b0202c1508b8005a10598586af160c8b42015088e07eec71684006161a845c5a26018586a111238b420030b0d422a6716840061c0b0d418e2d0805816660a845c5a360800c383508b8b420030b0d412117000b46c10018d418c19168202c15088fdc0000168202c150d28b46a150484470247
  | 7, 0, 12 => 0x2704006161a84472e2d080586a153f891c20030e0586a111cb8005a26040582a1161684170030b0d422ef0168402c350a809c0086058d42a1112300020030b0d418396000645a160a83048c001b0400635088e58802d080202c1508b90032a9080582a117080586a1508b9072e191684010030b045c5a10018586a0c0c38b46c10018d422187
  | 7, 0, 13 => 0x620402c350a8446ee19168411e160a845c322d080582a115938b420162685422377000a82c350a84448c2d4a84006161a845c8019082c42c1508b8b42c350a844488d7000642c150889072c2d080d42b00088e1d5e400c8402c1508b8645a20080582a1170c8b420160a84468e10018586a110c0e5c00c40b0d42a114db2b8322d080582a117
  | 7, 0, 14 => 0x406a15078e072c400c8b420160a831c322d080582a091238b42c350a83c487d7168d820030b0d41ee2d270400635088e1c5a10598586a1140b8005a16330541224616840061c1a84470eaf168402c350ab25c00400c840061608b0e85a10040582a117168417a161a85404e2d4a8402c3508861c00400c8402c1507b0005a10018d418386
  | 7, 0, 15 => 0x200b420030b0d48ce000c8402c0b0a83d800a9168202c1508b0005a10510586a0f6168402c350a83086e000c8b420160886197419168402c1508b8005a100b0d42a3b6083f02c350a84472ea91680c2c3508891c5a100b0d42a118139005a100b0d42a457000645a5f0b05422c2d0b0d42a1154091c5a101a854223880b800322d0a84470246
  | 7, 1, 0 => 0xb406161a83c48c100b0d42a11218e5d522d080586a1504b8b420fc1a854223870c8b420160a8747ee4e4604006161a845c5a364b0586a1508b8002c350a82448396200645a080b05422e000c83420160a8458802d080589a1508b8e8322d080582a0c7168402c350a824fae001b0a820031a84585a03588586a111238005a930b05422246
  | 7, 1, 1 => 0x3d36820161a85422e00168d42a091c09185a100b1a02a1121b8005a100182c6a0c61684162161a85412e00168402c9d0a8458000016820061608a800002d040582a0f5168402c350a84606e3a0c8402c15088e5c322d080582a115f38005a08588582a116000b49c1c0b0d422c2d080586a1532045cea19168402c150d38b42096018586a117
  | 7, 1, 2 => 0x1684006163304448ec40805816350a845c5a100182c6a110c38b420350a83070fe7298645a160a84448e2d27040060b1a845c002d0800c2c3504b0b46c1633054222473a8b420160a8447ee00168402c350306185a1001870163508b8e8322d040582a117000b510350a84486c2d080d42a111c10dc5a161a8541e241cb8005a100b1982a0c6
  | 7, 1, 3 => 0x168d820031a84448e19168d820160a869c322d080582a110538b46c161a854182471684066160a8447ee2d1b0402c350a919c002d0b2802a111230645a42080582a1170006420160a8446ec19168402c150d0fdc00100b1982a111cb1003210040582a117200b420030b0d41ee19169e820160a845c7a19168402c1508b8e8322d0805422387
  | 7, 1, 4 => 0x80586a15078e5eae19080202c0b0a845c5aa7018586a111238b42c660a844702470800c2c350889072e001684010160a831820161a8541e241cb8a820161a854224371b0586a150889072e00168f820160a8458002d081982a111c30005a161a85490246000b566161a84448c2d3280c2c3508891c5a10018586a0c1238b420161a85412397
  | 7, 1, 5 => 0xb5f8350a844fac2d0b0d42a0954091c002d210202c1508b0005a161a8548c246000b596100b0541ec00080202c15088e58001916840061603300098100b0d42a1160cb105a100b05422e8616858cc1508891c5a0d080586a1507b8b420161a8548c377168d820160a8447ee002022c2c350a91985a100b0d42a5408b9005a960b0d42a117
  | 7, 1, 6 => 0x200b42c660a84448e2d0b0d42a091226dc802d080586a15243a185a161a85418247168d84c10018d422f041684006161a845c5a10018d422381238586a1508890723776390032100b05422e2d080d42a0f1c091c5a161a85418381238005a080b054220a6168d86a15088e048e19080582a111226dc0019168582a1a1230645a36080582a487
  | 7, 1, 7 => 0xb42c7e0a84448c2d083f06a150890dc002d0b05422241fb31c322d080582a1171304006161a84472e19168982c1508891cea19168402c1507b8b420161a854230677d8b420030b0d41ee19168402c1504845c002d080202a111c30010c10058d42a0c6000b46c10018d490cc41680c2c3508891c5b050b0d42a111238b46c100b0d422187
  | 7, 1, 8 => 0x645a080b05418c2d018586a0908891c6c2a0b0d42a111238000040040582a115080586a1508bcc72e2d0800c2c35088ddc002a080586a150630005a161a9dc22246200645a100b05434e40168586a1506091c5a100b0d42a0f1bb800808b0b0d42a0f6578b42c350a84448e000c8402c15060e58002d080586a153230005a10018586a026
  | 7, 1, 9 => 0x6410160a84472ca9168d820031a845c802d080582a111fb8645a1001858223f7000645a100a83070c19168402c15078fdc20161a85422398438b4201633054229b7000b42c350886048c2d080586a15010e5c0000168582a110529002c350a844483971680c2c35088914ce2d0b02ccc1508891c20161a8560e111cb8b44c10018d422387
  | 7, 1, 10 => 0xcaa45a160a84448eaf168d820031a845c802d1a854223812380000080b02c2a115168402c350a83136e2d0800c163508891c002d080586a1504b0b420350a844708d7000b4d2160a8447ec19168582a11120d1c5a36080586a151db8b42c0b1a854182472c8b420030b0d422e19168d820160a83dc7419168402c150d38b420350a84470f37
  | 7, 1, 11 => 0xc8b562160a84448e2d080586a1508ab5c5a10018702c3507b900322d080582a467168d8061c0b0d422e001680c6a11121f585a100b0d42a4821b8b420030b0d422e47200b420161a84430e5b168402c350a845c742d080582a111fb8005a360800c6a0f6000645a080a84470c531684010160a845c5a360800d623508b8005a10498582a0c6
  | 7, 1, 12 => 0x168982003058d422e2d1b04006161a819c0040658402c1508b0b420161a85422b47000645a030b04448c191684010160a87dc5a7a0b0d42a111238645a104b0582a1177e0586a150889072e000800c2c35078e580019168582a0f123000322d080582a2e61684006161a83c30e00168402c350a9518001916a002c1508b0b49c10018586a0f7
  | 7, 1, 13 => 0x1684006161a89c30e001684010160a86985a108480c2c3508b900ea19080582a117168586a155084448e530c8402c15088e5c0019168402c1504b0005a10018586a136548b42c350a82448e2d7e0d42a111c091c002d0800c6a0f1c30b42c350a824487d70022c2c350a8446ec2d1b2206a150890dc00100b0d42a1144b00000190800c16115
  | 7, 1, 14 => 0x168d42a111c09086e2d1b0586a1524091c002d0b1982a0c1230d820161a85418397169e86c10018d422e001680c2c35030918a619168202c1508b8b562161a85412247000b420160a844d4c5e168402c3508861c002d082cc2c350630005a36082cc6a116168d82065018d422e5e1684006161a845c8019168402c1507b8b420037e0586a117
  | 7, 1, 15 => 0x58cc150889072c2d080586a15088ddc7a19168582a111238b4210a598586a117000402c350a92072c2d08058cc15089f5c5a10018586a1121bb102c0b1a854222470819406161a84472e001680c2c35048919f62d080586a110c38b420161a8541e4374304016350a84448e530c8b42015088e1c322d080582a0c1238b46c3e080582a117
  | 7, 2, 0 => 0x168586a150489072ec7168586a1508891c80191b0402c1508bb64322d080582a1170c8b444080b05422e00168d910350a83185a36080d42a0c1c38a820161a854222470c8b420330b05422e4c1b0402c350a845c741916840061608b86420160a84448397548b420163305422ec72022c2c350a845c8019080582a111fb8e8322d080582a0f7
  | 7, 2, 1 => 0xc8b4205f0b05422e00000b410160a87d4322d0805422381238005a100182c6a0f6168d820161a85592e003a8b410160a8458002d3305422381230b420b10b1982a117000b420350a92070c000c8402c150d0e5800161a85418241cb0645a080b05422247200b420030b0d40ce00080586a15230e585a103280c6a111c38b420161a854187d7
  | 7, 2, 2 => 0xb420350a91870c400c8402c15088ddc32c4168582a111238b42c350a9fc22247169e91e161a85422eaf168402c350a831c5a101a8541e387f38005a10018586a736000645a080b05434c19080581615088fdc002d06840063508b0b420160a874223f7000b420030b19822c861304016350a845c002d080582a0c1fb0005a100b1982a0f6
  | 7, 2, 3 => 0x16840061c0b0d56ae100b0d42a09120e5c5a100b1982a111cb8645a100b05422e17168d82c350a83c48e000c8b420160a80985426080586a1508b80080190b054222461684126160a84448e36150402c350a831c322d0800c881608baa45a10040582a117000645a100a86870c00168d42a0c1c09183226080582a111cb8411e161a85422397
  | 7, 2, 4 => 0xc8b42c150484448e2d0802162160a845c5a100e0586a110c39d4322d400582a11716938201c0b0d422e2d08058ccf20a845c002d040582a111fb00054100b0d42a4860c8b44c080b05422e001a8542238120e58002d080586a0c0c30645a100b054223771684006161a83c48e00168d820350886185a36018586a1112390020161a85418397
  | 7, 2, 5 => 0x200b420350a83070e0016a882c35088918802d0b0d42a461238b420350a82470247000b42c350aa8448c001684010030b045800100b0d422181cb0b61810018586a117000b420080b0541ec00168d810160a84585a100b0d42a641bb8005a100a844703f6168402c350a84616e19168982015088e1c5a4e080586a110c38b4208f1a85422387
  | 7, 2, 6 => 0x168d820161a854a8e86168586a1507891c5a100b2802a111238b42c660a844489b71684006161a8461ae40168402c350ab25c7419168402c1515b9305a100b0d42a117168586a15078e048e001688020160a84585a260824c2c1508bbec5a10018586a067168d820161a85412e2d082206a150890dc5a103280c163508b80032160585422246
  | 7, 2, 7 => 0x168402c350a82470e2d080586a150890dc322d27040061608b8b42c350a830489b7000b42c350a82448c2d0839c2c350a845c5a10018586a1179b8645a10018702c117000645a690b05422c40168402c350a991c32a9168202c1508b800322d0800c2c0c6000645a360800c22c004304016350a83d8322d080582a117238b420161a85412cc7
  | 7, 2, 8 => 0x645a080185822c2d0b0d42a11122b5c5a42080202c1508b800322d040582a0f6000b46c030e0d422c86168402c350a825c322d042c42c1508b94c5a100b054223f7200b406161a84448e00150402c350a83d85a10018586a1146b9005a161a8541e2473d0402c350a84472e36080586a1508a25c0019080582a0f1cb0645a100185822187
  | 7, 2, 9 => 0x200b420161a85412e000c8b42c15088d1898100b0d42a1121b8b42c350a84448b47000b46c10018d40cc00168586a153f89180075168402c150d30b4f4101a85422387000645a100a83c70c2d080582a111f9a9c741908058161508b8005a100b0543a3f616bb420161a85422e2d2700c38161a845c0040168202c1508b0645a100b05434247
  | 7, 2, 10 => 0x4006161a81872c001684126160a83d85a36080586a150138b41a161a85422247168402c15088907eec4080586a15088e5c5a10018586a060c38b420161a8541e9b7000b4200b1a84430c2d2704006161a819c2c350a84448397ab8b42c0b1a8541e24716840061c0b0d40ce2d068402c350a885c002d658402c158730645a107e0582a117
  | 7, 2, 11 => 0x168402c0b1a85412e19168f820160a845c5a360b0d42a111238005a100b054343f60010020080b05422c2d01bf02c3508891c003d168402c1508b0645a100b05422437168402c353b84448e000c8b42c15048918002d658582a111230b42016331d82a1171b0402c350a92072e2d08058fc1508891c003a168202c1508b0005a100b0d422816
  | 7, 2, 12 => 0x2022c2c350a8446ee001684006350890d8ea19168582a11123b1c20161a85422397130586a150889072efb1680c2c3508891c002d1b2206a152430b46c101a85490387168402c350886048e00168402c1508829820161a85412111cbc3c5a10018586a117000b420031a81870cc4168406a15088e1c322d080202c150639e854100b0d42a117
  | 7, 2, 13 => 0x880b42c350a84448e2d348402c15088fdc5a161a85422241bb8645a080b054220a7298645a100185822e2d0b0d42acc08891cea19168402c153a38b42c660a844487d7168344c161a85422e2d130402c15088fdc5a100b0d42a021c38645a42040582a117298645a5f0b05422e19080202c15088e5c002d0b0d42a021230b4207b0b0d42a117
  | 7, 2, 14 => 0xc8b42c15088907ee2d0800c6a11121f5c00101a85418381cb0b42c350a830487d7168d820030b0d418e19168401015088e1d5e2d080586a15243b1c5a101a85422387168986a15088e048e002006420160a83185a101a85412111c380020080b02c2a116548b42c660a84448e86168402c350a809c002d08058d01508b0b622100b0d42a117
  | 7, 2, 15 => 0xb420161a8548ac001680c2c66088918322d080582a0f1238645a360b05422247000b42c660a83c48c19168402c150e845c002d0800c2c352430d820161a8541e397168402c351384430e40168402c350a809c322d082002c1508b8b44c100b0d4221871b0a820161a85490e001684166161a83d85ab10b1982a111238b420030b0d44e117
  | 7, 3, 0 => 0x322d0800c2c11123abc5a100b0d42a467
  | 8, 0, 0 => 0x5a10018586a0f600100208b0b0d42a117000b42003588586a117000005a10498582a116168d820161a85422438000b42c0b1a85422247169e84c100b0d42a118002a45a10018586a11700000322d080542238616841628f0b0d42a11800000322d040582a1160000054100b0d42a116001005a161a85422247000b420161a854228d70000032100b054223961689820161a85422398
  | 8, 0, 1 => 0x5a36440d42a116000b46c101a8542238700000322d080582a1a6000005a161a85418246000645a100b05422247000005a163305422246000d820161a85422397000005a10598586a116000b42065018586a117638b44c100b0d42a118169e820b10b0d42a118000b46c100b0d42a0c70014c322d080582a117000b420161a8541e397000b420161a85422f57000b5f8161a85422247
  | 8, 0, 2 => 0xb42016058d42a0c7000005a100b0d4221860010020161a85422397000d854100b0d42a117000005a350a84470246001005a100b0d42a0c7000b420161a85412247002bc5a100b0d42a117000005a100b054223f6000645a26080582a117000b4208f0b0d42a11763aa45a100b0d42a118000b421050b0d42a117000002c350a84448396002185a100b0d42a0c7000b420161a85418387
  | 8, 0, 3 => 0x3105a100b0d42a117000b516161a85422247168d84c100b0d42a118000b42c881a85422247168402c350a84470248000b420161a85422fe7000b42c350a844489b7000b421120b0d42a11700000322d0800c2c116000b4f4100b0d42a11700000322d080582a0f6548b420960b0d42a118168d820161a85422248000645a10588582a11700065522d080582a117001005a101a85422387
  | 8, 0, 4 => 0x168d820b10b0d42a118000005a101a85418386578b46c100b0d42a118168402c0b1a85422248548b46c100b0d42a118430b44c100b0d42a1180000020161a85418396000645a10040582a1171689820161a854223880031c5a100b0d42a117000b44c161a85422247000b420161a85412117200b420161a85422248000b46c100b0d42a487000005a10018586a066430b420161a85422248
  | 8, 0, 5 => 0xb420960b0d42a117000005a161a8541e246000b562161a854222470000032100b02c2a116168982016058d42a118000005a10510586a116001005a100b0d42a467880b420b10b0d42a118002a45a161a854222470000020350a84470396882a45a100b0d42a118000b42c350a844487d7000b46c10018586a117000b46c100b0d42a0f7000008019080582a116200b44c100b0d42a118
  | 8, 0, 6 => 0xb420161a85418247000b626100b0d42a117001005a10018586a117001005a100b0d42a0f71684162161a85422e48000b420163305422247000005a100b0d42a096200b420b10b0d42a118000b42c350a84448397169e86c100b0d42a118579005a100b0d42a11800000002d040582a115002185a100b0d42a0f7202a45a100b0d42a118000b420161a8541e387000005a030b0d422246
  | 8, 0, 7 => 0xb420161a8542237700000808b0b0d42a116000005a100b0d42a026001d4322d080582a1170009820161a85422397003ec5a10018586a117003105a161a85422247000b420350a84470247000005acb080582a116000b41a100b0d42a117000402c350a84472f57000b42016058d42a0f7000402c350a84448397000b4208b0b0d42a0c7000b42016440d42a0c7000b46c10440d42a117
  | 8, 0, 8 => 0xb420030b0d422187002a45a101a85422387000b49c10018586a117000b420030e0586a1170004162161a85422397000005a10018586a0c6000005a360800c6a116000b420161a85422e47639005a100b0d42a118168402c350a844489b8002a420161a85422397000645a36080582a117000645a100b054223f7000b44c101a85422387000b42c350a82422247004405a100b0d42a117
  | 8, 0, 9 => 0x548b420161a85422248000005a100182c6a116168402c350a844487d8000e8322d080582a117000b420161a85422437000005a161a8541224600100322d080582a117548b420161a854228d8000b420fc0b0d42a117000005a10018d422386000005a101a8541e386000b420b11a85422387000b420161a854183970000020030b0d42239600000322d0b054222460000020161a8541e396
  | 8, 0, 10 => 0x10c10058d42a11600000322d080582a0c6002185a161a85422247000b44c10018586a117000b42c350a84470247200b46c100b0d42a118168402c350a84448398000005a10040582a116000b4208b0b0d42a0f7000b42016440d42a0f7000b420030b0d422247000b420161a8541e247000b46c161a854222471684162161a85422248000b420350a84470fe7000005a100b1982a116
  | 8, 0, 11 => 0x200b420161a85422378000b420161a85422f37
  | 9, 0, 0 => 0x168402c0b1a85422e40168402c350a845d0c2d080586a1508b8b420161a85422387000b42c350a84448c2d1b0402c350a845c0019168402c1508b0b420161a85422397000b420030b0d422c00168402c350a83d85a10588586a1508baa45a100b0d42a1171689820161a85422e2d0822c2c350a845c5a100b2206a1508b8b420161a85422247
  | 9, 0, 1 => 0x168406a15088e1800100b0d42a111cb0005a100b0d42a0c6
  | 10, 0, 0 => 0x5a100b0d42a116
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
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
  | 0, 0 => 0xf6fc50a019540024000032643c6a1b558cf93c102c20140004006c3efd3dfebfffbff93faf5fe6abffdbff93c102c201e00040fffc50ac3954002400003af53c6abffdbf
  | 0, 1 => 0xf93c993c201e4a87306c04080194000200fffc50affffe0024006c04083dfe000200f03c00000000000000003af53c6abffdbf06c3efd3dfe1fffbffffc50ac395400240
  | 0, 2 => 0x3af53c6abffdbff03c000fc089ff92aa92baf5b2623c649506c04083dfe1fffbf06c366c3dfe1b578cf93c000c20000000006c366c3dfe1b578cfffc50affffe00240
  | 0, 3 => 0x6c04080194000200f93c000c20000000006c366c3dfebb7f8ff93c000fe6aa0000006c040801941fffbf06c366c01941b0780fffffffc3955f87f006c050a0195400240
  | 0, 4 => 0x6c376e3dff5b57ccffff76efffffb57cc06c366c3dfe1b578c0003af500001ffdbff93c000fe6aa00000ffff76effff5b57cc06c04083dfe000200ffff76ec3955b07c0
  | 0, 5 => 0x6c376e01955b07c0f93c993c201448070fffffff0011000000fffffffffffffffff06c366c3dfe1b0780fffc50a0011000000ce30500c384400240f93c891c200a4a833
  | 0, 6 => 0x1ffdbffffc50afffffffb6ace33f80c3845f87f00003af500001f85b0f03c000fc6abff92f06c366c3dfe1b578c0003af500001ffdbffffc50affffe00240
  | 0, 7 => 0x3c6aa0780ffffc50ac3955f8360fffffffc3955fffff06c366c3dfe1b7f8ff93c102c201e4a862fffffffffffff87f00000000ffeeffffff0fc3fff03f76006d5
  | 0, 8 => 0xf93c102c201c4a86206c366c3dfe000200f93c993c201e00040f93faf5c2001f85b00003af50000000495fffc50aff9ddffb6afffc50a00111ffdbffffffffffffe00240
  | 0, 9 => 0xf93c993c201c4a872fffffffffffffffffce33f80c3845ffffffffffff0011000495f03faf5fc0880049506c04083dfe1ffb2afffff8ac3955fffff06c04083dfe1b5308
  | 0, 10 => 0xf93c993c201e4807006c3efd3dfe000200fffc50ac3955fffff06c3efd3dfe1b579dfffffffffff5fd7fc06c040801941b03000003af53c6aa07c9f06c3efd3dfe3b579d
  | 0, 11 => 0xfffc50affff400240fffffff0195400240f03c0003c6aa0780fffffffffffffffffffffffff02116000510003af53c6abf85b0ffffffffe7ba00000f93c000fe6aa00000
  | 0, 12 => 0x6c366c3dfe3b578dce33ff5c3845fffffffffefdfffebfffbf06c366c3dfe1fffbf06c3efd3dfe1fd7bc06c3efd3dfe000695fffc50ac395407a4f06c04083dfea07a0f
  | 0, 13 => 0xfffffffc3955f87f006c3efd01941f87b0f93faf5fe6aa00000f6ff66cfdfe80020006c04083d9c1b530800000003c6aa00000fffc50affffe07a4fce33ff5c3845f87f5
  | 0, 14 => 0xa92baf5b2623ffdbfc030000c0001ff92afffffffff9ddffffa06c366c3d9c1b578806c366c3c7a1b558c0003af500622004950003af53c6aa0000006c3fff01955fffff
  | 0, 15 => 0x6c3efd3dfe1b578cce33f80c3845ffffa000000000001ff92a06c04083dfe00520cf03c000fe08fff97bffff76effffffffee0003af53c6a1ffdbffffffff3c7ba00000
  | 1, 0 => 0x6c3fff01955fffffffffffffc199ff92a06c04083dfea00200ce33ff5c3844002400000000c3845fffff06c376e3dff5bdfee06c050a0195439b6afffc50aff9dc00240
  | 1, 1 => 0xf6fc408fdfe80020000032643c6a1b558c0000000c200e4a873fffffff0011000000fffc50a0011000000fffc408fffea002000000000ffeefffb6af03c000fc08800000
  | 1, 2 => 0xfffffffff9dc00240fffc50a3dff000200fffc50affffe0024006c050a0195400240fe3ff80c3845f87f00003af53c6a1ffdbffffc50a3dff1b5308ce33ff5c3845fd7fc
  | 1, 3 => 0xf93c993c201e4a873ce33f91c3845f87f1ce33f91c3845faff3f93c102c201e4a8730003af50000000000f6ff66cc1941f87a006c050a3dff40024006c050a3dff400240
  | 1, 4 => 0xf93faf5fe6abffdbf0003af500001ffdbfce33fe4c3845ffffeff3ff91c384ffaff3fffffffc3955f87f5f93faf5b2623c649506c366c3dfe1fffaece33ff5c3845f87f0
  | 1, 5 => 0xffffffffffffffb6affffffffffffffffa000326400001ffdae06c3efd3dfe1fffbff03c000fc089ff92afffffff0011000000fffffff3dff1b578c00000003c081ff92a
  | 1, 6 => 0x6c3efd01941fffbfce33ff5c3845fffff00000003c6a0000000003af500001b558cf93faf5fe6abc649500000000000a02803f6ff66cfdfe9fffae56d450a4d9dc00240
  | 1, 7 => 0x6c366c3dfebb578c00000000062200005f93c102fe09fff96a06c3efd3dfe1fffbf31cc00a3c7ba0780ffffffffffffdffffe06c04083dfe000200fffc50afe7ba00000
  | 1, 8 => 0xffffffffffffb57cc06c366c3dfe1b578c06c366c3dfe5b57ccfffffff00111ffdbf00000003c6aa0780acef3ffdc3945f87f00003af500623ffdbffffc50affffe02a43
  | 1, 9 => 0x3af50000bffdbfce33f80c3845f87f0e93baf5f2623ffdbf06c3efd0010000000fffff8ac3955f87f0ce33ff5c3845fffff06c366c3dfe1b5308ce33f80c3845f87f5
  | 1, 10 => 0x3af500001fd5bcf93c891c200a42011ce33f80c3845faff3a92baf5be6a3ffdbff6fc50afd9ddffb6a06c3fff3dff5fffff0fc3fff03f76006d5f93c993c201a4a833
  | 1, 11 => 0xfffffff0011000011f93c993c201e4a862ffffffffdff8002000003af500001ffdbaffff76e0011000000fffffffffffffd7fcffff76effffdfffee
  | 1, 12 => 0xf03c000fc089ffdbf06c376e3dff5b57cc06c366c3dfe1b579d09009930201600051f93c102c201e00040ffff76ec3955f87e00000000000000780ff93c993c201e00051
  | 1, 13 => 0xfffc50affffe002450000000ffeefffffffffc50afdff9ffb2afffc50affffc002400000000ffeeffffee06c366c01941b578c06c04083d9c000200f93c000c200a00000
  | 1, 14 => 0x495fffcd9bffffe002510000000ffeee00240ffff76efffffb57cc0000891000004a833ce33ff5000000000000032643c6a184484fffffffc211e00040
  | 1, 15 => 0xf93faf53c6a1b558c0fc050a03f7600240f93f264fe6abb558cf03faf5fc089ffdbfffffffffe7bbffdbffffffffffffffffee0000000018440024000000753c6aa0780f
  | 2, 0 => 0x6c366cfffefb57cc00008910000000011f6ff66c3dfe1b578cfffffffffffffffff0900993c201e4a8730000000000004a8330fc376e03f76006c40fc376e3fff7b57cc
  | 2, 1 => 0xfffffffffffbfffbf06c360801941b078000001020001400040fffffffffffffffff00000000200600051ffffefdfffebf779dffff66cfffebb578c0000000ffeefb57cc
  | 2, 2 => 0xffff76e3dff1b578cf6ff66cfdfe9b578cfffc50affffe4aa73ffffffffdff9fffae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf4bdfbf281ff6fbffffc3060ffe01b540000000000000000000fffffffffffffffffffff870ffe01ffc0000000000001e00000ffff870ffe01ffc00ffff870ffe01ffc00
  | 0, 1 => 0x3c9930001e4a873ffc3060ffe01b5400ffff870fffffffc00ffc2040fffe090400f4bd830280016f800003dfbf001ff6fbffffffffffffe1fffffffc2040ffe0090400
  | 0, 2 => 0x78f001fe003fff4bd830fd001ff800ab6b870b2e01c6400ffc2040fffe0907ffffc3060fffe1b5400ffc2040ffe0090400ffc366cfffe1b578cffc2040ffffe90400
  | 0, 3 => 0xffc2040ffe0090400ffff870ffe01ffc00ffc366cfffffb578fffc2040ffe0090400ffc2040ffe00907ffffc366cffe01b5780fffffffffe01ffff0000078f001fe003ff
  | 0, 4 => 0xffc37effffffb57ffffc366cfffffb578cffc366cffe01b5780003dfbf000016fbffffff870ffe01ffc00ffc366cfffe1b578cffc3060fffe1b5400ffc366cffe01b5780
  | 0, 5 => 0xffc37efffe01b57f0003c993000004a870fffffff284016f800ffff870ffe01ffc00ffc366cfffe1b5780ffff870284016f800ce02000d7a0090400003c810000004a800
  | 0, 6 => 0x3ffffff870fffffffc00ce33f80d7a01f87f0003dfbf000016fbf0f4bd830fd1ffff80fffc3060ffe01b5400000078f00000003ffffc2040ffe0090400
  | 0, 7 => 0x1fe0000fffff870ffe01ffc00fffffffffe01fffffffc366cfffe1b578f003c8100001e4a800ffffffffffffffff00000000d7bfe907ff0b427cf02ffe007ff
  | 0, 8 => 0x3c810000004a800ffc366cfffe1b5400003c9930001e4a800ffff870ffe01ffc00000078f00000003ffffff870ffe01ffc00ffc204028400003ffffffffffffffffc00
  | 0, 9 => 0x3c993000004a870ffff870fffffffc00ce33f80d7a01f87fffffffff284016fbfff48078ffd000903ffffff870fffe1ffc00fff3fc0ffe01f87ffffc3060fffe1b5400
  | 0, 10 => 0x3c9930001e4a870ffffffffffe1ffc00ffc2040ffe00907ffffc37effffe1b57ffffffffffffe1ffffcffc3060ffe01b5400000078f001fe003ffffc37effffffb57ff
  | 0, 11 => 0xffc2040fffe090400fffffff285ff6fbfff4bd830281ff6f80ffffffffffe01ffff0fffffff2841f6f873003dfbf001ff6fbf0fffffffffe01ffc00ffc27cfffe00907ff
  | 0, 12 => 0xffc366cfffffb578fce3ffbfd7a01fffffffffe7cfffe1fff8cffc366cfffe1b57ffffffffffffe1ffffcffc27cffffe0907ffffc2040ffe009040fffc2040ffffe9040f
  | 0, 13 => 0xffff870ffe01ffc00fffffffffe01ffff0ffff870ffe01ffc00ffffe7cfffe1ffc00ffc3060ffe01b54000000000001fe00000ffc2040ffffe9040fce33f8fd7a01f87ff
  | 0, 14 => 0xab7f870b2e01efc00c43d830d5001ff800fffffffffe01ffff0ffc366cffe01b5780ffc366cffe01b5400000078f001fe003ff003dfbf001ff6f800003d830001ff6f800
  | 0, 15 => 0xffffffffffe1fff8cce3ffb0d7a01ffff0003d830000016f800ffc2040fffe09040cf4bd830fd01fff873ffffe7cffffffff8cfffffffffe01ffffffffffff285ff6f800
  | 1, 0 => 0x3dfbf001ff6fbffffffffffd401ff800ffc2040ffffe90400ce3ffbfd7a01ffc000000000d7a00907ffffd77effffffbdfff001478f001fe29bffffc2040ffe0090400
  | 1, 1 => 0xffc2040fffe090400ffc366cffe01b578c00000000001e00073ffff870284016f800ffc20402840000000ffc2040fffe0904000000000d7bfe90400f480000fd00090000
  | 1, 2 => 0xfffffffffe01ffc00ffc2040fffe090400ffc27cfffffe907ff0000000001fe00000febffb0ffa01ffff0ffff870ffe01ffc00ffff870fffe1ffc00ce3ffbfd7a01ffffc
  | 1, 3 => 0x3c8100001e4a800ce33f83d7a01f87f3ce3ff93d7a01faff300000000001e00073003dfbf000016f800ffffe7cffe01fff80ffc27cfffffe907ffffc2040ffffe90400
  | 1, 4 => 0xfffffffffe01fffff003d830000016f800ce3ffbcd7a01ffffcce3ff90d7a01faff0fffffffffe01fffffffff870bae01efc00ffffe7cfffe1fff8cce3ffbfd7a01ffff0
  | 1, 5 => 0xffffffffffffffc00ffffffffffffffff0003de3c000016fb8cffffe7cfffe1fff8cf4bdfbffd001ffbfffffffff284016fbffffffffffffe1fff8cf4bd830fd001ff800
  | 1, 6 => 0xfffffffffe01fffffce33f8fd7a01f87ffffc2040ffe0090400003dfbf000016fb8cffeb870ffe01d640000000000001e00003ffffe7cfffe1fff8c548078f4d1fe103ff
  | 1, 7 => 0xffc366cfffffb578c0000000001fe0000ff4bd830fd01fff800ffc37effffe1b57ff31c0040285fe0000fffffffffffe1ffffcffc264cfffe09078cffc2040ffe0090400
  | 1, 8 => 0xfffffffffffffff8cffc37effffe1b57ffffc366cfffffb57fffffffff284016fbff0000000001fe00000fffffffffe01ffff0003dfbf001ff6fbffffc2040ffffe90403
  | 1, 9 => 0x3dfbf0001f6fbffce33f8fd7a01f87ffef7f870f7e01ffc00fffffff284016f800fff3fc0ffe01f87f0ce3ffb0d7a01ffff0ffc366cfffe1b5400ce33f80d7a01f87ff
  | 1, 10 => 0x3dfbf000016fbfc00288100000042000ce33f80d7a01f87f3ffff870ffe01ffc00f4bd830fd1ffff800fffffffffffffffff0b4204002ffe00400003c993000004a800
  | 1, 11 => 0x78f00000003fffffffff284016f873003c9930001e4a800ffffffffffe1ffc00003dfbf000016fbf0ffffe7c284016f800ffffffffffffffffcffffe7cfffe1fff8c
  | 1, 12 => 0xf4bd830fd001ffbffffc366cfffffb578cffc366cfffe1b57ff00001830001e00073003c8100001e4a800ffffe7cffe01fff800000000000000000f00001830001e00073
  | 1, 13 => 0xffc2040ffffe9040f0000000d7bfe90400ffff870fffe1ffc00ffc2040fffe0904000000000d7bfe9078cffc366cffe01b578cffc2040ffe009040000000000000000000
  | 1, 14 => 0x3ffffc21c3ffffe904730000000d7bfe90400ffffe7cffffffff8c003c993000004a873ce3ffbf000016f800ffc3060ffe0194400fffffff2841f6f800
  | 1, 15 => 0xffff870ffe01ffc000b4204002ffe00400ffc3060ffe01b5400f4bdfbffd001ffbfffffffffffe01ffc00fffffffffffffff8c0000000001fe003ff000c03f001fe0780f
  | 2, 0 => 0xffc366cfffffb578c00001830000000073ffffe7cfffe1fff8cffffffffffffffc0000001830001e00073000000000000000730b4264c02ffe0078cffc366cfffffb578c
  | 2, 1 => 0xffffffffffe1fff8cffc3640ffe01b078000001830001e00073ffffe7cffffffff8c00000000001e00073ffebe7cfffe1f778cffc366cfffe1b578c0000000d7bfe9078c
  | 2, 2 => 0xffc366cfffe1b578cffc366cfffe1b578cffc2040ffffe90473ffffffffffe1fff8c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 276 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 276 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 276 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 276 then wireAt i else 0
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
  | 4 => 50
  | 5 => 632
  | 6 => 2366
  | 7 => 3078
  | 8 => 814
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xffef1048fc924b8cf0f7ee5edaf6a3c4d5ec8d60bdd80e16ba548eb2b8e91db2b77bf83db6095b16b38a4b25b105d170acc849b9abab1164a97f0ad7a903f250a64d2498a1fd7e309001bc9285c93d6a8286cdbd80d7298b805ac7307e920b887dd64d7b792b2aa77879b0c86ab147875fe67bfe59597b82551c76a2457c2272406fcb8b3bbf4b493986796f330ef09032a276db310d0e462df42df027d7ab5223f3e2261470d6db13057470089ac2ae088328ab0860fadf0551fe1d0413e3b403b07a9d00846b07
  | 5, 0 => 0x19b49f23192bbd051905a1dd1902f6ed18fdc8ea188c2d40181fb38b17de3d8717759765173dfd8716d04de616ce8c1814f47f1a14e530d8148c643c139e67a713937cb213716aa0135eccd9135e3c19132ca09a131a609b12eb3eb8110f02fd10ff72590f3a78f30efda2470eccc9520e382b640e150cd20dc0c5ce0cd33aac0c7d3b840c484f9d0b9ae3130a9028b20a83bab00a144af309de9be609235051080baefd07c841e70791ff24075a22310738760d0654900e0634f4520634a6d005e01e6204cfd7b004a091640488096c0471a38804565bf5042a7c7303d0165903b3ec510335aaff02e35e1702a6309301ece1e301b656a3012f729c01205574
  | 5, 1 => 0x358d1185356cdfe1352279fd344b91d6344035bc33b6c3d6339cf929334a757d3348182732dec13331d7be7d3147ff05311e6ef02fad059c2f7b9d372eb31f842e09582c2dbd6f402d7c4fc12c6123612c35f4782bf217b52b41bd662b1807ed2af95f22299f853629809c98297f300529348828282146d427a5d1c127035213266886e925e99a822598b2712530d48e2523160924fff00924fd96bb23e853fb23e7b83823c7e5302309452e227dc082227b765421cfe4742153d338213c87f920deb37720c3feb21fb5c7861fa24d2d1ed292611ecf59831e5dffda1e11ea3c1d94b5c01d89c0f91d0ea8721bc771ce1ae70d821ae1d0251ab255441a62b73c
  | 5, 2 => 0x5420cb36541da2c952c125f052595c0f51b7b38f51aac068515e556a502e84374e0f03164e06edca4dff9dc74de505c64dcb4e374d8def9b4d4ace154ce7345b4cdccc9b4c3ce97c4a10e2ef4a0b128a49b42efb4898d95c47f7209447efc528478c693a471ef63e46e1a30d46ad679e46922b0746827f5d46145fa7450237db4456dd65433dd06f432f7af342cf83e1425f0c9f425e91e14250385742058da93fba6bda3f2c77f93e43c4fe3dada2523cfe7c2e3c198cb93b9d2a5e3b3a4bdb3adce1e73a99b3523a7a02793a5856553a3d91c739f8b1a939dd777639831d77394b83993856cc6438118b3a37efb7f83771dce2374a5cbb35dcfa4535c610db
  | 5, 3 => 0x6a9fbc9869a2201e6961a22f688cc02966ed74926695a6b16654663b65d803e06513d22d65069d34647f0dc364348e8f642638e8640f483863e2840963cc64e063bcaa8d63ad7b2f63538a2b62dac32a62ad1860623cf4506234ebec62055a72614a35596147eb2b612af0e160bd7a1b60aec7ea600f794c5f9460c55f7e3c285f5d537f5f0c02405ea867575e50076a5df6ed785d4ff8a15cf5a8415cdd930d5cd8d9ca5c87888b5c7552815c65dc675c4a16e05b4201b95ab95ff65a01d5de59fd3e0a59b4423a59ae44fc598867315957e2cd5946b0c5592386c25849aef3583ccdad57d396ed572d9bd35725a39d56dab2e0564dbbce5513a8725456392b
  | 5, 4 => 0x8410861182b714e38297689181d9e613818c0c5c818b225181510dd6814b584d812ee35e80ee456880de9fd2808d6dc6805ac7307ff32d7a7f5f1bc47f3dd6107f362e697e61ee827dbb40b47cd81abe7c07ffc57ba22f037b95ed437b4f5ce17b480d637af9f20b7a0b575b795cb43f78fb696478d6bc6578a3e75c7849dc9877c93c8676b974a076a73486767e657875f1650c757ef942757817127564a8d3756177af74ed641d73b1d37d7393fff1738a63c07365332a7335712272be5b6b72a3412c716cb57a716526c37160723a70e4fd277044843a701473dc6f64a5156f2dc9336e8e01b56ddb9c206c7894106c29bd7c6bb399ef6b545aba6b467a1a
  | 5, 5 => 0x9b8697c69b2070419b168bb79af6def59ac60d5499c98e4799739d6c99734885990787d598f469b498ce4ab5989b5cf49875599597dbe10d97461930970a572296eb679496830e209660f23896525f9d9633cab49626373095d2784c9576fee694e609ec94d8282294a70303942a70e9940ceb73939df64692458669923b8cd89197aae0912ef08e90f756b09009edb88f69f7288efc47878e43a55b8c7cfbd58bca61488b9dbd478b6cb4cd8acc4db58a9a463b8a5fff5c8a4a52ce89fa932889a4d64d8992964e897af2388903c0d488f3d21c88df6136883388ba8809d89e87c5d91987a42cf58776197386642505864012e4853b8e98851fb340847e35b2
  | 5, 6 => 0xb4f9c65bb48430f7b4335ba2b411af7eb40dec7cb3e3854eb24557acb1a91121b1777d3ab104d0ceb103b5e4b0b2b808b0a52461b07e089ab055ad29afe6c650af7f6a04af29750eaeacd293ae67edabadf98ee5ad912f91ad0b9046aca4fb59ac08193aabcc459dabc3c7a4ab69bce0aa8960bfaa871691aa410ecca9d6afcfa9839f85a8efa851a7fed1d9a7ee82ffa68f2407a68bbbc4a664f517a638ea5ba5ab70dea517c468a4fb168fa4a48c63a48764bca44fc41ca4141b14a3c80a80a35bbc27a3554ac6a33c6970a2ed7062a101d2c49ff765b89fd1cb629f499dc49e85bb569e6cfb259e665a629d2534519d1e0a119cf934ed9c59b4c99bde9c42
  | 5, 7 => 0xce8a6d84ce7ab9fece4583d4ce366bffcdd14db6cd7742f2cd2849e4cd1b4fe0ccb3ff43cc45ffbbcbf64049cb7236c4cb42f610cadc0685ca013d92c9e3ad30c9a52c07c9617728c8edbd0fc8c73752c896df2ec804b959c7c046f3c6ee7d27c609e95ac5575772c548803ac5386a07c48738c9c464cfa4c44383eac3e61b16c332954cc31e2f14c2d26c9ac2ad3ec2c2a45192c174c1bec15723d6c0d51f8dc073e074bfce23eabf2b3123bef7ebbabee35a5dbe577618be3a6630bdd6eec2bc23a11cbc08021ebbe26c92bbb5ec7bbb69ca10baa6393dbaa45229b9e03eb8b9a7b0a6b998c4bfb9539f42b7a5d452b714d97cb7041a0eb6b7d557b5d896c9
  | 5, 8 => 0xeab2bb2eeaa46540ea10faafe9912064e936911ee92db74de7da8330e79d7cbbe6bdf65de69e66eee65ba7a7e56c4cf8e5289819e455b71de41e1d3fe3dfca03e3d29850e3cf18a1e398cc5fe2b0875ae2ab1c3be20f883ce20d761be02c0da5dfe37957df600d85de4fb068de31272eddbd6bc4dd511d6bdcfafcf7dcf2b70bdc1a98abdbf1a928dab7b909da315413d9762efad952f8ddd93d6403d85aec47d74669c8d7074c6dd6752b0ed57f5f5ad51ed474d4c43a41d4c1f013d4721edcd4150bf7d3ee2494d3cb1163d39a4cf7d35a061dd341c05ad312db77d2f42819d2e78c97d23fc08cd1da3e9dd115d342d0a6c08bd07573bdcf45929dcedec665
  | 5, 9 => 0xffc12346fef364dcfe752e6afe378edbfd949815fd52ffa1fce2fb4ffcc7cddefcc50c4ffcbd3b6ffc258c08fb756ca0fb3ba4d1fae83c87f9ee138bf9ebae8cf8ec6f62f8d2376df8b79f6cf8b59380f882b120f857d3a8f82ca80ff8100c25f80dcd83f7f59804f7a71911f667f5adf63119cbf5fd6362f54f7b0df4d647a5f2da6153f2c9ba3af27ae629f251cdf0f24b706bf174906af043f211f01d70fef016e7e4f0156747ef872135ef6cf57eeec17af1ee00655bed0fc2adecf7ba2cecd3f832ec7297b8ec23e56febf255faebe34e97eb538df9eacf3acdeac5b49a
  | 6, 0 => 0x6acc70d0684843b0676a09906413b620611a3c705f6a9d405c71cf805948bf50546b323053f3f980534777c052ba74405027edc04a0d2840488104004715b980468a34704304f04042643760406a13403fb30c603f4cc3003c7f61603c5cdf7037ae0ce037198180343d313032627e4031460810306fda902f6ed1402c2733002ad5b9e0294aea0028c66c00275e4ca0266d13402459cfb02330b2c021e56b0021522e5020d2580020b623c0207ae4701ef564d01d84c3901bcfdf401b79ac201a77344019e02d70199a63901966428018e00230189f1c101637667012ecf7c011a8e440112d55601078ac800eda6d000c3d5e900c2068600b6e349009a84af
  | 6, 1 => 0xd2039170d17dd8f0d0be47b0d04e8650cf5c5bc0cbbc4f00c8b94d40c0e0fa50c0666f70bfa6f940bf9e00e0be3b33b0be04bcf0bcaf55b0b7d72f60b732acf0b66d7320b4f83da0b4757a70b170a1d0a5e03e80a5041570a417e6e0a3f8a8f0a18a7790a0ee6d009fd7be209de9be609dc5cd609aaf7d809a6377e096f77bc094521e0090b0f5c08fdb1d408f12b6408ec9b7d08e9ca8408d7f62e08b08ac808ac8edc08a5139b08a2c07208a2a726088681de0874fa0408655c30081cc235081025b607e51a8007dc8d9307ca75fe07aa1f38078dc57a07666b690759b96b0753819e074d21240730fc2407294c5e071a76ae070c832107077f130701f293
  | 6, 2 => 0x14913c2214759d3e14305c34141724b913d57eb913c54a6a13b9e92e13b95d69138694dc1309283f1304c387130331e312a4e88d1296d076126fff011260f695124d31b312394fe712386523121565aa11dbd7f511ad5c9e11ad3c53116346f31138a9cc112a7b0210e6c62310cbe150109dff67108d2ef010860b391068ae40102038f21011223c0fe89f140fe851420fe792730fe3dece0fd632940f93597c0f5d3dff0f4b40d70f42577d0f3a34580f2141d90f1280c50f0f0a780f0b03a70efdd9480efd143c0ee08da60ed2bb880eb1c4d80e9f28ed0e9e4c7c0e23b0230e2146200dd0c8000dc1b7740db269000d8e464c0d60b27f0d4d6f8c0d3d612e
  | 6, 3 => 0x1b82429f1b602bda1b590b471b47bfb31b0a4e351aeffb091a89bcee1a78fcc61a78208a1a76fb601a62b73c1a5d94531a4784d61a43a07d19ddfc0519ca6c9319a62857197cb106195fbbdc1954eb2019480892194330db192a78991907d784190141ca18fca84818dfaf2d185d48341823fdfb180b7e8017fdbffb17d2e62917b538a9178ad1c117824ae81754fb2d17400e6517380b08170dad93170b83b116f9cc5416cf6f1d16c2fded16c1a858169baba016722eb01651745f163b45501607b17515e2b5ce15b80e4515912afd15899cf3156d14cc156c4b45152a424c15236ddf1511a0eb14f8d9e714dc059c14c27d3214b6735714b2448214a3ee8c
  | 6, 4 => 0x2336b210232adf0222fae07122f1403122d3c4e022c3483722afdc65226a02232252546522410eb02240bca322235559221d5aea21f9ab6c21e1f29321cfed6c21b5e930219f31832177cca02108114020f7803e20f51a8220d921aa20bf88b920a66a04207151be205a1e9720421455202509292020b8961ff2102c1fe10dfc1fc43c0b1faadf111fa2bd9c1fa1358a1f76f1bd1f3b8f9c1f159e9d1f109e6a1f0f08451efc13d11eccc1a71ec1402f1ebb37f31e6218d31e54f8f31e3a4f791e1767581dde58651dd409141dcd08b61d89c0f91d597ab41cfb75151cef19921cc7996b1cbd6dcc1ca773201c7a2f281c365a0a1c3066091c1c36871bb9f6c0
  | 6, 5 => 0x293216bf2927fcc029050fa028b2bfaa28a0bacd2896fa24283f2e5f2825e8ae2819579927fd23ef27ded55727d235cf27cc311f27c49f3027b1df6f27ae63a527793eb827414c22272f3c1c272ba4ae26ff986526ec7f5126ebfa1426e0dc9626d4f2af26ca321126bc1e932677f5752670e18d266854a5263dd516261aebec261485bb25ea6bbc25e1dcf925d0d76525d095f6258866e02582335c2537a88a25231609251f965524c5a89e24b62e0924b2686f24a4975c249a192e2491eaf82479b087247056662451cd31244909d72422a8f724163a0f240803b823c101ae23be652f23bdedc823b0cb1a23b001e023af2d1f23900c06238def80235c8fdb
  | 6, 6 => 0x2f34a1592f32c0b02f20e5412f1612dd2f10eff02f0f0cea2ef436ab2eee73662eb1aa0b2ea4e1e72e77d4502e70b2682e5e27602e14f5cd2df11f4e2de772a02de6fcf52d8882372d8840862d8527902d745d442d4461a42d3300472d183bb92d15f4f82d02c8e62cfd23042cf455292c7c7e992c5dc7692c5c9cfa2c262d8b2c10dc1f2c0eaef22bffbc0d2bef8f572bedc5d12bbffcc22b837ef22b7c47e32b7558352b69d1b02b6732772b6622e12b209c402b0b37e62b041c0e2b02b9b02aec352c2abf04d12ab80c9a2ab3b9702a909e762a82d6942a456c842a302b152a27da512a2506ad29f5a19f29ebd66829e282ee29c7ef4a29908fad297f9768
  | 6, 7 => 0x34bd92e334b4466d34a9d209349ed9ab346e7ca7344f24753445420a3437d0ce342aec0b3416d4c8340f12ad33f5da5a33ebb7d433e95e0733e1110033d73f5933cd512c33bae2b0338f9c8d336be9a23362427633488ae733221f5a331a4996330d1b39330864a333063e4432df750632bd4a7f32b3f367329da0e53247f1573241a6da323b0b083224bce832237de3321ea84e3202528031ee409231ed208a31d370fb31b5d68231ac711f31ab2b3731a6725631a1591731991d6c317d9420312006d7311e6ef030fef36530c0787730b17a1b30ae2a2e306facb6306b76aa3069f7d23026382b301711db300cfbec3007407c2febeec92fd926202fcf6577
  | 6, 8 => 0x3ce2c1c13cc117773cb986ea3caad8833ca2e04d3c550ae83c1297413c0fa3663bda3af93bcb14833bc2ff183b6c5d803b68b8a53b6839d33b2cfed93b07d9ff3b058fd13acfbeec3ab7c6a73aa679763a90e6593a8fe5f33a7d0cb13a2c87283a232ac43a231f303a071de9399e07e6395acc2638e746f33866936b384a892f382bf0e738118b3a380dac10380ac51037fb9e6737f8e3ca37dce1cd37dbc6c237b4271b379eb10f379a7acf378c92613778b07d37597300371992e83710fda0370d9d4736db4df636bb4136369c1b76366872d73630fe5036187a613616cd5c35da0ff03534f1c4351c8c7934f1613b34d7987034d4440f34c839b734be59bc
  | 6, 9 => 0x43ef78a543c3f652439b98c24384d7de4364136e434ec7d4431e42e342f96d8642e842e442d4bebe42946aed428fb3004272e4f1425fff304258771c4226a3c44220ca72418b681141817bd4415bd834414ed7b24141cdca413e70a0412fd4b24106634d40e197bc40da47b940c8b7b04091faa9406d88fe40563f5740442f37403a578440369ca640205e74400292a53fda6fd23fda07963fc476753fba1ba73fb33d2d3f79ab5e3f25fd303f1c86963f17936e3f082ffe3eda5cc03ed9f6373ed51f7d3eafc8fd3eaaac283e9b161b3e5a3c6f3e3dee5f3e3a52983e2a0bdf3e18af223e0c5b553d662e2e3d5e8c3c3d5881f43d5352743d107e5e3ceb8ce1
  | 6, 10 => 0x4b4c50e64b4258e74b33850c4b22cb694b17779f4b12028f4af6c6284af2f8564add2e3d4ad5ff744ad58f8e4ac5524f4aae40df4a10e2ef49fc4a7349f37a7b49e5b89349d9b73149bc721349b1cb3f495fc0b9492ab7df4901556648d4b6734897cb42487cd4fe484d8f0d484079774834bf57483087cc480a7ca447e68fbe47e277a547c01d564788a46f471703eb46e70821467ccdff467a6960463ab6cb46340cef462d90734623f9224603249b45ce203a45c9a08d45c79f4f45bad07e4518752444fb78d844f2efb144d4f97c44d41dec44b1e9d444b02ea14483273b447804ae446341a4443f3e914438ff5c442a866144288dda4412b24f43f2dd26
  | 6, 11 => 0x5237fd71523308be521a212b51f5d0c051e93d2751e6ac3251e1d39951a6fa2c517c25a45163454d512ab15c5108d17e51030ed750d1976a50c6b76e507e37c65024daa14fe171b64f682d564f4fe1314f4086594f281bae4f24c0d24f029ee94ef7abef4eed08cb4ec8e2be4ead78184e838fd64e7e6afe4e7dedf44e61d7594e4089b24e2c80914e2186b24e1138ff4df6ae644ddb7f4f4dd3fdb04dc2e3df4dae61a84d9bc0044d893c564d2f51d14d2c71c84cfc15214cbc9d3b4ca413f14c95892d4c8eec2c4c6311234c60e5d24c52f2964c328cbf4c2a5e014c0ac6ee4bfe30b44be42d0d4bda912e4bd248a74bc8c95b4bad4c724b65ef3a4b63544d
  | 6, 12 => 0x58285f355824536e581c1f5258163691581531cf57d1018357c799135798222757719e97576071865738c8965700e2da56e9f22a56bd2dfb56b7581b56a70ed256952798568825215634f12255fba6e955e3f0b255cac03a55c1c0ea5594ad8a55909c5b558bc61f5553148455491a12553d3b32552671575520ae91551ff1aa55164c9e550f95de5507ba2754ddd5c454bd4cef54b2563554a794cb549a37de54990dc15498f5ca548394bc5482cecd547f1e32547a566f5455960b540b3e6553e82ec453df5a6353de15c253d84dea53aedf29538971dc536973ce532cafce52ea233e52d91422528d92955289ed70527d32c852725465526f0ab7525a668a
  | 6, 13 => 0x5e8e43e15e8567915e71edac5e53f9155e3875b65e21240c5dff2b7d5dfbf0725df90cf75d7a668a5d574b1e5d4a288f5d4679365d2853805d244aa55d16d4965cc958d05cb5c67f5c864f935c82045b5c63b4955c5e627e5c56efb55c17e2625c0d382b5c0070455bfa90675bf99e595be2def75bddb90a5bd9a4ff5bc9143d5bc465f75b6ea1bc5b56e11f5b2429ec5b2407705afb7d2d5af553c25a9f64b25a8cf5455a74197d5a6aa0cd5a592eb55a2e771a5a1a6a6d59e6d5b459c81e8459aa387f59a3a1fe5997d5bd59730078596dc3065949cdbf592f102d591842075907a07058f800e358f4281158e26fda58c0334058b2add2589c696558606d3f
  | 6, 14 => 0x64c16e0564b94b1364b36b19648b14db6489d42764666653645ec1ee644eddd3644ea833644948a364416f2564315e3b641b991163eeb52163ed0f9463df2b3263d7e43263cbb92963c18f1763bd456c63a642ab63a03fda634d861d632432d462ef1dce62c0e292628562b1627fba536240c5896232c1f3623008b0622f9513622561c8621b9241620af97061977ae5617de8ba6168aba761598eb961419fea61104c1e60f82c4760f78e8f60f4640f60d92f8f60ab6dce60986e94606f70365fe439715fd315455f841bc15f73be9f5f5d537f5f577ebd5f51d0275f49797c5f3c4d2a5f0c02405f0b8f8a5f04676e5ef9333e5ed9f0ef5ebc136a5e95abf0
  | 6, 15 => 0x6a7b3be26a59fab56a5676746a384ccc6a3445e869fca1c069f7510069e86ee769d154e669bea27c69ad4ed069904ec969816d4e69783aee695d134d6953735469199c6568fd21fb68f7e8a368e217c768b13b6668aef262689f661c68893cb9687abb026858fe116852c104684e33ab684c99be683a16076814a5416813de0a67dc281067d9054d67c515f967b9e1d66794245967935b766787a05567592818675722c36709bfad66ece1eb66c7fc9066af06e666aaae0e667e8e9f666ea312665db8946657e15c660f12ec65fd919c65e69e8665e5bbfb65d803e065c7f1e1657deb1e653e4fc2650ee1c16502639d64ed359d64dc587464d7415364cc0c2e
  | 6, 16 => 0x714e449b70fca1ba70e9f17d70d3c87070cf767470cd048970bad6a17098b96c7095eaa67075260d703ec3cb70223ba4701d6163701686607014f6586ffb49f96ffb0eec6fb3177a6fb2c4b06f48734f6f447bc96f2f83ae6f2dc9df6f21085f6f0fd2fe6f0d44416ef82ee86ef7d2ed6ef5db166e89a2ed6e7e3c016e7cd8f56e7097356e0116306dd887cc6dd672446dbdbf916db8c31e6da70e656da16e7e6d9dc1ef6d923d8a6d89a1566d5022df6d1dcb976cb379da6ca464536c9bbb416c668e6e6c6022366bf2d6b46bd7698e6bcf3dbd6bc0ca006bb166576ba6c6016b9d34526b565c8f6b2822246b24868a6b02e5656af09bdc6ac908ee6ab4fb56
  | 6, 17 => 0x78b94480787c59aa7871ec1678573eb5784e38507849dc98783532957816388a77efbb2077c00be3779143247781b699776e750a77608325775aa8137758dfa4774ac1447742eb4076eb3003767f0d8f7650531d761a10a876066d9475aa92f975872a68755c77a1752cf137751807bf74b4900574b2e9f9746eb7fa744fb4fa74297a2b7421e40e741fe6b774101d1773f2e4d673e89e4d73c1c7b773a0b8e67382772d7346f4897335712273294960732272ed730c9ab272a5f54a72938e0a7259fb0872443b067237ca7c7210d85b72009de37200265471ed31e071d95e1171d4d97a719c5cc8719702c27193078e717bbf82715990a8715776677151fb6e
  | 6, 18 => 0x7ff33fb47fe568997fa925a77f789d4e7f5f1bc47f57a5c77f5540ab7f368db07ef0da1c7eed2fb77edee3e07eba48d07eb11ad17ea8113a7e6d65f27e5ef4b17e42abb17e237e137dff91117de9a82d7dc4607e7daaad4a7d9c1f637d88b0917d660ecc7d3075cb7d28d73f7cf4900e7cf42f847c8793d27c2cfebf7c26558c7c1550137bfda14a7bf496bb7ba55bcf7b5eaecb7b4b0eba7b4230977b3709a17b1e66fb7b101f467afe3dbf7af73b2d7ae482907ac203ee7aa884b77a98c0657a7ed6e77a391f217a27ec227a276aef79f0b67479e394637981de597971b7ae795d8627793ecef7793dee5579356a1279235654791b32f678d2fb0878bda24f
  | 6, 19 => 0x86306109860ae9b1860824c7860042dd85e2259285d1ebfb85ae688e859fa3f7858fa4cf85861d9c85852a56857f04af853b8e98851636ca85050a0584fccbd184f7b41884f3708f84f2466384ec500784cac8a184c6da7484bbc429844e4b9b844379378434d71c841d008e8410861183fa9a76839f483d83965a77836ef760832c45848311e77b8305f29982f6ba6082d742e782beed5a82b70afd829b46c18277a72f8244a11a82435b528228a2148226725981edd1fc81e4724c81d6f17981c5e25d816845138149f07681446430812b75a181191fb980f9d41780ed631c80de2a4780d3cfd780af71c880ad4d1480a7cbcf80a656fa8030200a802b979e
  | 6, 20 => 0x8b95311e8b89d04e8b66b5c78b65cf2a8b5003878b3001168b028d518ae7795b8ac263778abed8728abd48518ab8026f8ab47faa8a645ec48a62581e8a4a52ce8a409d928a29f6ed8a20c3228a04a16c89fc87c789f5a01189ea70d589e5011489cf2dc889c6118689c2e205899850d4899157c48990c7848965372889191e2e88f9470d88f6cbb788f04fc288cbd9ee8876af89886528968851a8d88833f8cf8833a49e8825b57d881498b587e8ed2d87e7f31387bd6c2287b0c67a87af156987a42cf5877a7692877576538748fded87371274873705b6871a86e487186c8f87051adb8700d75586dbe9dc86d8919186c2c81886c137b3869f917b8678a038
  | 6, 21 => 0x9619b686960bc71b9573b05495640300952ff8ff94e319db94b1cd8f947ecb4694176ed79400ddff93d4fd5693cbd71093bb99a093602627931672a692ea469e92e09e62929dff269290d8f19275e9ea92452a0d924080cc922447b691db2e5091410454913d09c0911d99af910b025f90fead5190fccba190baf872909086298ff0babd8fd3dfd08f4a84268f4298d88ee07a6c8ec463908eb10f718e6f71098e634d4c8e1081c38e0fecd98dfb1a338df135a98de5aa268db47acb8d8289438d50ded78d2904c18d25c1bc8d20a1288d15b6998ce94ede8cc7fba68c846d618c613eae8c4df2778c46b2778c1a4fbe8be231c78bd396538bcf13a68bbc844d
  | 6, 22 => 0x9d13f6189d084f2f9ce4988a9cdd57e49cb60ac99c981b369c92a6179c7f14889c73539c9c10ff0c9c09233c9bec189a9bcabf409bbf1e349ba8fe949b9b4bbc9b88897c9b52c46a9b28688d9b1fd6a99af82e619af1e63a9ae2c51d9adb48b79ac92cf19ab993ee9aa270b39a77030b9a44056099f1a87a99e4e11999dd1caf99a3948e996f5cc0996665b69960c1fe9913944d98e2cb07989e750f989d449998940abd97f30a1d97e4b6de97c2bb3c97bd195a979c09da977fb518976b5180971aaab59719abe997181c849708b47996eec50696e3ff0096d694c396c52b7b96b4940596ae59c69680f294967c3e0c966bf0de965d3b0c962ff4b896226111
  | 6, 23 => 0xa3934aa5a37fc76ca36f55d5a358b28ca315f8b0a30610f2a2d77513a2c9265ea2af59f2a2a8f40aa2a481b6a2962cbda2113e6ea1e865ada1858a48a152f568a1383e26a131fb1ea12fb59aa0ffa746a0d7918aa0d5cfb7a0bda237a0bc2fc3a0a9dfa0a0a35d58a07cfdbba06ff038a05031c3a048e0fba0445690a02375eda00463309fe75e029fe63a389fda1f849fc63fd09f6dfc6a9f5d7b689f46c2b29f0593d99ef88e6e9ee9d86d9e91c1fa9e803daf9e659cbd9e552af89e46e58d9e4466d29e2dbe589e0f4baf9e021ccd9de416659db981d59daa3b589d8eef8d9d82eb1e9d6225b19d546f1a9d51dc689d41f5dd9d3c7c2a9d2311029d1d4128
  | 6, 24 => 0xaafcd34eaab832bfaa986526aa96de8daa939139aa867371aa807e44aa2b301daa2905dfaa17dda6a9c0c09aa9a8747ba9a03f10a9927f49a98c039da98398f3a982fc65a97a21bea96357c6a952cf6ca902b10ca8e48a6ea8da9847a8c65fd7a8afd1fca86eac94a83f7268a813793da7d7d792a7d4704da7a8a46ba781b956a75edae9a7563b64a73e56e3a705aa9da6e8966ea6e3ac5da6d4cae9a6d46086a6d43dd1a6bfedc6a6acf438a695468ea664247ca65dc014a6393b7ca5f44712a5a400d4a59cf55ca54b609aa51cbb42a4f182c7a4e0dc78a49b9fcaa486afd4a452272ca4417914a407c672a4030eb5a3fec5ada3e6bbdaa3d4b2c8a3d33496
  | 6, 25 => 0xb30eb15cb2c365ddb2c098b4b29c3eb3b26e22b0b258d772b2579eacb2313bf3b205db15b2012a25b1e70a32b1c26c4fb1a27f24b14e3a96b0d2ee23b0b198b4b0a6d5a5b0863ee7b05482adb03ee8f2b01dbf0caffe40eaaff42df7afdb62c5afd51882afd02685afcccb0caf758111af59bff8aedc791aaecbdfe5aec5fe5eaec51220aebd1684aeb1757bae447402ae166cb9ae1547fbae146348add2b7daadb895a0adb48d43ad8dd399ad7ff544ad082274acf4ff6dacd99b96acd73aa3acc58881acc407ebacb8dd10acac4dbfac990b93ac8a3468ac5babf4ac2e4934ac2cfbc6abea406eabae7fa9abae1b32ab9bc991ab87260aab69bce0ab197d44
  | 6, 26 => 0xb8f3f982b8f3dfc6b8e3b7aab8d11657b899acdcb87aec77b867554fb864c947b8638784b85a074ab84c6fa7b8452d75b8200932b81d72ecb80c6269b7f2d2bdb7c85f62b7af1ddeb748f89bb7404196b73f7996b73ce0d6b6ef700bb6e06a17b6ce55fab6cd093ab6bfc3eeb6b7d557b66e73b4b66c0e22b66a3963b62e00bdb627b2deb624f4e9b619f14db60e6fd5b5f8d906b5d896c9b5b811d7b5af4dceb5a0a8acb57efb84b5766867b50e6923b4fff566b4c345eeb4bb141db47f3681b473ff79b45c0315b451dbfbb44333b8b43e90e2b43d0b20b4346eecb431cdc8b3e7946db3b64dbbb3b19fc6b386871bb3755a18b3635f2eb34fb997b34e8a66
  | 6, 27 => 0xc051ece4bff6542fbfef41aebfb47d19bf890cfdbf1711e5bf15d541befce039bee9be5fbee53345bea60980bea5a148be9e9604be97e410be80d9aebe4ce0b6be43ac27be3027a0be2af0f9be226d99bddbc1e5bdd828f7bdd5cb89bdace158bda809e5bd880029bd562d9bbcfb20b3bce2c24dbce10029bcdfe44cbcc9593fbcc6ca82bc9e6cdfbc975f03bc84891dbc7fd5f9bc617f9bbc55608fbc43292ebc3c211abbfd1eb7bbdc6d40bb9c096cbb95a876bb718920bb61beddbb3f51babb217582bb1404e0bac0648ebabaeae8ba935bdcba8e5944ba71a744ba6900a8ba14f123ba04a7adb9f2132bb9d13c44b9a5552eb98347cab948ff6bb91a75ee
  | 6, 28 => 0xc5ed8569c5c23689c5a94a55c5a0f33dc597fd4dc586be57c56c2a25c554b594c54fa1fec54ac965c54aba30c5302df9c5277075c4dd4a35c4c52727c4b4c926c4b1daeac48d5a1ec4773a69c44f4aacc446ecf9c43d79f7c42fad3ac410fcb5c40b95cdc4017209c3da712ac3d7ebcbc3cfca56c3cced18c3bd291ec3b248d3c35cd344c340b0a9c32fe1dac31d8c9fc315fde2c306a09ec2ec2cfbc2eb25ebc2d474bfc2ced4d8c2cb2849c2c9ef51c2c6f036c25e6102c2145485c212266ec20c70eec1e04739c1ba8e9ac1a208c3c15563f0c129a47dc114dad1c11139d2c11115f1c0e13d4dc0d42c5bc0c9a5dbc09d3170c06e498dc0670c18c054dc0c
  | 6, 29 => 0xcde1d34ccdceff37cdce6aaacdbf1ffdcd8a42ebcd7742f2cd6298efcd57bfe0cd507a41cd3c4352cd2f9a87ccdd72c1ccc374d6cc7865a1cc5d37a1cc4a718dcc3556b2cc1ba39ecc180df5cbdb705fcbd8e457cbca19e4cbbbba8dcb8e8251cb6057d8cb557daecb1fca7ecb050dc3cad7f953cacd73e5cac99817cac4a9d2ca38e79cca2113baca04e4a5c9e1f65fc98f3eeec94fd500c946f006c9326b1ac930d39bc8a0763fc83a010cc82dc40ac82c145ac82858ebc81e0f46c8114838c7f97e66c78be7d8c74cc8cec72722c1c71a983ac6efb5e9c6ce74a5c6bbf3a6c6a925dcc697072ec690362fc68c9066c673572ec66e9dcdc634b00fc5fd5e6b
  | 6, 30 => 0xd516bdf6d50d5fc7d4ea322ed4d83bf2d4c7d880d4b37981d3fb8e72d3fa9666d3de812bd3c33da0d3b9991fd3b72c47d37e4266d2be2349d28cff5dd2567434d25134e2d23cd33ed23c6c30d21f958fd212b114d2048079d1f9833ed1ca0c52d1b8bdd6d18e0737d188ea6cd17f2f3ad16f92aad161a9ead1404a03d12a5a5ad1281893d1106ebcd0c9fd89d097e5bed08d3d72d05b0086d054cd02d042f14ad03d85a0d024a187d02193dacff22ffbcf8e375fcf66d5c0cf5ce3dfcf55527ccf54d149cf3346b3cf1e1ccecef5429dcee2fab3cedecf5dcecc531acec23a51ce93bac3ce878036ce7ab9fece5c1ebbce4780a2ce364cb6cdf26214cde9d44a
  | 6, 31 => 0xdc7f99c5dc6779cfdc28f74adbfa1eb2dbf2a07ddbdbf84adbc2ad01dbbfc7bedbba730adba7c0a0db7cb3ecdb4eddd6db414e5bdb3e3953db38500bdb2d20cfdb2978badb2516dedb19ed00db14fa30daf82ab4daecc8a1dacbfef8daac6b09da7fcaecda7826adda0a0c4fd9e92a83d9c10d0cd998a04fd96b72c5d94a66e8d9365199d933dac3d8f7f006d8e8c3d2d8b8fb3cd8b2f1a5d890c206d87d2b88d846f6ead840ff80d803420bd7c8ad1bd74f183fd73d0c15d730610fd70b6360d6f8c731d6f1cd1ad6c4a5cdd6ba73f5d6a9c293d6a89e23d66bb3abd65a4e6ed637c657d5ddd18cd5b426d6d5aed646d5ace93ed59242b5d57f5f5ad51a3e9f
  | 6, 32 => 0xe2f191d6e2f01139e2cf838ce2afef9de2874929e279bda6e2714ab5e26d1475e25e4431e23a781fe223aba5e1f11c9ce1ec2c8ee1d33623e19c24e3e197d42ee18b98f6e1890ceee1425c4fe123e244e110806fe0ec4866e0e0f111e0e0cde9e0b67639e0addab3e09fd58ce059b559e02ff3abe0232a66e006af77e002875cdfef261fdfda6ceddfcd65aedfb399f6df818e13df7730c0df41164ddf3acee8defd2283def0485fdedecbc2debdf889debbf7adde8d7c56de34dc1cde0220bcdddafe49ddb8456eddb38186ddae6660dda9e4bfdda05e8cdd9c8fd0dd95c749dd7f0f32dd3b3859dd372227dcf141f4dce544b4dcbbee1bdcb5cdc8dca52eae
  | 6, 33 => 0xe9c7d2cbe9bf2a3ce9a7b923e988f69fe9558739e933df68e92497e1e918fe3ee8e4527de8bb46ede7efa9bce7ec94c7e7ddd5f1e7cfac1ae7b55b67e79ec7e4e7809d4de727a48ee72622eae707d935e6e4c329e6df156be69107cee68dc20ae64b0009e63ef726e63c5419e62d0fd1e62c13abe62b5752e61d4614e6153a30e5fc83d6e5d1bc71e5c01c36e5b50b45e5a25892e555901be53e5ff6e5168ad3e4fe499ae4df2babe4d01938e49e20e8e49d4e8ee491efd0e4901b04e477fe61e475ceaae470a18ce458c67ce45732d2e4537e72e42f43b9e3f26b1ae3ecc3a1e3bdf79ee3b79f83e3ae96f4e3855d7fe33d5333e31e9c03e31e2132e31d7194
  | 6, 34 => 0xf101bf17f0fba22df08df28cf06f4207f03d4cdff000f760efbda541efaa2decef9fb641ef9dc590eefa9d3deed0fae8eec2124bee964f4aee82be37ee537201ee2007deee0978d7ee090e23ee017f8cede7ccb3eddacb30ed97463ded8ed275ed8e79f3ed7f987fed5c0c4ded457e97ed36436aed2f78c8ed2f4065ed2b10c2ed28a563ece75be3ece4cef7ecd5ff28ecc53576ec957464ec8b2f7eec76bbd3ec4582deec32c84debe74499ebccb287ebb23102ebace15feb96d944eb967318eb7f2e56eb5d5b12eb4cd050eb327d9aeb2a0786eb279113eb1e8836eb12b305eaeab617ead041f6eaad0d2aea5425cfea389ac9ea108035e9ece982e9e2f3f4
  | 6, 35 => 0xf950879af94acfaef93ae1c7f919a8dff90f9e44f90f50c2f903a508f8dc0989f8c1afb5f8b59380f8b2a011f8979d4bf7f8df4ef7ceaec7f7ce64e8f7bf73ebf798a245f7560a7bf74c4d7af7258c3cf7052665f6fa5172f67fe618f67f791bf63119cbf5f7b50ef5e49c35f5d2d55df5d0c3b2f5c95fcef5c530e4f5be0809f5adefe4f5a06294f59acad1f597ebf5f580da85f5296bd4f4f00845f4d983bcf4b14b4bf4ac50d7f4a369dbf49d329ef461dde0f425f4c8f419568ef3924982f36ed581f353ee68f32bbe76f2ddf09cf2d68140f258e8c8f250775cf22f978ef21ef026f2193e2ef20c17daf1cb575ff1630055f15ac567f14d0306f13e6566
  | 6, 36 => 0xffd1faa8ffc5cb80ffade49eff745bbaff59880dff29031cff240698ff1a0f1cff1222e5fef73d3dfee8e2c0feda1b6efeb969f7fe9f9db8fe82de8dfe8178cffe80f1f0fe80339dfe4eeab9fe434a73fe11f0c8fe071c3efdff4974fdf3c631fde905a2fd76da79fd5e64a2fd4fcc6efcf0cb2cfcbcdc33fcb945d8fcadd29afc42e37efbfc1191fbed5420fbd5a87dfbce3d47fbb3c44bfb95ce16fb76b0c0fb71033bfb6e1384fb4e554cfb25e251faca5bb6fac0816dfab10a9efa93a30afa861961fa71bbcafa6edb27fa6ca916fa5c6d5cfa1cc2c2fa1ad21cfa131ffffa0f9c6efa09a0ecf9fab554f9b4162ef9a47b37f968ade7
  | 7, 0 => 0x4b681e70488b776043df0e5043d33b9043874a3043502bc042d20380429783904186bdd0408974203fe5f7803f28e3f03ddb4b703d42f3f03afd081039588ff037b834d0371beab034763950335143e0306fda90303e9c302fae2e402e65fec02db817802d02f2d02c57eb202c3490602c2fb3402b0dc8602b05e9c02adda4e028c367e0265ec620262b71c0229321f021a30de0214de4a020a349501ed2ab701e36a0e01e3068e01d1256801be086c01b60d1501b1ba2601ad657a019f51af0189f1c10188bf7201782383016e0547015faf0e015f4010015055d4012f02e400fe5a1500c5aea200c4fc6300bd3d0b00a8eff1006e76c600252651000c4031
  | 7, 1 => 0xa2fa51f0a2e98ed0a200d4a0a0f27a80a01adfb0a00579909d41c9d09baeccb09a5801e0960b884091d03a5091660de090b2c3008f0655608d2a61808cb9ce108bd5fc0087d456408667a4208359101082d6e1308147536080a2bd208028ac807fe17d107f4b52307cb813407b2b3c607a0920907983db60786afdb07850d32073f35800735b008073325e006b21ca506b028ab06a947f10684843b0682030e0676a0990674bcee066e67c6065b88aa0657a9610644efc8063e652d0620bd3c0613f48205eabb9705e338f105ab6a7705aa94bf05717a68056f8ba10567fa51054815c90544cdf605406a46053ba087053805270531dfde05277b1104fa6d9d
  | 7, 2 => 0xf4650ca0f39231c0f2a25db0f27162b0f0c631e0f09ff950ee2931f0ed778d70ea36c260e7ba3c10e5cec910e46c47b0e31721a0dfa82c30dee402b0de050250dde4b6f0dd2cc140daeef0b0d5b5e310d4b6ee40d4180e80d3d612e0d2ba0550d222ec80d16ec7b0d0f1f3b0cfdf2310cc6ddd90c9328990c80d2490c7eacfb0c7d955a0c7515ce0c6b776b0c325fc90c2d1daa0c219a160c1de1fe0c1b94cd0c10da480c0e0fa50bb355150bac83940ba8a9e60ba04a110b98289c0b8caf690b7770420b6e44390b66943c0b4e81820b2ec5a40af41ab60ad3b3c10ad1e5480abdb32f0ab15ee20a9cd3050a96e8980a61674a0a5db90d0a4b0a760a364335
  | 7, 3 => 0x14f979f214e8b4e814de37be14c1c479149a4ea1148e2ca014871cc51479db75147387c814529040142726ca13c54b9e13ac2e7a13991b62138eec7e135f1b8e1357233a134044b8133723d712f5bc5712f3ed4312e4a74a12b62121127bdf7c124896381231c29f122eb87a122391de1221f70f1205328f11b8c783119bea211194d57e1194261f1189509711845c72116a64391157991f1149fa7a1149f22211428062113fcc3811319c93112b6c90111ae5d6111acccb1100bba210d730f710c7913810bee58f10a7b2a8108dfb00106203981056c74b104d8af910391595101cf3100fda3c340fcf05c80fb89c5c0fa2435d0fa1b6220f9362740f52f7e7
  | 7, 4 => 0x1a700ee01a1c165b1a0f4b761a0a201f1a0397ba19f8581619f1854419ed676819d881f519bb868819729319196c97d4195e48381957081119517b1c1934dbb1191c880718f5929718f4e10a18b26e2218917f941882c7a1186b8f5c185ae160182077a4181b6ec81815a4b217fc1a5217f0077617e17fa417bee38a17bc20f017a485a01783d36c17803e9d1774c320173b2b29172867e71723b3c9169baba0168b750c168aabd2168962f11682538b167ebc1d166f10fc1664b132165c3e87162273c015e4520815e3d4b915d03be715c569831599514b159301331581e17415626a9515522f70154ef378154ed0c31541ec72153e2c9515303b88151b6695
  | 7, 5 => 0x1e82e74f1e7b3bf21e6e6ef41e6835c61e56cbc31e3469b11e0cf3d91e0c97d61dfb45261de5e1d81ddec6001ddb25f71dc7c5df1d8ec7ea1d828b091d78db171d6dc7ad1d6b48681d5d80861d3526381d2535041d1d84151d1a31a91cf2098d1cd264771cc6805a1cbc6c011ca711891ca347471c9e7def1c99991f1c92106b1c7cb5f41c7962b61c62453c1c54452b1c1e905d1c1b70571c166f5f1c0377111be4486a1be43f661bbb453c1baafe811ba08a871b9e85b81b9b06e31b92525e1b8d699c1b8240731b77905d1b5aa7ce1b19d8511b0cee2b1b070ec61ae8bcff1adb9ef91ac426e21aa0a2381a9b0e7a1a8c89611a812e9f1a8120be1a76b50e
  | 7, 6 => 0x2405f5cc23fab0c923e95a4623dff6a623d2805323bec9d023b78f4823b0b50723763cf22371f15e2370825c234a56a82343ced9234095ff232fdfb722f2103122eebb1f22e7a5de22e36ade22dbc8ec22d3c4e022c3e59722b0f35f228611c72284b33322739374226708832252a772224a67ed22340de721f0ebfc2193e1a321701c6821677a51216708632161cccc214b5c5a21485133211a35ef210f144020fb4f1320f4c25f20e5768320d26cd220b14afe2083dc582051b98a204cfb9c202d9691201f2c1a2016bee3200d22a31fe198081fcef5c61fce16b31fc1b3651fa9b9161f78d0de1ee958e41eca847c1ec8b1a91e93822c1e85d81f1e835d67
  | 7, 7 => 0x2950415629449d64293af780293216bf29286183290c46622902148e28f1774e28ec52fa28e7b6a528e07b21289b7f93289694e728535afb285080302841347c2841265828346bd9282ec36b2821f566281e7a94281da14c27df2b5827d27a5a2773e486274926992737a5c4272ba4ae2721ef72271aa6fe2719791b2717c44226d0844c26c407f926bbad5026b85e4826b1e94b269d04852686e1fb267ee6c02664b3212663c3e12652ef7a2622312926144d362608ac4425d1910e2597e269258b998625784ad725714c41254ab6f825271dcb24ff66da24fe27d524f858f224f266bc24e19c2324bff09524bc32c9245394bd2453159c242a74e02422aaa3
  | 7, 8 => 0x2ee415fd2ec4ef602e8223a12e57191c2e4c44592e3973762dfd8d012debac2c2de3d37c2dd5e4112dadc47c2d9c7f642d7eac952d6b904b2d4fa5152d48cd4d2d0f62852d07311a2cfdd4b62cfd4cb22cf761ed2cf5eb502cebb6082ce31b062cc6b4a22cbfb75d2cbb319d2cba42b42ca651be2c9c3fd02c98e8d32c3331482c26f4b52c003d532bef10682bdc242a2bc930302bc2ebfb2bb261b42b6a14522b42644a2b411ce62b1b995f2b1859872aff1c0f2afbe5a92aec352c2ae6ef722ad101ba2aca669f2ac5b9242a71ab6e2a71985b2a136a1429ff93fd29f7ba8529ebfa5729eba79229c9cb492993f6352990012d297400f8297019d62968d97f
  | 7, 9 => 0x341479b4340a7ea433e1110033addc9633a361a2337cc8dd3355b65833513a603345e8de3344a17a333fecef333e9b98331102a8330c30de32f5b1f632d4864e32c69f3432c2068732ac8e81328aacd0324fcfde3247800a3214bfa631b52cbf31afc96f3192b64b318a72ef316e3c873153dc70314f85573146060b31411d09312efe5b3117d85f311134f83107d3ae30ecf62730dec58c30dc869e30d0e93c308f3f3f308a8d7e308719c2307c5741306bc8b9306461c730563133304e44793044b9103040cf6a3034e8e030332be6303247ff301c9a44300226232ff0c8502feb28502fcf65772fc5b03b2f840d192f7c7bea2f47a3a52f2fb4da2ef50134
  | 7, 10 => 0x3a9cdd1a3a8e31643a80a80b3a8040e63a7d2b673a55b58f3a46f6ad3a232ac43a1fbb533a110c1639d5a7ea39a6440b39a03bd2395f96ae3952aa0838f9f1d038df448338ddce8d388bc01a38879a073872f208385e89a5385650d2384d86bf384956683834164a3823bc0b37d7a33a37aec7de37975ddb378dad9c378ad8933783c293375dd12d375c328c371be021371992e83705305336d40a5d3685a83536817d7636804b87360a8ed035db239335d968a535d91ad335c6fc2535a8cf6a358f846f35823129356f14df3529078e35277ccd3512e71935017f8434d0c55034c730bd34c38519348ee9a334702a65346be80d34323c7134185e5d34173658
  | 7, 11 => 0x3fc476753fc308d13fbefea83fbcee743fbb12fc3faa646c3f96f1e83f5575473f45042c3f36e8fe3f12e7d53f06abd23f039af83ee60e733eda5cc03ed9c5573ed033b73ec683df3e9c7a3d3e76efb93e51fe3b3e4848ff3e4778cd3e4182713e4134ef3e3dfe3f3e3b5b583e362a513e209aba3e1d02d93e0ae8303dfdffd93df657a43de6cc3b3dccbcab3d99f5103d32bac53ceb8ce13c9e943e3c8fcec03c83a7e03c7eb0e93c7bdb083c771e663c3a6aab3c370a923c0561d13bd23dc43bcdea913bb15d483ba453603b943c443b73834e3b5dde5d3b4c329e3b1437703b087dbf3b04ecb13b02a7df3af510bc3af3b0173aefec363aaffb383a9deb41
  | 7, 12 => 0x45a2e19a459be4e14599525b4591ff1b45706daa4559b20f4557dcba4516992c450db2b044f3bbc144f0fb4f44bb019444ad38f34481a41e447f5f9c4460ebc44456cf9644462812443def3f441dffbb43f8662a43bdd24743b78a8843b5b266439b98c2433fa33f433f11f4430988cc42fd434042f9159c42c7653f42a47bcc42a4684d429e50b9429821b6429048cf425c0150424bfe2142465802420dbfab41eec1fc41a9c89f4183d824417ae7e741609f1741588a44414544fb411f0c834116e9954109dfad40fc30a440e6327b40b04b7940a1669c40890b9a405e5f214028b102401f2b8a401ca162400269673ff4c3e53fea76db3fdd96333fc6f07c
  | 7, 13 => 0x4b1f7aec4b0d0d604afefd604afc9a304aee95694ae809a44acf5bef4acd49174ac30fb04aa243054a9c663a4a7fa04d4a72cc194a4cd7ba4a4cbebc4a4137134a2947ba4a058ddf4a04c69849fcdcc349f1948249e5b89349e27c2d49cc1a8349c6855349a0cb71496fd18a49229117491e08fb4909972049066e9248ed8a9548a98b884897cb42488b4d57486b9cc5486670114860daab485e935b483de49e4822f11948076a2147de67bc47be979047b87fb647a6e535478a6e5d4774e1d0473a6d9247303ffd470a306646e5e85746d9577146bfb4924697f60b46644e45465ec4094605170145de9edc45da715345c9387e45bd00e645b6711845b5059c
  | 7, 14 => 0x508168075073a025505de6e35048c82e5046459e5036a980500b5b434ffb3acc4ff17e884fe884164fc4b6674fc12e744fbcfe8d4fb750c94fa402c24f9b32ec4f968dac4f9070714f7d90934f60f9854f2b68574f1147d84f09552f4f0945814e84270f4e7f95ac4e7a19874e7525534e42b01a4e318b114e2ff7f04e2e2ce84e1ca4aa4e10be834e089b954e0679694df4de4f4defa2b84dd6271f4dd3fdb04dcffdb44d677ab94d5e5d8c4d5d034a4d5516414d5415874d194e6b4d121f5c4cefaf374ce710f94cd1a6274cc3be474cacc4fc4c87034d4c7e4bf04c4daa6a4c45f4264c35d0cc4c0ac6ee4bfbeabe4bce73ae4b3964284b3060ba4b202657
  | 7, 15 => 0x54664d4e54617bf95450c524543438ab54307b21540efd8e5409ad4053f08a4853eaf61053d2388153be501853b3d98153ae5b1a53acd569539a0e005394c2fe537f76e6537c49aa5371ab6f533d603a532862f0530f7a3a530f681b52f39ba152f219fd52bc8da352b2351452adbf3752996d67528cf0845271f78f5270ec6c526f455b525ec5b3525c0e9b525043505237fd715216986552084b2c5206038951e93d2751e6397c51df0e1951d37fe3519b593a519b1c3a5192c0e7517cb2de517c25a4517055e251701364516b48d7514eb2885141b62e512ea3075123c13251122ffc510fcc315109f32650fc017750f4e59f50e8a9c950d632f750c083ea
  | 7, 16 => 0x58f9f4ac58e3a88858cc699658c7437a58c2ef5958c065ed58b2add258a7c810589c888658871ddb5874c9ef58558d3658224c15580bb89257db40a857c7df8f57bacf2757b5072c57a6a013579c17f75793f505578e150b57647e195764197c5757ea7657396be0571c1917571a9648571999785718f8f757143f725710d06857106ce8570cca1556ee1a7156df208056cabbf056b7581b56ac910056a8a9fb5697767c5686a70e563e300a563881a45638135156337c8455fdc57d55f8209255f262bd55eaa3655593c9de5593c31055784b9c556631765543a0675539a68b5529dc49550ab2a254e0433154d4249d54b57d035495c43a54947a0354906fbe
  | 7, 17 => 0x5e7515085e46b5315e2b0c335e10994d5dfc82eb5dee6b6b5dee0d355dc5b9b65db26f455d94e3875d7e13575d5cf8dc5d55e5d45d05a0265ceb59e05cd1faf25cc5a5c95cb2738c5c52e4e05c4617e25c37bd3f5c195b395bfc4a3f5bf745775be23d125bdf82ff5bcd8fcd5ba927685b96d7675b8be5585b7a100e5b6d297d5b5840ee5b445df55b2743b05b26af105b212d615b0a164f5b0429155af3e0e15aedd26d5ab8a9c85a9cf1fb5a895bc55a7eec075a757c235a6e05685a656b815a63a30b5a624a475a5f46385a50f5d35a5083e55a31ccb55a2cc3f45a1ff0525a06035559e3aa5b59c808ea599f20be599d2367597840fb5965dafd5910cd98
  | 7, 18 => 0x64499c766445143a64428297643765ef64343a9a64254dea63d74bac63d1eb7063b72ebb63ab3a94639a5bfb63494b856336422f632a33a46319f4576305ed4162d8cb5d62bc2e5c62adb27b62796e4d6257e3766241b5f7622d0e0962231d4161eea8e661e76f2761ac1355617ef17b615838a96144815f61183eed6107f61660e23c4860d6c19560a00d1a609ba3ab60936d1060834f8b607f8486605c2bfe603fd012602bde88601d50b9601407686013f45560017eb05fdec53c5faccd355fa528d25f7f0e455f6459b65f4d3f635f165cf25f0fe0325f084a655ef9333e5ee0352e5ed1d7c75ecc6b4d5eb14dbb5ea093045e8e1ede5e88f3ec5e7b8a52
  | 7, 19 => 0x6a161b4269ced13669b46fdc6992737469904ec9698f8f776986998d697e8c35697e6e456977216c696a7a8269548d246937bffb6930df5d691bc38168a3fc9b685388a46821124f6802b2e767f8c41b67f84fa267ea980167c5038567c3a34567a62199679b211f67935b76678d93eb677c92b96773c1ad677123b46767de4a6742a7d3672a5eec67209e43671424dd66eac70966cfefe166c18c7966bf5f9366b9814166ae5133668c78806678e44966595d0f66484c3066484149662841e66625159d662141df660e0f7a6608fa686603f35265b4cf4a655c4e5a65455c4764df374764dc587464b7c16f64b7656c64b3ca6064a612bc6499d33464566974
  | 7, 20 => 0x6ec2e4276eb4585a6eb077a76e7ee1766e7408676e6cc2c86e550da16e4bc5dd6e25b8ac6e05b5cd6de2735a6dd672446dbdca856db1357f6d72199c6d652fc36d3aa8d26d1bb7f36cfdf5366cfdbd106cfd717f6cd803146ccddb9f6cca8c826cba40576cb455396c873f416c6f25de6c5c884b6c55ce416c3ef1636c2842a76c1bcbd26c1898476c0ecbaf6bf5dce86bdf2d786bc3de996bb6c94b6bab9a0f6ba38c316b9b9cb66b984c416b8826616b6f4ef26b38a08c6b0c8cd76afd64966afb3f026ad963c86ac4e77d6ac0678d6aaf47ce6aa0f8326a9ab5d56a74f17b6a698cb76a5db3226a5c608b6a57b8096a3900d96a30f65d6a210a886a1b4ff2
  | 7, 21 => 0x75525121753c1a05753745407529fb57751807bf74d9759b74261ad8741f0e227412504373e4978d73b1119373b0c3c173a9b87d73a8a24c739d6ef27396839e737778e67371dd967310265e72f0955172d87a3472c7a5f272b32c5e72a64171729b2e077283f4cf7251af63724c41d17209e55f71ec22a271ebea7c71e4012d71b8b9ee71b1e3f77194f2c2718fab96717115897167236c7162f43971541dde7111a5c070e8ab9670cd5ae470cbec127084376f707653cd707238ab7060cb4f703431b170055ba3700381316fe06a1c6fc727d96fc2e55f6f997bbd6f8f93f16f8af9066f623dc46f4a1c966f33af006f2dc9336eec8df16eeb08236edf7c9c
  | 7, 22 => 0x7c2e85b57c1ebfe47c13b1b47bfd64717be2911e7bcaf9b47bbdc1c07bb448557bb3936c7bac4d1a7ba229a77b8055d47b7c8fb07b6af9b17aef42a77a9eb29b7a87bb4c7a7ed6e77a6bf5b27a6a91547a666c3c7a5520847a5020457a0d69f379fc07f679ef6f1079e9692e79c81d3079bc3e82799d720a7999a7987983e4767978bf7b78ec302a78ebe05e78d8d13c78d0df7878b9448078ae1181789571ab786dfc59785ddb12783a65af780e15a17806e96477ccf05577ad50d877a1846677496a0976fe0e0e76eb9d0076e3013076ccbe8c769264df76883f0f766a83c4765f42f57650531d7647eb12763516b675fee2c375ec916d75d26a9f75b76f15
  | 7, 23 => 0x8168cc8a81551847814c09da80eb2bb58084d4d28079bf36806fcaa48052eb34805199b4804b09688040c324802b88c9801aad267fc142107fb0d56c7fab60c37f4a638f7f4922517f483f8b7f348d087f1dbf9e7f1a8fd67eeda02d7eed2fb77ede64a67ec81a5e7ec15c8f7eb5102b7eae40457ea67c687e9f37be7e9e811e7e6b005c7e62c7897e5944707e37c5be7e3030dd7e151cff7e0cb76e7e0700227de629e77ddd37437ddb6c327dc7732a7dc2234d7dc21fc97dbb83567db8f8e07d9982647d92ac617d88ebb87d87c3987d841d297d6e9ad67d24fcc07d1566bc7d077b3d7cf70da37c85f1297c8514447c83cce07c6c01b67c415f657c37e609
  | 7, 24 => 0x85c4f09085c3ded685c1934085bb21a985b26a0b85b1d8b385a3bc0f8578a9188574e55285748fba85721f6a856a8c2985437c80853476d2851ef2528515b8cd8510a58d850c1a6a850bebc384f3169584e0f7e784cdc56e84c8f40284c3ff6284a9a7cd846480f18449779b842aef148408f66e83e67b1b83e615b283dd885b83d267a883cd5cca83b377ea8369a8098362a3fc835a170f8342e145833e3f82832e75768315c732830a5b7d83079e2782e013dd82db100482d742e782cf156e82cb64af82c9e5be82c055b282ba226182b0af5c829ec21482771924826fddef823fe56f823c15fd81f5a8a981e0a19181976bb081957b35817341b081715083
  | 7, 25 => 0x8c13567c8bf875f98be58ad68bd6858c8bb2b8e58b6d2c9d8b6410178b5cebb78b5806898b55b5f88b537b518ae8f4058addff2e8aa94f158aa3ab568a7a9db88a4a52ce89dd48028998ffc98976c644896ae3898949da1a8937e4fe892848738917649e88d1ff9888c3bb4f88b036398888791d88734f388856635b8838fbc38820d24187f2185f87db306f87d4a50f87d0b878879cb30c8789fb9f8787c2378778745f8761487487499d308738119c8733d930871dd38d870fa2f286f218c986e8582086c9f92086acf24a86a3fbbf86910d2c8667888c865f7def86453eb9862d03eb8628a868861a5c81861792ec860c2be685e1e0f785cf5b4385c5a45d
  | 7, 26 => 0x914d955991190641910eeaf790fdc2f690a4109a909b800090943691907998f8906c0e75906c0573905d951090495bcc903b5a4390211671900d98039007e3a18ffdbaf48fd721718fbd928a8fb464b68fa3c7cc8f8cf8c18f7bf8f38f75b67d8f72c5288f6f7fe28f6d50098f69047f8f2d48e08f1d7bc08f11d6738f113da78ed6728c8ed3aa658ecc8e8d8ead3fb68e902fad8e61c71e8e5910f58e4b49138e3d634f8e2d6e5c8dd2d8538dbe8b028db72a9c8d943de08d90b5ed8d8425078d7d1aa58d7aed198d7869e68d6a82288d6006dd8d51acfd8d4af77b8d3bd3218d145d498d0a84aa8cefa32f8ccad26d8cc9e67e8cbb13f68c89107e8c7e3e80
  | 7, 27 => 0x96037b9795feb81b95ebf06295c7433b95b21f0595af214b95716aa79556175c954a07bc950fa57494fcf30a94ebe86094e8795694bebddf94b701b2949a118394825339947cc7b2947818f194726a86946f1f6a9456a4ff943bc596942f4bea941f7fc494102a92940ca5109407d0e093e120c093da0a2093d56e6b93c41c0193a98caf939284ab93593a8c934ff48a9340ec7093384e8a9323bdfe92cbf65192c207f492b5948492b1846c92acd3a992a4807992a45566928e55a49261bc7d9260211f924e0271923924e7923619c0922628d2921e079e91dab36f91cefddb91b813ea91b629f491b1205b919631ea91869cbe916c6bec916470ec9152523e
  | 7, 28 => 0x9b4956869b4776929b2b31799b28688d9b0132a19af3a5179ae939cd9adaaa209ab281849aa9e49c9a799d4d9a6e8bc99a43ff869a399e549a2a447c9a24b0be99f13c2999bb987e99ba47d099af0a7899aee7c3998e521e998841669985ce5c996ff080996bf0539937be1a99338a6b993244bd991a12f19913e56e98fd82ea987e4d799836ef2698199ee997ffd87497fd6b5a97daa60597d1cea79781008d977649bc976c89139767597b975793bd974fe9e9974a5a399747c6fb972ece1e972d529c96e1771696ddb8a796d72ef996d0132196b628d996ad97909671bfb5965c9589964ecda7964d7ec8964c72dd96444fef96391e1e96305e1096130535
  | 7, 29 => 0x9f72a7ea9f6f4fdb9f67cab99f56ae149f536e7d9f31eb719f26eedb9efa02b19ed42a8b9ecad3cf9ea229639e7bfcdb9e60f45a9e4ff7719e4e53079e45c9dc9e33d4ec9e2963479df4f9a79def74f69deb9d439de491ff9daa7bcd9d9d45e29d7c5fe09d78660b9d730f189d611d639d5377919d4e037f9d2e8fbc9d216f409d15405a9d14bd429d132a089cf287989cee05e09cebfdea9ceadadd9ce83a339ce503cd9ce4fca09caed7489caaf3c29c9eca5f9c72a3fe9c6cacbb9c5da6579c32c7079c2ced709c27b13a9c13af269bef12289bea9eb89bd8f2ff9bd8bd039bd4a9df9bba094e9bb3769b9b972dfd9b8f6eb69b8c98c79b5bb1f19b53791e
  | 7, 30 => 0xa4f18a74a4da518da4d4300ea4912a2fa473baa0a458ca74a43fb11da428e488a4234630a4232d48a403f25ca3d1a40ca3d083eda3c0280ea3bcb7dba3b74bbea3ae62ffa3a3d1d9a3530839a34e6e53a346bed5a33be304a33576f6a304b735a2b60cb7a2acc598a2ac4ab7a2a86ed8a28a69a4a28911d2a2785d63a26fa34ca267461ba2639c5ea241a4fda2066a62a1faa13aa1c22db6a1bcf586a18ed7a9a14a8c27a13bd84ba138fd27a118d2fea101dc92a0b0d0eba093d74aa06bbb55a066ca82a05bb1f0a05a9f36a057b4f4a054abd4a0522798a04bf57ba03a73baa03392da9ff06fa99fcfa95f9fbed9729fa3366c9fa032739f9d87719f8844ec
  | 7, 31 => 0xaa452991aa4263d7aa018af7aa0163e3a9df3880a9c2e99ca9c1e05da9936612a9927f49a9925c3da988d27da9491da6a9247907a91df0a2a902b10ca8ff9edba8faa7dca8dbc174a8c08a8da894d850a8923cbda8707faba86969aba8515f69a8442ce6a836e0efa82101fba80feb7fa807e656a7f2f8e0a7e1d616a7df1306a7d16140a7d06981a78974f5a76b4f4da7635bf8a75d83e9a7352dc1a73369e3a721479da721042fa70c7473a6ea9da8a67b0d35a65b951ea640a41ca6375980a6081633a5f8fc39a5f87e3ba5f1ecc4a5ef21d7a5eb5803a59d7b87a596fabaa576e8a5a54b1580a548cca2a54714f0a53f8738a521e4f1a51841d6a4f84731
  | 7, 32 => 0xaea31d38ae8e3c58ae843760ae40f7faae3e33f2ae3c68cfadf95653adc8bc7aadbb5be8ad9b0e80ad9594daad8ace9cad88c7dcad84a531ad81abe0ad690336ad4fc582ad4fb26fad4c5136ad3be70cad13ee5aacfdeca1acfbcbc5acf6fa26acebc603acc407ebacb391a9ac94aec3ac88a6bbac8550d0ac7fff20ac695f0aac5b5918ac4bb155ac3db7aeac31d9b6ac2bb3aaac0f0be6ac08d977ac0816faabfb59c2abf9e0bdabd61055abcea374abb40d68ab84c9f8ab6f266cab6e7098ab65e7feab49c28aab3f7339ab2818a3ab19c469aacd7cafaab832bfaaae7d83aa996aeeaa9397d0aa939139aa89c7d0aa7cb906aa619f79aa56082aaa4e206b
  | 7, 33 => 0xb44ea222b448d8a7b41f3c63b4122ae2b40748eeb3aebd22b3a27b62b39f9d8db371f52cb36c0fb2b34d471eb34c3be7b341a868b33dffa7b3129c5ab2dfd59fb2d6c33fb2cdb6f1b2a00218b299699db258d772b2466a4cb23f27e3b216e21fb1f5a251b1804b3ab1793ff6b176d427b165918ab158ad0fb1475694b146c193b1200722b11b3480b0fd178bb0f356e2b0e34a84b0c4a235b0afa203b0a709b0b082b3d7b07c25b4b0799eccb062aa1bb03b1c5fb0316723b02b52ffb0154818b00f1b47b00c731faff67d74afcba3e6afbbaa1bafb5dacfaf8c9c29af822155af81c9c5af7e5c2daf7dea3faf5f330faf2bc6ccaee11953aedbeef0aeba08ff
  | 7, 34 => 0xb9357910b9238bb6b91cd535b91637dcb906533fb8f70f67b8f3b578b8db102fb8b4c543b88ec8b7b867554fb84d6c69b81e088ab80d583cb80431b8b7e9c390b7d3b0e4b7bfc562b7a54ad1b7904f5cb78af143b7536befb740fadeb7401fceb72f4b60b6f07ba4b6deff47b6a7970ab6859f03b6738055b66db2f5b645a547b6355c70b6238b00b615226eb5e1844eb5df9bc7b5a0a8acb59ed08ab58c339ab57e1cc9b57ac8adb56f6cabb558942eb533f09fb52bb7ccb523cd87b51da41cb50d9741b5039714b4fddd0cb4e4a8ddb4d88d36b4d28f2cb4c0fde4b4b08363b4a387b6b47aa5bdb46a87eeb4603763b45b5809b4576ebcb454d8bdb44f35e9
  | 7, 35 => 0xbfb0bb14bf9e1ec8bf945e1fbf851e63bf785d50bf6ce847bf666733bf653cc4bf4a4801bf487896bf1f539ebf11ad0dbed4a19ebeb38e49bea165c7be70b324be652655be4929dbbe42d1bbbe29aebcbdf2ad4ebde508e2bde3f013bdb740f0bd8252a2bd5c6ceabd266794bce81b84bca58debbc92439cbc88a010bc7b5a4ebc69e8e0bc4e049dbc3b9256bc2199f8bc1d1430bc1b174dbc17a59abbfb3c7abbf2c5fdbbecc5edbbe6e79bbba2f3c3bb9a2adebb6094a6bb5fe904bb389c78bb2960f1bb151e4fbb12305ebad603c7bad23f71baa9ed0cba51f76cba0bd188b9e25545b9baf3f4b983cfceb97a58bbb971b120b96455b7b954389eb93a9098
  | 7, 36 => 0xc4c0010ec4a4b644c4a1a20ec4828b8bc4755f1fc46e2e25c465bac4c45b15b3c43f317ac43bc065c43040dac41554bec4085248c3f04a81c3e97801c3ddde01c3c77ab0c3c143e6c364193ac35a0575c33155b1c32e9a76c31d9b3cc2fb69e8c2a56d3fc2491e4dc2417fb2c22b5b90c22b236ac2100adec20f561cc1fd94bec1fcd675c1f7f2dcc1c6e769c1ba8e9ac1b903c7c19ce443c19b8b9ac1622a28c157bd32c13fe9b1c1358a15c110b027c10c93d2c0df4715c0b58cbbc0ad9bb0c0aa5d7fc0a7fd53c0a2538ec091cb4fc088956fc07672c3c06e498dc06606e6c06337abc053e838c04efcebc0218d1ec01666bdc005c2cebfd73578bfcb1aa4
  | 7, 37 => 0xca2e9058ca2828fbca2113baca1ff028ca17292dca011952c9f3d846c9d34933c9c45eccc9c03996c99f4fbfc96fe6b4c95580f5c9406d5bc930a359c928a34fc8f98b0cc8f000d2c8e88be6c8e2cba9c8c83ea4c8b87b7ec8a0763fc8954fe3c88b6f27c87c4895c87106afc85246a6c7f45b57c7db80e1c7bddc72c7b58e37c7a28272c79ee433c779ab2fc76e594cc72fa268c727fe7ec726ded1c722d832c722c4afc708d5a6c6e378b6c69e7be3c66da089c654fc98c64c00a3c6363909c62c4e4bc5f87b2fc5f06cf3c5d82793c5c435aec5c0a9d5c5b84604c563420fc532c1fdc4f8863fc4f17c22c4ed5b06c4e571b1c4df2a6bc4d63160c4d42d30
  | 7, 38 => 0xcfd785f5cfcaf298cfbfeea6cf9077bacf5ce3dfcf06334fcf04cfc3cef7f5b3cecd4a6fceb14ad0ce846d20ce8368cace43ae61ce328fcdce18e345ce0776ecce0422accdfbffc3cdde99e3cdd6fb34cdd100f8cdc8ba32cdc8a123cda6a8eacd838d05cd4803e3cd3ae17acd3787ddcd2585cccd254118cd1c0494cce18c39ccc385a2cca526a2cc86101fcc7a28d9cc6e980bcc67d89bcc5e9a47cc4e89a5cc42b60ecc414862cc32a41fcc2a050dcc1f5d50cc16c363cbdf3f38cbc9bfe8cba2641dcb9f0c58cb9dc8a2cb88fc05cb83eae4cb5012d4cb4ef921cb3d58e6cb1f9542caea07e8cae95889cac188fccaac0d7dcaa18f6cca809efaca4dfbcc
  | 7, 39 => 0xd463b6e0d430d163d41d0641d41a1202d41890d1d4138bfad40806fed3f580b8d3f50a7ad3da6768d3d3e2c2d3cbe778d3c51035d3bb77dbd39eec29d3953179d384b116d37a7f7ed35f5289d35d4250d342b7c3d32319d6d313bffed30c0f25d30a9d9dd2e4209ed2dd314ed2d954e0d2d4b27bd2b65212d2a80fa0d2a51400d28e43e8d283b9e1d2824f4dd251dab2d2467e2cd234e197d21bc03fd2136e84d212b114d2098388d1e29601d1c7e360d1b27a9ed196a19fd17fd6a4d1793065d17225bbd130e37ad1214eecd11415f4d10ff778d10d190dd0eed897d0e6e6dcd0b92cb0d0b89139d092ef60d07fa50ed0773d02d06a7c0fd008a737cff10397
  | 7, 40 => 0xd9137c0cd90aeeb5d8f8d007d8f7f006d8efe422d8df48fdd8d63aa6d8cc2427d8bb2459d8b20ce6d871e3f2d8697810d851463bd83e9696d8334ffbd8316a54d81b66f3d8186e8dd80abb2ad808765ed803d90fd801ed6ad8006828d7db0a89d7d7b214d7c12904d79a6764d7806269d76c99c2d7464d96d73f0427d73b93ffd709edabd6e77751d6c4d20ad6b2b35cd69eb6ddd68847bdd6827ea1d67efbc7d65829b5d64732f5d61a4d78d606e541d5f879b1d5d51448d5d1b5b5d5ce7f4fd5aa2d7ed5a576d8d59852cad57f7a4cd558a97bd5443201d52ea7e1d5220327d51b0240d50030ebd4fe5597d4cd42abd4c14cf3d4ac5803d4826e10d475a5e5
  | 7, 41 => 0xde6620dfde62c61ade45787ade3eec65de020722ddff65f2dded5cf7dde39c4eddd4e2e2dd9fe76fdd5aa086dd4a50d8dd422f63dd2f3cbedd27b2bddd2587bbdd09945fdd076004dcfb7236dca985b1dca27cbddc990143dc9865f2dc8c6496dc826315dc47429bdc28f74adc15be7adc13b6afdc0f4174dc0b8b92dbff3966dbbefc6fdba270bddba0175fdb9f9a57db9a3d28db94eee6db655438db61d8e5db61cf48db5ba77ddb3dab48db0b1b9adb02e79fdb01a53ddae88803dae3d806dad3c4a1da868036da803c01da61dd2cda50817dda4f6143da024e80da00ccdcd9fa4268d9bf6d1bd984ba31d982c8fbd94804e8d936ca72d9365cc8d916fe0b
  | 7, 42 => 0xe3b83e5ce38f2d78e37bd4e1e378c9bae3764d97e355c158e3412cc1e2ff440ee2fac3e4e2dba152e2d1c9bae2b50a36e2a13387e28a04cae2874929e283c095e27d93ede27b5cc0e278fb6ee2785dd5e2096b8be1f74cd8e1ec2c8ee1b9431ae1aba4dae1a7d086e198f737e186202be1634577e152e52de14d27b3e12ddecce10d1fe4e0b57522e0abb479e08a5211e07f22d5e0783363e06eab85e054cacfe0165a5fe010dfbae00f3e87e00571fee0034f55dfd4192adfbd870fdf9fdf68df99d6a4df961ebfdf8df90ddf701e56df5165c5df26c378df138139df0d723fdef54073dee4c313dee0cbf0de9c937dde9849e3de8cdaf4de80763cde665dd6
  | 7, 43 => 0xe8e261d2e8d36004e8bab8e2e89f5651e894ba39e8538ae5e8384e7ee7f3217ae7e40de4e7deeac6e7d1bbc0e7c2d9abe7bf9d12e7bd6f55e79d5b38e78f22d7e76c92fde71705cde6f40080e6e489dbe6da59fae6a4d76ae652556ee6411299e63dafc2e6341ff9e6318b73e62e985ae62b2950e617c15fe60d1aa1e6066868e5fd94e7e5efa957e5d54185e5b1cf64e58863b2e552da8ce543ac24e542f83be52b214ee5181e65e50f25ade50d18f3e50cd6afe507941ee4f5c46ae4f254f9e4aea01ae4a63fcce4a60151e4a12065e4966ad9e492a484e48f5f95e4874ff9e4844c2be458c67ce4000906e3ff2314e3f5cfb5e3cc8b76e3cc3cd6e3b93d05
  | 7, 44 => 0xee4b5c2dee44972dee30b5daee2ae944ee297679ee12c54dee0d2566edd63798ed9b2b5fed99fee5ed8d83bded6abb5ced69ac1eed59ca43ed35b18eed2d3eceed26731fed105b43ecf958ccecb8c241ec99ef6dec962599ec87d0bfec43e29bec38359dec2b23eaec1a7a9bec127ce9ec01c0ebebe8a748eb903d72eb883869eb82e51feb69f210eb4d7c62eb4ba032eb406b8feae6ea5deadc87a5ead54e4eeaa90edaeaa78c21ea8f881aea8b3a97ea8706daea734c37ea50b532ea4e9f6fea4107f8ea181b8bea0982a4e9dc4c2ce9d302b0e9a643bae9991d85e9840b59e94cd053e94bd022e9430aa7e93d90ece935373ae92497e1e91ae2a5e910a478
  | 7, 45 => 0xf4a423e9f4a1f9dcf4738a10f46969daf3e6b4a2f3de57a4f3de0afdf3baeb76f378519af3733036f37209e4f36d449cf3337451f324b0e9f2fcb59ff2eb2fbaf2d2b8d4f2d187a3f2caac3cf2a7dc72f2a07572f280ddebf25bf616f258e8c8f2448c8cf20d0738f1d68744f1602d61f15d887ff15a53caf1594b19f1563f65f148351cf1411580f136e7ebf12742a7f1195156f0c49457f0be3d76f0aa7ab3f08df28cf05897d3f04df3e5f0430750f041bfecf02a7660efb37568efa703a7ef95be8def95b2abef7ab892ef5fc13aef3f8a25ef2e4d3deecaffd0ee8ca3acee8a242eee884c0cee874af1ee7eb29eee576d3cee515ab2ee4cd000ee4bad2d
  | 7, 46 => 0xfa9321d7fa686f6cfa63f832fa5c6d5cfa25ad8bfa1df795f9f2d9eef9e72d13f9df4065f98630cef9502422f94cb32df935a8daf91c22e6f919a8dff90e8f31f8fffeabf8f93442f8ef3e50f8dbc959f8d153c6f8b59380f8a1c6eaf8806e93f871b900f85b0967f83832fff82e5cddf821a1bdf8129d99f80f216ef8037aa5f7f54a0af7c43d1bf788e2e1f7730bd5f7153a95f708134df6f4507cf6d5dab8f6ce8464f6b2b91df6a2a008f68f2ba7f6823732f67bfea6f67ab570f66671a5f61649e1f5fef830f5d4c644f5d3da29f5d19706f5880590f5611b7ef55d4ed7f54a0a26f52de445f52046edf5034a54f4f78871f4e4b923f4c296b8f4bc46d5
  | 7, 47 => 0xff966ee2ff888b40ff640b3dff4da10aff4a5af6ff2fa3bdff1cd1b9fee73185feb63db1fea4321afe949126fe82066dfe7e7e7afe6ae332fe69f639fe581ce8fe547aa8fe3ae099fdf1b40ffdeaed64fde87715fde201c1fdcab952fd9e4ce2fd90ee05fd8e614ffd6c070dfd449135fd3ce5b2fd1c2860fd0942dffcbd4b15fcb0afc1fc8c7284fc8aea43fc4e747bfc24ab7bfc1f4ed7fbf9ae36fbf38323fbd85bc6fbce9b1dfbc1bc8dfb9c1d90fb8a5da7fb88fb78fb835accfb7bd62efb62f4eefb62f215fb50f6a5fb4fa3f6fb372713fb354af5fb2abd33fb266293fb210322fb1b61d4fb155584faf96fb8faeacfa8fabfc472fab0dfb1fa93a30a
  | 7, 48 => 0xffff0634fffae309fff63976ffdf9257ffc5183bffc10572
  | 8, 0 => 0x117fcfcb1106cdc71101c9f510eee49c10bcd6ce108a8de8106971dc106602d20feca8e60f970d4b0f8db40e0f88aeee0f52f7e70f1c517e0ed133ec0ecd7e060eb2ba8a0e532e160db6ae630d359d660d2e3d660ce9f5680cd4669f0cc838990c9500f20c11c00d0c041eab0b203b970b15b6280af1fed60af04ea40ae68dfb0a9f6c030a5133e10a4a180909efeca509d69a7109c8d28f093db6800907828d08cb2a3508719fb807f0d02407a3890607852a5a07540f0806d33f7406940e550626d89105a02dba04be9b5d0474ad560451cc9a03e572760346c6ec0327c54502f5fddb020fff7e01c0cf2f019bcd0d0193adbd011dc73700f26ece009cec3f
  | 8, 1 => 0x244d7067241a19e7240356ad23f62a9c23bebf212370825c22b3913a2238b79e21d460ea21b44742214b274120c6561e20bd10b42085ba6f2075d0ad204508b5200eb3ab1eb180c41e21c84f1e08fcca1dbf2e791da0f8bb1d9a46a41d42c60e1d3ebfa81d0c61251c9e7def1c7f660e1c3bd1d81c1160c61c02e4e51b96e8611ae554351a51558f1a3039c419b15e6819959b0d19728323196939d2196926bf194eea6e1917953718ed5c0818b98c20189246be180f157b17c02815179ba5681703b38d16c885cc169f5cd9167ebc1d167506e1161ad83314c25be7147be17a140ddc3213b478a2133606d912d88d1712cd736512b53745126f593f11c9fc59
  | 8, 2 => 0x3d41059b3ce7d84a3c79d3023c5cd0913c0f54cb3c05e1c63bcc4b8e3b9517d93a4a87f9392a12193889bf72387f886f376a4f6936de1e22368f6cac35db2393352b3a5934d1c21a34bca48e33e83ed833c0c90033833edf3354954533513a6032c96d1e327c9e7a3265f79931c32ec331b30d7c315f0dca3116eaad3069bd2d2ff1212a2f1583e82eb1aa0b2ea7d59d2dbb214e2d6782ad2d2b64b72cfdd4b62cf45da32cebb6082cc710002c9d909e2c8995d12b7a0cc62b3933972b384c952aa950482a5066c52900b4f7280d857f27ded55727d93e0027c93ad127928aca26dddbc726c74c0625e008592563fe192547379b24c4815c24ba3ed6248349f2
  | 8, 3 => 0x4ef5be6c4ed13bb34def43ed4dcff4e94d90f8004d2f3c8a4cfebf194cae6cf64c8d80f44be20cd84bba97004b8b4c2a4b550f714b0d46544a93910d4a258bc549dfd61949c137dd4937a4af490e14d748be36e9482cc71147e56217479295b946d9577146cd9c50465f78f8461f18e845c571634541e848452bb7f644aae8624433319843fdcee443cfd02243cc419643cb072843a4cbbe438a0115436b49e5424b4c73417604ab412582f0411da5b740f62fdf40b9cff8408d4406403d8a8a401f2b8a400015073ff1a89f3fd89f2f3fc0243e3fbcbaf63f9ad3953f521ef63f1911403eca17bc3e22f7d83e0da1cd3d9f9c853d9cd9ed3d88f5423d7b1e3a
  | 8, 4 => 0x64bb1a686438425e63e033f763e020e463ce02366257e376621b7fc5620d6f8d61c5b21561be9c15619f6a4561318505611f665760c081b760bf4dc96091d258608a602b604bbc7e60364b426013f4555f6ce3e65eec2d245c8aa9605c5597f65c0fa18f5bf8a09c5bcd8fcd5b8a9b545b7badac5b1760205a910ab55a6e056858c7da5458bcfd235820063956cdce4e56a65876563d6c9d563a3637560409b25516b86d5514da2a53fc1e2653e9ff7853cecfb753ad13b6538ed0be532569085310cae852d41b9452877727526f455b52377d0751f0701b51529dc45123e01950d632f750c1bb7d50a840dd509f8ca35036a9804f85907a4f1c75a54f01e97c
  | 8, 5 => 0x773a3b4c76e1ad9c76cf8eee76518918763d4dee75a33707751d0c7d74e1c74f749f06a7740279ad739f2b3973793d2472f58c2c7278be20724ff73c7230429971e3fb2171a29ed371801e44712a2db970aebe3870962d48706ffaba705b213270519bba6fef2b266f36b6b86ef5db166ef402f46ebd78496e3ca8b56e05b5cd6dd672446d97aec66d42739e6d16df326ce0bd3b6cd46e566c96dad26c8cdfa26bf5ec266bee9c076be3cd786a75398c6a48894c6a314b076a0e5a806a04d46d69fc3c1a69904ec9690b0d3968d753bf685bd80f68364bbd67e36ec267360e8c67108e52664b1a336640f86d6608c41365be917465870c20655e0be165508c2c
  | 8, 6 => 0x8b9a7c8c8b3625d88b1d15ca8a3f96dd89cc6f6c8969c355895dd9a188c3fb858899f1fd877f470c87263362871dd38d86bb27768646d6de861b4d8585db428985b3ccb1859d96c6857f37778513d73f84d0ab2d84a42b8b8402ce3784013fe783b31a7d836cb1a683490ab083199136824ebd76821d710e81f5a8a9816c4ed8813745fe8130b34b8128f3f38124f5e7810644fc8077f719805efbd880067e947f82a65d7f2d59fd7f1e4fa97ed5e67c7e4db8a97e2b63ca7e2a903d7dd7bdf57db0481d7d57e2b57b7c8fb07b4367897ac297f57ab727867a5bb7ea79ff8fe979b86a157985c097795af53878e9908978c21ab178ba6f2e78a93579779b444e
  | 8, 7 => 0x9c6b500d9c4ff64e9c4dfd449c26fc249c0a3ca09b4c7f429b0e75849a80d3c49a7af97c9a00e6e399d4553f99661cd8991cda3d98c8770b98a7fe43989ed4679839f57d97de4ccf97b7adba97a2ad88979476b897941ecf9790a9e0977c745d97181da9969761cd96608734964fc4fc95f9626495ed985c95b97c50956af0e495546bd094ea215094dbd1b49492ddb29406f9df93080b4c9301e1e192e1305c92bd4609928a0576923c767591ffdd0791869cbe917f8e97915051969097011990943691903af60b8f95124e8f87e3d58f66a91b8f0252678ed4acb68ea1b5b78cea63e38cb80d3c8ca877188c90870c8c5ba5cf8c53b6888c27a7848c0b847c
  | 8, 8 => 0xb6b375dab535655eb523cd87b476358cb3ef6d88b3c7f7b0b3b19fc6b25ec8e9b1f1f8aeb1838f47b158ad0fb14a7c74afabcd08af8e44b8af7aafbbae5dd3faad48081dad1f9a1cacab5189abae1b32aba98afbab858806aa70fe3da9ffad1da9536d8da91c00b9a8fc3611a8f48ae1a7787976a7697e48a7420870a6bfedc6a6bea662a64e8b36a643b4c5a61c3eeda5ef21d7a5dd0329a5c5513da54e664ba4c9dd97a451de4ea42a80b8a3dc3944a3d3d878a3bebdf8a3ac4ce7a26835d3a203df1fa184c90da0bdc985a08ce91fa05927dda04f7c21a039bc459df24a1a9deb9d439de491ff9ddb52d89dd97e959d717a869d3b975e9cf9c3bc9ccdfc24
  | 8, 9 => 0xca94fea2ca8c625dca86cefdca5896e9ca1e5d15c9ad816cc98e47ffc972257ac92fe007c9123a57c90dcec6c8f91191c87c4895c7fd48dcc79bf6e5c77d5d96c76b3ee8c66c1ee5c6579413c6457565c5ca4838c5825014c563420fc5547d17c52d073fc4ed5b06c4cca2acc492f2f4c483f80ec3753fb4c33bcbb0c3101f35c242cba7c18ac36bc182a07dc169a7a0c09467eac08ae272c088584ac02126d4bfb0bb14bf942fc8bf75efa6bebd2cbbbe871248be769f18bd95ab3dbcc844cbbc9c95ffbc64b401bbb7e986bb5f66ffbb389c78bab4727aba84354eba7a062eb9a45e1db981579cb93140c9b9046fc8b8b93da7b806c79fb800f691b7f96484
  | 8, 10 => 0xdbff73e2dbe0235adb747efcdae1e332dabcacbbdabc3acddab6ff36da9d839dda70651bda49f4c9da067d68da025fd3d9e2caf7d982c8fbd97c8480d916e5cfd7d06e5cd7c3a15ed7c1c93cd7a6873cd753c3f4d71460e3d6f25df6d6d37c15d6a4388cd69e5019d676da41d6494dafd6363344d5d1e85ed58f793dd544585fd53fdb85d50030ebd45c4130d43def69d41a1202d4034cd6d3f12e28d35f5289d358ca24d304bc80d2c7c583d2b37aa2d271ba71d24ac501d23eabb7d175aa0ed118e234d111535ad0ab1f49ceca0d03ce16f6e3cdef810bcddc4f2fcd79adfbcb78c448cb694c08cb5da1a9cb41d630cb0df9edcade8301cacb121cca965058
  | 8, 11 => 0xf179c596f0715766f071128bf029aa86ef2e9b0fef2e4d3def1c2e8feeb98278ee9a4055ed876edbed71f1d3ed69ac1eed6973f8ed36436aed070007ed03ec8beccf062fec4ae460ec01c0ebebf3dd49ebeba476ebe13684eb8687baeb7d2b56eb6b0ca8eb5bd121eb5881baeb1c83beeac36ef1eaa4b7c1ea5d0618e9f6ba3be9b88a37e9a376e3e9877a69e95ac8b5e8a9e5dbe78c552be72b167be6c3db03e68136c5e6527f1ce5856fa9e5685c65e5563db7e3a3bb46e3412cc1e286305de23ce90fe2182b15e1c5cac5e1c02f6ee183f5d5e173acfee07b3ab3e010dfbadfcb65f5dfb8f64bdf5c7d15dee0cbf0deae0fc1de7c5035dc95c869dc851221
  | 8, 12 => 0xffb3f673ff89d50dff33d146ff257e59ff123350fee73185feceb7ccfe5a0e72fe48ee2bfdf7bd66fdf4a2a0fd733225fd1304b1fcf0cb2cfc4e4806fc453af5fbed5420fbd97b37fbcfa734fb3c38d9fb1f7172fabb6945f98cef47f93fa945f8ec2452f87f3071f8437cc5f7a272fef7601a9af6b22f67f6a010b9f63e7977f5b49804f4ed8e48f4da989ff4b6683ef46969daf452118af36e4cfcf32ada54f303e5cdf29f8f19f28c5bebf1de1c4af1dccc71f1af9c79
  | 9, 0 => 0xfe971ab2f9554771f92dd199eab44034e5f2c308d43a869fc68acfd0c43bc065c0a94172c02871deba47a138b749d50aa0e187959437159c8ff96af68f8b65ae8302b3d677cbd18269904ec962a89ff75d017f514e31041e44efaef6448b58423ef2c9303d084ce7272ba4ae196926bf
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x21aa620a603cc414c0029017000d29882a02801954310830700318848046040053140424c0800209a0429818018c4240e302001200b18a609080694c41501400c6212601810000053109202e620aa421a80a81531084150040000200461000000023040200000000000000c000008c300800000011803100000000488c2000000046100400006014c424c0b988290284200a150d450c94070031884880604814214c415004000011801100000000008c100003188480c6048163105421004000d298849817310542081401
  | 1 => 0x848804040043114204c1c0042a1801183f310535002405c63008281480a0a0694c41501400002120310100015430123070021a8a19260e0000000028424008622801183f0189531054050e834a620a80b8c6010504901400c620a051808798c414124050029aa620a602006540e048c1c00c620a0918080000531052010010aa021a60fcc414c004901610c029882a02a1518324c0407a6210a020a80a00000904008100000120091020000000002100002186001460e006510d008c1c000d298829808000005890204
  | 2 => 0xe620a0102480a00000003004010a8c19260a03800c55009030400000000142000063149414c0400a021a6498380105420813016ab1882a1080a003254c414c079882a10012028000031500204003008601460e000008c0388000000000400800010d5010c3078a3188281c80a004354c404c1c004828062982001052050830100000628244080021514324c1f80a4a9882a02c701a5310540542a306481c80e0000016314810000018046100000154300e307002306481c60a00460c9204c040000000070807314950105405
  | 3 => 0x429926a00480ec00694c415014000020048102000000004010086b188298080a002150c300c1c004299286183801582150c30700180a6212605d94301643501c0086228429838010c0588530742a28a019280e0060109430c1c008601407183800190590c307000008481c40400001403148100086a9884981054853240e407000004810040800460c9320c1400861a801183f31050080a40500298a420a60a0043100028c1c0086980071838008153105301003288600460e0060149430c1c0000000030800000000000004
  | 4 => 0x84980404004350c300c1c008602c86983800855250c307000000000001200000c54048100082a908698280081421053010010aa021860e0004816434c1c000000000003f64c8058c94050010282a106020043500038c1c0086280429838014c4210530100310a620a60bd56310542101400c620a641828001a5310530500318829026020053016414c061ac620a052028018c4150830142a306480480e000001232082400001200110273105420c0405002180101460e0000080230803a8c620a012028000005909202
  | 5 => 0xe620aa021a80bc03254c41501400001a005101800154340e3070000040918400004350c400c1c008c19240182f018c4140a40500312a620a60a002150c038c1fb26402c64a038010d0080e3078e1920b10a80fc063105049014008ca9884983d001a531054050031882a1a6020006416434c1c0086a1805183c354c50105405e620a0b21a80a0002816430c1c006292080182001805250d3070010a8620060e00000000000202a8c19207203800002348c2000000062804408195301641501400c021a0718380081450c9301
  | 6 => 0x86834a620a80a002150d430c1c00a002c8618380000424022020021a8600460fc05354c415014004282c86183800d54301230742a828a19280e006010d028c1c00c021a86183c70c9350854070028086a1260e00600c9430c1c00ca21a07183800c52408030400000a012040800434d4008c1c008a21807183800005010920201034a620a80b1c3254021501c000000000001000003200e20986b188280480a004214c414c078086a9882a0280108059053058e1926a00480e000010123080000c620a05182800c553490304
  | 7 => 0x1800702460a000001643481c000000000000000004140a201002128401c60e004140e048c140000218051038000052505201000320b19260e00000c004881c0000000000008008530012307003008682460a00214c9048c1c00000000708100085500c93070018a0b1206090d6014c4150140000192641018558c4140e40500312a620a6020000105230800000d218091838010d0590c307c63288280480a000008c10480000a4a9882980f650c0590d40500280a62126040031490008c13b20702c82a028010c4500e307
  | 8 => 0x2100b10a60e00460c9038c1c0000000400848019432412307000008281c4020053016414c1400002908090280000324c8205002306498060e0042140414c1400a628082982800c005905305000aa0101c60a006014c414c1400002188010380000504c82010000000120208000000032040c0086a988298280149531053050000040990402001540a038c140042804091838000003812207000000a82440e0063105300c140000102071008018c41402305000000018a20800000c524081000c0192051828018041412305
  | 9 => 0xa021840e000011420481c0064a98829828000202812307000000001c20200414d4008c14000002c829008018035485307000000502440e004150d038c14004280405183801804140a305001800501c60a000010c30081c000502c82982800853240e307000000002420800214c0028c1c00c021a05182800004350c201001920101c60e00000000184080000228649038000043012207000008681c40e000000030040800a6a98829828018c414123050000040824402005054c414c14000a8aa071828000003812201
  | 10 => 0x20a8401c60a0005485038c1c000002c40900800192500e305002306498260e006050d430c1c000019001102800000280e2050000040992402000000204881400c2a1001183800003150d204000000000420400000d504881c00c010a07183800153240e3070030a6418060e00514c9320c1c00002280710380194324023070030a8401c60a00064d4048c1c000020009103800004050c2070000042a1840e000000a038804008a280649828000a038123050031882a1060a000010c00881c000000080082000004300e207
  | 11 => 0x1900b19260e0042508008c14000018246100000150280e30700230a498260e00414d5420c1400c019205183800c0038123070010a8418060e00460d5204c1c00c021a091838010153105305000046a02460e0041508008c14000000020081000003000a205001926418060e0036485008c1c0000000010840008543402307001aa6a10a60e0065105304c14000101c09183800850080e3070031a8081c60e000008503881c00001020510080019038123070010a6480460e00600c9048c1c006c00405182800000080e207
  | 12 => 0xa420a40a000001643081c000021a609038005903812305003006482460a00514c1420c1c006001407183800003200e2050000040a0a4020042140214c1c000028064102800d94200e307002306480460a000010943081c00c022a42983801050081230500000000142080036416214c1c000021a861038008535508307000000000001400600d5420c1c00ca98007182800594500e305000006001c40e000010c42081c006c82c829828008542002307001820502460e0050016214c1c000028064902800000540e207
  | 13 => 0xa0a1a40e00000c943081c000010a0910380185420023050030a8401c60e00000c9200814000000409103800192500e307002320b19260e000000000000c006402c649828001a21412307002800b20a60a0060145430c140000014071038000000109102003288281c60a000010943480800649a8011838000041412201000008a9024020000000200410000ca280718280149501053050010a6081c60e0041402028c14008a280649838000a03812307001800b10a60e0032416214c1c000c82c829828000035012207
  | 14 => 0xa4a1a40e0016494038c1c00ca980071838000002812201001b00101c60a00000d4204804006c0040918380085350023070000040a1040200000c9320804000022842903801094200230700190a019260a0000094038814008a0040718380109420c0307003188290260a004340e048c1c002c9280718280180454c93070001c0b20a60a00000c941480400caa0a07182800000080a205000000502440a0005505038c1400000aa0710080194414c93050030a8601c60a000014043481c00c0a9882982800d92500e307
  | 15 => 0x3288680460a0000114324804006c82c8098380019058c13070000086a0a4020021508038c1c0064a8042983800004150d201000328a01c60e00460c9300c1400c020a07182800c002812305001aa0b10a60e0043416214c1c0064804091838000032481201000344281c60e000009003881000002280710080105434c0305001926a10a60e0036541214c1c0000102869008000000000005000b20b19260a00214c9300c1c008c192011838010d0280e307000006401440a000540a038c14000021a601038000043081207
  | 16 => 0x1b00101c60e0021416324c1c000029286103800c8500c93070000084a10402000001502881400c010a051838000203812305000008420a40200464c1048c1c006c902071838000043481201003188281c6020000141420804008c9aa42983800590590d305000008299040a00324c8008c14000002c8290280000414812010010a4a01c60e0000816414c140082a1a05182800003240e2010000082a104020006945320c1c00c010a0918380000000021040020a8418060a0032402028c1c000021a051038018c4140e305
  | 17 => 0x10a6001c60e00324c8008c1c000002c60903801402150d307000004a01c40e006150c300c14000d28a861828018d4240e30700000a2a104020061508300c1c0042982091838018c4040a307002804299260e0000145430804006aa80429838010d500853070030a6400460e000001632481c004299260983800c0028123070010aa099260e00154c0038c140000190401028018c40412307000004002440a000640e048c14006ca1060183800020280e3050020a8a01c60a00464c1028c1c0000000010848019430412307
  | 18 => 0x1c2100000105028814000aa2807183800854340e307003284280460e0041540434c140042982841838014d53101307000000702440a000008002881400002100710280002058853070021a0b20a60a0061515038c14000c82c42983800850280e307001b00102460a000014d24081000010140718380085454c93070021a6001460e004350c300c14000022a629020010c5010d3070021aa020a60a0041416434c14004281c091838000043500207000004818240800434c0048c1c0042982051838000042081201
  | 19 => 0x2180b21a60a0060145320c1c00a0a286498380000314802040010a8a98260e0000100314810008c99260183801093050830700192a620260e000014143081c006c004051838019432402305000008a19240a0063141414c14008281407182800020281230500000460144000063115214c1c00c498205183800193500a3070020a8680460a000008543481c00001920510080000434022070022a8a01c60a0036481048c1c0060a9882982801094200e3050020a6001c60a00038d4048c1c000019209100800d92140e307
  | 20 => 0x1806a02460e0036485300c1c00000006008400000320122050010a8698060e002150d324c1c004a92807182801804340e3050030a8600460a0046416324c140064814071838010c5010d305000006418040a00000c0048814000019209102801803240e30500000a421a40a003240e048c1c00001aa05102800001540e205001b28a01c60e0036508008c1c000021a07100800c93000e3070000060a1840e002154c404c1c00c021a64983800002500e2010022a8a01c60e000010c434804000018a0510200059058c1305
  | 21 => 0x1926002460e0052540434c1c00ca19209182801454350c305001b242a1060e0030416214c1c008280407182801143000e307003288280460a00214d5204c1c000c82c649828018c525053050022aa019260e003040a038c1c004a9280718380185420c0305002306a90a60e0006416304c14006081c09183801803240e3070030a6401c60e00414c0028c1400c099264183800d92140a30700000641924020043402028c1c0086a18011828010530012305000320b21a60a0042508300c14006c90a091838010d00812307
  | 22 => 0x6001c40a000008542081c000021a091028000005901207000008418040e0000145420814000021a8610280000001091010000082a1040a00001150388140000000648808000000108105000000021820200000004144040000190601038000035002205000000101c40a00000c932081c0000210011028000050105205000006a00440e0000000204404000021a60102800c9320c0305002326480460e000010d028804006498005183800004150c201000006a9024020036016414c14000021a09100801944040e307
  | 23 => 0xa010a40e00001404348140000102091028000042508207000000001420200000c1038814000010a64903800004340a205000008418040a000009503881c000010207103800000540e205000000019020200000162048140000202091038000000012102000004281440e00000c002881c0000000840808000053105205000000002420200000d542081c00000000708380000430c0205000008082440a000010c038814000021807100800004150d205000008400440e0000141420814000020a64902800003040a207
  | 24 => 0x21a20e0000109038814000022a409038000035012205000008a90240a000014d414814000020a649008000051508207000006a01440e0000081028814000010a601038000000012107000000021020e000001621481c000021260103800000010010700000a019240e000010102881c000018209103800004548520700000a620240a0000109008814000022a07103800004140e205000008a98240e000000043440400001820710380000504c82070000082a0240a00000d520481c000020205102800004500e205
  | 25 => 0x6481c40e000011532481c000019207102800002040a207000006a01440a000014142081c000029282902800004200e207000004290240e00001052048140000298809038000035485207000006a10a40e000008104881c0000192011038000005881207000008280440a00000002044140000190071038000000080105000000b19240a000008500881c000028a86102800000080a207000008401c402000010d008814000000080883800003040a205000000021820e00000c1048814000000009082800002540e205
  | 26 => 0x6400440e0000109300814000021a071028000041412205000004298240e0000016304814000029a829008000042508205000000021820400000c930481c000002c8690280000504c9207000008480440e000010d04881c000019205103800004040e205000000019220a000010d20481c000021a649038000032402205000006482440e000010c008814000021a80903800003240a205000008081c40e0000000038410000019260103800000000a105000000b20240a000014532081c00001a84090280000414c0205
  | 27 => 0x1420e00000004244140000000648838000000002105000000001c20a00000c803880400002120710080000524c1207000004a81c40200000c920481c00002026490380000454c120500000a0a1840a000014132081400001aa40902800005350120700000a090a40e0000115324814000020a609028000030508207000006498040a000014141481400001a840903800004540e201000008481c40e00000d5420814000010207102800003500a201000006a0244020000000320414000010a8090380000424c1207
  | 28 => 0xc8107000000018020a000000030441c0000000608828000000085107000000000420e000000030041c0000000408838000000105105000000021820a0000000404414000000084883800000010d105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x8150341404c1203011008110400f0140e0340c0000b028090200700c0601400010030080200400
  | 4, 1 => 0x380e02c1b0080e0181a0501906001044170580000810
  | 5, 0 => 0x3c2e0b42c0502b0a82903c2809c0f0982505010090230882105c0f0082003c0407c1e0741c03c0f
  | 5, 1 => 0xf43c008110040b0280c0683b0e83905038010310cc370d80c0d4040d033044320c430040040bc05
  | 5, 2 => 0x545103c451404f1384d1304b12849120470cc0c010281182d014331140f1104310841038400fc3e
  | 5, 3 => 0x30651906303c411886103c600105f1285e1745c16c5a1645815c1a02c560385501014150530c452
  | 5, 4 => 0x44311c84e03c71044701bc6e0105e0c8141b42d1b00503c6b0346a1a41b1a05e19c66178020443b
  | 5, 5 => 0x907d1f0160440b1ec111e80b06c241e4781dc0f1d80d1d40f0440e0900a030740440f1907303c11
  | 5, 6 => 0x2285f044892205321c640840f21885210140a03020c1002c1a0088207c81190682007f03c0f1f80f
  | 5, 7 => 0xb40f0b49200c910501403c410444b038900105203c140308e23c010c43a2080c238542348c22c73
  | 5, 8 => 0x104010301121c880509d1849c26c0426893264140c4980c497190930149625452250140381024c15
  | 5, 9 => 0x2acaa050a903c612a02929c2d07c3a01021298a5290a32888903c0406c6108ca1010a018c0427c9e
  | 5, 10 => 0x2e40a2e0b709c1607c64220b6050b52d0b303c0f0d4042000e2c8b12c0af03c2503c072b8ad080ac
  | 5, 11 => 0x30cc1054111f00f1ccc2094c1030212e87c02cc02fc2003cbe03cbd0100e07c7c1d80f2f0bb044ba
  | 5, 12 => 0x3c0f324c825cc71bc02028420444101001190b52cc0e0f40b1f0143180b11838068c51501431058
  | 5, 13 => 0x34038084cf15c8003c531547c0085e1901f338872e00f3346603c421480f03c46330ba2080c32cca
  | 5, 14 => 0x35cab3280f07c0f014d606c4122c0f03ca003cd502cd41900f220041904134c410140e22cd22c8d1
  | 5, 15 => 0x3cde3741a370db02c4526cda3640f1b80f0840a0380403c9302c1f0440f104d803c0f1e80f1e45d
  | 5, 16 => 0xa8452f01638c8e07ca0120e202ce11140b03c840b47d03c330b40a304e00100f0680f1d08337c47
  | 5, 17 => 0x23805030880500111c8b034040100e010150782d144110840c1780e0300c07c04050052d4b339021
  | 5, 18 => 0x3acea29ce93a0d40b40f0505e39c0f28ca006c9122ce61685e304041bcd5150e50505b0c4212200b
  | 5, 19 => 0x3bc5e270ee3b4313b0ca02c0403c580e497318763a415178cd0146d24c1f
  | 6, 0 => 0x4105e3109a40d0217901400043fcfe3f4fc3ec243e8f93e0043dcf60b0113d47c3d0f33c8c93c4f0
  | 6, 1 => 0x46919461174591501105450fd4340f44d1210512089114410f4390d4310b0b10a4250841c4341905
  | 6, 2 => 0x4bd2e0b12d0b08c274614b00f4ad2a4a52849d264952448c2c231224852047d1e4751c4542c1051b
  | 6, 3 => 0x14144e53d4f0043c53b4e80f03d3924d384a137145364d5043d4cc304044d133129320ad314c004
  | 6, 4 => 0x50d49304645210351c43518360911a1782c514f10114450d425054003c14091121793f4140f28d3e
  | 6, 5 => 0x5055733d564355503c9b16d04551535493d201155440f4c55007d110902c1794f5394d5314b2994a
  | 6, 6 => 0x108c0b0045956458d62585601b80f4a4b70b55f41404128215780f5745e0c55c56c0f5695956141
  | 6, 7 => 0x500f011700316f3dd575b80f0116d1aca026c0f0b16c5aca65a89f03c241051b5a56859c5e4fd66
  | 6, 8 => 0x3d2346d7d1057c5ed7a5e578331435dd760c404105751797440d730b05e22041499725c40f49c0f
  | 6, 9 => 0x505e62d8a624f14b18859187618c93d90a4455e12d1125585611834b18240581541804717f5f8f1
  | 6, 10 => 0x858e3580f03c2c64c6f4fc24139413f507494c9648f56441f6418f498046398d4445603c2163004
  | 6, 11 => 0x671043f5434d1330b40f5c59766c2c4459a435654b54742095664806613d65d963f40f6559450841
  | 6, 12 => 0x4a0046951b691a355da203da1231a003c2c0b05e67cfd678414341f03c0f4989365d1a5399d4fc95
  | 6, 13 => 0x6c9b141941631376c1533cdaf6b8c16b5ac03d4d03c206ad44090596a861499a93c5a8424dc69da6
  | 6, 14 => 0x3c540010046e5b86dd702780f03c5e03d494fdb60b0a603d316d5b44540f03d3903c25589286ccff
  | 6, 15 => 0x5100f5245e411c24e51d7052f491255bc1f7018d6fd4203c0f091be6f42c1f1bc4982c6edba50c95
  | 6, 16 => 0x7300443579179cb72912714210919e7240f720144fdc703d12718043f11503065715c462dc317947
  | 6, 17 => 0x7514474c806b485304f67484b231d12dd575200f03ca3119d0010f0549cf411ce254247345e6ccf1
  | 6, 18 => 0x77d17779413f52f7745e3f595771db1852f768412210c03dd9714ae55c7c760fd40dd7409d6051d5
  | 6, 19 => 0x5082c5984a46de97a14379c5e011e67940f03de478d1871de2785e03c506574513702c46d2a0b162
  | 6, 20 => 0x7cc5e4c9757c9127c5417c07c449283c4c97bc2c181a551c047b9ed1902c6880f03dec0b1eb7a84a
  | 6, 21 => 0x118d1042c65c24091f951df80100f69804045f7481421792f010144dc0e4a1f63c5075e04a7d5f4
  | 6, 22 => 0x8050d3040f7ec5e7480480170010414fdc87fdfe4bc7c3302c03c937f5fc7ec2c105fa3c51348c2c
  | 6, 23 => 0x4e54382c1451a0a2300e634048260858e070b2068140f1040f811c880c51679c1429f0770a68091f
  | 6, 24 => 0xb0fc1bd43845bd6342c3c47c0b0803dcf903852105233c6106e60f5960e8340462dc741112830a6
  | 6, 25 => 0x865044bc0f10552419060b0248605e85cfd6e4fd011b042616854f181e1403e138480f525a432521
  | 6, 26 => 0x461e50121e8690f050544be0a875121b91c6d0398702f03d0d6561b181431821a3e207541b04145e
  | 6, 27 => 0x1f223180044d49f8889b441ac0b1531048c7ac2c191244904a462218800f87d2a62cf15946e0b09d
  | 6, 28 => 0x5ae2a03e298a09b43c2c05227418040b2260b00f5c42c491570b00f895c5891424345e635fe4e02c
  | 6, 29 => 0x50c12900f3053950e2b090f14351253df9506045392f3f45103cfd5055d0908c3c42c455070b02c
  | 6, 30 => 0x6a2321810819124306310999c6006003d4d4fdf48c22f03daa499240122e3f1510822d43c608b011
  | 6, 31 => 0x4340f1840f8d56250c0f81204089e88d02d0100f75d640112607de230502578046c233490460500f
  | 6, 32 => 0x3705165a3b8e90f3fd2603cc93d42c8e63845404086371280f104513f6364bcf5179324fd1028112
  | 6, 33 => 0x309480500f5d42c299bf685c88fd328f8a603cfd4c0048242c575498f63c0110a2000f2540f104fd
  | 6, 34 => 0x5a44a8780410584050411780f26e436aa428719e4a8fd9049b1f1795e00f54d54106400c5cf03c2c
  | 6, 35 => 0x180615980f6f532280f94802c2310d58248502476e5919198c40c414bdf42dc0f9158d1510c91115
  | 6, 36 => 0x3c4fd02c0f3d42c63c8c9324b03d877e0a1445441801449a4a66604192498143f05153298bb35922
  | 6, 37 => 0x5190854a532999754c4b694956912268d02689c50b2529453f891485905e03e504358193e4e93404
  | 6, 38 => 0x678c1298514ed100b1410b11654d8b1798d704c4052553c174104a803e54231124e4c96780409251
  | 6, 39 => 0x535262ba57400046ed7c5055d415413e64471618585b8800f11840b5dd048100f1798d959b41042c
  | 6, 40 => 0x179304182c179231784a54d4650db19645e1b80f43d1a02e58515e27202c6d8db70824050a66609b
  | 6, 41 => 0x7e5d4fe5c9108c4191596d3d945154a8c42d12403d2614404184244815416e5a418410b0f88863e
  | 6, 42 => 0x491d408662985d64922657c048b25e27d3423126050244e4f170a51011d69806097d121bc049787c
  | 6, 43 => 0x104fa429e58112699dd2454cf2f13999804869067ea6555c0f011bd14664331b998d541785e3f520
  | 6, 44 => 0x419489ac8024d1b182325187c0512358db69a843179eb2784165e69010043055d2226846d041782c
  | 6, 45 => 0x9c00f7dd205082d9bcfd03d3395a6e4866d5753f050044142c4359203d1b26c2c0106b16e6c76656
  | 6, 46 => 0x535042992659651105650500f091249ca450106f4452f9c4057e54764dd607d695744194451038f1
  | 6, 47 => 0x27561819f881677409c862dab0b276012754fd1f0850d129b03c40f03e7403cf629a390b0eb9cc04
  | 6, 48 => 0x41e269edc55e80f59005051879e8c14a10e0b1c5502791044152d460c5415c87c4217403d8f7fa78
  | 6, 49 => 0x7064f0b1283240417971449cf6f80f40c2c4c8410154156d0d561e65062a9f488168410527c03d38
  | 6, 50 => 0x8699703e073d21ea00f20519c09106231049fc0f410f512c0f8685e4982403c5b9f9083c44144619
  | 6, 51 => 0x3f86fa1804491e8a149b832844712fa0c2da09c26cdd7011b53380fa04e58a91228c0f7880f3edb6
  | 6, 52 => 0x77d044b804919404280fa2df875c411459c4e68a0111e4806150c41a242403cfd6c552a21baa1cdc
  | 6, 53 => 0x9945e324a65d604a3c04a3a8da305b150956d80e8b00444c516d851280146200f03c2c0b00f181e8
  | 6, 54 => 0x428229c4851789551a903f51b03e70254514363350d53050641842c3042c1793c3f4fd4c9468be04
  | 6, 55 => 0x5082c03e94a4c8c03c5ea4958a442d0123603db65753f7c115419fe4994c43c149584145404105c4
  | 6, 56 => 0x48cb78fdd9a60044c2978615303d241280f55e3ca59e66358751d2f461583300f555963598da540f
  | 6, 57 => 0x978fd0302c4207c5a00f5088ca7a9d68804499480500fa729b591f50b10ea680417a5772c14a6578
  | 6, 58 => 0xa8623414a3050510110520108a800ca7c5e9145b1798080c0f5a5ac3c80c0c4f94200f0116b6b1dc
  | 6, 59 => 0x788fd609cd5c5422811e5507c5fe324550372d7c438047e158011771282c5953f634149c0c1782a2
  | 6, 60 => 0x599324fe2d5902c7d80ba99609405e0308a57553a94f1936a43255e178046c40451ea30d8f10502c
  | 6, 61 => 0x5492f17841435b295906951491f0eb105f84bcfd5040caa128304144350d03d2c576a716e1b50db0
  | 6, 62 => 0x3f6ac46d24455ac5f08c17aab26e043d1b627cf2aa9fe051ac3e14c772a91042c03c8c4bdac23226
  | 6, 63 => 0x630f1ab9120b1851282c4bd2f03d0a03c2c54d054344aab5181844143e042f20c1f184498619cc24
  | 6, 64 => 0x716510b1430502c418f86dd04230fc07d32178f9ac02c96e5181c51abcfc09212118f650d8b50e48
  | 6, 65 => 0x830a6011536715d0845e560040b04a5c1059780f9550f43c14900c103c043f2b14546f411572858d
  | 6, 66 => 0x679fa16db0152b70800fad82c03df9ad404ad23703c5e182b354924874cc3c4462540f4f0dc03eb2
  | 6, 67 => 0x4900f220a6305083d40f0102caf2bbae80f740f003c26994414a02c1040fae6b8635aa0917f0b143
  | 6, 68 => 0xb00f03dd9444042dc0436cc19fd2f0509f325393e4242b9aeaf9d83c40b7e0a64e58daf55303d37
  | 6, 69 => 0x12915491b646c1471a56144fd03d044c8fd03c0f4140f4480f43c644bc4a03d640b1172542c7780f
  | 6, 70 => 0x44141040faa85b01275b0d32232c24fc0f7b80403c1443d2f7bd08016ac23041b04c14eec0afe24
  | 6, 71 => 0xb1520011fc6c07c560361058d548046dd708005b0b12f1180f24c518a9f86780f1785e6e45e052c4
  | 6, 72 => 0x4506e8c841581e6714f9011240c59c0da47b1c2c788c9104141f1166c4f166d41b18045c20425461
  | 6, 73 => 0x4bc2c090c17320b1805b1068c71c2c50a7e220f6178113f58158cf5b21130b2646c106599c7
  | 7, 0 => 0xb52d3599c803e0d562d24eed1b40fdb3c5e812ce3dacd600fdb3160b2d3b6c0f55c1879daca562c9
  | 7, 1 => 0x7e0fdb4adcb6cfda32ceb2c0fb6ad9b652c559329cd8d61ed81818db5ed6b55bd3265e65d037a0f6
  | 7, 2 => 0xb9ae54bd26b92d6324f1326e33252fa4c41806cf46060b2908b8ae15c13b5c0f5b82ccb4edfb7add
  | 7, 3 => 0x3f6ec95cc9bac2c63657b685e3f4c9baae92998d26c6003d0849d3bba1463f2deb9ecb325a0b792c
  | 7, 4 => 0xbdaf5bd2de49eebbcef24613b72118bc6f0105106c6ecbacc9b7cfdbbd803f6ee091053f5c7bb5c7
  | 7, 5 => 0x56095bfd2f5c40fbf92f3f5376c0410b0fd326fd181c56c60d092fc182fb6aafabe6f8714c9b4af7
  | 7, 6 => 0xc2587c22d33f707bef064a4f1c16f449b04b54c98107cc0d563f542c09b195ed8c065781cfdbd300
  | 7, 7 => 0xc4b11b2acfb3eeac231003f0fa48c9c394dbecfdc36cac330b8370a3249b6000f03d58b2afbc22d7
  | 7, 8 => 0x6618d3f71ab285e7e060c431903d0895f183f4c9c5ecac5aec180f1b4f15b2dd6090c9c52f93d713
  | 7, 9 => 0x6f45ebb0415810376956a32e1c79b9482e655c60105988131d7218dc713b560fe0b318c1b1b3c558
  | 7, 10 => 0x561fe49956325103d52f49f15178f1be71155acab5f203f6e06b18d59b08602eb326ceb9060c7d3b
  | 7, 11 => 0xc991b49cfdbaef4bd0c903ed2c97093c4042985e506e47e0c9b386077324c8e0dc89c8a33214e6fb
  | 7, 12 => 0xca257421469792f5989503d87b55bd4eede326043c42c5830f03db9bd327bec0f3f461c4eff6c523
  | 7, 13 => 0x6fed203efcba526b572b602fc3d6cc602df6c40f3f460182edbd103090f53f6ef3f72aa331772329
  | 7, 14 => 0xc69f83c700182d55940fcb92761d5dca095bd2043c6d717b2acb4fd3f6041832ac92f1b532cc8918
  | 7, 15 => 0xbe4c9bf28c03f304a6cc29adf255e8c1d8154eebbcca695ca6106fcbb328b572f25495602cb03eef
  | 7, 16 => 0xb4860bb2d0be4416020d3d908ccc61811563f4c9ccad8cc4fd773088df2303db046315674fd4a4f5
  | 7, 17 => 0x423126f701324fdb66ec74a574a6d86e4fdc480f3f736cbd3bb28fdc8c9503f0ecd73425495c4af4
  | 7, 18 => 0x180f6836cf5c126cdda0090fda30603f4c9b2b2dbee8cca5035630629afc6c13b4ec04326d28121b
  | 7, 19 => 0x3c740cfee3b49e8ca5d2bb9b1cfa8c03ecacf73ccec0f104fdc54c96033a81ca6ce508c23383c612
  | 7, 20 => 0xbe6d2bcd08722d23d6ef3d731bd1c75610510744d0f283f60dd08fd03f41bc00fbaeffc596640dc2
  | 7, 21 => 0x3f4fd3f72ab42d02542c56723d1eeba30fd03ecfc1b1440f3dbd804011263d537b7860d1a3bd1597
  | 7, 22 => 0xbec60ca273714fdb670d03c60d2ed93f5d76c34a32706bf6ca6d80fc5546be4046e7495c0f5d20c9
  | 7, 23 => 0x6034db2f06baf1d4ede8505b9bb6ebc6306b29c2bbf4cb2aec5593bbb0c91f2d25740f3f71f61eec
  | 7, 24 => 0xa4af4580c9326f96dae93f6fbceefbd3d53bb0f67874e978c96e62ec2110ba0f5505df7a2f57480f
  | 7, 25 => 0x10a6bf80f50895cbde1b5f08b566abd05ed46ee254fd3f50855b509a32859aebcd692b650854dc5
  | 7, 26 => 0x3d5a02571e46ecfc02ef602cab6afbb5eec3f6d2ca05ebec9b95c0f3f753b9b526600fcd558cd13b
  | 7, 27 => 0x42170cbdb1c8afbd5cfd40f4018356d01e8cc85b49b55d4860956ebd0b543c6083f6ee1800fa4b0c
  | 7, 28 => 0xb8d378050fbc6fb180c96c06003c0fd0ad603d2cc7342cf75a3f58dd66e43c6de601c8cec2cd60c9
  | 7, 29 => 0xd76893f6327fb29a31c7b4940b28f1c4b1765ee9d0f5c9ab5cd100fd0f0d3f75b9a004680fd48358
  | 7, 30 => 0xbb75cd7b3cb48f58045ebeee4a4ef44611bd0980c8ed24a539ced053f40475ed25c13bd1cfd18273
  | 7, 31 => 0xbb15832460b4afcccb156c3409ced261ef99db08bccc971553bd8c9ca85ec9120b56d255b0955aed
  | 7, 32 => 0xd7ee0598243d5b9b3adfc1532bd187181464bdc77216071c60cfd7003f26c82d2c62d184aec49ace
  | 7, 33 => 0x3d40f03f1750b5c26cc94233b580c986d576e4606f6e003db09789b97aec786d7b92ce182841053b
  | 7, 34 => 0xb3acad7108bac0f3255d3f508721a003dc8d72d3d825eb3e923d9413267303cf503d298b966b8d32
  | 7, 35 => 0x49ada106d18b93bb7aec7f80fd8b14b90c9d86d71052c6b3523f6eeba860c8d53182f395df897a55
  | 7, 36 => 0xbbed96c73e1828cd5ecf03cf5d9441b3d29ca2ec49acc421e103cc9d9323183633d86018024bacc9
  | 7, 37 => 0x80558d980fcd90f256f4c168c560413d5b11805e3f5b16c59dd1041c82d218180b34c90b2daa485e
  | 7, 38 => 0x71eccb7cfd3f6ee582924ef58beef448d53c370cc704140e1218352d9eecbd060bd0f14bc0fd6cfc
  | 7, 39 => 0xd4ef48f52f7a0fd4eeff25769bd156b47685c1e8b2efc46060a331259860b68f543f39c480fc21b1
  | 7, 40 => 0x3f5b095c9bdacfd03d3bc7495da9263c6373f9d6c1895106d3ca905b498d3c495b90f6b6d036013b
  | 7, 41 => 0x5c0c917957cfcfdd9ae0b4adac26e97a12949f6c17b154998786ef93c745324f5b706065c2480712
  | 7, 42 => 0xd2eecda953dadb63253bca824a47533f6f0bb1bf600f6b92733f40fb29e8ccc60836ff254fe0b156
  | 7, 43 => 0xb48f53f6d3c8ed432703562ed71d233251b2552fbce554eda0becc93f424810fd4ee8c6f6f042041
  | 7, 44 => 0x3f55377060d20608dddfb3f387a2d525708bc4514dcc9a31c8b42de181e8a44a6c3cfdd865eca6f3
  | 7, 45 => 0xb4cf5cdf303db403d5653d40f3f5604ef29b5c24d3c608ef2cd120d146ef3c5b1a30fdd45b0536ca
  | 7, 46 => 0x463480b0c9b2ecfccc0f3f7401818db3332bb060b86ccb7cf5d0aeb835393d9371071559ad2be6c3
  | 7, 47 => 0x4635e03cfd3d7126e6ec6368cc49b0b405bc3b343d718ba041bdace3f49563693ca8f53f570bad3b
  | 7, 48 => 0x10fdd68fdbb2cab88fd03da0d093b576f74ef34d72d8561054bcfd95c5b502d9c52f4442e76f6eb
  | 7, 49 => 0xd013b9cf6b83604b4f6d95c0fbef57bed4103f418c95d4bd3b03f1e7a2fb0b0c9186733db42bb9c5
  | 7, 50 => 0x4eed83d6d9bb09bb2ef4986ffb3841c2344326ccb7d3b4a5c2bb187badb92980f722d054e0d3d73c
  | 7, 51 => 0xc1c6103e57bccc9bd9d6bd1089ceca4be9170958c8dedc06efb2744cbcf5bd1327a20d32728dbad9
  | 7, 52 => 0x256ebbc6f256345b76c195cfdb92f9baed2106573f5535600fdbdaa5c358d62d9c4c6061f31bcf40
  | 7, 53 => 0x26cf1dbecabac0fbaf2ac935d7e2cac8dc803f06178fdb780fc60fd9a68c6b18026d20b4c608351b
  | 7, 54 => 0x4be2e6c74b4ed60bee73cbd8003f489cd393f7157140f71d2fd1af9bcc2c420c9b6b423275c75d03
  | 7, 55 => 0xbb6d33f56040c5e63f4a81060180fdbadab7a041b28950b204c36f759aec180f6b900fca5581800f
  | 7, 56 => 0xbd156c480f6c4fd5592f3f14626f136f7659aacad612fc0efbc3a8c03eecbe2c640db99a2ca582df
  | 7, 57 => 0x81e6a17aca95eedc4a126c1e861c0f9a0f103f3f011b1104246c328ca6ca97918c24fdc2041b485e
  | 7, 58 => 0xc4aeb32736c72fbd212f95dc2cfd80dbee07f8241795d3f6ee3f53b3f72bc80c97a2eecded0b3b51
  | 7, 59 => 0x414fd42153bbc0fb792abef0801312327281831155ad0bf4c9558c9c1d4103f70b48fdb7d2f5c00f
  | 7, 60 => 0xbb2ca95f69b2af57a30d5353bdc92f4dc0f4df710b13bd00c9c8edad6dc8ceaffcbd2f3f72f9ced3
  | 7, 61 => 0x3f5c23f6eb3252603daca47043f713b407c0b3001786049b4255f6e61d583e2e9baf1703c95105e8
  | 7, 62 => 0xc6356c29b1c6345d4024baeda5640fd05e1cedc8602cac5ad97228cb3b383f40fd733e4dc60bee92
  | 7, 63 => 0x56126d7cfd5992f54c60b4ae0d36d23f72a5632fcd5605c4c96011bcfee94a6f009362d8aeb4eed5
  | 7, 64 => 0xbdf4b7a187c4b18660fd59860b3f6d50b0f1f0fd583523f40fbe45e3d40f605c8324fdbd108a32ec
  | 7, 65 => 0xa3146cd37350ae4b59c5b99b065d039a8c9326d23f61b9780fb392f5c060420f53c6fbb7e6850566
  | 7, 66 => 0x42357b32df3f6cecf56618165bd1b095ef4606f4c54f5beeca3f5b1bb13b181566e604baedfc1b17
  | 7, 67 => 0x600c97a00fc78fd54cc932518804fd3c75fbcdfe3f860bad087a2f6634a6181ac26e5768158b6f28
  | 7, 68 => 0x9314d5a57325276c4609ab3017a763f4fd3d6ed182de7a2f860153010f126e68600c9836ce03f51
  | 7, 69 => 0xdd5b18358029a8cb2edfdd2fa3276717b0d3f68c3f723326ffd6ed2c22f4beef3601b00b32303d56
  | 7, 70 => 0x6c2cf7a0fdd549bb28c9d09564ec0f5069255cf54c98dbf329326ec3e0608c93b3f158d1860480c9
  | 7, 71 => 0x182ccb7db9b72dfb8f05ddb3b3f40f40cfd32571d7dc8cfb04bfd58c4b5ea33023f7088f632d2f14
  | 7, 72 => 0xbab313271f324fdbb0fd5192929b62d32eb54f584ed4d4a5236f5181823749c604605ec1b38325b0
  | 7, 73 => 0xa4ae4bae576049bb2a573d8f5b5095255c803c24506d95c2fbc5d66146f9d132a4e5535834f326eb
  | 7, 74 => 0xb91b65c129dddc5a48fdd7655b2b4ca49184b1bd75eebbb2cf4e6f4b38f56e566c0a5e181b061ee4
  | 7, 75 => 0x594fd180fd75afbd4378421a06c0c9b24043263dcb7619cefb106d242165bd2ebcd1c725558835d2
  | 7, 76 => 0x5c2fb5613b749c75600fbb8957a13b03eca3240fbfefb602ec03dc7ce05b5070961d41500f67a0fd
  | 7, 77 => 0x42141b5ed7b2860cdefeb4aca4ecfdb76f4b4b44b92fbc8d0fd1c0f3c46017918cae733f715c3ef9
  | 7, 78 => 0xb5cfd3d6d2b55b9d01bd01358535b1ca9f818095c7137b2cc96e4febf2eed198db48c910541d96ca
  | 7, 79 => 0x18180182e971cfd6e5591800f7213b3d4fd6e655b6acc71f0b63526bcd29cbf07c7f58636cfb4aee
  | 7, 80 => 0xd72de440fdbaf12c2929d52f8601a0a3137506923f707d1705181dc0b2fd3f762b480f010c9d4b4a
  | 7, 81 => 0xca1c503ed2b5cfdd60fd55c9bd62733d80fbb0f103d5703ecdbb0fdc61b103f298358d3f40f480fd
  | 7, 82 => 0x3f72803e8c8356040c5ec832395d033f6ecd300f3d74b4be0403cf55076db4f14d1afb1800f6e71f
  | 7, 83 => 0xbaf1875c419cd421440f03c0fbfd2346e8cba7163f460cd40fd70955986081c0fbd2cf84aecca367
  | 7, 84 => 0x3d997415d64ecfd03eeeb28c9d84c9b480f255aacc80f7a4fd3f6f4bae5e3f6fab52fbc99b0b6e73
  | 7, 85 => 0xdcf31d10f118180b4eca599b01076732751a304103ed83d5c8b41605c379cbeec3f40fbb345c08fd
  | 7, 86 => 0x256da3db5bbd315b6137090a6be73bb9d800b2934623b97af9482f9107424bc60dbeec43edf03c60
  | 7, 87 => 0x3f63b95eee03cfd3f4601800f4e50f63f06cf32a3f6fbd1b4771ee83274b534f1325b0b2b0f16c60
  | 7, 88 => 0x3d9800b00fb3c60090f1c231cc1af0dead2ba8416f4fd3da8c6f6ecdaecdbe4f53d5b903e924eeee
  | 7, 89 => 0xbff513f424ca65732460b49264dd87d8aebc340fc7301bd69251a8c1077b03d26d9b18bb5c2256da
  | 7, 90 => 0x18728c4729bc32856166c8c24cd53250340c4960dc52a4a6f4dcb7ca493b786eea45bdb2b5cb38fc
  | 7, 91 => 0xb58fd716fb03ed43d70cd4b534ed3bb7f3a180fdbf35b8100fb4acf72108bbeeebbc2481d5d03ede
  | 7, 92 => 0x3c40fca5a0cfb234bc605c292ce758bbd037a32271eff03ecad032f182fb3263740f33da4fdc2d70
  | 7, 93 => 0xb676ad09b155aec3d6d232553b55e1b280f6037832580b6c24b33233f553b4302cf90895c2cb9158
  | 7, 94 => 0x3f66acc76203e73716f4b493bc6c60d1268602017a095dd0957a129d56cac223260180c6b5c3d4c9
  | 7, 95 => 0x26db03c4c93f40fc4af35c33fa32eb104fdc931429b52cbef418315c62f9b66f9a4a92c365ebb2fb
  | 7, 96 => 0x48024b56e1bb180
  | 8, 0 => 0xe04f5c977be00f5c8f253d744dfcf5baf7bba4fd7a060dfb14dfcfd7a3443d744df8c93277ddec60
  | 8, 1 => 0x3272ee0782d8b823f4f52577be1afb183853277db637fd12e903f84e0383dfcf5bef7ed8b82b493b
  | 8, 2 => 0xba7143d77c181e83f77c1831f3f7143d71fb5389cbb06cbb7b03cfdb5314c537ce0060e231fe0f87
  | 8, 3 => 0xdfcfdc4eca324f5cbb21c86ed32784dff7de2cf53d781b5060def13d1389dfb8a3f77fc877fdfcfd
  | 8, 4 => 0x4ef2e3d782dff44e16d27a060b52e9e0aeb3f4603d71fe08c93d4c9df723d3f1fe3321d3cc9ba4fd
  | 8, 5 => 0xe02e9ba4f5b2860c8495c877d3f71fdf38bbb4fddf8f5cbb4fd3f21e28c9b4f44e2b7cc4f7bbcf81
  | 8, 6 => 0x18323d137ec977ec5313e30f5ba744d134f3f78b3d77bc877bc8f86327233d7217a38ce30f5b54f5
  | 8, 7 => 0xd8b8a3277be23441837fe1f80e0060ba714e2b8ae15e8c5381baed4d1321c8744dff86182e9c8714
  | 8, 8 => 0xb2b14e12d4b50607a0953d714b54fde1ae932725dff89e1060326f3dff1f182fbe0f2e18387e1cf5
  | 8, 9 => 0xe1f7b3f6d81834432785b4b7de16fb3f77fb50fde0aebc953b32495e1b06c4f2518325e27853d460
  | 8, 10 => 0xba77bc52e9e0b14324c9c1b1418314e2cfde0f4fe21e8dfcf5d8b8b3d77be0f85254c9e2386d8b88
  | 8, 11 => 0xd12ed18323e137c32789e32d3deee9cbb7fbcf8be2781c513bc8f84e0f83b4f23c8495dff62e30c9
  | 8, 12 => 0x325e8ba78ae2780d88fdd3f7cd3cf5e2386c8721c84fd4ef89e280f180f5c7f4fc4f8be2c953277d
  | 8, 13 => 0xdef7bdfed43f77ecbad5dfb81254c9d13823f744d137b3d4fddff13def23ba4c9e0b14e30fdc50fd
  | 8, 14 => 0xe07874ef21e3060326e9cbb25e16e9327801837dbacf5c7cc9dfb7ee28fdb5344e0b8ccbb44c977c
  | 8, 15 => 0xb5388e00fd257873d713e0eca3d46032762b63857a385e337bd3c60c8780e02d23f4f5bef88c8f7c
  | 8, 16 => 0x25785def7bbecfd18389d1060324f5c50f5deed4b52ebc1b8ac84c9c9721bacc903c60c534f180c9
  | 8, 17 => 0xe0b803d784e2789dff7dc9714d10c9bef80e0f23d8b7ee3314bb6e9d1388def83e1f83dfb62d8b86
  | 8, 18 => 0xe0714c7cf57a0f5182d41837fdf0f5e2ee9b572ee1b13e23443d7873d6d403c0fe2b23327853f77d
  | 8, 19 => 0x3277de2b1fdf53bdff21b4f82c8744183213f6f33f7894ec0f2571f3d782e08fddfc0fe2f21c5321
  | 8, 20 => 0xe30c9e2384ba4f503cfde1f80dfaeb3f76203f4403f44e177ddf37ce12d8d132e1832ee1384bef25
  | 8, 21 => 0xdff14d3ee9c8714bec60e07863d781decc9c8cf5b4895dff8adff7bc8f13ba721c8725ba5e8c1b13
  | 8, 22 => 0x3278cd12ebd137bc871fe04f5b60f5180fd1831fe2f1fe293bc84fdbb4c9e071f324c9e0495e2c95
  | 8, 23 => 0xdecfdc50f5d12ca3f7833f788c4cc9ba495d8b13c8f4f324c93277bcb8f53f723dfb8cc5313df2e9
  | 8, 24 => 0xc52f3e1cc93274f4ef7de27853d4fdba78ae1aeb180f5180fdd3f83bef83e0325d8b62df77bd3f13
  | 8, 25 => 0xe0f897a389d10c9b56d4e12d3dec957a388
  | 9, 0 => 0x255e87a1e825495254f57a0957a1e87a095254953d4957a1e87a0f57a1e87a095254f5
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_23 roots_23 6 s ws hint
  | 1 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 2 => checkCutEntry dom_55 roots_55 7 s ws hint
  | 3 => checkCutEntry dom_58 roots_58 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 7 s ws hint
  | 5 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 6 => checkCutEntry dom_42 roots_42 4 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 8 => checkCutEntry dom_29 roots_29 6 s ws hint
  | 9 => checkCutEntry dom_51 roots_51 6 s ws hint
  | 10 => checkCutEntry dom_60 roots_60 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_42 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4 : ∀ i, 0 ≤ i → i < 80 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 (range_split z4_48 z4_64)))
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
private theorem z5_320 : ∀ i, 320 ≤ i → i < 335 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 320 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 335 → Z 5 i = true := (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 z5_96) (range_split z5_112 (range_split z5_128 z5_144)))) (range_split (range_split (range_split z5_160 z5_176) (range_split z5_192 (range_split z5_208 z5_224))) (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split z5_288 (range_split z5_304 z5_320)))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1043 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1043 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_768 : ∀ i, 768 ≤ i → i < 770 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 768 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 770 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768))))))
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
private theorem z8_176 : ∀ i, 176 ≤ i → i < 178 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 176 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 178 → Z 8 i = true := (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split z8_144 (range_split z8_160 z8_176))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 19 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 19 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 6 → Bool) : Bool := (12288352180481753139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129351__k11_aux

theorem PEqualNP.Outside.V_meta_129351__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288352180481753139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288352180481753139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129351__k11_aux.upper, PEqualNP.Outside.V_meta_129351__k11_aux.lower⟩
