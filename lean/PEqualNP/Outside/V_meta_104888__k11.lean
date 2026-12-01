import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104888__k11_aux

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

def dom_122 : Nat := 0x5050505050505050505050505050505
def goal_122 : Nat := 0xffffcc00cccc00000000000000000000ffffcc00cccc00000000000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfffff000f0000000f000f00000000000fffff000f0000000f000f00000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeaacccc00000000000000000000ffffeeaacccc00000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaaaf0000000f000f00000000000fffffaaaf0000000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffc00fccc0000f000f00000000000fffffc00fccc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffeaafccc0000f000f00000000000fffffeaafccc0000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(18, 82), (26, 90), (42, 106), (48, 112), (50, 114), (56, 120), (58, 122), (66, 82), (74, 90), (74, 106), (80, 82), (80, 112), (88, 90), (88, 120), (96, 112), (98, 106), (98, 114), (104, 106), (104, 120)]
def r1sG : List Nat := [18, 26, 42, 48, 50, 56, 58, 66, 74, 74, 80, 80, 88, 88, 96, 98, 98, 104, 104]
def r2sG : List Nat := [82, 90, 106, 112, 114, 120, 122, 82, 90, 106, 82, 112, 90, 120, 112, 106, 114, 106, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [97076602630226, 108131345126000]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5050505000000000505050500000000a0a00000a0a00000a0a00000a0a000140014001400140014001400140014020202020202020202020202020202025050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 123 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7c07c078f78cd98c1ebfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7ea7cafbf7acd99cbebfffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_122 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_122 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_122 roots_122 goal_122 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_122 goal_122 := by
    have h0 : isConstB dom_122 goal_122 = false := by decide +kernel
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

end S_122

theorem low_122 : Lower dom_122 roots_122 goal_122 6 := S_122.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(12, 44), (28, 60), (28, 92), (36, 44), (40, 44), (48, 112), (52, 60), (52, 116), (56, 60), (56, 120), (76, 92), (76, 108), (80, 112), (84, 92), (84, 116), (88, 92), (88, 120), (96, 112), (100, 108), (100, 116), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 28, 28, 36, 40, 48, 52, 52, 56, 56, 76, 76, 80, 84, 84, 88, 88, 96, 100, 100, 104, 104]
def r2sG : List Nat := [44, 60, 92, 44, 44, 112, 60, 116, 60, 120, 92, 108, 112, 92, 116, 92, 120, 112, 108, 116, 108, 120]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [57296279072812, 61694392692780]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xcab418e
  | 4, 0 => 0x65563edd
  | 5, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x444400004444000044440000444400022222222222222220000000000000001100110011001100110011001100110080808080808080808080808080808084444444400000000444444440000000200020002000200020002000200020011110000111100000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d1d5
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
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
  | 0, 0 => 0x1f3e6fff00318f1731b33fe03f800301c1f000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2bf7e6fffa935af5f73b77ff5bfb52b57ebf6a4
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 22 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 22 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xffff0000ffff00000000000000000000ffff0000ffff0000, 48), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f0f0f0f0f0f0f00000000000000000f0f0f0f0f0f0f0f0, 60)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_124 == dom_124) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_124 goalM u ys) : RunD dom_124 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_124 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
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

theorem low_123 : Lower dom_123 roots_123 goal_123 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 96, 97)] (by decide +kernel) (by decide +kernel) low_122

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (41, 105), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (69, 101), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 112), (81, 113), (84, 92), (84, 116), (85, 93), (85, 117), (88, 92), (88, 120), (89, 93), (89, 121), (96, 97), (96, 112), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 13, 28, 28, 29, 29, 33, 36, 37, 37, 40, 41, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 69, 73, 76, 76, 77, 77, 80, 81, 84, 84, 85, 85, 88, 88, 89, 89, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 45, 60, 92, 61, 93, 97, 44, 45, 101, 44, 45, 105, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 97, 101, 105, 92, 108, 93, 109, 112, 113, 92, 116, 93, 117, 92, 120, 93, 121, 97, 112, 101, 108, 116, 105, 108, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [62798216065068, 93790885915740, 84890521185377, 110317532897648, 93583937973340, 57296295911724]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 8
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x7e83de69
  | 5, 0 => 0xe0203c3fb402c0c8a0933f5e9899bd618730281376139a483bdff38311bc19d1
  | 6, 0 => 0xd61221bdcfc91526ce189fc0bcaf0a72ab927ca78e6157f173bf584e159f1e9e
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc888c888c888c888c888c888c888c88a22222222222222222222222222222220ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccf3333333333333330000000000000000cccccccc00000000cccccccc000000033330000333300003333000033330000c000c000c000c000c000c000c000c0033332222333322220000000000000000
  | 0, 1 => 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3332222333322223333222233332222cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030300000cccc0000cccc0000cccc0000cccc0000000333333330000000033333333cccc0000cccc000000000000000000000000000000000003333333333333333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3e214532dc05316b45216a45316495832165327145326545
  | 6, 0, 0 => 0x3dc6b4632d16462dc6a463dc6496832dc66032164532d6f463e2dc46
  | 7, 0, 0 => 0x32dc646
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccbfe65b7f00ccb3e65b72ffffc3ffffc0ffffff800000ff00007fffc000ffc07fe03c00003c00003f00fff3800000
  | 0, 1 => 0xe3f0c2f87c4000fff3fffb7ee0f03e781c3f1c0f3d0783bfff003f801fc300ffff80003f00ffc00000000000007fffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6dddbfeedfff25ccb3e65b72b7aac3d57240ffffffd57268ffaaebffffd792ffd47fe03c48553c2a8dbfb7fff7d57268
  | 0, 1 => 0xa3a0c2d07040b7fff7fffb7ee8f53e7a9dbf5c5f3d2f8fbf6d002b801fc300551400002892ffd45560280000002a8d97
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe3e6fff
  | 5, 0 => 0xfd0be83f79535b7343bd525e26d5aeb4
  | 6, 0 => 0xc3e03a50aed23dd25c549113328aca9e
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10090200
  | 5, 0 => 0x200800010040001202000040100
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
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 29 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 8 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 0 = true)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_125 goal_125 := by
    have h0 : isConstB dom_125 goal_125 = false := by decide +kernel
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

end S_125

theorem low_125 : Lower dom_125 roots_125 goal_125 8 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (22, 86), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (36, 44), (38, 46), (40, 44), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (70, 86), (74, 90), (74, 106), (76, 92), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 92), (84, 116), (88, 90), (88, 92), (88, 120), (96, 112), (98, 106), (98, 114), (100, 108), (100, 116), (102, 110), (102, 118), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 18, 22, 26, 28, 28, 30, 30, 36, 38, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 70, 74, 74, 76, 76, 78, 78, 80, 80, 84, 84, 84, 88, 88, 88, 96, 98, 98, 100, 100, 102, 102, 104, 104, 104]
def r2sG : List Nat := [44, 46, 82, 86, 90, 60, 92, 62, 94, 44, 46, 44, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 86, 90, 106, 92, 108, 94, 110, 82, 112, 86, 92, 116, 90, 92, 120, 112, 106, 114, 108, 116, 110, 118, 106, 108, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [92695735988306, 63902007712812, 92695700843612, 96886850727004, 92591413668976, 92798815203410]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 14
  | 6 => 78
  | 7 => 35
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x2b249734
  | 5, 0 => 0xd8c02cb5d2fccb32c216299caf577051ac7c3b667e8869456e6888ad6915f146654aed525c9ee77154046e1c4550eb7f3c0f1302142b7c82
  | 6, 0 => 0xb9965a73b6213bcdb08fb199b07a5041b05481f6b03bfec1affe837bafdfe764ae5a0ed7adb1ba19ac59e2bfabe7c392a83a19d8a419e321a1ca295c9fe2d8ea89e759d38894dcf88870eb76817553a18091dd527f53047b7cb03c9e7bbf91bd77c76deb721a0e6b6c6c48bf6be170975f2f28d55de93095576f6dfb54a75818545b1f935370c2775204903b4d54fdfa4b190a204900c2cb47d0e34d449e8a5c447971ea3e29456d37c11af0365b98903376c0a4321fc6b12f2285752cc3c1982a34e82727fab09825e0acf8233de51b20b6c2f51640bcab10878fbf0e5f896b0be9289f0bd32a630794ed70055a1b15045555b7025151a7017a20cc0114de3f
  | 6, 1 => 0xfdfd1678fb022fcef0da0ac0ef1d8f74de441b76dae7ab24d7e219fbd6936ff5d53f521ed4931ab7d2f2f7e6cbfd79a1c0e5ddb8bba866b2
  | 7, 0 => 0xfb022fcef1c05751ef1d8f74dd5a9d66d37497c9ce5d6c26caad8994c9dcc0d1c4b9451aafb03a38a95904f9a6db6515a2731a4e9f0900429eb586be9ea5623e9629d1cc91edaff88ed5037677c76deb743552236b3ea21163fab46e635d6ed14d54fdfa4900c2cb45cf79b544996c48407e18383b20f4e134e3af232cdfff61183a16db17d70c3014e06d24
  | 8, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaa00aa00aa00aa00aa00aa00aa00ab400140014001400140014001400140002828282828282828282828282828282c4444444444444440000000000000000aaaaaaaa00000000aaaaaaaa0000000154015401540154015401540154015402a222a222a222a22280028002800280055550000555500000000000000000000
  | 0, 1 => 0xaaaa0000aaaa0000aaaa0000aaaa000155555555555555540000000000000002a802a802a802a80280028002800280000005555000055555555555555555555aaaaaaaa00000000a0a0a0a00000000111111111111111111111111111111112222222222222222202020202020202050505050505050505050505050505050
  | 0, 2 => 0xaaaaaaaaaaaaaaaaaaaaaaaa000000015555555400000000000000000000000222222222222222222220000222200005500550055005500000000000000000000000000aaaaaaaa00000000aaaaaaab55555401555554000000000000000002aaaaa80000000002aaaaa800000000044444400444444004444440044444400
  | 0, 3 => 0xaa00aa00aa00aa00aa00aa000000000000015554000155540001555400015556aaaaaaaaaaaaaaaaaaa80002aaa800055550000555500005050000050500000aaaaaa00aaaaaa00aaaaaa00aaaaaa01555400015554000155540000000000000000000000000002aaaaaaaaaaaaaaa91111111111111111111111111111111
  | 0, 4 => 0xaa000000aa000000aa000000aa00000154015400000000015401540000000000888888888888888800000000000000055555555555555555500550055005500aa00aa00a000a000aa00aa00a000a00155540001555400011110000111100002aaaa222222222222aaaa2222222222244444444444444445555555555555555
  | 0, 5 => 0xaaaa000000000000aaaa00000000000154015401540000015401540154000002aaaaaaaaa802a802aaaaaaaaa802a8000005555000055550000000000000000a0aaa0aaa0aaa0aaa0aaa0aaa0aaa0aa14001400140014001400140014001402aaaaaaaaaaa8000000000000000000055550000555500005555555555555555
  | 0, 6 => 0xaaaaaaaa88888888aaaaaaaa8888888955115511551155115511551155115512aaaa2222aaaa222000000000000000054005400540054005400540054005400aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a155540001555400015400000154000002aaaaaaa800000002a802a800000000055555555555500005555555555550000
  | 0, 7 => 0x2aaaaaaaaaaaaaaaa22222222222222255555555505050505555555550505050aaaa8888aaaa8888aaaa8888aaaa888955415541554155415541554155415542aaaa8282aaaa8282aaaa8282aaaa82854545454545454545454545454545454
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc20404
  | 5, 0, 0 => 0xc2215014318a01450884c011433c6292544f18a39433c640e50cf081394320d2805303088114220b28050c2209014320700450c218011430850045
  | 6, 0, 0 => 0xc218a38060c220a01466433c218a664308829e60dd08828060cf18a39460c221c28e60db3c628e60c221838060da08828e66433c221863c221338460cf08829260c2285380644f08828e65cf0882966
  | 6, 0, 1 => 0xcf98628e630308828e608829e4ce60c220a38060cf0883a566433c220a60cf90829460cf8c828e60c220a88e60e13c220e68033c220e63c22184ce60c828738060cf7c828e66433c828763c22854ce6
  | 6, 0, 2 => 0xcf08aa8e60cf20738460cf09814e664308828060cf0882a960cf08638460c221e3846a0308828e63c220a4ce60db9c828e60c220a58068190cf088600308800453c82874ce60cf08538463c218a4ce6
  | 6, 0, 3 => 0xcf2181ce6c2f08828e60cf08800460cfb8828e60cf08660e608829338060cf2851ce6a190c220a6b4f98828e60c221878e60cf20d28e664f08829360c220a3ac60c228578e60cfaca1ce63c220b28e6
  | 6, 0, 4 => 0x6433c228560cf20a1ce60cf0882b560c220a78e60cfd0828e60c220e00460cf18a1ce66433c220460c828778e60c2cc828060c2c8828e60c218a78e63c2c4828e60cf0ab28e6
  | 7, 0, 0 => 0xf08829339833fa08828e70cf08828e51c374f08828e70db3c220a39c00c220a38060190cf0882983e4f08828e70cf0b820a39c33c220a78e7dc33c220a39d70cf08828e70cf08828739c33f608828e70cf0b320a39c00cf08828e6
  | 7, 0, 1 => 0xc033c220a39c00cf08860e60cf088f4a39c33c220a4ce70033c228539990cf08828e70cf08828e59c33c298828e70cf0a720a39c00cf08838460cf90220a39c33c220a3807b433c220a39fc0cf08828e70cfbc220a39c3ecf08828e7
  | 7, 0, 2 => 0xcf20a1ce60033c218a39800c220a78e6
  | 8, 0, 0 => 0xcf08828e6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 127 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1fc7c0c3f18300000f00001e3e1f8c37c3e0506600cf000000ffc0003fff80380e0fcf039f319803fc00078c00ff00000000
  | 0, 1 => 0x3fc03ff07f3ffffff000000e0383f000078fff00ffffffffffc00003c18006600cfccb59e198033c301628781cf20f07eb
  | 0, 2 => 0xffffffffff803ff0000000000198033f32067380e0fc000000003fffc0007ff80fffc000000e000003ffe0000000ccccb19e
  | 0, 3 => 0xe0383f3c0e003ff00ff003e03fffffffff07f000ff000f01e8e03fff3ffe7fc00ff00ffc0000000003ffffff99ff30334a61
  | 0, 4 => 0x38003c007c3800000f03800e67fcc0000003fffffff039f3e0003c3c0e78c00ff00cc819c198033fffd6786600cfffffff
  | 0, 5 => 0x3ff000380e000f039f0fff83f3ffffcfff00ff0000001fc7fcc3f1fbf80e00cf03810ffffc0000000000ff00ffffff
  | 0, 6 => 0xffc033ffffe7be6e0fffcbdff19bff3c0000000000fcc031f3ffffffc3c1fac00ff00f001f0ffc0003c0e003ffff00fffffc
  | 0, 7 => 0xfffffff32d67bff1cf2ffffeb19bff3fffd7fbf8fcfeff3ffb1e3ffcbff1ffc7e1cffcfb7ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1545c0c2b00312848f0551fe3a1e8c36838050e625cf88a11cffe4aa3fffa8faae8fcf53ff37b9b7ff76fffe55ff57aac15c
  | 0, 1 => 0x957fd5fff07f3ffffffaae15ceaba3f3d4ffcdaa00a8553ea3ffe4aa3fffa8ce625cfccb59e398973f32d679785cf25f1feb
  | 0, 2 => 0xfffffffffffffff92a8aae000398973f328673aae8fca02150001b55c000573ffffffaae15cffe4aa3fffa8ce625cfccb59e
  | 0, 3 => 0xeaba3f3d4ffcdaa00a8003e03fffffffff87f255ff57ffc1fcffffffffffffe55ff57ffc1fc0000001547a8f19da30334a61
  | 0, 4 => 0x803a153d407c3aa80a8f53ea3c6768c0890103ffffffffffffeab23e3d4ff8e55ff57eec1dcbdedf3fffd6f8e625cfddbfbf
  | 0, 5 => 0x9564803ff0283aae8fcf53ff3fffebf3ffffcdaa00a80020005f57fcd7f7fbe82a00ca02010ffffffeab857255ff57ffdfff
  | 0, 6 => 0xffedfbffffeffeeedfffdbfffbdfff7eab8571aa68fcd53ff3ffffffffffffe55ff57ffc1fcffe4aa3fffa8fffffffffffff
  | 0, 7 => 0xfffffffbbd77bffdefaffffebbdfff7fffd7fbfafcfeff3ffbdf7ffdfff7ffdfe7dffdfbfff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 62 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 62 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 62 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 62 then wireAt i else 0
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
  | 5 => 5
  | 6 => 32
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbbcd9541899d56b05f2f28d556539cc5084994e9
  | 6, 0 => 0xf696dadaf1c05751ec6af062e399ed5fe0379701df64ab5bd3864eabd37497c9cf097fc5cce14829cbfa0de6c9dcc0d1bc2eda11b8444e32a44baa91a2731a4e97485f958eac80a88329b9df78a8109f7829dace74da41bc6806fd8b66e4770a59c88df7556cd20e4e0eddc44b8d866228dd5a3c1f376cbd1c041e2e14e06d24
  | 7, 0 => 0xffa47019ce630649be7047f68a8e20287d93125060b05f565f4485972faee1db2ebb9d3527880699112cbf77
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x9010090100901009010090100
  | 6, 0 => 0x100001901000000100000000010000000000000010000000000000014010000001000010000000000000000000100000000010000000001000010000000000000010000000000000010000000000
  | 7, 0 => 0x100001000000000100001000000000000000000000000100000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_124 roots_124 6 s ws hint
  | 1 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 20 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_126 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 78 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 78 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 35 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 3 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 35 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_126 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_126 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_126 roots_126 goal_126 9 := by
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

theorem low_126 : Lower dom_126 roots_126 goal_126 9 := S_126.noCircuit

namespace S_127
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (22, 86), (23, 87), (26, 90), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (35, 99), (36, 44), (37, 45), (37, 101), (38, 46), (39, 47), (39, 103), (40, 44), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (65, 97), (66, 82), (67, 83), (67, 99), (69, 101), (70, 86), (71, 87), (71, 103), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 92), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 113), (84, 86), (84, 92), (84, 116), (85, 87), (85, 93), (85, 117), (88, 90), (88, 92), (88, 120), (89, 91), (89, 93), (89, 121), (96, 97), (96, 112), (98, 99), (98, 106), (98, 114), (100, 101), (100, 108), (100, 116), (102, 103), (102, 110), (102, 118), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 22, 23, 26, 27, 28, 28, 29, 29, 30, 30, 31, 31, 33, 35, 36, 37, 37, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 66, 67, 67, 69, 70, 71, 71, 73, 74, 74, 75, 75, 76, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 84, 84, 84, 85, 85, 85, 88, 88, 88, 89, 89, 89, 96, 96, 98, 98, 98, 100, 100, 100, 102, 102, 102, 104, 104, 104, 104]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 86, 87, 90, 91, 60, 92, 61, 93, 62, 94, 63, 95, 97, 99, 44, 45, 101, 46, 47, 103, 44, 45, 105, 46, 106, 47, 107, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 97, 82, 83, 99, 101, 86, 87, 103, 105, 90, 106, 91, 107, 92, 108, 93, 109, 94, 110, 95, 111, 82, 112, 83, 113, 86, 92, 116, 87, 93, 117, 90, 92, 120, 91, 93, 121, 97, 112, 99, 106, 114, 101, 108, 116, 103, 110, 118, 105, 106, 108, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [114690011255402, 93592559047260, 112517010059346, 65005830102060, 112516590031472, 112404518218858, 97990674099292, 87098167340385, 114788728066666, 98197589470300, 97990675082332, 43221689588780, 92695735988306, 87115347143786, 93799507438684, 93765183760978, 98180409225298, 63902022721836, 47619801641004, 93583968195164, 93713643237458, 98197553949788, 114689943153770, 98222335470684, 112490014583905, 59503909101868, 97990675672156]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 3 => 1
  | 4 => 3
  | 5 => 17
  | 6 => 163
  | 7 => 1148
  | 8 => 663
  | 9 => 40
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc20c3441
  | 4, 0 => 0xf9a233dbb685e7de0fca7802
  | 5, 0 => 0xf0645e32e06b2e60c8b533e4be63d2348bbdf5e983ed87b96b050326641f6a435b46252951a87b0942f7da0427995c6c21f9c4081802e9d812ab5d3511c07302030ddecb
  | 6, 0 => 0x59bc67eb594311d4591270ca58af886358426c775770af8355d621885480eee0547897df5476762e52dfdd6c4eeaa58a4cd08e5c4a722e714a3aed994a219f00454981f3442f1a90441694994396734841f1857841e8305a414eb6173cb17ee43ba5b9843a95e18d39fe346c380040ca37e1ea7f3701c371346250103443161730a996da2e67f6ef2e096395272c9606251ff50924daa93b23efbf082395f2b32240c00b21b7d722214c86991a5272321a49a4b41a01164b17f6bf5a17df106e17b403f116bee7c614820ea512c1ded410c0c05a1061b5240ecf0e0a0b5a746308c8eb0c066ea11203eea7120361c24b01e7c6d701c6b55201b1e6520096297c
  | 6, 1 => 0xc19ef1bdc18e893ec0fb0c63c067ef29bf840e48ba0160dfb96108cfb661ce22b5a33c6bb317c41ab26e456cb013fb72add2ce3babd956a3aacd7bdea9f3d39ba8b10bf0a7e36a58a33609c6a061dcaa9ed6d2619ec5e2d59b1ef5519ae2c90799f363e1992a044399259f9c918f024e8e04b0c58cf978fa8cdb9e198befd71f8b6f100289f7d1be8907a48e88c4b2de86c3bac4834b9a9a828f4716802fb1347d5803057d344f2c7cfb4003771ac59d75d7aa37756cf263744612d073da224a7342097471f87ad671882c837009635a6f62da136f617d356de5e8596ddca2206b444c1d69eb2818666d665c622bb4b861c468b75f0090775bbe0abb5ad3569d
  | 6, 2 => 0xfeb0d464f624d822f5d78a13f490ecd5f4276c55f29a7a66f04e0981ef7c4c8def1e489deb0bf0b2e8df3628e7ac0757e71c3dade704dad0e5fca221e4107f7ce28af75fe17adeb9e0774ae3df68e9fddf4548b4df2812dddec0cd9adc4323ced4ecb1fdd4dbe362d4749f1cd330e658d12d4ba0cec54f69cde805e2cd8aa2f4cab1d651c9439cb4c81c358e
  | 7, 0 => 0xb31ff410b2989630aef37990aec1de60a6f5a300a5460ed0a43b18d0a35e04f0a16031a0a15f3e70a0e18860a03363809e8b8d709b7ea8709928d3a098f4acd097a66210942f368090d595f089a90f10891d3ec0877477e07b3f6a50752c67506f9084006eb86ba06cb4f90067fba650679547206702c4b064302cb0608070205e0128305d5497305936841054191a105382aab051def1404c274a2045ad592044817e303d1490503ac647f039d893d03688d6502d6b59702c3a51a02c36ffb02b3099f02884e510217769f01e7c6d701db182601d9bbc601c0a2e70162624001520e1400e3454100dc2c9a00c6e6fa00bd3370001c95860016ae530009e06e
  | 7, 1 => 0x19011df9188ddd571881bb0a1823ad111815c0da179f56e0166dee5c16672ff0163d2d17162a77ff15e1007b15cf7b8815c9631715622a0e14f1373414ef1b2714e9bf2214c0bcb214ba8064146ac20b1441992f13870ab21385109f1364e40d130d36ff12b0971f124bebdf124b489e11a7f5891153214a1129b4bb111824b810c2f5051092fa6510820ec2106f59aa105fae6e0fba4e5f0f682ec40f4dab8f0f00ef090e9ae28d0e6fa2b50e6595c50e657e930e586b1a0e150fb00dba13390da8d0900d8014360d4c47e00c902a490c703de10c5d80320c18f2de0c05f0c70bfe21200bd4b01b0baad0170b66c6c60b65848b0b60253b0b4e86960b37ca88
  | 7, 2 => 0x26653d7e265d76572647d3f22634f4c4263428a32604191425b8ea7e251ff9a024f12ada24a7126b246cacb82457c9732413e44d23e7ab3f23daaaca23aa1506233cdc41233bb589231f235d231151c22310a41422cbbd5722c9928a2254bfff2240c00b21b89a8621af3d4421ade7492174f9112116864820cf6a4720b3af6f20b16fa020ae5540204a2fe52014f6c6200418631fc8aafc1fab1f481f5c86281f0ffb8b1e502afe1e21ba521df8bd821db97ebd1d63285b1d1df0f71c71e4881c60ea6b1c5b2ca51c3f3a7e1c355ec21c2ddfdb1bf5e1041bd03fd31b1c2f171b072cbb1ac96d751abfa9ea1a9a4dc71a8af6b419f69888196d810c195cd326
  | 7, 3 => 0x33444f003315346132bf0662328181fc328060c9325fc724324a0f4332385ea9323481533226858531bf4deb318250eb30fc9c9530ea050630c187482ffe65202fa77c282fa1bc442f996bda2f3605002edfd7012edc79862ea2529b2e6b717c2e6adfe22e0e63d32dfeff862cd3970b2cc663a72cbc7aba2c4f33532bf013192bc090202bbf38c12bba257a2bb31bf82b57f9062b2ee6b12ae907422adb17f52aaf75172a6230c02a5c92ff2a0d7b3929ffda8d29e3487529e0b7ed29ce02d529930643296ceded29018c1128e7344628c747de28b48a2f27f6417227daf6192773b8db274327e32738bc49272a95882718bc64267858ab26668a432665a623
  | 7, 4 => 0x4213fbd141dca50e41c1df4a41ba6c9041994a73417fc094414eaa50407c8821404457483fec9e6d3fcdf0de3fc23a413f939def3f66c3a93f3526313ed82e5f3e956d863e7ea2cb3e2281c93e16d9033de22c653dbcd7213d6d90453d49fa513d3953f53d1eba793d0b30453cd70c963c766e513c763adf3bb7bdcc3b3596cf3af7f12a3aef7cbf3adc471f3a46fba63a1b7fae39f0b0df398eef70395d73d2390150a338b4c60638b37c9b386169bc380135dd377e35a036c2c6103695bf1836630e693633f7123602158435fff72035f6951735a094a8357a787a35286c36350338fa34fd8f9434dbcbf634b1ebf2347ab70e33e7426f33a2557d3352c396
  | 7, 5 => 0x51ba63d9515f634650d1a3e05048b8cf5025c54b50216f3b4fdc9dd44f9b58fd4edfaee24eddeff44ed921a54ec40e8a4e7779904e663a524e04f6154deb8f024dd5058a4daf738d4da34dc14d00fea84ca055284c83a5fa4c6223fa4be803844bd606374b6418664b5bdbda4b4903c74afb42544ad8304c4ab6d7b14aa167104a77870c4a07da0049dd75b749b6447f4991c11b498c6bec494dc8ea49372780491384b748a0f85a48471d16480faa5d47a1cc1a4784e90546cafe81464e6ea446250cd245ea10404598f8e7458405e845553f88454df6fc4405252043ed5e4243c3903843a169a24398d6e6434e2aa44345535f42e5da05428bfec142749ce7
  | 7, 6 => 0x5f7e4f5f5f57bf115f24d4995efdb0f25ee1b02f5ec9502f5e84028c5e7a70745e21f32a5dab64d65d3cf1d25cf5910d5cc82cfa5c6f06355c4483305c13b8715beaa7ec5be9bf4c5be5a1115b8875b95b2f385c5b1e81915a9e3d925a8edd5c5a1bbdbb59e6eac659cac03a59b96e77596704bc593190ac585f81d558426c7758349362581f726857eebc4c57365bbb56cf2e8f56c6a0c756b5173b56b3e7e0567f2d7856522feb55eca32755e5f96d55999c045596417f5584b28754ff352254e40c885497707f5476faa35462dc165428944e53fe502253e2c52953da855c536a91e2533f520a532dee8452bede4352b0354c529265b7522ec75651bd3112
  | 7, 7 => 0x71f0a601713b16857137565e709b34bc708c04e0705a60a2703d20ac702ed8586f0d31046e9bb6316e94f3716e94f23d6e93a4626e6c0d696e57fb536e42b5b36dfc69f86dd475796d5cf94d6cf2899a6cec92016ce793366c6c735f6c4a3ae16c153e686bd81e386b9178b06b7f01cc6b34f9f16b12ba756b04a4196a5d6d8d6a09992e69fa57be69d17f0b68f7627768b92df76884795d6871e1d867b068676763ddca673ef015670e1cb866e9484066e2dce0662d4d646602d4796548fcf36526cf0a64e4a61b64af0ee463f6989a63d7187c637cb390631d7978630a18df629bae856236c44d61e5874c61b2090b6039612a602730d05fd6dc105f8d5de5
  | 7, 8 => 0x81123de180c1f98680b0623380945194802b49f28015345f7ffa9d427fdebf557f94711d7f273ed07ebd748f7ea82eef7e8f65687e8830077e5bbcb07e0913087dd0fff87dbea5f77dadb6747d84755b7d7f39fa7d595e407d29f06f7cfc958b7c4de4f57be6b32d7bd0949f7b35e3317b205a2c7acfa6757a13302a79f31e1879bc33b479a807f87994591679507ed479269ed0790c87ae788830f178804a33786ac26e776d562d76f2570576e5e75976402316763400c9762185d9758df98c7570a54974e09eff74c34c0c746f70fc743ee0ce7420341b737a66e673728860734e1a3373199b927318b35073146fcd730c334172fb49e772562a0c721be5d9
  | 7, 9 => 0x8eaee2548e999fa78e73314b8e51afca8e112fb38dc931fe8d391bff8d32f1478d2b7cd68d2739828d1a424e8c54985a8be421fe8bd1ffd18bb145458a99bfb08a5f09208a55d2268a420c1389fc154189b5f810898c180c8973e9a489717e808959ec9e890a3ec588dc4f8288d0d83988856b3a8879d7fe880cee8687ef607b87bd0df287b2204c8799327c878ce846875cc5a7875bae1687243b5d871697bc86e9adc286d2dcde8698f6258687d54986798d9d8666cfee85c8c0fd84f56da284f1a8d884bc4dc284b54a5f84a63bd984a1dbd0848f9194847892e484634d44845a8e8b84219e828395fa1282649a2082483f6782184463816145a28142ead8
  | 7, 10 => 0x9df5cf459dbfc3e49d59fc909d274ff69cc42ee09cbc98229ca0039b9c8253ef9c35c9529c1b8ba89bdba5659ba926479b680f909b1fd6049aff38ec9a74c3bf9a71029c9a5d01ff9a552cae9a3e723999f2fabf9980fa6c9969f8b99948209598d826ea987b95bc985fd898983c5c47981c1dba97ec0a08974ec901973391219709c675965f42d89575994b95738f3a946e69be93e5cbe9937bc7e492b856d692a0c6cd928e11b59248a43491d10b0191abe7fd91a1805b91945fd991748ace913fc5b2913362cd9128003190fc68cc90fb7e4b90faa97290f0952e9033c7bb9004c8ca8fd8cb448fd08eb88fae9acb8f7116658f4736618f156fc48ebddac6
  | 7, 11 => 0xac2c6002ac05a4c8aba20c32aba17a17ab90ada9ab8d39dcab825a3bab5dfb1eab392a54ab2b35feab1e6490ab05ec51aa85986baa1d5a1ca9b0b1b9a92d2baba881cff4a86b4b78a853accfa84b7043a82e5aaba76d6ab2a73eb1aba736751fa6c5ca76a6b712faa638dc61a616e4bfa5f962d5a5f12649a5efafb7a500c3e0a4d55030a44f2b4aa3d75291a36da1b9a314a13ba302407da2feb719a2fad4a3a2263023a1bba7cca14e09a6a110647ea0f7dba7a0f4b989a0ba5741a090fe0ba082e488a0801229a03607f49f73db939f6431509f473ef19f3b1ca49f2dd7079eddb0b79e9a6f8f9e9673539e5a14da9e5494c79e4b06549e3c8ef89e1e2fe6
  | 7, 12 => 0xbba7e2a8bb3418a8bace1b3bb99cedabb951b987b9113bbdb8f1c043b8ec665fb8e17e1bb8dfe71fb8d0c4b4b8b484ffb84bc6d0b7c8b347b7b5fe2fb7993085b78e6097b76678ceb75a353eb754e947b6c80653b6a0808bb60de1c1b5c10d88b5a4d64fb55bb435b5545684b54488cab51290e2b50cda0bb500b7beb4b86120b48a66c7b3d7dd0cb363f10bb309a64fb2eceb10b287db5cb2789a5bb2115aa0b1da3ee7b1c24a7fb0b93c27b0ad722cb0040d53afbc9eafafae72acafa095e0af6debc9af2f93d3aee51bb2aeb1f0d4ae996afaae322b3fadfba401adf88a58adc84d9cad5428b2ad4d9ebcad49e388ac9d4b7eac65e7a8ac5bd2c7ac564c50
  | 7, 13 => 0xc945605bc92a3de0c9172d44c8c84686c8c44279c899b818c8938f18c863d337c83e3575c825cba5c800b15fc7d6f5bac7adb006c7a849aac76058dbc72e71cbc6ccbd27c67ed741c56630fac55a2346c5464492c537b917c53386e3c5321e52c53154c8c5049210c4aab6ccc4a55fa2c4a27a40c47e3942c42598aac3ec82f8c3487105c3246cf4c25696b2c24e5a2fc244f79fc2326ec6c1ef4465c1a7f180c17e92afc1609695c1322c55c0f7b388c0e62d03c0c99b53c05b6139c047c27ebf16cc31bf127549be8be309be1065d6be0edd4dbdc48788bdbe8c31bd816734bd4bc386bd0920ddbce80808bcb499b3bbed455bbbe2090bbbc3745abbbb3b4d
  | 7, 14 => 0xd825779ad80a149bd7b888aed79fc674d72631afd702c493d6cee20ad670a0d3d654ba97d63f6913d624b7ebd61d082dd5fe0f03d5221d85d4c61c2dd4820b5bd46a395dd45cea96d43ee6d4d40d082cd3e51f19d39c51fed2d12ce0d2bf91f9d263a3ccd240b5b8d202a09cd1d9204fd1adceddd1a46025d16d7dc2d15ac8aad144a0a0d140a754d130158dd11d97c3d0f9b3c2d0d23c34d0d19668d045cd86d0100f4bd008803ecfce2b98cfcce651cf5840c0cf407144cf007eb0ceb75b5dce860bb7ce2a00c4cd886acdcd7b9949cd458b17cd368637cd2dcdf1cd092c9eccfa1e18cc9c318dcc669e25cc478247cc057ca9cb8487dacb214f4fc9d2572b
  | 7, 15 => 0xe603d098e5d3c32de5c06ca2e5abbc3ae592816be58bbf71e5840e29e5661d35e547e1dfe52a800ee4d7559fe48c223be485ba91e3e115d3e3bbf1cfe3818e94e36622a8e353a926e329c42fe31ab5a9e2fbba84e2a5312be2a40986e2690cf4e2079320e1e899f6e17f25fde0a04c60e02fe6a6e0297eafe0277a65dfc005fcdfa25f33df358e02df281c36de50faa1de096a95ddf1c139dddeab97dd777b33dd6ea5dadd5f9754dd3d3700dd17a9addcc11cffdc9f5b07dc68b887dc3a75c6dc198727dbb49797dba99926db57c61adae8fa02daa84752da6769d9d9ec8cf9d9e84218d9c529f5d969bdaed8d29febd8c02ba6d8b84927d8b3a6c1d8444f58
  | 7, 16 => 0xf3e29ea7f3c3f0e4f3b3c8cff3667e36f359ce90f2f3a188f2c866d9f2967310f2713c5bf264f621f26323a3f2536c16f2366f09f234ecb7f2017c10f1ee5b8bf1710cb0f0f5b7c2f0b3f493f0b3b958f09c7637f00a7f76f008d9a9efd50b66ef728f91ef2bee39ef189e53eebbc534ee9f484bee970d43ee587d50ee0f2c2aee0badebedf84031edb4ffc6edb1d2a7ed235c24ed22a832ecb0f16cecad6d1ceca30d89ec581153ec1a55b1eb936030eb477ce2eab89a10ea5f4cd6ea4dbb54ea2c7e8ae9d2a346e8b96856e84c056fe83f0724e83190e8e7f9ecdfe7db91d7e7ce666ee7bf7392e788a9efe6e9c486e6d3b407e668c321e63a5bb8e619fd63
  | 7, 17 => 0xffe836c7ffa8cb86ff0e5f39fe6c9d00fde8d8b3fd9c6aa0fd667321fd3d5f87fd1521c2fd0886c5fc792c06fc5978d2fc2ab10dfb71f144fb44f4a7fb3400ebfb0e3047faebec65facd46a8f9dc8960f9c01992f9573119f94729aef92d13fef90b2011f8d54773f8aa079bf880d5c3f85763bff7f624edf7f4781ff7cd4c64f7c4f1aef7ae3510f7481018f71e18f8f709ad7ef70633a4f6cd4f05f6be407ff6728ad6f665e77af6598d22f5ef30d3f5dd898ff5c84f53f52def05f523895df4f61812f4dc82a0f4d3bca8f4cad83af4b52652f48dc47df47c8197f4216b0bf417d57ff41548bef3ff4328f3f55c56
  | 8, 0 => 0x2276c645211ed87820d53b2f20d44a152073dbac1f7a0c981f233dd11f1de2f31df557b81d6cc1251d29cf891cf51ab41c4397801afe09451a69146e1a19358c19cec221198c7073194af0fa191da05119056fde1884162217beeb92179e9253168f19c115ecdf7b15c9f8f414e4c638143b447a13f2b34813e03d4013d5d67113525e1412afea6012034bf41134d98b10fb98ac10cf47f7105fae6e100673930f5b4b4d0f4b63b70c5d09e50b8bc3500b66c6c60b0609310a7c280e0a1fa6d609de22d109c00ece0959750709362f25092d7b59090539cd085d45d508132e77072f7f9a0455b239039fa6b502c61e3b02073845019e540101203cb500274461
  | 8, 1 => 0x3d156d413c9cdd8f3c82caf53c1a0eb13b6409d33ab9038339a40a0839a231d3394fb8b4394f0793392c4c5d38b59803379bce513758d8c136703f8936703943362d840b360b26313539ee0d35099d5034fd8f9434f2412834ee810e346df1223415ef493380ffa7326090e2322fe9df316461b03157935130f8a7682fd2b83c2ecb0af82e8161812e5ad0f42e1d54c32de250752d9c2f0a2c6d94d32c54b4db2c07c3d52b6edaf12b6276682b61d0852b1fd4852a23fcd82a134ad929cf964b299e18fb28e43b1e28d33cda28c93b4a28501ec7279ef905267c45fe263c19f42603f20d25eb3ab625b8ea7e25050bbd24582c84242898c823d4433c23c8f7f1
  | 8, 2 => 0x55229a3554faa4b65497707f536d36bc52f4ce4052d9dbb352c7434052877815526dcb4f5259d3f65214412e51e8ca4851b693ab50cbe845504068654fd860234f8361d94ef8d9b44d654bd94d625a1e4c976bcf4bc1e32f4bb054c54ba432784b7de2204a46c813499065ca48c49ed04884a17c48812873485d335648262bfc479eb2bf4747e7a84729fcca46a7880d462e36a145d30e8d4553225e454ab35b451c491b44a1f912449bf73f446905d6431145a4429afbc4428f55044210a9cf41dca50e41bedf38416b83fa41579f7d4129e34b40cb005240bb73744005044c3fb6052e3f6bf1183f3c68383ef727893ea9d6383e8e344a3e70b6583db6d5af
  | 8, 3 => 0x6990f250698745fb68cac9576810f87c67fe436467d1ec95679d2e7c66a00faf6633c4bb661c891c65a9e55465a3f96a6589e6d0657e3cb1655ad6176548fcf3648b31c7641f14036256236e623d59bb61c4ca0961aab76f619d587e6151ec7461437d3a612176f460de9ed75ffebdc45fe8db155f42f66a5ee1b02f5ed814615ec0a0d45e7a70745e76f40d5e46c38d5e10b92b5dfdfb1f5df314645dd1ec855d7a22bc5d220a4f5d16d8ca5cf92bd15cd9d4965ccd19515c5a729c5c09abb45be9bf4c5bd7019d5b4e31865b104e755b0a368f5b03cc9f5abc8ed05ab1743c5a659f515a3189ca598a107858d9d41758afec9556cab36256bc14ea555817c9
  | 8, 4 => 0x7e439ce07e29b6107e29734e7dc3de7e7dbe67387caee35a7c64df8a7bf5a68f7be224367b71e4607b6994847b4f81ea7a915ed17a4a86af796de2c779478440790c87ae78bbf1df78684b4e781bbe88781b5a2d7761408c775fe21d76ce82737656ba3b7610422375f5044775d9148e75ae762f7432ac4a73effae773e2a59b73d6544573c806ee739aba4d737eae2a723112c2712eded371246430709007b36ffb47d66f96aa0c6f7703606e9f6f316e6019a66ddf9bf86ddf391b6dc9ac696db8b9526d7021b16d58edfc6ce1db266ccba2d86c9dac1a6c7230226c6fb5386c53776b6be59fe46bc50eb06ba28d866b6945db6af34b896aad1ab569a020e9
  | 8, 5 => 0x9a1ae87b99f3538199563c299953801d9856c76d980b9786973ed5bb971d1063971b78fa971576b396bfd52d95f61702943c37c093ef512a936e5d7d924c0e4492251e76913ca0a890bb5efa9089b0019016997d8ff294fe8feaa4688fd5b8278f50254b8f0d1f5a8e53f6198e51afca8d7050208d0962348cf9d90f8cf5db518ca08ee28bf9ac1f8bd5dd3d8b313f378a80765f8a59084f8a31c07589bf6639890870db88d6de54887fc317873abcfc873a7812869920c38679d8ee863e8dca85d3cf8785618e7784c7ef0684554d618379858d8335bccb82912c538245fc6c81825f1680761e00805cdfa1802bb5fe7fdacc907faddb687f4e6f717e66cd0b
  | 8, 6 => 0xb36f1e86b359fd8cb3491b5db3294770b2eae545b270e6dfb1e4d48fb1b9b89cb1aaa775b1835a13b12b8a76b0ba412eb07988ffadeac070adb40031ac857047ac72f642aba938e9aba72f48ab8d39dcab8343f3aaab0016aa913bfaaa8f5ebaaa085ec7a9fe99aea9167427a86d7689a7451c10a6cad64ca69ea38aa676e48fa6132c8fa570bcdca53e5d47a5131d6fa45d8df3a3bc95ada2dc573ea2856c09a23a47c4a22ad984a1227608a0996627a0580e3aa01ea3699fdffdca9e7fde839e57715f9ddc40279d7dd3be9d74f3089d5b548d9d4e86f59d4346a79d1ccf2c9c702a6a9bdba5659b2729919af4a6149ac5a49b9a74c3bf9a6fb1559a24df75
  | 8, 7 => 0xca6f605dca5fb61aca247a61c9d64155c95ae30ec93813c2c92832a7c8ca003fc8056c20c78ef939c74fc98cc749d4ecc712a95cc705df31c6baaf4ac4c3a943c397ce49c37a77fbc30c1d85c29e68eec2938dd3c2797b39c25b793ec24a4dcbc22f99e2c2054b3fc1c7c6d9c1905420c1162fb5c0ded9e4c0b1d38bc01f313fbf45b7d7be9151c1bdbc371ebd29a123bceb6dddbcd86f7ebca76cc7bc61b383bbec2fc5bb73ec4ebb4b2d4bbb004d94baf6b536bad4500ebac7e909ba84f501ba7e2584ba6412eab9b6b765b94a71c2b91526ddb8a6039ab7f3667ab7304f88b6e81122b6b9fdb8b6b87180b6ad522db5c96880b3a73663b38bd90ab38388a0
  | 8, 8 => 0xdf3590d5df333469df3041e7df281c36deea97d0ded08536deb32517de2863bfdd836026dd2676c2dcdb46dbdbfc84aadba8f6f6db9cc1d4db6181a4db34880bdb194a79da67937eda3bba91d980a4dad92f797bd909a4cbd8bf007fd8a058a1d8233b4ed76b586dd7575791d744e4e4d6901927d64c5e49d63718a9d54dbb4ed513864bd4f48d21d4950c5cd4555e61d3dcceafd3c2bc15d303e22ad2ffd68cd2ef3c3dd2e7ae7fd220727dd2093797d1bae1c4d170931fd134612bd0a58c92d08ef8b3cfe6e6c3cfa4cb5dcf7e006acf5840c0cee4c0d7cecdbb2dce88a557ce21b05ace077de0cdfdc547cca371dacc498e70cb9ed109cb56f0a8caa8a944
  | 8, 9 => 0xf7705476f6e3b16bf6ba45b7f65a6128f5fca222f5d284e5f589f083f4eb2b32f4e5aef1f43ab31cf412b20ef3af6996f39a63bcf2d80fa1f2b86089f28e22a6f2301733f1551f9cf07ed1b1f06e3af4f00a7f76effe5403ef56e089ef463ff4eeddb2bbee9ef714ee43f5cfedc89cd9ed87fde6ec628b55eb9a0147eb6e52dfe9b0e5b2e98d012ee7ab06f8e7a23e5ee7489cb8e6c9add1e6b6c017e60659a2e5b3348ae59728e6e548998ee5439b84e4fa4eb6e4ee52bee48b24f7e4491768e3e7eb29e3db6be9e39c45fae25122e0e2079320e1b418c1e144e1cae02ff8c6dffc3c88dff6d8e6dfdc66f4dfdbee33df80c0bcdf7e4a35df6958f2df632782
  | 8, 10 => 0xffdd1f43ff42f187ff27f417ff11ddb5fea82cddfe1aa226fe120a71fcfd74c7fc481500fc1715cdfbd7cab9fbb7c077fba678c4fb8c9ad2faea3f8cfa551912fa3b72c5f9305a69f891dd94f8213c27f7e43a7df7cd2e3af7c4f1ae
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2cd3d5fe9c56e85b2c2f82f95b777c4cfb398956eac905a35aa83b7fa904481bd8e70a8f485e9baae7be7163e6992b6f74d8b8bdc475dbbe84328eb013d421e4436c21e2331caa44b30be63352efa42272eaf12402a92cbe425b09a14227957f719d937851467593812859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffff00ffff0000ff00ff0000000000ccccccccccccccccccccccccccccccccffffaaaa00000000aaaaaaaa00000000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000fcccfcccfcccfcccfcccfcccfcccfcccf000f000f000f000f000f000f000f000fffffeaaffff00000000000000000000
  | 0, 1 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ff00ff00ffffffff00000000f000f00000000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff00000000000000000000fffffeaaffff0000fffffeaaffff0000ffffaaaa00000000ffffaaaa00000000
  | 0, 2 => 0xcccccccccccccccc0000000000000000ffff0000ffff0000ffff0000ffff0000fcccfcccfcccfccc0000000000000000ffffaaaaffff00000000000000000000cccccccccccc00000000000000000000ff00ff0000000000ff00ff0000000000ff00ff00ff000000ff00ff00ff000000cccccccccccc0000cccccccccccc0000
  | 0, 3 => 0xffffffff00000000f0f0f0f000000000ffffaaaaffffaaaaffffaaaaffffaaaafcccfcccfcccfcccf000f000f000f000ffffaaaaffffaaaa0000000000000000ffffff00ffff0000ffffff00ffff0000f0f0f0f0f0f00000f0f0f0f0f0f00000ffffffffffff00000000000000000000feaafeaa00000000feaafeaa00000000
  | 0, 4 => 0xffff0000ffff0000ffff0000fffffcccfc00fcccfc00fcccfc00fcccfc00faaafaaafaaafaaafaaafaaafaaafaaacccccc00cccccc00cccccc00cccccc00ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffffffff000000000000000000000000ffff000000000000ffff000000000000
  | 0, 5 => 0xffffffaa00000000ffffffaa00000000f0f0f0f0f0f0f0f0f0f0f0f000000000cccccccccccccccccccccccc00000000cccccc00cccc0000cccccc00cccc0000cc00cc00cccccccccc00cc00cccccccc00000000ffffffff00000000ffffffffffffffffffff0000ffffffffffff0000ffffeeeeccccccccffffeeeecccccccc
  | 0, 6 => 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffeaafeaafeaafeaafeaafeaafeaafeaaffffffffffff0000ffffffff00000000ff00ff00ff00ff00f000f000f000f000f0f0f0f000000000f0f0f0f000000000fffffffff0f0f0f00000000000000000fc00fc00fc00fc00f000f000f000f000ff00ff0000ff00ffff00ff0000ff00ff
  | 0, 7 => 0xffff0000ffff0000ffffffffffffffffffffffff00000000ff00ff0000000000cccccccccccccccccc00cc00cc00cc00ff00ff00ff00ff000000000000000000ffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000ffff0000ffff00000000ffff0000ffffcccccc00cccccc00cccc0000cccc0000
  | 0, 8 => 0xffffffffffffffff00000000f00ff00ff00ff00ff00ff00ff00ff00fcccccc00cccccc00cc00cc00cc00cc00ffffffffffff0000ffff0000ffff0000ff00ff00ff00aa00ff00ff00ff00aa00fffffffffffffffff000f000f000f00000ff00ff00ff00ffff00ff00ff00ff00f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 9 => 0xffffffff00000000ffffffff0000333333333333333333333333333333330000000000000000ffffffffffffffffff00ff00ff000000ff00ff0000000000ffaaeeaaffaaeeaaffaaeeaaffaaeeaa00005555ffffffff00005555ffffffffccccccccccccccccc0c0c0c0c0c0c0c0ffffffaaffffffaa0000000000000000
  | 0, 10 => 0xffffaaaaff00aa00ffffaaaaff00aa00f0f0f0f0f0f00000f0f0f0f000000000ffffffffff00ff0000000000000000000000555500005555ffffffffffffffffcccccccccccccccccccc8888cccc8888ffffaaaaffff0000ffffffffffff000000ff00ff00ff00ff00ff00ff00ff00ff0000ffff0000ffff0000000000000000
  | 0, 11 => 0xfcfcfcfcfcfcfcfc0000000000000000ff00aa00ff00aa00ff00aa00ff00aa0003330333033303330fff0fff0fff0fffffffff00ffffff00ffffff00ffffff00fcccfcccfcccfcccf0c0f0c0f0c0f0c0f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcccccccccccccccccccc0000cccc0000
  | 0, 12 => 0xfffffffffffffffffffff0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f00ffff0000ffff0000ffff0000ffff00ffff0000ffff0000ff000000ff000000fcfcfcfcfcccfcccf0f0f0f0f000f000ff00ff00ff00ff0000ff00ff00ff00ffffffaaaaaaaaaaaaffffaaaaaaaaaaaa0fff0fff0fff0fff0fff0fff0fff0fff
  | 0, 13 => 0xfc00fc00fc00fc00fc00fc00fc00fc00000000000000ffff000000000000ffff00ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff00005555000055550000555500005555ffffffff0000000000000000ffffffffffffaaaaffff0000ffffaaaa00000000ccccccc0ccccccc0ccccccc0ccccccc0
  | 0, 14 => 0xff000000ff000000ff000000ff0000ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc00000000fffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffffffffffff00000000aaaaaaaaffffffffaaaaaaaaffffffffcccccc88cccccc88cccccc88cccccc880000ffff0000ffffffff0000ffff0000
  | 0, 15 => 0xfffffffff0f0f0f0fffffffff0f0f0f00f000f000f000f000f000f000f000f0033333333333333330000000000000000ffffff00ffffff00ff00ff00ff00ff00ffffaaaacccc8888ffffaaaacccc8888ffffffffffffffffff00ff00ff00ff0000ff00ff00ff00ffffffffffffffffffffff00ffffff00ffffff00ffffff00ff
  | 1, 0 => 0xccccccccccccccccffffffffffffffff33333333333300003333333333330000aaaaaaaaafafafafaaaaaaaaafafafaf00000000ffff000000000000ffff0000fafaaaaafafaaaaafafaaaaafafaaaaaf0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fff0fff0fff0fff0fff0fff0fff0fff0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 1, 1 => 0xffffffaaffffffaaffffffaaffffffaa000000ff000000ff000000ff000000ffccccccccccccccccccccccccfffffffff0f0f000f0f0f000f000f000f000f000ff00ff00ff00ff00cc00cc00cc00cc00ccccccccccccccccffffffffccccccccffffffffffffffffffff0000ffff0000aaaaaaaaffaaffaaaaaaaaaaffaaffaa
  | 1, 2 => 0xf0fff0fff0fff0fff0fff0fff0fff0ffaaaaaaaaaaaaaaaaffffffffffffffffffffccccccccccccffffccccccccccccfffffffff000f000fffffffff000f000f0f0f000f0f0f000f0f0f000f0f0f0000000ff000000ff000000ff000000ff00fcfcfcfc00000000fcfcfcfc00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa
  | 1, 3 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000fff0fff000000000fff0fff00000000000f000f000f000f000f000f000f000f0ffff0000ffff0000ffffffffffff0000fcfcfcfcccccccccfcfcfcfcccccccccffffeeeeffffeeee0000000000000000ffffffffffffffff000000000000ffff
  | 1, 4 => 0xffffff00ffffff000000000000000000f0f0f0f0f000f000f0f0f0f0f000f0000000ffff0000fffffffffffffffffffffffffffffffff0f0000000000000000000ffffff00ffffff00ffffff00ffffffffff0000ffff000000000000ffff0000ff000000ff000000ff000000ff000000ffffffffffffffffffff000000000000
  | 1, 5 => 0xffff0000ffff0000cccc0000cccc0000ffffffff00000000ffffff0000000000ffaaaaaaffaaaaaaaaaaaaaaaaaaaaaafcfcfcfccccccccc0000000000000000ffffaaaaffffaaaaffaaaaaaffaaaaaa00000000fffffffffffffffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffaaaaffffaaaafafaaaaafafaaaaa
  | 1, 6 => 0xffffffffff00ff00ffffffffff00ff00fffff0f0fffff0f0f0f0f0f0f0f0f0f0f0f00000f0f00000f0f00000f0f00000f0f0fffff0f0fffff0f0fffff0f0ffff0000f0f00000f0f00000f0f00000f0f0ffffaaaaaaaaaaaa0000000000000000fffffaaafffffaaafffffaaafffffaaaffffaaaaffffaaaaeeeeaaaaeeeeaaaa
  | 1, 7 => 0xf0f0f0f0f0f0f0f0ffeeaaaaffeeaaaaffeeaaaaffeeaaaaff00ff00f000f000ff00ff00f000f000aaaaaaaaaaaaaaaaffffffffaaaaaaaaafafaaaaafafaaaaafafaaaaafafaaaaff00ff00ffffffffff00ff00ffffffff03330333033303330333033303330333ffccffccffccffccffccffccffccffcc
  | 1, 8 => 0xf0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaaaa00000000ffffffff00000000ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffff0000ffff0000ff00000000000000ffffaaaaffffaaaaffffffffffffffffaaaaaaaafffffffffffffffffffffffff0f0f0f0f0f0f0f0ffffffffffffffff
  | 1, 9 => 0xf0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0aaffaaaaaaffaaaaaaffaaaaaaffaaaafffff0f0ffff0000fffff0f0ffff0000ccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff33333333333333333030303030303030ffffaaaaffffffffffffaaaaffffffff00ff00ff00ffffff00ff00ff00ffffff
  | 1, 10 => 0xccccccccccccccccccccffffccccffffccccccccccccccccfcfcfcfcfcfcfcfcfffff0f0fffff0f0fffff0f0fffff0f0ffaafaaaffaafaaaffaafaaaffaafaaafefeaaaafefeaaaafefeaaaafefeaaaaffffffffffffaaaa0000000000000000ffffff00ffffff00ffff0000ffff0000fffffafafffffafafffffafafffffafa
  | 1, 11 => 0xff00ff0fff0fff00ff00ff0fff0fffffff0000ffff000000ff000000ff0000ff0fff00ff0fff00ff0fff00ff0fff00ff00ff00ff00ffffff00ff00ff00ffffff00ff00cc00cc00ff00ff00cc00cc000f0f0f0f0f0f00000f0f0f0f0f0f0000ffffaaaaeeeeaaaaffffaaaaeeeeaaaa00005555000055555555555555555555
  | 1, 12 => 0xfffffcfcccccccccfffffcfcccccccccf000f000f000f000f000f00000000000ffff0000ffffffffffff0000ffffffffccccccccccccccccffccffccffccffcc00ff00ff00ff00ff0fff0fff0fff0fffaaaaaaaaaaaaaaaaaaffaaffaaffaafffff0fff0fff0fff00000000000000000cccccccccccc0000cccccccc00000000
  | 1, 13 => 0xffff0000ffff0000ffff0000f0f00000ff00ff00ff00f000ff00ff00ff00f000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffff0000ffff0000fcfc0000fcfc0000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000f0f3f0f3f0f3f0f3f0f3f0f3f0f3f0f3fffffff0fffffff0fffffff0fffffff0
  | 1, 14 => 0x3333330033333300333333003333330000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00fffffffffffffffff0f00000f0f00000fff0fff0fff0fff0f0f0f0f0f0f0f0f00000ffff0000ffff3333ffff3333ffff00555555005555550055555500555555ff00ff00ff00ff00f000f00000000000
  | 1, 15 => 0xff00ff00ff00ff00ff000000ff000000ffffff00ff00ff00ffffff00ff00ff00aaaaaaaabbbbbbbbaaaaaaaabbbbbbbbffff0000ffff0000ffff0000cccc0000ff00ff00ff00ff00ffffffffffffffffccccfcfcccccfcfcccccfcfcccccfcfcccffccffccccccccccffccffcccccccc00ff00ffffffffff00ff00ffffffffff
  | 2, 0 => 0xffffcccccccccccc0000000000000000ffffffff00000000ffccffcc00000000f000f000f0f0f0f0f000f000f0f0f0f0ffff0000ffff0000ffffff00ffffff00ffffaaaaf0f0a0a0ffffaaaaf0f0a0a0ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff0000ffff0000f0f0000000000000aaaaaaaaaaaaaaaaffffaaaaffffaaaa
  | 2, 1 => 0xccccccffccccccffccccccffccccccff000000000000000000000000ffffffffcccccccccccccccc00000000ccccccccffffff0000000000ffffff0000000000ffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccffff00ffffff00ffffff00ffffff00ffffffffaaaa000000000000000000000000
  | 2, 2 => 0xffffffffff000000ffffffffff00000000ff00ff00ff00ff00ff00ffffffffff00000f0f00000f0f00000f0f00000f0f0f0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00ffff0000ffff0000fffff0f0fffff0f0aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 2, 3 => 0xf0fff0fff0f0f0f0f0fff0fff0f0f0f0ffffffffffffffffff00ff0000000000ffffaaaaffffaaaaffffaaaaaaaaaaaa33333333333333333300330033003300ff00ff00ff00ff00fc00fc00fc00fc00f0f0f0f0f0fff0fff0f0f0f0f0fff0ff0000333333333333000033333333333333333333333333333333000033330000
  | 2, 4 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffff00000000ffff00000000000000000000ffffffff0f0f0f0fffffffffff00ff00000000000000000000000000f0fff0f0f0fff0f0f0fff0f0f0fff0f00000000000000000ffff0000ffff0000ffffaaaafafaaaaaffffaaaafafaaaaaffff0000ffff0000f0000000f0000000
  | 2, 5 => 0xff00fc00ff00fc00ff00fc00ff00fc000f0f0f0f0f000f000f0f0f0f0f000f00ffffccccccccccccccccccccccccccccfffaaaaafffaaaaafffaaaaafffaaaaaffffff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 2, 6 => 0xffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff0000000000005555000055550000000000000000ffff0000fcfc0000ffff0000fcfc0000ffffffffffffffffffffaaaaffffaaaa000000000f0f0f0f000000000f0f0f0fffff0000ffff0000ffff3333ffff3333aaaaaaaaaaaaaaaafafafafafafafafa
  | 2, 7 => 0xff00ff00ff00ff00ff00ff00cc00cc000f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c00000000ffffffff00000000ff00ff00ffffffffcccccccc0000000000000000ffffaaaaffffaaaaff00aa00ff00aa000000ffff0000ffff0000fffffffffffff000ff00f000ff00f000ff00f000ff00f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 2, 8 => 0xffffccccccccccccffff000000000000ffffaaaaffaaaaaaffffaaaaffaaaaaaffffffffffffffff00000000ffffffffffffffff00000000fffff0f00000000000ff00ff00f000f000ff00ff00f000f000000000ffffffff00000000f0f0f0f0aaaaaaaaffffaaaaaaaaaaaaffffaaaaff00cc00ff00cc00ff00cc00ff00cc00
  | 2, 9 => 0xffffaaaaffffaaaaffffaaaa00000000cccccccccccc8888cccccccccccc8888aaaaaaaafafafafaaaaaaaaafafafafa00ff00ff0000000000ff00ff00000000fafaaaaafafaaaaaaaaaaaaaaaaaaaaa00000000ffffffff00000000000000000000ffff0000ffff0000f0f00000f0f0f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0
  | 2, 10 => 0xff00ff00ff00ff00cccccccccccccccc0000cccc0000ccccffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f000ffcc0000ffcc0000ffcc0000ffcc0000cccccccccccccccccfcfcfcfcfcfcfcfffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000
  | 2, 11 => 0xffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000ffffffffff0f0f0f0f0f0f0f0f0f0f0f0ff00ff00ff00ff00ff00ff00ffffffffaaaaaaaaffffffff0000000000000000cccccccccccccccc00cc00cc00cc00ccff000000ff0000000000000000000000ffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 2, 12 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffff00000000fcfcfcfc00000000ffccccccccccccccffcccccccccccccc00005555555555550000555555555555aaaaaaaaffffffffaaaaaaaaaaaaaaaaffffaaaaffffaaaacccc8888cccc8888aaaaaaaaaaaaaaaabbbbbbbbbbbbbbbb
  | 2, 13 => 0xfcfcfcfcccccccccf0f0f0f000000000ffffffff00000000ffffffff0f0f0f0fffff0000ffff0000ffcc0000ffcc0000ffffffffffccffcc0000000000000000f0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0fff00ff00f000f000f000f000f000f000ffff0000000000000000000000000000
  | 2, 14 => 0xffffccccffffccccffffccccffffccccffff0000cccc0000ffff0000cccc0000ffffffffffffff000000000000000000ffaaaaaaaaaaaaaaffaaaaaaaaaaaaaaccccccccccccccccc000c000c000c000ccccccccccccffffccccccccccccffffffff0000ffcc0000ffff0000ffcc0000fffffffffcfcfcfc0000000000000000
  | 2, 15 => 0xfff0fff0f0f0f0f0fff0fff0f0f0f0f033333333333333333333333300000000ffffffffff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00000000ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fffaaaaaa00000000ffaaaaaa00000000f000f0f0f000f0f0f000f0f0f000f0f0
  | 3, 0 => 0xffffffffffffaaaaffffffffffffaaaa0000000000ff00ff0000000000ff00fff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00000ffff0000ffff00ffffff00ffffffff00ff00ff00cc00ff00ff00ff00cc00f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff
  | 3, 1 => 0xff00ff00ff00ff00ff00ff0000000003030303333333330303030333333333ff00ff00f000f000ff00ff00000000000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafff00ff00f0000000ff00ff00f0000000
  | 3, 2 => 0x3ff03ff03ff03ff03ff03ff03ff03ffffaaaaaaffaaaaaa0000000000000000f000f000f0000000f000f000f0000000ff00ff00ff00ff00ff00ff00f000f000ffffffff00ff00ffffffffff00ff00ff0000ffff0000ffff0000cccc0000ccccffffffffffffcccc00000000000000000000ffff0000ffff0000ffff00000000
  | 3, 3 => 0xff00ff0000000000ff00ff00fcfc0000fcfc0000fcfc0000fcfc0000fffffffffffffffff0f0f0f000000000ff00ff00ff0fff0fff00ff00ff0fff0f00000000ffffffff00ff00ffffffffffff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000f0f00000f0f000000000000000000000
  | 3, 4 => 0x3333000033330000333300003333ccccccccffffffffccccccccffffffff00ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000fffff000f000f000f000f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffff00005555000000000000555500000000aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 3, 5 => 0x333333330000000033333333ffffccccffffccccccccccccccccccccfffff000fffff000fffff000fffff000ffffffffcccccccccccccccccccccccc0f0f0f0f000000000f0f0f0f00000000ffccffccffccffcc0000000000000000ffffffccffffffccffffffccffffffccfffcfffcfffcfffcfffcfffcfffcfffc
  | 3, 6 => 0xff00000000000000ff00000000000000fff0f0f0fff0f0f0fff0f0f0fff0f0f0ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0fff0fff0fff0fff0ff00ff00ff00ff00ffff0000ff000000ffff0000ff000000ffffccccffffcccc0000000000000000ffccccccffccccccffccccccffcccccc
  | 3, 7 => 0x303030303030303030303030303030300000000000000003333333333333333ff00f000ff00f000ff00f000ff00f000ffffffffffffffffccccccccccccccccccffccffccffccffccffccffccffccffccccffffccccffffccccffffccccfffffffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 3, 8 => 0xffffffff00000000cccccccc00000000ffffeeeeffffeeeeffffeeeeffffeeee0f0f00000f0f00000f0f00000f0f000000330033003300330033003300330033fcfcccccfcfcccccfcfcccccfcfcccccfffffcfcfffffcfcfffffcfcfffffcfc0f0f0f0f0f0f0f0f0000000000000000ffffffffffffccccffffffffffffcccc
  | 3, 9 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00ffccffccffccffccccccccccccccccccfffff0f000000000fffff0f000000000fff00000fff00000fff00000fff00000ffffffffffffffffffffccccffffccccfffffffffffffffffcfcfcfcfcfcfcfcffccffcc00000000ffccffcc00000000
  | 3, 10 => 0xfffffffffcfcfcfcfffffffffcfcfcfcffff0000f0f00000ffff0000f0f00000fffffffffffffffffff0fff0fff0fff0ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00fcfcfcfcfcfcfcfcccccccccccccccccfffffffff0f00000fffffffff0f00000
  | 3, 11 => 0xfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fff0ff00fff0ff00fff0ff00fff0ff00fffff0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0fffff0f00000000000000000ffccffccccccccccffccffcccccccccc
  | 3, 12 => 0xffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x180802004
  | 4, 0, 0 => 0xc120200811410070081808a07008180a045
  | 5, 0, 0 => 0x18780e01030118101200818080a60000c2c0d0e8714000806868200450006c10010301141a07070180a046000201a1a03065406160c008020460000c1a0e0a05d4001606830161550000c1a0e0a04d4240103014080a600020220e0801140607008181e046040340e0e030118000d01030160a5
  | 5, 0, 1 => 0x8088380c195
  | 6, 0, 0 => 0xa410110701808c000683818060582980016068b85a0b10b00c2c0700818160470000c2c011602c08c00148201a0e0306580016008ac162a0230005228040341c0460000c3c160687408c00018343a0b13811800030b098020b023000061612804480460000c2c011202c08c00118881c060588580020088380c0b0cb0002c0d0707c0c1c6
  | 6, 0, 1 => 0x202c120081808c00018586c02008118001606808180b0230006a0d070180a046000581a1d058a808c03090040c0f02029c100d090380c040538006a1e068380c2160000c3c0d0701832c000b0881c2d05885800030b008680b0230001a330302c640a60000c3c110701832c000185862060581180016180380c0b0230005e1e0b0040c046
  | 6, 0, 2 => 0xfc060d0701838c000b0f81c3d058f180016068cc16320bb000060d07018321460000c2c011582c08c0001878220e080118000d008300c0b053000061600818383c6018781a070701808e00018781a0e0806580003068384e1c0bb00052080683820046000343e3b0302c74c00018341c06058e5800030b004700b0230000616068dc38176
  | 6, 0, 3 => 0xc2c0d1287408c00238581a0e0302d800030b1180c0b0230002c0d070a8381760000c2c0d0e82c08c000185802450581180035068380c0f10b000060d070181e1960000c880d0701838c0004058860e0301180003068380c040a3000061601108163c60000c3c0d0081832c0001858820e0302d800290403402060230002c0d2001816046
  | 6, 0, 4 => 0xa4100e0314408c00018781a0e2706580003068380c1c2830001a0e0302c9e046000a4100d0713808c00110380c0b108298060d038380c0f02380024010302c420a60013406160089016c00260380c0b10829800030b12c02060230001a2e0302c420a6000a41a0e0312808c001f0380c0b050f1800160687c920b1d3000061e0b0040c486
  | 6, 0, 5 => 0xa4100d0d01808c00018581a0e2c0718004d148201a0e0330002c3e0702c78176000581a020f82c08c002b858240e030118000d2b0181621053000240e0302caa0a6001500616068382ec0d090380c0502029c00030b0341c530e3000a403068380c0460000c3c0e0314432c001003434060586580608068040c0405380006160907416046
  | 6, 0, 6 => 0xc2c240598008c000b0343e060597d8002f0b1781c0602300006160e82c083c60000c1a022102c14c00018581a0b2e811800030b03868060e3000060d07018321c60000c02240581014c00019702c1d05811800161103816210bb00006160696c160460000c3c0d0d01832c0001834b4060581180059068380c0b0230002c0d1702c42176
  | 6, 0, 7 => 0x13406160687416c001f1901c06058f180029018341c1c0bb00006160698c160460000c100d0701832c00018781a0e0c84d800030b0380c0b313000061606804381760000c3c0d0d04008c00019841a0e03065800030f058022402300006011202c4e0460000c361e0081808c00018583a0b28811806070081816040538002c120702caa176
  | 6, 0, 8 => 0xc2c0e288702ec000b0341c06059a98001b040341c06023000061606908161560000cd20d0701808c000687c0c0b050e9800030b004d00b023000ce030f0341c0660185824010301038e00018581a06059998001600890162a0230006a08068380c0460183402060281014e00018781a061b865800030701816650230005208068186e046
  | 6, 0, 9 => 0x8c1a2e0302c42c000b1bc3e06058118061e090040c04053800060d0e82c080a60000c02450581014c000f0341c061506580008068380c6e023000061606838921c6000581c06059b408c030f058240200811c0003360380c0b023000060d07018d61960000c3c0d070642ec0004058220e0301180029040341c040bb0009a52018341c066
  | 6, 0, 10 => 0xb0343e0b1d05d800030f05802710230000670068380c0b6
  | 7, 0, 0 => 0xc2c0d00818d6047000a41016068380c047000581a0605980540470000006160089016046000581c340302c540470000c2c0e1682ca20470000cf00e0302cee0470000c1016068389c047001d8ea1606838160470000c2c0d3a02c9c3a7001cc2c0d00818162170000c3c160680408177001cc460d07018162170000c1a0e031c8080a70000c501e0b0341c0470000c3c0e03144080a7
  | 7, 0, 1 => 0xc1a800302c080a7001fc1a330302c080a70000c2c0d1202c6e0470000c101607018a204700134061606818167e70000c3c16068380c1970000c2c740302ca23a70000c2c110302c6e0470000c2c0d058dc087d7001342c0d0707c0c0b7000581a3e0702c081770000c2c7c00818160470000cf616068380c0470000c2c7a0302c6e3c70000c1a0e0302c4e197001e406160081816047
  | 7, 0, 2 => 0x3402060589c540470000c1a010303c080a70000c361e068380c0470000c2c0d070190a0470000cf40e0302c4e3c70000c2c0d0703c08177001340616068b80c0b70000c1a3b0302c6e047000781a0e030a9080470000c1a640302c6e0470019c0616068380c0b7000581a83070185404700134061606a080c0b70000c2c810082c9c0470000c2c6f0302c6e047018340e0e0302c080a8
  | 7, 0, 3 => 0x341c330302c420a70000c1a8c0302c080a70000c2c0d070180a0470000c3c163d0380c3c70000c2c010322c16047000fc9a0306838161770000cf01600818160470000c1a0b270dc4e04700228061606838160470000c220e0302c4e0470000d120d00818160a70000c1a0e0589c087d7000581a0e0322054047000fc060d00818160470021c9a030b034163770000c2c0d0702d0c047
  | 7, 0, 4 => 0xc3c1606838480470000c2c900683808177000a4060d07018d60470000c3c16069386e0470000c3c16088380c0470000c3c1606838087d70000d1e162f0380c0470000c2c1201038160470000cde0e0302c4e047000782c0d00818540470000c2c0d008f4160470000c1a0e0302c085070000c2c010302d1c047000a4061e06838081770000c1a0e1202c4e0470000c2c0d0723416047
  | 7, 0, 5 => 0x1cc2c0d17018162170021d2c4d018581a0e70000c2c0d031c86e0470000c3c16030dca20470000d2a160683816047002502c1200818160470000c3c0d070ec0c0470021c9a0306838162770000c3c0d320380c0470013406610b0341c06700134061606a4c0c0b70000c02060589d24047001d82c0d48838160470000c3c16378380c0470000c0c0b1b9444e04700134060d0302c6e0a7
  | 7, 0, 6 => 0x1340616110380c0b70000c2c9d0081816047002589a03068380c0a70000c2c970302d380470000c1a0e0802c080a70000c1a25070184e047000581a0e0303c54047001340616090040c0b7001353603068380c0b7000581a9a0702c540470000c3c16068380c9970000c3c0d071384e0470021c9a030f0581a0e70000c1c0b28810141770000c2c0d07018169870000c1a970302c080a7
  | 7, 0, 7 => 0xcb8a10302c6e04700059200d0701854047000341c0b270a8080a70000c3c1606a780c0470000d400d07018160a7001340616068385a0b7000a43c0d07018540470000c2c0d0702c321770000c1a0e031c84e0470000c3c0e031444e0470000c2c0d0302d3e04700134061e068380c0a70000c1a9e0302c4e047000fc9a0d07018162a70000c3c0d07018dc0470000c2c023780416047
  | 7, 0, 8 => 0x380c0b288a8080a70000c2c9705938a2047000581aa90f818160470000c2c7a0702c781770000c2c0d3a018165f7001fc1a330302c4e0470000c1aa8070ec0c0470000c2c010302c08a770013406080b0341c0670000c1a0e2482c080a70000c2c12530181604700294060d00818160470000c2c0d0701816a470000cb80e0302d460470000c1a010302c420a70000c1a0e0302d44047
  | 7, 0, 9 => 0xc1a0e1d82c08177001cc2c0d070b4162170000c1a640702c08177001340616408040c0b7002b82c0d07018160470000c1a0e032b4080a7000005208068380c0460000c2c0d0d02c9c0470000cb8160082c9c047001fc3c16068cc0c0470000c2c0d0702c08ac7001cc2c2207018162170000c2c110702c081770000d560d320380c047000581a01058a808177002a8e616068380c0b7
  | 7, 0, 10 => 0x2dc240e0302c080a70000c2c1a0302ca20470000c1ab65a818160470000c1ab40302d660470000c2c0d0e804160470000c2c0d0701808b270000c2cab068380c0470021c0616068041604700000061e068380c1960000c2c0b1b94408177000a4400d07018161970000d6216068040c047000581a0e0302c541970000cb81e508380c0470000c2c0d540380c0470000c1a0e580195e047
  | 7, 0, 11 => 0x3040616068380c04700300061606afc0c0b70000c2c0105938083c700134061e0b0340c3770000c2cbe068380c047001cc2c0d0702c9c2170000c2cbd0701816047002589a030b0340c3770185824010302c080a80000c2c0d0802c6e047002f00616068380c0470000c2c0d032ec6e0470005974010302c540470000c2c0d0702d7204700134060d0302c6e2770000c2cb83783816047
  | 7, 0, 12 => 0xc3c1606a5c0c0470000c2c0d4f02c08177000a440110701816047000581a0b270dc5404700058220e0302c54047000581a0e058a8087d70000c1a2500818080a70000c2c0d07138d60470000c1c0b2889c0817700058f40e0302c543c70000c1a970302c4e0470000c2c0d128380817700134060d0702c14177002dc2c1253018160470000c1ac30701816047003087e4d018341c067
  | 7, 0, 13 => 0xc1a0e0302caa0a7000341c3b0302c540470000c2c0e03144d60470013406c60b0341c06700034c80e0302c540470000c2c0d2482c6e0470000d8a0d0701816047002589a03068380c27700058de0e0302c540470000c1a0e0802c4e0470000c1ac407018160a7000d4060d070181e047000581a0e1202c54047001cc2c0e0302ca22170000c2c0d071c8081770000c3c160714408177
  | 7, 0, 14 => 0xc2c0d0702d94047001fc2cbd1981816047001fc2c0d1982c081770000d120d0702c9c0a7000fc060d0702c9c0470000cae16068380c047000341c0b2709c54047018581a1207018081c80000c1a0e07938080a70000d9216068380c0470021c9a1606838162a70000c2c0e0302d90047000580c0b1b944540470000c3c1606838200470000c2cc70302ca204700134061e068380c277
  | 7, 0, 15 => 0xc3c1606838920470000d120e0302ca20a7000fc060e0302ca2047000380c0b2889c54047000341c1f0302c080a70000cb8a10702c081770000c1c0607944080a7000581a2507018540470000d9a1e068380c047001341a0e0302c540a70000c2c0105938a20470013406cc0b0341c0b7000782c0d07138540470000c1a0e2482c4e0470000c2c0e0302d963c70000c1c3b1a01816047
  | 7, 1, 0 => 0xc1a2e0302c080a70000c3c16068380cd270000da21600818160470013406164b818165170000c1a010302c085070000da01606b3c0c0470000c2c0d030dc081c70000c1a820302c080a7002a8060d07018160a70000c2c0e1a01816047000782c0e03144540470000c2c0e1e82ca2047000581a9e0302c540470000c1a06059f8080a7002dc2c120302c6e0470000c2c0d070199c047
  | 7, 1, 1 => 0xc2c0d0735c160470000d2a1606804160470000c2c0d4b82c08177000a4061e068380c1970000c3c0d070190804700134061606b581c0b70000daa1e06ad40c047002dc240e0302c4e047001340616068680c0b700134065c0b0040c0b70000c2cd4068380c04700058f43e07018163c70000c2c0d698380c0470013406160682c6e1770000c460d0302c6e0470000c2c120100416047
  | 7, 1, 2 => 0xc1a0e05938420a7002589a030b0341c1770000c980e0302c080a70000c1a25008184e047002580616068040c0470000c2c0d0302db404700171420e0302c540470000cc20d07018080a700134060d0702c4e1770000c1a930302c080a70000c2c0d07019100470000db216068380c0470000c2c0d07019b0047000347c640701816047002dc3c16090380c0470000c1a0e0309c081c7
  | 7, 1, 3 => 0xc24010302c080a7000581a3e0701816047003080616068380c047000581a0e0601816047000a4061e088380c047001340616068380c6b70000c1a0e7002c080a70000c2c0e0302dbe0470000c1c0605945bc04700134061600818163c70000c2cdd070181604700294060d0702c9c04700134061e0b0341c1770000c2cdc07018160470000c2cdb00818160470000c3c23068380c047
  | 7, 1, 4 => 0x581c0b288a808177000581a970302c54047000581a3e4f018160470000c2c227301816047003941a0e0302d08047000581a330302c083270000c2c020702ca20470000c2ce406838160470000c2c0e0302dc604700294060e0302ca20470000c440e0302c080a70000c2c0d07019c40470000c2c010302c08e17000581a1f0302c6e047001342c0d0302c6e2a70000c1c0605944420a7
  | 7, 1, 5 => 0x1340616068387a0b70000c1a06059f84e047003ac1a0e0302dd40470000c100d07018080a70000c2c0d7481816047002589a16068380c2a7000a4400d07040160470000c1a740302c143a7000581a0e0802c54047000341c1f0302c4e047001341a0e0302c4e2a700134060d070181e0a70000dd016008181604700134061606804164e70000dce1606838160470000c1a0e1682c080a7
  | 7, 1, 6 => 0x18781a1207018080a80000cc216068186e0470000c3c1606a080c047002dc2c120702c081770000c2c1107018161970000c1a2e0302c4e0470000c3c1606818fc0470000c2ced068380c0470000c1aec070181604700134061600818165170021c06160702ca20470000c1a820302c4e047000782c0d0707c0c0470000daa0d5a82c081770000c1a0e2282c080a7001343c16068380c2a7
  | 7, 1, 7 => 0xc2c0d12804081770000c3c1606838e20470000c2c120302cc00470000c2cbd00818160470000c2c0d07019e20470000c460d0702c081770000c2c0e7801816047000581a0e2482c540470000c2c0d5302c9c0470000c3c16068b80c0470000c2c0d07010381770000d02010302c080a70000c2c0d0082d720470000c2c0d00960160470000dde0d07018160470000c2cee0701816047
  | 7, 1, 8 => 0xc3c0d030dc080a70000c2c0d0701816197002dc2c0e0302df00470000c2c0d0702dee0470000c2c0e0302dec0470000c2c220302c6e0470000c2cf507018160470000c2c0e1a124160470000cc20d070184e0470000c1a930302c4e0470000c1a0e7a018160a70000c2ca60302ca20470000c2cf300818160470000c1a0e0302de40470000c1a01032bc160470000d2a610b0341c047
  | 7, 1, 9 => 0xc24010302c4e0470000c2cff00818160470000dfc1600818160470000c2cba00818160470000c2c0d07019fa0470000c1a560302c080a70000df80d07018160470000c2c0d1682c6e047003ec9a030b0040c0b70000c1a0e7d02c4e047000d42c0d0701816217003541ab50302c540470000c3c1606a4c0c0470000c2c0d073e4160470000c2c0d0702caa1770000cf46407018163c7
  | 7, 1, 10 => 0x1342c0d0702c541770000c2c1107018160470000cb8160100416047000a4400d00818160470008c1a0e0302c540470000c1a0e05938085070000c1a0e80818160470000c3c16090040c0470000c1016068186e047000581a0e030a8081c7001340616068081c0b70000c440e0302c4e047002949a03068380c0b70013407000b0341c0670000cb890508380c0470000006160687416046
  | 7, 1, 11 => 0x581a01031c8540470000c1a740302c4e3a7001340704068380c0b70000c1c0605944085070000c1a0e1d818160470000c3c16068385a0470000e0616068380c0470000c1a6407018160470000c2c7a4f018163c70000c2c0d059f8081770000c1a0e03408080a70000c2c0d072c00c047000581a2500818540470000c1a0e1682c4e047000581a0e0f82c081770000c3c16110380c047
  | 7, 1, 12 => 0xc2c0d0702c090770000d02010302c4e0470000d2e0605944080a70000d2a160702ca20470005a0c0d0701816047000581b050302c540470000c2c020082c083c7002580616068389c0470000c2c0e21018163c70000c1a644f01816047000a4061e06838200470000c3c16069d00c3a70000c2c010302d240470000c2c0d1702c081770000c100d070184e0470000c2c340081816047
  | 7, 1, 13 => 0x581a0e1582c54047000581a820302c540470000cb8a107090160470000c2cbd1981816047000581a06059f85404700134061606a980c0b70000c2c6f3a018160470000c1a1a0302c080a70000cb8010302c080a70000c3c16408040c0470000cc216068380817700258061607018a20470000c2c0d4982c081770000c1a0b1b810141770000c2c0d070180908700134060d07018160a7
  | 7, 1, 14 => 0x18581a0707018160480000c2c0d40018160470000c2c220702c08177000581a0e0302e1c2170000c2c0d0704016197000581a0e058aa1a047000581a3e0081816047000581a0106018160470000e181600818160470000c2c120082c08177000581c1f1a018160470000e160d0701816047000581a2e0302c540470000c2c0d07428160470000c3c0d030dc4e0470000e120e0302d24047
  | 7, 1, 15 => 0x581a930302c54047000340c0b1b8a8080a70000c2c0d008181e0470000d1216068380c1c70013406160702c9c5170000c2c0d0302e280470000c2c0d0302e260470000c1a0e031ac080a70000c1a0e0302e240470000c020605810143c70000c2c020082ca2047001340711068380c0b70000c2c0d0701a200470000c2c0d0743c16047001cc1a0e0302c420a70000c3c0d0701014177
  | 7, 2, 0 => 0xc2cbd0702c9c0470000c2c0d3a0380c1c700134060d07018165070000c2c0e0302e2c0470000c2c110704016047000a4061e068040c0470000c101606838081770013514030b0341c0b70000c2c010302df0047000bc3c16068380c0470000c1ab50302e2a047000fc9a03068040c0b7000fd0e0306838160470000c2c0d3a02c74177000a4c220068380c047001842c0d0701854047
  | 7, 2, 1 => 0x13406950b0341c0b70000c2d1b07018160470000c2c0d8d01816047000781a0e030a8080a70000c1a0e1e82c080a70000c2c0d4b818160470000c2c810082c081770000c2c0d0702e3204700058440e0302c540470000c2c0e2c02ca20470000c2c0d0702e300470005824010302c540470000c2c90068040c0470000c1a0105938080a70000cb8160302cc00470045c2c120701816047
  | 7, 2, 2 => 0xc1a1a0302c4e0470000c1a0e1d924160470000c2c0d8f818160470000cb8010302c4e047000581b1e07018162170000c2c0605980083c70000c3c164b818a20470000e3a16068380c0470000c1a0b1b89c081770000c2c0d0701976047000a4060d070181e0470000c1c065782ca2047000581a0e1682c540470000d2e06059444e0470000c020605944080a70000c2c0d0702e38047
  | 7, 2, 3 => 0xc1a0e90018160470000d1e1e0b0040c047000a4400d0702c9c0470000c2c0d030dcd60470000c3c16068680c04701834240e0303c080a80000c2c0d07018421c70000cb81e0b0040c047018202c0d07018083c80000c2c0d0081816197001cc2c0d0302c6e2170000c3c16068dc08177001500616068380c047000202c0d07018540470000c3c16218380c047000581a740302c543a7
  | 7, 2, 4 => 0xc2c0d05938c00470000c02060589c083c70000c2c0e1a02c9c047000581a0e39138540470000c2c010302c09247000a4400e0302ca2047001cc1a0e0302c4e2170000c3c0d0709c0817700134061606808020b70000c2c0d91818160470005902010302c54047000fc0722068380c0b70000c2c741a018163a70000e4216068380c0470000c36a107018160470000c460d0701816217
  | 7, 2, 5 => 0xc2c0d070195a0470000c2c0d0089016047000fc060d0302c6e047000a43c08068380c0470000c2c0d9381816047000340c0b1b89c540470000c1a06078dc080a70000c3c1600818083c70000c2c0e03338a2047001cc3c16068380c217001e406163d0380c0b70000e4c0d07018160a70000c2c1100818160470000c2c0d0082c087d7000581a0e0302e4a0470000c2c7a00818163c7
  | 7, 2, 6 => 0xc1a0e9682c080a70000c2d2c068380c0470000e560e0302c080a7000587c0e0302c083c7000782c0d030dc540470000c2c0d1e82c6e0470000e540d07018160470000c1a3b00818160470000c2c0d418389c0470000c1a6400818160470000e520d07018160470000c2c0605980a2047000581c0639144540470000c1a020702c080a70000c2c0d94018160470000d120d0302c6e0a7
  | 7, 2, 7 => 0xc3c16068049c047000fd2c03068380c0470000c2c9705944081770000c460d07018160470000c2d2f07018160470013578030b0341c0670000c2c8307018a204700134061606838b00b70000c2c4200818163c7000581a2e0302c082170000c2c0d0302e5c0470000c1a01059384e047000202c0d090380c04700000061606838381760021c9a030b034020b7000341c0b1501014177
  | 7, 2, 8 => 0xc2c0d07018093570000e680d07018160470000cb8160082c081770000e6616068380c1c700134060d070195e0b7000581a330302e640470000e620d07018160470000c0206059444e0470000c3c89068380c0a700134060d00818160a70021c060d0702c080a7000fc061e068380c047000781a0e0309c540470000c1a0e1e82c4e0470013406165e8380c0b700134061606cc01c067
  | 7, 2, 9 => 0xfc060d07018160a70000c2c0d0703c9c047000341c1f1d81816047000587c0e0302ca2047018782c0d07018093c80000c2c0d9d8380c0470000c1a0e0302e740470000c1d390302c4e0470000c2c0d00818e40470000c3c1600818a20470000c2c0d9c018160470000e6e0d07018160470000e6c0d07018160a70000c3c16068387a047000581a3e0702c9c0470000c2c0d0d02c08177
  | 7, 2, 10 => 0xc2c340302c083a700058440e0302c08217001345220068380c0b70000c2c0e0303ca20470000c2c0d071ac08177000592e0605944540470000c2c9a0702ca2047000a4061e068389c0470005824010302c0821700294060d0302c6e0470000c2c010581078177000fc9a0306838164e7001cc2c0d0702c421770000c2c0d07018383c70000c1a06058dc420a70000c1aa60302c080a7
  | 7, 2, 11 => 0xc2d4000818160470000c2d3f07018160470000c50080b0341c047000a4061e07018a20470000c2c0d0302e7c047000a4400d0d01816047000581a0e0302e7a047000581a1a0302c54047001702c010302c54047000fc9a0307018165170000c2c0d0302cfc0470000cf8010302c080a70000c2c90068389c0470000cb8a10081816047000581a0b1b8a808177000581a0e0f81816047
  | 7, 2, 12 => 0xc1a0e07810141770000c2c0e0302e860470021c06160682c6e0470000d120d07160160a70000c3c0d07018420a70000c2c9007018a20470000c1c0b27144080a7000581a0e0302e840470000c3c44068380c0470000c1a020702c4e0470013406160681816607001340616070d00c0b70000c2c0d4989016047001342c0d07018e42a70000c1a0e0302c640a7000581a0e0350454047
  | 7, 2, 13 => 0xcf8a107018160470000c2c0d0702c9c1970000c2c010594408177000580206058a8083c7000782c0d070a808177000341c0605d14540a700134061606a0c1c0670000c1a0e03014080a70000c2c0e0089016047005102c0d07018160470000d120d0702c141770000c2c6f1981816047000fc060d0702c081770000c3c16068081c047000341c0b138a80817700294061e068380c047
  | 7, 2, 14 => 0xc2d4706838160470000d2a0d0702c080a700134061e0b034020670021c061e0b0341c0470000c2c0e0302ca21970000e3a23068380c047002589a030b034020670021d2c030b0341c0470000c2c0d00840160470000e8c16068380c0470000c880d07018160a70000c2c4c070181604700134060d00818162770021c060d0702c4e047001d806163783816047000581a0e031ac54047
  | 7, 2, 15 => 0xc1a741d818163a7000fc1a0e0302c540470000c1a0190018160470000c2c110702c9c047000341c06078a8080a70000c2c2207018160470000c2c12128040c04700258060d07018080a7001342c0d1f0380c0b700058240e0302c08557003089a030b0341c067000581a0105938540470000c3c1606d200c0470000c2c7a0702c9c3c70026c060d07018160470000c2c0e7c82ca2047
  | 7, 3, 0 => 0xc2c0e05944087d700134061606a681c0b70005802060594454047000581a0e03534540470000c1a0e1d82c9c0470000c1a640702c9c0470000c2c010302e98047000581a0e1e82c540470000c1a0e0352c080a70000c1aa60302c4e0470000c2c0d0092416047001340616720341c0b70000d420e0302d1c047000581a0e0302e8b4a7002241a0e0302c540a70000c1a0e0302e92047
  | 7, 3, 1 => 0xe9e16068380c0470000c1a06058dc085070000c3c160683a9c0470000c1a020082c080a70013452030f0341c0670000c1a0e21018160a70000c1c3b0302ca20470000cc80e0302ca204700294060d0702c081770000cb8a149818160470000c2c0e1202ca20470000c1a0e0588414177001340616068380c0f70000c2c9e0302c083c70000c3c1606a980c0470000c2c0b270dca2047
  | 7, 3, 2 => 0xc2d54070181604700294060d07018165070000c3d53068380c0470000c2c0d4f02c9c0470000c2ca91a018160470000c2c0d07548160470000c3c16068380c487002dc2c1200818160470000c2c0e0302ea35070000c1c0b271444e047000a4061e068680c047001340616768341c0670000c2c0d128389c047001340616480341c06700134060d0702c9c0a70021c9a030b03816517
  | 7, 3, 3 => 0xc2c0e031c8a20470000c2c9e0302ca2047003ec0616ab8380c0b70013406160680416177000581a0e0f924160470000c1a0e0589eac0470000c2c2507018a20470000c1a0e0302e780a70000c460d008181604700134060e0302ca20a70000d2a160682c6e0470000c2c124101816047005542c0d07018160470000c2c0d071c89c0470000c3c1607138a20470000c2c0d00818081c7
  | 7, 3, 4 => 0x581a3e070f416047000581a0e030a8095b70000d2a0d0702c4e0470000c2c9700818160470000c2c0e05946b40470000d7a0e0302c080a70000cf80e0302c09597001fc2c0d1982c9c047000581a020702c54047003087e03068380c047002941a0e0302c540470000c2c0d075600c0470000c3c0d07018085070000c1a0e2c02c080a7002580616068186e047000341c06058a8420a7
  | 7, 3, 5 => 0xc1a0e0302c145070000c2c0d0701ac00470000d8c16068380c0470057c2c1207018160470000d120d070181e0a7000a4060d07018081c70000c2c010302ebc0470000c2c4b068380c04700258060d070184e047001fc2c330302ca2047000581b5d19818160470000c2c0d5302c081770000d2a1e0b0341c0470000c2d5c07018160470000c2c0d0d018161970000cb8a10702c9c047
  | 7, 3, 6 => 0xd41a0e0302c0968700134061606838480b70013406160682c9c3770005ace0d0701816047001340616088380c0b70000c2c0d0701acc04700134061606838167d7000581b6507018160470000c2c0d0701a04047000581a1f0081816047001342c0d00818162a70000c2d6406838160470021c2c0d0702c540470000c2c0d0701ac6047000581a0e03588540470000c2c0d0701ac2047
  | 7, 3, 7 => 0x13406160302c6e5170000c1a020082c4e04700034240e0302c420a70000c460d17018160470000c2c0d4b82c9c0470000cb8160089016047003ac061e068380c0470000c2c0d0702c0815700134060d070ec0c0b70000d981606838160470000c2c0d0702c6417700134060d320380c0b70000c2c110d018160470000c2c0eb4818160470000c3c1606838a6047001340616378380c0b7
  | 7, 3, 8 => 0xeda0d07018160470000c2cbd0302c6e0470000c2c0d07018176c700134061e0b0341c4e70000c1a0605980080a70000c1a0e058102e5070000c2c0db5818160470000c1c340302c080a7000341c06390a8080a70000c2d6a0701816047002589a030b0341c4e70000c2c0d2c02c6e047000581aa60302c540470000c3c16068080204700134060d0702c9c2770000c2c0d0110816047
  | 7, 3, 9 => 0xc2d1f0302ca20470000c2c0d0701a820470000c2c0d07018177070000c2c0d075bc1604700134061606a780c0b70000cb816128040c0470000c400d0701816197002589a030b0380c5170000c1a065782c6e0470000c2c0d3a124163a70000cc216068040c0470000c2c0e0802ca20470000cb8160081816047005b82c0d070181604700134060e0302ca2277001340616068941c067
  | 7, 3, 10 => 0xeef7606838160470000c3c1606838b00470000c2c0d0701817757000581c0b27144540470000d7a0e0302c4e047002940689068380c0b700294060d070181e0470000c2d74068380c0470000c2c0d00dcc160470000c2c0d075c8160470000c1a0e2c02c4e0470000ee20d07018160470000c1a8307018080a70000c1a0e0303c420a7001340616068380c72700134061e0b0380c517
  | 7, 3, 11 => 0xc3c0d070195e0470000c2c2500818083c70000c2d230302ca20470000c2c7a070f4163c700134fe16068cc0c0b70000c3c0d00818080a70000c2d1e07018163c70000c2d79068380c0470000c2c0e2482ca20470000c3c165e8380c0470000c1a0e0302e8a0a70000c2c2200818160470000c4622070181604700258061606838081770000c1b780302c4e0470000c1a0e03360080a7
  | 7, 3, 12 => 0xc2c0d0702efc0470000c1a64070f4160470005afa1207018160470000c2d7c0701816047002dc2c120702c9c0470000c2c0e0302ef6047000a40661068380c04700134065c508380c0b7000347c0e0302c080a70000c2c0d0302ef43a7000a4400d0302c6e0470000c2c0d008b4160470000daa0d5a82c9c0470000c2c0d63818160470000c460d070b416047000341c06058a808507
  | 7, 3, 13 => 0xc2c0d128049c047000d4400d0701816047000fc060d07018160470000c2c0d0701b000470000c460d0702c9c0470000c2d7f00818160470000c1a9a0702c080a7000a52a2006838160470000c2c340302c6e047000581a06390dc54047002542c0d0702c540470000c1a4200818160a70000c2c0d07138081c70000daab50302ca2047000fd0e4d018341c0b70000c1016068040c047
  | 7, 3, 14 => 0xc1a06059804e0470000c2c010302c095070000c1c340302c4e047000341c063909c5404700294060d07018162170000c1a0e0302f080470013406160702ca217700134061606a5c0c0b70000c2c010302ca20470000c460e0302ca2047000a43c20068380c0470000c2c0e03144081c7002582c0d07018540470000c361600818160470000c2d830701816047000581b820302f02047
  | 7, 3, 15 => 0xc2c2217018160470000c1a0e0302f140a70000c3c1606818c00470000c2c0d0701b1204700134061606838200b70000c2d8807018160470000c3c16070d00c0470061c1016068380c0470000c3c0d0701808197002502c1207018160470000c2c0d4f0f4160470000c2c0e9c8181604700058240e0302f0c0470000c3c1606e140c0470000d200d07018080a70000c2c2500818a2047
  | 7, 4, 0 => 0x581a0e0f82c9c047001342c0d0702c9c2a70000c2c0d170b4160470000c1a0105810141770000c2cdd0302c6e0470000c2c0d0702f1c0470000c2c0d0d04016047000581a020082c540470000c1a83070184e047000581a740f818163a70000c2cbd0702c081770000c2d8d0701816047000a40608068380c047000a41a0e0302f18047000341c06058a9440470000c1a0e0302f16047
  | 7, 4, 1 => 0x581c1f0302ca2047000d41a0e0302c420a70000c1a0e0302f24047001342c0e0302ca22a70000c3c0d008184e047003ec061600818160470000c2c0d07018179170000c1a0e0302dbc0470000c1a0e0302c320a70000c2c0d0702c3213700134061606838920b70000c2c0d05938fc0470000c1a0e0302f200470000c2c0e0302f1e0470000c2c023783816047000581a3e0302c6e047
  | 7, 4, 2 => 0xc1ab60302c09987000fc9a030681816377000581a0e2c02c540470000c2c820302ca20470000c2c0e0302f2e04700294060d0701816047000347c0e0302c4e0470000e0016068380c0470000c2c06059f8a20470000c2c0d07018099670000c2c0d0303c6e0470000c2c11ca818160470000c2d9407018160473b00c2c0d07018081c80064c2c0e0302e980470000c2c0d1702c9c047
  | 7, 4, 3 => 0xc1a0e05810147d70000c2c0d07018940470000c3c160683838177006640616068380c0b7000340206058a8080a70000c2c0d0082c08157000a4400d0702c08177000597a0e0302c540470000cf40e0302c143c70013406d506ad40c0b7000782c0d1f0380c0470000c2c0d074b4160470000c2d2b07018160470000c2c0d07018095b7000a4061e068186e0470000c2c2e0302ca2047
  | 7, 4, 4 => 0xcde0e0302c080a70000e080d07018160470000c1a0e1202c080a7000581a0ece818162170000cc216068389c0470000c2d9c07018160470000c1a0e0303c4e0470000c2c0d4982c9c047000581a0e0302f36047001356e16090380c0b7000341c065782c540470000c2c90068186e0470000c2d9a07018160470000c1a0b270dc080a70000c1a9a0702c4e0470000c220e0302c080a7
  | 7, 4, 5 => 0x59740e0302f3e047000fd2c4d018341c0670000c0c0b1b944080a7000d4061e068380c0470021c06160683816047001340623068380c0b70000c2c0d0701ac40470000d6216068380c0470000c2c0d05980081770000c2c36378380c0470000c2c0e1a02c08177000581a0e390a8081770000c3c0dcf0380c047001340616068380c1c70000c3c1606a681c0470000c2c22070b416047
  | 7, 4, 6 => 0xc3c0d07138080a70000c2c0d41838081770000c2c220702c9c0470000c2c0d0701b420470000c2c0d011d016047003242c0d0701854047018782c12070040c0480000d200d070184e0470000c2c120082c9c0470000c2c0d0701b4004700134061606894020670021c9a0306838160a7000fc9a030f0341c0670000cc21607018a20470000c2c930302ca20470000c2c0d0707416047
  | 7, 4, 7 => 0x581a1f0302c083a70000c1a9e0302c080a70000c2c0e0302f4a0470000c1a010589c08177018782c1207018083c80000c1a0e0302f485070000c1a2507018080a700134061606e8c0c0b70000c2c0d1b0380c0470000c2c0d0302c6e1970068a6c16068380c0b7000801a0e0302cdc047
  | 8, 0, 0 => 0xc2c0d010380c0b024000060d3a038760605812000030b03402060581015000018581a0e0302e980480000c2c0d070cc16040bc0000616068f81c060581200003bb8581a010302c09000018581a4200818160480000006160702c9c5102380006610b0801a0e03012000b70b0341c06058a809000018581a0e0302f4e0480000c2c0d076980c0b024000060d070181604050ea000030b0341c0605d1409000018581c06058dca2048
  | 8, 0, 1 => 0x12c030b0341c060238000616100341c0b2701200003d48581a0e0302c090004380c2c0d0701816048002dc2c0d090380c0b0240000616068380c0bc50120000001a542c0d0702c08e000b2e01a0e0302c540480000daa160683816040bc0030e030f0581a0e03012000030b6a01a0e0302c090001f934060d070181604800000060d070181604283800060d07018162775012000030b0341c065782c090000b0341c060594454048
  | 8, 0, 2 => 0xc1ab4070181627024000061e040581a0e03012000030b0352e0e0302c09000018581a0e0302f48048001d80616070181651024000061e0b0341ccf0301200003068380c0b1381075000018581a0e0302c081980000c2c200701816510240009a030b0341c06058de000030b0341c060581355000018581a0e0302e64048000581a0e19818162a0240005203068380c0b0202a0004d3980c2c0d070181700014858400d0701816048
  | 8, 0, 3 => 0xc2c0d00818162a0240022e030b0341c0605812000c0018581a0e0302c0900000134061607018165170000c2c0d076b00c0b0240000616068040c0b13812000030b036ae0e0302c09000018581a0e0302f560480000c1aa907018160405400006163d0380c0b020f2000030b0341c0605d780900000134061606838164e7001fc0616068040c0b02400000030b034040105811c00d50b0341c06058a809000018782c0d07018083a8
  | 8, 0, 4 => 0xe120d07018162702400006163d0380c0b28812000030b0341dae0302c09000018581b9e070181604800134060d0701816040540000003068380caf05811c00000183402060581014e0001eb42c0d07018160480013407360b0341c0605c000ec03bb8581a0e0581200000018597a0e0302c08e0001858f40d0702c9c048000a406160681816370240010e4d018581a0e05812000032e0581a0e1202c09000018581a0e0302ea2048
  | 8, 0, 5 => 0x134ec030b0341c0605c000061606838164e0202a000030b0355206058dc090000185824a10701816048006880616068380c0b0240000616069d01c490581200029018782c0d07018090002680c2c20068380c0b80000c2db0068380c0b0240000616068380c0b02566000030b0341c0b020e82f0001f9340616068380c0b80000c2c0d0701817af0240006a030b0341c060581200029018341c060589c0900001a542c0d0701816048
  | 8, 0, 6 => 0x581a0e19818160410c0009a030b0341cbf0302e00000018581a060598008e0001a242c0d0081816048000000616070d00c0b023800fe030b034660605812000000b0341c06390a808e00018581a0200818160480000c1aa90701816270240009a030b4881a0e0302e000030b0380c0b2881015000018782c0d2f0380c0480000eee160701816510240000616068881c060581200000148801a0e0302c08e00018581a120081816048
  | 8, 0, 7 => 0xc2c0d508040c0b0240000003068040c0b13811c00030b2041a010302c09000018581a0e0302cfc0480000c3616068380c0b0240000616068380c0b026c600003680782c0d07018090000000c2c0d418380c047000581a0e0302c54840240000616069d0020605812000030b5fc1a0e0302c090002680c2c0d0302c6e0480000c2c0d0701817150240000616068380c0bbd01200016068380c0b1501075000018782c0d548380c048
  | 8, 0, 8 => 0x2c0d1f0380c0b0238000616068387606058120007f018581a0e0593809000018581a6407018160480000c2c0d07018170e0240009a030f0581a0e03012001b4018581a0e0302c09000018782c0d07018d6048002589a030b0341c060240000616d98341c0605812000030b6c81a0e0302c090000000c3c16068040c0470013406163d0341c0605c0000616068380c0b025420004d018341c060589c090001480c2c0d0702c08178
  | 8, 0, 9 => 0xc2c0d0702c9c2a0240000616068380c0b370120004d01ddc2c0d07018170000000c2c0d070181e0470000c2db6068380c0b02400000030b035340e05811c0016069d01c1f0302c090003f80c2c0e0302ca20480000c2c0dae8380c0b024000061606838164e1381200003068380c0b1b81015000018581a010302c082180000c2ca0068380c0b024000060d070181604055a200073018341c060581015000da80c2c0d0701816048
  | 8, 0, 10 => 0x60e0302ca20405380370030b0341c0605812000030b0376e0e0302c0900001858240e0302c083c80000c1a0e0302c4eb302400006165c035520e058120000001859200d0701808e000000c1a0e05938080a70000c2c0e0302ca22a024000061609038020605812000001480c3c0d0701808e00148581a0e0302c54048000007e4d018341c0605b800061607018165113812000fb018581a0e0302c090002680c2c0d07018160a8
  | 8, 0, 11 => 0xcb816068040c0b0240000616068481c0b2701200000018581a0e0302c32e00019702ca10701816048001cc06160681816370240000616076ec0c0b288120001606aa41c06058a80900001858f40d070f4160480000c2c0d4b81816510240016e030b0481c06058120004d018581a0e058102f000018341dba0302c4e0480000c2c0d8f0380c0b02400007ad0b03402060581200000018581a01058102ee00dc80c2c0d0701816048
  | 8, 0, 12 => 0x616088380c0b02380000030b0341c0b021f5c00000b0340206058a808e00269fc0616068380c0b8001cc061e0b0341c060240000620068380c0b0202a00003068380c0b1b89c09000018581bbd07018160480000006163d0380c0b1e380006890b0341c0b27012000030b03403bc0302c0900001858240e0302ca2048001cc060d0701816270240000616bb0341c0605812000030b0341c0605810ab000018581ac40701816048
  | 8, 0, 13 => 0xc2cb8090380c0b0240000003069901c0605811c00030b034e80e05938090002680c2c0d07018162780000d1216070181651024000f2030b0341c0605812000030b0341c0605efc090000000c2c6f0701816047001d8060d0701816040540009a16068380c0b15012000030f0581a0e030dc09000018581a0e0302f7c0480000c2c0d0701816ea0240000616070181651a6012000030b034020605810790000000c2c0d059386e047
  | 8, 0, 14 => 0xd9a16068380c0b02400000030f0581a0e27011c00030b1d01c060594409000018581aa10702c9c04800000060d0702c9c270238000616408341c0b27012000030b0341c1f0302c090005b80c2c0d0081816048001340616068380c0b15400000872680c2c0d0702dc01c0018581a0e0302c090005500c2c0d07018160480000006160302c6e51023800061606a681c060581200000018341c3b0302c08e0001858f80d0701816048
  | 8, 0, 15 => 0xc2c0d0702c9c0410c000061606818163702706000030b0341c06059dc090000000c2c0d07018e404700000061e0b0380c510238000616068040c0b2881200000018581a9e0302c08e00018581a0e0302d1c048000581a0e0302c5404a540000616508380c0b28812000030b0341c064582c090000000c1c06059444e0470000c2c8107018165102400006780b0341c060581200000018581a250701808e0000134060d07018160a7
  | 8, 1, 0 => 0xc2cb8068040c0b024000061607018165102086000033d0341c060581015000018592e0e0302ca20480000c2c0d0701817c402400052030b0341c0605866000030b0341c0605a1009000018581bc30701816048001cc06160683816040bc00006d50b0356a0605812000032e0581a930302c09000018581ab407018160480000c2c200681816370240014a03068380c0b0202a00003e10581a0e0302c09000018341c060589d24048
  | 8, 1, 1 => 0x13406890b0341c0605c0000616068181637e281200076018341c060589c09000018782c20068380c0480000c2c0d072d4164e0240000616118341c060581200003100341c060589c090000000cb8a107018160470000c2c9d068380c0b024000065c0b038020605812000034a858400d0702c090002680c2c0d090380c0b80000c2c0d0702c6e040bc000ec030b0340c0b1b8120015f018581a0e0302c09000001fc2c0d1981816047
  | 8, 1, 2 => 0x61606a5c0c0b0238000616068380dc705812000030b0341c0605e30090002680c2c0d3a0380c0b80000daa16068040c0b024000e616068380c0b15012000030b0380c0ba894409000018581c010302c083c80000c2c0d07018160453c0000616072d40c0b2881200076018782c0d070180900001ddc1a0e0302c080a8000009a030b0340c0b1bb8000616069d00c0b020ea0002901858220e0302c0900001f183c16068380c048
  | 8, 1, 3 => 0xc2c0de48380c0b024000065c0b0380c0b28812000030b0341cf40302c0900000134061e0b0341c0670000c2c7a06818163702400000962680c2c0d07019c00030b2e01a820302c090000185b900d070181604800134061606a841c0605c0000616848341c0605812000002680c1a0e0302c4ee002680c2c81068380c0b80021c9a030b0341c0605c000065c0b0341c0b2701200016068380c0b1b8a8090000000c2c0e0594408177
  | 8, 1, 4 => 0xc3c163d0341c060240000616070181651020f2000030b0801a0e058102f000000581c0605944540470000cf40d0701816270240009a030b0341c0605886000030b03b78060594409000018581c010302ca20480000c2c0d0702c9c041e4000001606838164e15011c00033a8581a0e0302c090030b034240e0302c080a90000c2ca9378380c0b024000060d5b0380c0b0202a000165d0341c06058a809000018581a0e0082c9c048
  | 8, 1, 5 => 0xf9816068380c0b0240000777068380c0b138120004d018581a0e5a81817000002dc2c1207018160470000c2dcb068380c0b0240016e030b0380c0b28812000c02680c2c0d07018170003f80c1a0e0302c080a80000006d506ad40c0b023800060d070181604056620004d018581b570701817000018581a06058dc080a80000c2d7d068380c0b02400007ca0b0341c0605812000b7018581a0e059380900001ddc2c0d0302c6e048
  | 8, 1, 6 => 0xc2c0e0302ca204a8400006d10b0341c060581200094018581a0e0302c09000018581aa93a018160480000c2c0d070181786024000060d07018162a0202a00000018581a250081808e000b0801a0e0302c540480000c3c16068380c04054000004d018581a0e0585dc0003bb8782c0d07018090000000c460d07018160470000c2c0d488380c0b02400000030b0341c0602071c00030b0341c0b2714409000018341c060589c080a8
  | 8, 1, 7 => 0x9a16068380c0b1538000616e78341c0605812000030b0341c060581295000398581a0e0302c082180013406160683b780605c0009a030b0341c010302e001a22680c2c0d070181700001858f40d0702c08178007380616068380c0b024000061606838660b27012000030b2e01c060594409000c980c2c0d0701816048000a4061606838200b0240009a032e0581a0e0302e000030b0341dcd0302c090003b0581a0e0302c54048
  | 8, 1, 8 => 0x616068b80c0b02380006160683ba2060581200016068380c0b15604090003980c2c0d07018162180000c2c0d0302c6e27024000060d090380c0b0202a000036a8581a0e05938090000000c2c0d41018160470000c1a0e0302c4e0428400000030b0340c0b3f011c004d018581a0e0302c79000018581c330302ca2048007400616068380c0b0240000016068383e0605811c00030b035b60e0302c090003f80c2c0d0302c6e048
  | 8, 1, 9 => 0xc1a0e0302c4e2a024000061e0b0341c061381200000019842c0d0701808e000000c2c0d498181604700000060d0302c6e0405380006160683b74060581200003740581a0e0302c0900001a241a0e0302c080a8001fc061e0b0341c060240002c7a068380c0b15012000036a8581c060594409000018581a0e05810141780000c2c0d0302c6e2a0240009ab7018581a0e0302e0007f018341c060589c09000018581a0e0302c08e18
  | 8, 1, 10 => 0x61e068380c040538000616068380c0b6581200016068380c0b15010150000000c2c2207018160470000c2c0d5e8380c0b024002ee16068380c0b150120000306a841c060581015000018581a0e0302c09688000000616090040c0b0238000681068380c0b0202a000eb018341c060589c09000018782c0d0701854048000581b8207018162a024000060d3a0380c0b0202a0004d018581a0e0302ca30001480c2c0d0081816048
  | 8, 1, 11 => 0xc1a12070181627024000061606bfc1c0605812000163d0347c0e0302c0900001bf82c0d07018160480000d121606818163702400006165d0341c060581200003068380c0b02084150007d9340616068380c0b80000006080b0341c060238000616930341c060581200000018581a740302c74e002680c2c0d070cc0c0b80000c2c0d548040c0b024000061606bcc1c0605812000030b0342406058dc090002680c2cb8068380c0b8
  | 8, 1, 12 => 0x60d0302c6e270238000616408340c0b1b812000030b0341c0b150102f000018581a0e05938083a80000cf0160701816510240000689068380c0b1381200003e98581a0e0302c09000018581a740302c6e0480013406d50b0341c0605c00006160683816270205e000000185902010302c08e000185ba40d07018160480000c3c16068481c06024001ca16068380c0b150120007f018597a0e0302c090003f80c2c0d0702c08178
  | 8, 1, 13 => 0xc3c16069d01c06024000fe16068380c0b1501200000018341c0b020282ee00018581c0605944083a80000c1a7407018162702400000030f0581a061b811c00039b0581a0e0302c09000018581c0605944ee0480000c2c0d0701816a30240000616068380c0b4901200094018581a010302c09000018791216068380c0480000c2c0d5081816370240009a030b034020605812000030b0341c340302c09000018341cb50302c080a8
  | 8, 1, 14 => 0x581a0e0302c559f024000060d07018160405566000030f0581aa10701809000019701a0e0302c080a800000061e068380c27023800061e0b2041a0e0301200003448581a0e0302c15000018581a06058dc08218000d4060d0701816040540007e030b0341c060581200016068380c0b138a809000018581a0e0303c080a80000c2c0d070181604e0c000060d076b80c0b0202a0000306a841c060589c0900001a041a0e0302c4e048
  | 8, 1, 15 => 0xd121606838b00b024000061e0b0341c0602086000030b4881a0e0302c09000018341c0605810143c80000c2c0d076740c0b0240000616068380c0b020ca000030b03552330302c09000000341c06058a8080a70000c1a0e0302c4e0410c0000616068181637d581200003860581a0e0302c09000018341c0605e904e0480000c2c0d0903816040bc000060d076f00c0b0202a000030683802060581015000ea00c2c0d0701816048
  | 8, 2, 0 => 0xc2c0d3a03816040bc000067a069901c060581200000018581a1a0302c08e001480c2c0e0302ca204800000065c0b0040c0b0238002c0d076980c0b15012000b7018341c060581015000018581a0e0302df00480000006160682c6e040bb800ec030b035520e0581200016068380c0ba28a8090000000c2c970302ca20470000d12160683816040bc00052030b0341c0b27012000030b0341c0605f14090000185baa0d0701816048
  | 8, 2, 1 => 0x1cc0616068040c0b024000e603118341c0605812000030b0341c0605810bf000018581aa10702c0817800000060d0702c4e040bb8000616408341c0b0205e000032e0581a06058dc09000018782c0d072d40c048001340616068380c0b1d40014a030b0341c060581200016068481c06058a8090005b80c2c0d53018160480000c2c0d0701816210540000616eb0341c060581200003220581a0e0302c09000018341cb50302c4e048
  | 8, 2, 2 => 0xcb81e0b0341c06024000061606e081c0605812000030b0340c0b1b8107900001859520e0302ca2048000002c0d0302c6e2a02380006163d0353c0605812000032e0341c060589c09000018581c060594538048000000616068380c6b023800061606ef00c0b1b812000890b0341c06058a809000eb80c2c0d07018160480000006160081816041e380000730b0341c0605885c0000018782c0d070102ee00018341c0605944080a8
  | 8, 2, 3 => 0xc3c160683802060240016e030b0340c0b1b812000030b7601a0e0302c09000000fc060d0701816047000001a0e0302c4e2a0238002c81068380c0b1501200000018341c060781014e000000c2c0d0082c9c0470000c2c0d071080c0b024000060d076f00c0b13812000030683802060589c0900001a3c3c16068380c0480000c2c0d0702c08210bc0002c0d3a0380c0b1501200003998782c0d070180900001ae01a0e0302c080a8
  | 8, 2, 4 => 0xc2c0d0701816049e40009a030b0380c0b28812000030b034de0e0302c09000018782c0d07018083c80000006160081816510238000616068441c0605812000000f0581a0e030a808e0001858f40d07018163c800134061606838164e024000060d070181627020f2000030b0341c06058124900001858e80e1a018160480000c3c160683b78060240000003448341c0605829c000306838660605810150000b035420e0302c54048
  | 8, 2, 5 => 0xc2d53068380c0b02400326030b0380c0b2881200029018581a1a0302c09000018581ab60701816048002dc061e0b0341c0602400006e50b0341c060581200016068380c0b150104300001f682c0d07018160480000c2c0d0302c6e5102400006d5068380c0b0202a000030b0341c0605813b3000268a40616068380c0b8001cc0616068b80c0b0240016e03068380c0b13812000030b0340c0b1b9f809000018581a0e5a82c08178
  | 8, 2, 6 => 0x1cc0616110380c0b02400006b8068380c0b13812000030b0341c01058102f0000000c2c0d0103816047000014a03068380c0b023800ec030b03402060581200016068396a06058a8090002680c2c0d548380c0b800000060d0701816210538000616ed8341c0605812000030b0341c0605810a1000018782c0d07018a20480000c2c20068040c0b024000065c0b0341c0b0205e000030b2e01a06058dc09000018341c06059444e048
  | 8, 2, 7 => 0x1702c0d07018162a024000067c068380c0b0202a000030b0341c0605e7c09000019701aa107018160480000daa1606818163702400007de0b0341c0605812000030683866060589c09000018782c0d07018081c8001cc0616068385a0b024003ba030b0341c060581200016068481c060581043000018782cb8068380c0480000c2c0d0702c083c0bc003b8030b0341c0605812000030683b78065782c09000000581a0e058a808177
  | 8, 2, 8 => 0x7800616068380c0b024000061606838164e1b812000030b0341c06390a8090000b0341dbc0302c540480000daa0d07018162702400007df0b0341c060581200016068380206058a8090007580c2c0d07018160480000c2c9006a841c06024000e6030b0341c0b27012000030b036800e0302c090005b80c2c0d0702c08178000a40620068380c0b024000061e0b0341c3303012000002680c2c0d0081816e000021c06160683816047
  | 8, 2, 9 => 0x6163d034020605812000030b0341dbb0302c090000000c2c0d53018160470000c2c0d0702ca2040bc0002c0d07018162a020f200073018581c06059440900001b543c16068380c048
  | 9, 0, 0 => 0x18581a0e0302c083c8000581a0e0302c54047018581a0ede01816048018581a0e0081816048019702c0d07018160480000c2c0d0702c08177018581a0e5a81816048018581a0e0302c082180000c3c16068380c047018581aa107018160480000c1a0e0302c4e04701859020d0701816048018581a7407018160480000c2c0d0302c6e04701a242c0d0701816048018581a120701816048
  | 9, 0, 1 => 0x3b00c2c0d070181604801858400d07018160480000c2c0e0302ca20470000c2c0d0702c9c047018581a0e0302c6e0483980c2c0d07018160482680c2c0d07018160480000c2c0d0081816047018581aa907018160481480c2c0d0701816048018581a0e0302c083a801b542c0d0701816048018581a0e198181604801859700d0701816048018581a0e0302ca20485b80c2c0d0701816048
  | 9, 0, 2 => 0xc1a0e0302c080a7018581a0e0302c54048018581a0e0302c4e0483f80c2c0d0701816048018581a0e0302c080a801ddc2c0d070181604801858f40d0701816048001340616068380c0b7
  | 10, 0, 0 => 0xc2c0d0701816047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 40
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 85
  | 9 => 76
  | 10 => 67
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 128 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf001fffe00000ff000fe000000071c0000f0f777878678e2f0ff000000000000033332b36d80001ffffffffffffe0000000000000fffe000000000ffffffffe0000071c0000fff777878678e2ffffc00000007f8000000000007f81e0003fffc000000000000000000
  | 0, 1 => 0x1ffff999ddccccacdb7995507e003f0ff078007f800fcff33fc007e007ffc03fc003f807fe1ffffc00000000000000000000000001c719999ddccccacdb799550000ffff00000000000000000000007fff800003ffffff6dfffe00000000000001fffff9b6c0000
  | 0, 2 => 0xe380001e1eee00000000000000000ffff000007ffff8000fffc038e00007ffbb800000000000000003fffc0000000000000000000e38000000000000000000000078000000000007f8007f0000003c007e00000003fc003f807fe001c70000000001e1e19e38bc3f0
  | 0, 3 => 0xfffe00000000000ff001f800000000ffffccceefffffe6dbfffe838e00007ffbb8000000007f81e0003ffff333ba0000000000000f001fffe00000ffffffe01fff807e003f000000007f800fcff303fffffff80000000000000000000000000000001f9995fb6c0000
  | 0, 4 => 0xfffe0001fffff00000fffe000780000000fff00787867800ffffc00071c67fe7773332b36dffd5e00000003c3c01e1e19e003c3fc0001fffe00000fffff000000007800fc00fff807f8007f0000003fff800000000000000000000000000000000001ffffe00000000
  | 0, 5 => 0xf000000000000fffffffb6000007e003f0ff078007f800fc0000038e0000787bbbc3c33c71000000000000000001e1e19e003c3f000000001e1eeef0000f001e1fe0000fffffffff800000000ffffffffffff800003fffffffffffe01c700003c3dddffffffbefc3fc
  | 0, 6 => 0xf03ff81e01f0fff00ffe0601980000e38cfffeefe6657edbffebffffffff800003ffffffff80001e003f003ffe00000000003fc0f0fc000000000000ff001f800007fff03f0ff0780000000000000000000007ff800000000007f81fe0000ffc001fffe001fc0000f0
  | 0, 7 => 0x1fffe00000fffffffffffffffff0000000007f8007f000000038e0000787bbbc0003c0078619e003f003ffe0000000000000000001fffe0000000ff00001fe6007e003f0ff078000000000000000007fff80000000003fff8001e00000003c3c01e1e180003c3f0
  | 0, 8 => 0x1fffffffffffffffffe0000001f000fff007800078003ff0fc0000000787803c0003c0078619fffffffc00001ffffe0003fff0f001f80199900ff000fe01ff857ffffffffffff800000000ff03c3ff81ff8003fffc003f807fe1e1f83f03c03e1e01fe003f00330
  | 0, 9 => 0xfffffffe0000000000fffffff878e3ffff0f08887879871d0f00c0000000000003fffffffffffffe003f00000001fe001fc0000000001ff19f9fddffccafdb7ffd77ffffffffffff800001924ffffc38e0000787bb803c0007078199e003fffffffba0000000000000
  | 0, 10 => 0x1f80199900fffffcdb7ff8507e003f000000007f800fc00003ffffe007ffc000000000000001fffc0000ccc45fffffffffffff0e380001e1eeef0f0cc185e1fc0000ffff000007fffffffffffc03ff81ff8003fc03ffc07f801e1fffc0003ffffe0000000000000
  | 0, 11 => 0xff807e1ffefe00000000000000000fc00ccc807f8006600ffc2bc71ffff800447ffffffff807e1e003ffffffe01ffffffc03ffff0e380001ffeee00f0001c1fe67f81f03f000f87807f87f03ff30000000007fffffffffc0000001e1c700003c3ddde1e180003c3f0
  | 0, 12 => 0x1ffffffffffffffffff87e003f0ff0787f807ff0300cc3c0001fffffc0003ffff80001fe0003fffc00001fe0000003ff000ff80001ffeee00ff001f9fe07f800fc00fff80007ff80ff003c000071c6666777fffff36de6555fffffffc03fffffffffffc03f0
  | 0, 13 => 0x1ffe00f0000f001ff8780000000fffff8000000000003c3fffe007ffc0003ffc07fffe1e1ffff000001fffe00003ffff00fffe0000666220000032480002ffff000000000000000000ffffc0007fff800003fffff36d800001c000003c3dc1e1e19e383c3fc
  | 0, 14 => 0x7fe0000000fff000000787fff0000f0f777fffffffff0ff038e0000000003fffffc7100001ffffffffffffe01fe003f3fccffffffffffffffffffffffe00000000fffffffffe666566dbffffc0000000787b33c3c33c61787f9fffc0003fffffffffe0003fff0
  | 0, 15 => 0xfffe07e1fe0f0ffffffffffe67f800fc0000f807f8007f0000c03c71ffff8784440000000000001e003ffffffe01fe001fc03ff0f00000001818ccfffffcdb7e1fc7ffffffffffffff8007f00ffc3c3ff81ff8003ffffffffffffffe1ffffffc001ffffffe03fffff0
  | 1, 0 => 0xe380001e1eeeffffffffffffff8e3ffff0000007879871d0f0000007fc7e67f7f3332b36de67740003fffc00000000000003fff00001c7f9999ddccffacdb7ff7507000000ff0700078000e0ff33fff07ff87fffc3fffc3ffe7ff9e1f800fc3fc1e001fe003f3fccf
  | 1, 1 => 0xf001fffffffddfffffffb7ffff87ff00000007f8000000ff0000038e0000787bbbc3c33c717fffe00000fc3fc000000000003fc0ff001f801fff00f0000f001e186071c0000f0f777fffffffff0ff3fffffffffffffffffc0007ffe00003fe33fffbb999959b6fffaf
  | 1, 2 => 0xffe07fffe0ff00fff01fffe7f8000e38cccceefffffffffffffc38e0000787bbbfffffc71787f9fffc0003fc001ffffffffffc0f000007e1fe00000ff00001fe67f8000000fff80000007f000003c3fe0000000003c3ff3c7f000000003fe33333bbff9959b6fffaa
  | 1, 3 => 0xf03ff81e01f0fff00ffe06000007e003f0ff078000000000ff03fff00000000003fffc3ffe000001f800fc0001e001fe003f000c00001fffe00000ffffffffffff807fc0000f0f77787fe78fef0ff038e7ffffe7ffc0000000000001ffffffffffffe000000000000f
  | 1, 4 => 0xf001fffffff00000000000000007e00000ff000007f800fcff03ffff80007fffffffffffffffffffffffffffc1e00000000000000fffe07fffffff00ffffffe007f8000ffff00000000000000fffc00007e00000003fc0000007fe01fffffffffffffffffe00000000
  | 1, 5 => 0x1fffe00000f0f0c0001e1f87fff0000000007ffffff00000000007fc66667773332b36de65541ff00003c3ddc00000000000000001ffff999ddffccacdb7ffd50000ffffffffffffffffffffffc3fe01f87ffbfbc3ff3c7f7fffe0003ffff333bb99ff59b6ffeea
  | 1, 6 => 0xfffff801fff00fffffffffff8787e0ffffff078007f800fcff33c00001f800000003fc00007f981fffc0fc3ffffe01fe1fffffccf0fc00001fe0f00000001f800078000e38ccccee800000000000000007fffffe777fffff36dffffe0003ffff333bbf9f9d9b6ff3fa
  | 1, 7 => 0xff001f9fe678000ff8cccceefffe766dbfffebc0000007f8003fc003f807f81e00038e33333bbfffffffff32aa0001ff1f999ddffccfcdb799dd7800fffffffffff8007f00fffffc71ffff8004443c3cc38e80001fc73f003fffddffe19ff8bffff
  | 1, 8 => 0xffe07fffe0ff00ff001f9fe6780000000000007ffffffff000000007fff800003fffc00007ff81ffffffffffffffe0000003ff000001fffe00000ff000000000000000ffffccceefffffffffffffc0007fffffffffffffffffffffe1f800fc3fc1e1fffffffffffff
  | 1, 9 => 0x7e1980d000ff001b1fe650000e3ffccceee67ffe6dbccbe83f07fff800003ffffc07e7ffe01c700003c3dddfffffe38bfffc000000000000000fff01fe007878e3ffff0f08880078001c0f00c0007ffffffffffffff36dffffe1ffc0fffffffe01ffe03fc00ff
  | 1, 10 => 0xe380001e1eeef0f0cffffe1ff871c0000f0f77787fe78feffffc3f07fffff83c3ffffc07e7fffe0003fe33ff3bbff9959b6fffaf0001c7f9999ddfcffecdb7fffd7fffffffcccee80000000000003c007ffffffc03ffffc0007ffe01f83ffffff3fbfffff9bffffff
  | 1, 11 => 0xffffffe01fff00fff01fe01f80000ffff00000007ff8000003c3c007e07fffc03fc03ff807fe7fe003f003ffffffe001fc03ff0ff0000001e1e00ff000fe01e186781ffc0f000007f807ff0300cc000071c6666777fffff36dfe7f5fffc0000ccc446666a6490cd55
  | 1, 12 => 0xff80001e1eeeffffff1fde1fe00000000ff000000000000000000007fffffffffffffc0007fffe1c700003c3dddffe19ff8bffff0ffe07fe000ffffffffffe01f80000e38cccceee67ffe6ffccbebff07ff87fffc000000000000001c70000000001e1e19e3880000
  | 1, 13 => 0x1fffe00000fffff0001fe607800fc00ff0007f8007f00ffc3c00071c6666777ff32bfedfff5e0003fffc00001e1ff80003fff0fffe0001fffffffffffffe0007ffff000000000000007fff000003f181ffff83c403fcc07eff99fff83fffffffe1ffffffff3ffff
  | 1, 14 => 0xf001fffe1e1000f0f30e001e0187fc03f00007f007fe00fe003c3c0000007ff803fc003f807fe1fffffffffffffe01fe00003fcc0ffc1ffe1ffff000ff001f9fe67ffff0000fffff87879ffff0f03ffff803999988800cd4c92000abe003f003ffe000000000000000
  | 1, 15 => 0xf001f801fff00ff0000001ff807800fc00fff807ffffff00ffc3c0007fffe7e7773332b36de7d560003fffc00001ffffe0003c3f0f001f801fff00fffffffffffff87fc0000fff7f7878678fef0ffc3ff8000787bbbc3fffc7ff87f81fffffffffffe01ffe03ffffff
  | 2, 0 => 0xe380001e1eee00000000000007fff0000000007ff867fe20000000001f87f83c0000000007f99e0003fffc00001ffffffc03ffff000007e1980d0fffffcdb7fe650000e38cccceee666566dbccaa80007fff80000003fc00000000000038e33333bbfffff9b6ffffa
  | 2, 1 => 0xffe0001e1efff0f0cf1ffe1fe0000000000000000000000ffffc38e0000787bb800000000787f9e000000000001ffffffc0000000001fffe00000fffff0001ff80071c0000f0f77787fff8fff0ff3ffffe007ffffffc003fffffe1e00000000000000000000000000
  | 2, 2 => 0xfffff80000000fffffffffff8007ff03ff0007f807ff80fffffffc0f8000007c3c00003f8180001e003f03c03e01fe01ffc000330f03ff81e01f0fff000fe0001807fff0000fffff800007f000003c0007fff800003ffffc07e7fffe00038e33333bb99995ffff32af
  | 2, 3 => 0xffe07e1fe0f000fff01fffe67fffffffffffffff8007f00000000007fffe66777fffff36de6555e38ffffc3c2221e0001c003c03f001f801fff00f0000f001ff8787e003ffff07f807f800fcff3ffc71ffff8784440000038e87807e38ffffc3c2221e1e600003c00
  | 2, 4 => 0xffe07e1fe0ff00ff001fffe67ffff0000000007ffff8000000000007ffffffffffc03ff81fffffe00000000000000000000000000fc007fffe0f000fff01f9fe7f80000000000007ffff8000fffc000071fe666777fffff36dffdd40003fffc00000000000003fc00
  | 2, 5 => 0x1f801ffe00ff000f001ff87f81ffc0000f807f807ff0300c0038e0000787bbbc3c33c71787f80003fff3333bbffff59b6fffeaf001f801fff00ff000fe01ff878000ffff000007ffffff03fffc00007fff800003ffffc07ffffe01f800fc3fc1e001ffe03fffcff
  | 2, 6 => 0x1fffe00000fffff0001ffff80000000000007ffffffff00003fff8000199888000000000000000000fc000001ffffe0003fff0ffffffffffffffffffcdb7fffd0000fc0f00f8780000000000cc00007fff800003ffffc38efffe600038e33333bb99ff59bfffeef
  | 2, 7 => 0xf001f801fff00ff000fe01e186781cfc0000f877f8067f0200cc00007ffffffffc000000007fe1ffffc0003c3ddc00000000000000001ffff999ddff000cc01ff857fff0000fffff800007ffffffffc0000007ffc0000003f807f81e1f800fc3ffffe01fe003f3fccf
  | 2, 8 => 0xe380001e1eeefffff000000000000ff8cccceefffffe6dbffeabffffffffffffc000000007fffffffc000000001ffffe03f000000ffe07e0000f000fff01fe00600000fffffffff800000000ff33c0007fffe667773332b36dffff40003f003c3c01fe001e003ff0c
  | 2, 9 => 0x1ffff999ddfffffcdb60000071c0000c0c667878678e2f0fe000071fe7fe7f73332b36dffdde1ffc00000000001ffe03fc00000001c7f9999ddccccacdb799550000fffffffff80000000000003fff80007ffffc0000007e0001e1f800fc3301a001fe003f3fcca
  | 2, 10 => 0xff000fe01ff87871c0000f0f770000078e200033fff8000000003ffffffff801e1e003f003ffe01fe0000003ff0f0001f80000000fff0c0001fff8071c0000f0f777ff87ffe3f0ff3ffffffffffffc03ffc07f801e01ffc0ffc001fe0000000000000
  | 2, 11 => 0xfffff801fff00ffffffffe0000001f000f00007800078003000c3fff81f87f83c003fc007e7f99fe003f003ffe01fe001fc03ffff0001fffffffff0000000000000071c0000f0f770078600e2003c00007e0000000000000000000000003ffff333ba01fe00363fcca
  | 2, 12 => 0xfffe000000000ffff0fff800000000e38cfffffe666566dbccabffff8000000003c3ff3c7f000001c700003c3dddffe19e38bc3fcfffe38e66662200000324866aa8000fffffffffe666566dbccaa80007fffe66777c3c33061787f000038e33333bb9f9f79f7f3eab
  | 2, 13 => 0xff80001e1eee00ff001f800007fff0000000007ffffffff00cc00007fff800003ffc300007ffe1fffff003fffdc00000000000000fc007e1fe0f000ff001f9fffff800fc00fff807f807ff03ffcffc0000007f8000000000007f81e00000000000000000000000000
  | 2, 14 => 0xe39ffffe1eeeffffff1c5fffe00000000000007ffff8000f0fc3ffffffffffc00000000000000000038e33333bbff9959b6f32aa0e380001e1eee000000001e006071c0000ffffff878678e2f0ffc0007e00000003ffffc0007ffe1fffc0fc3ffdfc0000000000000
  | 2, 15 => 0xffc007e1fe0f0ffff0fff9fe67f8e3ffff0f08887879871d00003ffffe007ffc03fc003f807fe1fe003f003ffe01fe001fc03ff000ffe07fe0000000fff01fe007800000000000007f807ff0300cc00000000000003ff32b36d800001f800003fc1e00000003f3fc0f
  | 3, 0 => 0xffffffff999ddffffffffffffd000003ff0007f800000000003c000001f87f834003fc006c7f99ffffc0003ffffe01ffffffc00fff001f801e1e00ff000fe01ff8607e0fffffffff807f800fcffffc00001f87f83c0000000007f99e00038e33333bb999959b6fffff
  | 3, 1 => 0xffe07fe000ff00fff01fe00007803ffff0f0888780187010f00fc0000007f8003fc003f8000001ffffffffffffe00001fffffffffffe0001fffffff00ffffe019f8000000000000000007fff0003c00071c6666777ff33ffede6775e000000000001fe001fc03fc00
  | 3, 2 => 0xfffffffe001ff0ffff0ffe00780000ff8ccccee800000000000000000000000000000000007f801e003f003ffe01fe001fc03fc0ffffe07fe000ffffffffffe00787fff0000fffff8000078e200033ffffffff87bb80000000000001fffc0003ffffe00001fffc0000
  | 3, 3 => 0x1f801fff00000000001ff87800003f000000787fe0000fffc3ffffffffffffc03fc007e00001e003f03fffe1ffe001fc03ff3f0001fffffffff00fff01fffffff803fc0ffff80ff801ff01ffc3c0000000000003fffffffffffe000000fc0000000000000000000
  | 3, 4 => 0xf1c600001e111000000e3a0001871cffffffffff878678e2ffffc3ff81ff8003fc03fc007e00181ffffffffffffe00001fffc000f00000001fe00000ff001f9fe67ffff0000000007ffffffffffffffff800000000000000c920000000038fff333ff999959b6f32fa
  | 3, 5 => 0x1fffe1e1110000000001e01871cfffff0f777878678e2f0ff00007fffff8003ffffc0007fffffffc0003c3ddde1e19e38bc3fcf03e000000000ff00ffe0600007f1cfc00ffff700000000000003f8e7fffffffbbfffffff17fffffff3ffc3ffffdffff9fffbffff
  | 3, 6 => 0xff0000000000007e0fff0ff0787fff800fcfff3fffffe007fffbbfffffffffffffffffffc3fffe1fffffffffffcfffc1ffe1ffff0ff000fe01ff878000fc00000007ffff8000ffc0038e7ffff87bb800000000000001c73f003c3dddffe19e38bfffc
  | 3, 7 => 0xf007f81e001010f0030e020000000000000000007879871d0f00c0007e007f8003fc0000007fe1ffffffffffffffe1e19e38bc3fc0ffe07ffe1efff0ffff1ffe1fe7fff0000ffffff87867ffff0ffffffffffffffffffffffffff99fffffffffffffffffffffffff0f
  | 3, 8 => 0xfffe000000000f0f0cf1c40000071cfffffcfffffffffefbffff80007e07800003fc03c00000660038c0ffc00022001e6007400000e3807e1e1eeef0ffcf1c5fffe07fcfffffff7f7fffff8fefffffc0ffe07807c3c0000000000001ffffffffc3dddffffffffffffc
  | 3, 9 => 0xffffffffffffffff0cffc5fffffffffffffff807ffffffffffffff8e7e007fffbbc3c33c71787f81f80000000001ffffe03f000000001ffe000000ffff00001ffe07ffffffffffffffffff8e2ffff3fffffffffffffc3ff3c7f7fffffc70000000001ffe19ff880000
  | 3, 10 => 0xfffe07e1ffefefffffffffffff800003f0000007ffff8000ff303ffffffffffffffffc3ffe7ff9ffffffffffffffffffffffffff0ffffffffffffffffff01f9ffffffe0fc00fff807fff87ffcffc3c3fe01f87ffbfbc3c33c71787f9fffc0fc000001ffffffffffcc0
  | 3, 11 => 0xfc1fffffe0f0fffff0001fff87fffffffffffffffffff00ffffffff81f87f83c3ffffffff80001fffffffffc1e1ffffffffffffff001ffe1fff00ffff0fe01ffe787e003f0ff0787ffff80fcff33c3f07fffff83c00000000000001fc700003c3dddffe19ff8bc3fc
  | 3, 12 => 0x1ffffffffffffffffffffffc3fc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfdb5fffffff66ffffffed9ffff971c2495f0f777878678e2f0ff26dbc925444667bbbbf36da2015fffffffffffff5555f524eabf0ffff249555599ffffffffeaa07b75c6db5fff777afae7beeffffd12024907f8001555415b67f81ffffffffffffff5555f524eabf0
  | 0, 1 => 0x9b6fffffbbbffeeeefcdb7ddfd27e04bf0ff0782aff82bfcff33fd247e907ffc03fd543fb67fe1ffffe492aaab33ffffffffd540f124bc719999ddccccacdb799554492ffff55533555578000aafc3ffffffffffffffffffffffffff36de492a22333fffff9b6d540a
  | 0, 2 => 0x2e38492be1eeea0a0ca10541f84492ffff555337ffff8000fffc1bae36dafffbba82832841557e136dfffff777ff5555f124eabf02e38492be1eeea0a0ca10541f87a489000aaa807faa87f6c5503fd247e907ffc03fd543fb67fe1e5c709257c3ddde1e19e38bc3fc
  | 0, 3 => 0xffff249555599ffffffffeaa07cdb7ffffdddfffffffe6dbfffe9bae36dafffbbbd7d73df77ffff36dfffff777ff5555f124eabf0fdb5fffffff66ffffffed9ffffa7e04bf0ff0782aff82bfcff33fffffffffffffeaaabea49d57e0edb60822aab33fbbb5fffd540f
  | 0, 4 => 0x76da00015559900000fffe0007b6586db5fff337afae7b6cffffd5b2f5d67fe7777776b7ffffd5e58609257c3ccde1e19e183c3fc8925fffeaaa66fffff0001fff87a48fd20fff807faa87f6cffc3ffffc925555666aaabea4980001124a492800001ffffe00015400
  | 0, 5 => 0xffff249555599ffffffffeaa07a7e04bf0ff0782aff82bfcff33cb8e124af87bbbc3c33c71787f858609257c3ccde1e19e183c3fc2410492be1e66f0500f0c1e1fe00006db555533000000000aafc3ffffffffffffffffffffffffff7efedb7fe3fffffffffbefd7fe
  | 0, 6 => 0xb03f681e01f0faa00fa80601983b6defacfffeefeeed7fffffebfffffffffffffffffffffffffffe923f483ffe01feaa1fdb3ff0f4fc004815409055ff057f8aa07ffffdbfaffafcd5557d493aa30192436907ff803d5543db67fe1fe9224256aaacdfeaa1fdb154ff
  | 0, 7 => 0x8925fffeaaa66fffff56d9ffffffff924aaaaccfffffffff5503cb8e124af87bbbc3c33c71787f9e923f483ffe01540015002ab008925fffeaaa66fffff0001fff827e04bf0ff078005500090aa3022497fffaaa99aaaabd5b6557fe58609257c3ccde1e194003c3f0
  | 0, 8 => 0xdb6aaaa665555056d9ffffa257492fff007aaaafab6fff0fcb0c124af8799bc3c33c30787f9ffffffffffffffffff524ffff0f491fa41fff00ff550fed9ff87ffffffffffffffffffffffffffc2db816f8003fd57ffd5ffaa9fe9f809916a952cabfe0aff1573f
  | 0, 9 => 0x76dadb6bfffff00000ffff55ffe8e3db6a0f08887879871d0f00c0000000000001555415b62a81fe923f483ffe01feaa1fdb3ff0fb65bff59fbfddffddafdf7ffd732486db577733000001924aafd4b8e124af87bbbc3c33c71787f9fffffffffffff5555f524eabf0
  | 0, 10 => 0x9b6ffed5bbb99fffffcdb7ff8527e04bf0ff0782aff82bfcff33ffffffb57ffe66aaabea49d5600c920000088800aaaa0edb1540f2e38492be1eeef0f0ce185e1fc4db7ffffdddfffffffefffffffc2db816f8003fc02abc049801e0edb40002aab3200001524c0000
  | 0, 11 => 0x6ff8dfebffefea0aaca12555f84800fd20ddd807faa86648ffc2a451c9250004442828c20880001fb6bffffffecdffffffdb3ffff6eb8db6bffeeef5f5cf7ddffff9c8d4bf055ab4aaff85403ff3022494925000003ffffc0002a8005c709257c3ddde1e19420bc3f0
  | 0, 12 => 0x5555056d8aa07a7e04bf0ff078005500090aa301f6d016fd5559802abffb6001ff124bfffd554cdffffe0003fff06ff8dfebffefef5ffcf7fdfffffa48fd20fff80550005400aac026dbf9e7666777fffff36deed5576fedb7c03fff5555f524c03f0
  | 0, 13 => 0x6490da41ffe00f5550f6d9ff878000000000000000000000000002dbb7b52aaa6402abc049d56010497f48155533feaa0024fff0064900000444000000032480002ffff924aaaaccd5557d493000026dbffffeeeffffffff36dffff45c609257c3dcde1e19e383c3fc
  | 0, 14 => 0x92405be0006600aaf000000787fffb6dffafffffffffffff5ffebcf4925505223fffffc712a819ffffffffffffffffffffffffffffffffffffffffffffffffffff8925efbddddffe666566dbeefe8b8e124af87bbbc3c33c71787f8edb40002aab32aaaa1524d5400
  | 0, 15 => 0xffffb7f5ff5f9ffffffffffe67d808b40000f8055000540000c03471edb50784442828c20885001fb6bffffffecdffffffdb3ffff9b6f6dbfb1bfffffffcdb7ebfd7fffffffffffffffffffffffffc2db816f8003fd57ffd5ffaa9ff16dffffd555ffffffe024ffff0
  | 1, 0 => 0x2e38492be1eeef5f5cf7ddebffe8e3db6a0f08887879871d0f00c492f3c6e66f7f3332b36de67740001b6d5554cc000000002abf01b4bd7f9bb9fdddffacdb7ff75274049b0ff0702afa82becff33fff47ff87fffc3fffc3ffe7ff9f9fcb6febfc1e1ffffeaff3fccf
  | 1, 1 => 0xffffffffffffffffffffffffff812500000004c80000009300000b8e124af87bbbc3c33c71787f89b012fc3fc0c0abfe0adb3fccff491fa41fff00fa500f8c1f586171c2495f0f777afae7beef5ffffffffffffffffffffea49fffe02497beb3777bb999959b6fbbaa
  | 1, 2 => 0x4fee97fffe0ff55fff57fffe7f8925e38cccceeeeeed6fffddabebcf5b6ff87bbbfffffc717aff9ffff6dabfeb33ffffffffffc0f4d8097e1fe06055ff056d9fe67ba480000aaa80000007f6c0003dbfe0120555263d7ff3dff2a81f2497feb3777bbffbb59b6fffaa
  | 1, 3 => 0xb03f681e01f0faa00fa806019827e04bf0ff0782aff82bfcff33fff44920555643fffc3ffe2a81e16800b40001e001540024000c08925fffeaaa66fffff56d9ffffb7fc26d5faf7f7affe7bfef5ffefdffffffefffeaaabea49d57e1fffffffffffff5555f524eabf0
  | 1, 4 => 0xfdb5fffffff66aaaafa80155f827e04b60ff0482aff82bfcff03ddb6800055566555543fffaa81ffffffffffffff5555f524eabf07ffe05bf555ff00aaffffe007fc492ffff55533555578000aafc20007e902aa803fd5400007fe01ffffffffffffffffff524ffff0
  | 1, 5 => 0x8925fffeaaa66fafaf0001f5f87fff924aaaaccfffffffff5503e492ffd66eef77bb32b36df7754dff09b57ebdfd41559424a83f09b6fffffbbbfffffffcdb7fffd00006db5555332aaa82b6cffffdbfe37fafffbfbd7ff3dff7ffff36dfffff777fffffff9b6ffffa
  | 1, 6 => 0xfffffed5fff99fffffffffff87e7f2ffffff57b7ffffabfcffffc24025f82a818157fc00007f980ffb52fc3febf2abfe1fffffccf46c00001540900000057f80007cdb7f3ceccceed5557c49388a837fbffffffeffffffff7fffffff36dfffff777fffdfdf9b6ffbfa
  | 1, 7 => 0x5555056d8aa07cd35ffbddddfffffef66dbfffebd246c907fd403fd543fb67f81e24978e33333bbbbbb5bfff76af926fef1f99bdfeeccfcdb799dd7a48fdb5fffb37faa87f6cffffe451c9250004442828c20880001fd73f6d7fffddffeb9ffbbffff
  | 1, 8 => 0x4fee97fffe0ff55fff57fffe7f89258208888cceeeed6fff5503e2497fffaaa99bffffc0007ffe1ffffffffffffffffff524ffff08925fffeaaa66fffff0001fff84db7ffffdddfffffffefffffffc492f7deeeefff7776b7ffffffe9f812fc3fc1e0abfe0aff3fccf
  | 1, 9 => 0xb4097e1ba0f055ff045b1fe650db7e3dfcccffe6777e6dbccbeb3f97fffffabdbffffd5fe7fffe5c709257c3dddebeb9e38bd7fc0000000000000000000000000068e3db6a0f08887879871d0f00e6dbffffeeeffffffff36dffff416dc0b7c001fe0155e024c00f0
  | 1, 10 => 0x2e38492be1eeef0f0cf7dde1ff971c2495f0f777afae7beef5fff3f97fffffabdbffffd5fe7ffffad97feb3ff7bbffbb5bfffffaf1b6bdffbbbbfffdffecdb7fffd7ffffffffffffd5557d493aafc3f6d7ffffffd9bffffea007ffe1bfdfffffff7fffffffbfffffff
  | 1, 11 => 0xb6e4dbe00aff00aaf012601f84492ffff55533555578000aafc3d2d7e97fffc1bfd57ffb67fe7fe923f483ffe01feaa1fdb3ff0ff4916801f5f00ff550fed9eb87d81fb40f00f87d5007d40300cc26dbfbefee6ffffffff36dfeff4c9200000888002222064904405
  | 1, 12 => 0xeffd6dbff5efeffffff7fdebffa2404920ff0002aaa82b6cff03e2497fffaaa99bffffc0007ffe05c709257c3dddebeb9efbbd7ff0b6e05be000ff00aaf012600780925e38cccceee666566dbccaabff47ff87fffc2aaa82a48557805c709257c3ddde1e19e38bc3fc
  | 1, 13 => 0x8925fffeaaa66fffff0001fff87a48fd20fff807faa87f6cffc3c492f1c66667777776b7ffeed5f124bfffd554cdffffe0003fff0ffff249555599ffffffffeaa07bb6d0000aaacc800007fff0003d3f1a5fd7f83c557fcd5feff99fffebfffffffedffffffff3ffff
  | 1, 14 => 0xd185b6d41e1000f0f30e181e0185b402d50007f005560092003c3d247e907ffc03fd543fb67fe1fffffffffffffffffff524ffff0ffd1ffe1ffff0ffff0fff9ffe7bb6d0000aaacc828287fff0503db6d002991108800894c92000abe923f483ffe01feaa1fdb3ff0f
  | 1, 15 => 0xf491fa41fff00ff550a801ff807edaff6afff807ffffff6cffc3c492f5d666e7773332b36de7555124bfffd554cdffffe0003fff0f491fa41fff00ff550fed9ff87b77c2495faf7f787867bfef0ffcbdf936ff87bffc3ebfc79f87f816ddbffd555fe0155e024eabf0
  | 2, 0 => 0xaf3d6dbfe1eeeaaaafa10541f87fff924aaaaccfffffffff5503d12024d87f8181555415b67f99f124bfffd554cdffffeadb3ffff9b6fb7f5bb1f9fffffcdb7fe654db7f3ceccceef7777e6dbccaaa2497fffaaa99bffffc0007ffe024978e33333bbbbbb59b6f76aa
  | 2, 1 => 0x2e7a492be1efff0f0cf1e7e1fe000000000000000000000000000b8e124af87bba82832841507e1fb6a492aaaa01ffffffdb1540f8925fffeaaa66fffff0001fff8171c2495f0f777878678e2f0ff3db6fe907ffe67fd543fffffe1f36de492a223335555f124c0000
  | 2, 2 => 0xfffffed5fff99fffffffffff8785b702df0007f805578093003c0c06800000542400002a0180001606ad03c03e0d5401f50000330b03f681e01f0faa00fa80601983b6d0000aaacc800007fff0003e2497fffaaa99bffffd5b67fffe24978e33333bb99995bfff32af
  | 2, 3 => 0x4fee97f5fe0f955fff57fffe67ffffffffffffffffffffffffffe6dbffffeeeffffffff36dffff5a38f6da83c2221e1e61c743c03f491fa41fff00ff550fed9ff87a7e04bf5ff07b2aff82bfcff3fd430a4900784440000038e85007a38f6da83c2221e1e610443c00
  | 2, 4 => 0x4fca97e1fe0f955ff057fffe67ffff924aaaaccfffffd4935500000036daaaa99800000000557e1e9224002aaa0154001500000004fe497fffe0f655fff57f9fe7f80000000000002aaa80000550026dbfdff6ee7f7fffff36dffdd5124bfffd554cdffffe0003fff0
  | 2, 5 => 0xe491fa41ffe00ff550f6d9ff87d81fb40a00f84d5007d40300c02bcf5b6ff87bbbebebfc71787f93697fff3777fbffff59b6fffeafdb5fed5fff00ffffffed9ff87c492ffff555337ffff8000fffc22497fffaaa99bffffc0007ffe09f812fc3fc1e0abfe0aff3fccf
  | 2, 6 => 0x8925fffeaaa66fffff0001fff800000000000002aaa82b6c5503d92400001110000000080000001124bfffd554cdffffe0003fff0ffffffffffffffffffedb7fffd000024050050300000000000cc22497fffaaa99bffffc1867ffe624978e33333bbbbbb5bfff76af
  | 2, 7 => 0xf491fa41fff00ff550fed9ff87d81cb40500f8755006540200cc000036daaaa99800000000557e1fffedb7febfff5555f524e83f09b6fffffbbbfffffffcdb7fffd3b6d0000aaacc800007fff0003dd2424907fd40155543fb67f81e9f812fc3fc1e0abfe0aff3fccf
  | 2, 8 => 0xaf3d6dbfe1eeefffffa105ebf84db7ffeedddeefffffe6dbffeabffffffffffffeaaabea49d57e1fffe492aaab33ffffffffd540f0b6e05b4000f900aaf0126006000006db555533000000000aafc0492f7deeeefff3332b36df77f54823f483d7c01feaa1e183ff0c
  | 2, 9 => 0x9b6fffffbbbfffffffcdb7fffd171c2495f0f777878678e2f0ff0492f5de6ee7f73332b36df75d416dc0928001320155e024c00001b4bd7f9bb9fdcceeacdb7dd7500006db555533000000000aafc1db6800055566400003fff8001e9f812fc3fc1e0abfe0aff3fccf
  | 2, 10 => 0x5555056d8aa07971c2495f0f775050678e2a0ff3fffc925555667ffffffffaa81fe923f483ffe01feaa1fdb3ff0f8821fb6aaaa66fff5c0001fff8171c2495f0f777878678e2f0ff3ffffffffffffeaaabea49d57e016dc0b7c001fe0155e024c00f0
  | 2, 11 => 0xfffffed5fff99fffffffffff878017000f00007800078003000c3fffedfd7fd7e7ffffffffff99fe923f483ffe01feaa1fdb3ff0f124bdf7bbbbff8888a892755f8171c2495f0f77505065082a0fc20007e902aa802a80000005560136dfffff777fffffff9b6ffffa
  | 2, 12 => 0xffff249555599ffffffffeaa078925e38cccceee666566dbccaabfffc925555667ffffffffaa81f5c72d257c3dddffeb9e38bd7fc649018626662200000324844aa8925efbddddffe666566dbeefea6dbffffeeefffebebf269fd7f024978e33333bb9b9b59f7f36ab
  | 2, 13 => 0x6ff84dabf5efef5ffcf7fdebffffff924aaaaccfffffffff5503e2497fffaaa99bffffc0007ffe1fffffffffffff5555f524eabf04fc097e1fe0f055ff057f9fe67fa48fd20fff807faa87f6cffc3fd246c907fd403fd543fb67f81f124a4928000015555e00000000
  | 2, 14 => 0xaf3dffffebeeeffffff1c5fffe4492b6df505337ffff8000f5fc3ffffffffffffeaaabea49d57e12497ce33333bbffbb59b6f76aa2e38492be1eeef0f0cf1c5e1fe171c2495f0f777878678e2f0ff22497fffaaa99bffffc0007ffe1fffffffffffff5555f524eabf0
  | 2, 15 => 0xffd1b7e1ff5f0ffff0fff9fe67e8e3db6a0f08887879871d0f00ffffffb57ffe67ffffffffffe1fe923f483ffe01feaa1fdb3ff0f0b6e05be000ff00aaf01260078000000000000000000000000002492c904444667ff76b36daa8148d812483fc120aaaa0aff3fc0f
  | 3, 0 => 0xffffffffffffffffffffffffff8000009500033000000000003c13f025f87f83c157fc15fe7f99eedb40002aab3200001fffc000ff491fa41fff00ff550fed9ff87a7e06ff5ff57b2aff82bfcffffc00024d82a8180000000005518024978e33333bb999959b6f32aa
  | 3, 1 => 0xb6e05be000ff00aaf012600784803d92a050808500184010a003d246c907fd403fd543fb67f81eedb5b6d7ffffe00001fffeabff76da00015559900000fffe00078000000000000000002b6c0003c492f1c66667773332b36de6555e9236483fea01feaa1fdb3fc0f
  | 3, 2 => 0x9b6f25be001ff0aaaf092600784925ffacdddeed54454493aae8112024907f8001555415b67f81fe923f483ffe01feaa1fdb3ff0fffff25bf555ffffffffffeaa7fbb6d0000aaacc800007cf300033ffffffffffffeaaabea49d57e0edb40002aab3200001fffc000f
  | 3, 3 => 0xda40aaa00000000001558004906ff5555337affe0000fffc3ffffffffffffffffffffffffffe923f497ffe0dfeaa1fdb3ff3f0000db6aaaa6600000000155f87a4bfd2afff80ffaa9ff6dffc3c0000000000001555415b62a81e12012fc1540c0015400002a8c0
  | 3, 4 => 0x50c2000014111000000e3a0001971c6db5f5f777878678e2faff02db816f8003fc02abc049801e1fffffffffffff5555ffffeabff44809241fe0005555056d9fe07ffff924aaaaccfffffffff5503d924000011100000000c920000a24978e77333ff999959b6f32fa
  | 3, 5 => 0x92400a0000000000001400579efffff5f777d7d7f8e2faff33697fffffa99bffffd5b67fffffffedb7febffff5f5ff3cfc3fcb03f201401509aa00fa80600007f5cfdb5ffff7555065482aafc3fef7fffffffbbfffffff77fffffff3ffd7ffffdffff9fffbffff
  | 3, 6 => 0x8001200000000ff5500000aa0067e0fff0ff5787fff82bfcfff3fffffffffffffffffffffffffffffffffebffff3fffffffffffcfffd1ffe1ffff0ffff0fff9ffe7c492ff6a555007ffff8000ffc02bcf7ffffafbbaaaabe841557e15c73f6d7d7dddffeb9e38bfffc
  | 3, 7 => 0x90072014001010a00308020000000000000000002828030c0500f1207e907fa803fd5415b67fe1fffffffffffffff5f5ff3cfebfc2f7e4dbfe1efff0faff1e7e1fe3f7d2495faffff87867ffff0fffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 3, 8 => 0xffff249555599fafaff9e6a0065fbffffffdfffffffffefbffffa0095a0780281aa803c00000660028c09280002200146004400002f38dfebebeeef5ffcf1c5fffe77fefffffff7f7fffffbfeffffec0fda07807c3ea803ea0180661ffffffffffffffffffffffffff
  | 3, 9 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffae7edaffffbbebc33e717d7f99fca492aa8121ffffeaff1540f8901ffe0aaa60ffff00001ffe07ffffffffffffffffffcf3ffff3fffffffffffffffffffffffffffd724002aab11ffeb9ffb9540f
  | 3, 10 => 0xffffffffffffffffffffffffffc492dbfa550307ffff8000ff303ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe8ff60fffc87fff87ffcffc3dbfe37fafffbfbc3eb3c797d7f9ffff6febfebf3ffffffffffccf
  | 3, 11 => 0xcfe5fffffeaf6fffff0121fff87fffffffffffffffffffffffffffffedfd7fd7e7ffffffffff99ffffffffffffffffffffffffffffd91ffe1fff60ffff0fed9ffe7e7f2dbfaff0787ffffabfcff33f3f97fffffabdaaaabc048557e1fd72d257ebfddffeb9ffbbd7ff
  | 3, 12 => 0x1ffffffffffffffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 481 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 481 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 481 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 481 then wireAt i else 0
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
  | 5 => 2
  | 6 => 51
  | 7 => 744
  | 8 => 533
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x3af50b8c2580006e
  | 6, 0 => 0xfa20df98f344b20ef113fff8eb4d96b7e70c35d4e3fb47eadef40729dc707901d93d4dc0c2b52095c0223aa0bfcbb69dbbc7140ab89b5960b514717faea1116bae9bd81fa882cb14a5623ef9a3cdad1ea1da969ea10f204b9bb5c8549b5f4451995a0b9e957323c8915ad8578c377d688bd1ffd167b257b66240b3c05f08a2c85ca13754507b8538504e26044ffb646247f4d52946db9c3a4685183744dfdc1d42fc6cd93f187e282435d0ba23dd9cdb225ba2a71fab1f481dd4805f1d7dfc5c0b99d39005459692023b238b
  | 7, 0 => 0x149189b61467593813c0d0781399e5af137d159a13525e141337220612e3be4f1288ee5b12373fbc12344f22120d0f3e119b4df51184775f110d860010e7383810e585b10ffd77280fd0eae90e617db40dcbec5d0d69f8b30cd582ae0cd142340c88f8110c56ccd00c51f0e90be626c50b5267ab0b4aeda90ae507220ac65b250a91bd830a61ec200a614bb00a5779500a3ba75e09d4292b0975d7d208ff05a50898c72f076ca8b5072b8fbc0693111505fab79005f4b6be05f3d597059c0ea3056c0a58056a15c80562d82e04bc783904b784ae04b67adc0488472a039fdf87039d8bc802af43b602a5da070285c8da00ddacaa00d8554d002483ea00162e73
  | 7, 1 => 0x2c0e6a0c2b03cfe629aa2f7d2931c0292922ed2828a985ec28727a44283e1289279ef90526cf67d32699e792262854bf25b09a14256d331d2514ff3e24d1ae5b2490f63623f41423238c1e2822ee6797227764612257008021aab8b821811b9d212098c820e55250208cfc25203fc9491fd811c61fa1abf61f384a711eb55ebf1e1524071df2033f1d5ce7251cbc460c1caf01861cadccc41c7804b91c58d3871c1b4f211bbca6341b591b101b57aeb41afe09451ad7126d1abab8251a7d1fc819832d151931313f190d62d618780cfb1874ded0180d0108175808f017115e6916db87d5166030cc165ad6cc160187df157da31b1557faf4152e337514a27132
  | 7, 2 => 0x413e9ec74128b85840bdba3d3fd7371e3f81091f3f61959f3f4384b93e8150a83e0c274e3d7fd1de3c58ab683c1d729a3c1464d73b8dcaae3b0067963a6dfa2b3a3aec3a3a15bdcf39caa023398866643927368d36e9061036b3e98136a54b323652973f35d2ac593582d5673539ee0d34fde58b34f5a8ff34ee810e34d5f650343e2e1c3435bb9833acb2ed338213c532607e9c30e893b330cc821c30be633530166e862ffdb8462fbed9f72fb12da92fab20bf2f3b37e52eecde952e8bd2fe2e7a9d432e51cea52e44bd4a2e30869a2e2d98992e2af0ab2e17c79a2d9ef2452d7306ce2d4018832d3c4e342d3b36c72d36a8552cfc5ec32c5170532c458681
  | 7, 3 => 0x5b267b0c5a3f1ea55a25d20559fde2ca5991b0c8595d7527595a8fb558ff5b215852ae15582ec09658261b235821f3d6581dde9757cfe6d457b36da457896fd0571ac8f056b38935560b054655cf1240556324d55442c4755432c2115422d80d54101a5e53f4d42853874a4752e70f8f529eb8125246ebc551f84f4f510d252c50c727dd50636c5f4fbbe0534f369fa44f3155844f29e0d14f24f7484d9065bf4d5727714cdeec904cd089404cafc42b4b0b215c492c378c48977e174884a17c487a72624879812647bc7a9a4723f69445d30e8d45cebaee452fd3f8446036eb43dd4b3943c02be14345d1d142608009425f5adc4238d4a841d1236f4192d613
  | 7, 4 => 0x6feafa706e295eb96de78ef06d0f56f16c0ef7276bfb4b7e6bc734426bbfb3af6b7c236d6b56f87a6a77f3216a73980168c920746889e0736810f87c6809bf0f67ba188f679e9220679d2e7c67886c836770f1946602c52a65cee4de659035e76501af0364cfb0566458954e644556d46432002463e0daa363c01e0763acfd4f62e9a1cf62d1bbfe62ccf2c461b8fef3612176f46105ed176101f15c608021b65fd6473d5fc444005f80e1005f4ccf1d5f2345085ef28c9d5eec8e9d5ec9c80b5e0501665dfd2e695dfc1d035ddd122b5dd1ec855d8215b45d81b6995d448e255d2738d75c8581a55c75eba05c35b7855c19f3645bd7019d5bc1c96e5b72c709
  | 7, 5 => 0x872f0a3186d532e786cf900d868ac88b864f6fe98611d76785b558cd84a2a97383bdb7d783b3d109837e504a836a57f883420aeb8303c5de82433bf58159c9f08141899c812d36fe809d161e7fefb15a7fcc1aaf7f34ac6f7f16c98d7f0d5c5f7e36f1407dfe23147d4e079d7cee6e4c7caee35a7c8e66227bf5e21c7b56f62e7b4e07a07b2246947a9af9cf79cd94e078c80f8378af36c178975718786cfde477eb92b57756b3d0768628ac7664c19b762e75cc7567283f73fad5ba73a2ad45731dec59730a40b372f059f372bce2ca726aa55e722e46e572226be571809d017168e6707145a06f710e72a070f0696570e818fb70b89b577062dcde70509656
  | 7, 6 => 0x9d1992669cf5ca789c96a6b49c952b279c1267809c115c8e9bf8ea8e9bab27c59b02a3d69a9ff5899a3a2cdd99d39a8b993a6305991a769d9907b8ee98df513a987ee8d798203fea979656a297457b0a969f2afe96908a209592daf695567c7d9555e7ed9414be2693e0da4193646bf092addc80928f37499254013c91c827d0919a97cf915194519117501e9113a2ba9110daea90b7a4a59085ce4d8feaa4688faa386b8f9cdb348f0d1f5a8ec5d16a8e70a8f48e1b17ed8deb1aab8d711fb68d4c72af8d31ab898d0962348cb4192a8c7f0e558afb01f28a98c17e8a6c67b389a815928989542b896d434e88d4e9c98861bad687f7e5ee87a8c8a68746381b
  | 7, 7 => 0xb5f8e53db5f54fdfb5386053b4f05d68b3a760c3b398956eb2df2d80b2b73e45b2ab3aa7b1d6f7a8b1aaa775b099554eafdc4ec2aef18a41adc0bf04ad89a750ad87244facf9655dac72f642abfd1f61ab88b128ab4a57d0aafa63baaa91324faa497874a9873909a964a337a9430d46a93de178a8dd8e65a7d3d57ba7772747a76b286fa7466edca6d67604a62bfb76a5e05e28a5b5c75aa541e7aea5285e4ba5131d6fa50d1fa2a4cde5cda454e127a3c6529da3120dc9a2d4b0bba279b444a2417788a23591f7a20951b7a17419bfa00a0aa4a00816c69ef5815a9ee8402f9edafe179e57715f9e522e459dede79d9d693aad9d4c36309d2c109c9d1ccf2c
  | 7, 8 => 0xcb4442ebc952a32ec90df1b9c861f688c8024131c7f61b65c7f433a2c7dde41ec7915981c719b769c65ac91bc639282cc61e73d1c5fce653c5ce7ccec5a1e9dcc57678aac4dc8a9bc439c78cc403ad38c3f6374ac25b691bc21db6f2c1c74e5ec18604b2c1816788c17a63ddc1275bc5c11c134cc10ff2eac1031900c041c7fec03691f8bf3a9d18bed35d5dbebb03bdbe2ad96ebda6d551bd97bed8bd67066dbd343ab3bd0f724abc62989dbc42ac35bc2fee86bba71e6fbabe8c3aba389469ba28122bb9b383c1b98de3f4b9012b50b89c9b0fb89a4bd5b8326cf4b7f16464b7abe818b7a1f54db777c4cfb7599c14b739b4d9b6783b91b63d3effb634cf56
  | 7, 9 => 0xde495e59dda7b50cdd1950dedd191330dc4912cfdc1e7956dc185a64dbfccd39dbef145fdbc2816ddbb068d3db8828b0db640746db38df51db126aabda7cd10ada4d867dda40abe1d9a827dbd9a07129d99c0a74d9657497d90c5cb6d83d9c09d7b762f6d7a57b10d786c149d76134f7d74b9fccd723b091d6ecf6dfd6617c80d633f60ad621e117d6076318d5cb5d14d5858dc8d4fca1f7d4f9c91cd417075ad40fa247d3984e2ad1c1258dd168923cd13b49aed10a9143d0e8f49cd0aad1dcd03b7af1d02833bacfb91ec9cfa4cb5dcec931e8ce85770ace229952ce143b7dcd88a925cd679067cd3d5fe9cca371dacc493475cc3dd6abcc15e770cb82671b
  | 7, 10 => 0xf494a606f473714bf3e928d1f344b20ef2ee2e0bf180fe26f0efa983f0eb88a8f06e3af4f00646fbeffe0a6fef660c43eefdf988eeaa9cb3ee937b89ee5ea42fee5c41c7ee4424d3ecd489f7ec95637bec007132eba62559eb8a2c20eb5b6847eac73b67eab87239e96eb876e9615dc4e95de944e8bdf12de8a753b5e8439837e7ff7344e7e1bd1ee7aefbcee7391618e716cb7ce6d02b6de5eb0704e5e8cc9de56d3d5be4c862bae4ae3a4ae43165f4e3d9d697e3d1af63e3bf2476e2e37376e2e25028e243d4c0e2269ec9e2134819e1b23c2ee18e4544e164da7ce0f8803fe0df838de0cf0ae9e0860f6ce05786c3e02ea024e01c9ac7dedfcd84deb32517
  | 7, 11 => 0xffdf9f6affa51c9eff6babe3ff68985bff49b02fff27f417ff083842fed01455feb05e48fdd7a6affd75bc15fd3b8b21fd1e2335fcef2995fc34924efc16a82bfc09642efbec77adfba17b77fb8547f4fb48ea22faecee6ffacdb0a8faa06856fa73d564f93ef3d4f906bdb1f905cab7f900f0f7f869c949f7c7322ff7aedcd5f785e04af766e720f7610cd8f6be1b59f6b2e08bf6a6a6fdf6819ca5f64e45d9
  | 8, 0 => 0x1795e897165c07191526407d13f1825713a0aeff1398ef5013741cbf13172ba7127e0843121250461203cd3d11f56dd811aa665d113370610fd78a7a0f6b8a3d0f3fa5900f3ad1d20f0eb80d0e0815b50d82bce40ce9471e0c96cc030c773f860c0d30c80bfe0a830adca4e30abeb7b10ab35a530a944c7d0a7b81a90a6e173a0a4627ff0a2c1565089092cb084ce4640833f081082f42f207db97c806f85203069910f8068a022606313f6305dedabf053879fc04f8aa7204d9263804c06354048b09aa0449746d030b9f2e02b2e7c002b1b26b029f3d0302364b0c01dbcf08012c9525011ae94c00ebb03300e490f200e34df100ddf2a30028e6e6000825aa
  | 8, 1 => 0x3517af45340a2dc333fa8a6f3338a5e1321af59831cd2cc230290db42efb36e42ee480802dc2dfc42d964cd22d85324f2c75d4d22b7606152b745f432adb030f2a709c152a4383fa2a2e847a2a03bd0c29c14690298a64c9294fefd22946da27292cd5a028f77bf627b71d742770017727335ae826e82b0126404a902629e4ba25c7729b254a64ef24ebbc02247c3e7f2417f12f2406283b23d66c0123ba19b023511c7e2337f35b22cbe4a522a83ace224ab559209f67771f6c42e51f598dcd1e1f0c7f1dedaf2f1de9b2d51cb620801c4f9d401bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51aea0a4d1ab270b81a3c9bce18f6971718d249fc17d0b1b8
  | 8, 2 => 0x4f23b3f54ddd2f934d1f0d0a4d0926484c197ce34beff0934b8bd0864afeb5044982a83a487a726248729a8747b97a1f47aa86504745eed14732c7a14719203d4674aa7a460f732745c4a49d455186bb44bce07c43007ac44273a13c4223348341a5e6104127055140fbaa5140656172404f1c0b404bf1993ff68f7c3f96d4a93f22939f3ef803273e95daab3e26646d3e050c1e3d79f0be3d64d1663d5b38783d4653de3d421e443cecc7523ceb48163bef7fd43b7a38d33b6203c23b26574a3ac240543a93fdb63a909cad3a5d6d8d39b58883391d2efe378e462f37839df3375cae67367490733665029135a63ddb357b370535758c3a353ad8eb351f28e7
  | 8, 3 => 0x6d9049156caaddd26c3fb0cc6c2af9786c21c35c6bdfc9916ad2bbe86a9e97986a865dcd69b05042696c7d4d687be4eb686b79bd6865a01267c383356718f764670c27f9668492776673a3f365b7cff0659bd6d4658d4dec65141a55650d018564fe0ced64ea79b1640b0b2163e0daa363ce40ab632cf89862e4a82462e1516561cbcfb8611f4c9560e283725faa0f485f0070025ecd2f0b5ec4e5225d9313835d2251fb5c99a7b05c4564965b642e405a9e160e5843cc14583fe4dd57b36da45709eed657071c3856f6dacc561f193b55802c5955432b30547a381d53f2a6e153af9a6d5288adbf520cb6185169f3c25146eedb4fb656414f47666b4f3dc68f
  | 8, 4 => 0x891d8b73887d9a7e87d44ae6878f7c00878bfb77873e452386df1b5f86a9c1b5860986fd85096e75848e7339847d64f584515c6282fcaaae82d244e082bdd06b8162dfe380f8674380bf2f298059a252800163fe7fd0a08c7f3218677eb1fcf27e22d36f7d8efbe07d7af2fe7cd1c3137c5b23ec7c35fc257b34b1e67b0410d47a7d51517a73dcc57a72d5957a32246e79eed83c79eac4a479413ee2789c2ad67703944876f5200b769239d875a3384475835276757c98e975799391744b2fc67433b9e774202eff73f2d57472de8bd97265fc27724be98d71ed8a3971d9b716709f29e06ff842d26fe334a96fdeeb236f18262b6efb5b9c6def1a866d907199
  | 8, 5 => 0xac0707d9ac03c689abd1ae2fab80dad7aa0ea173a9dcb0daa9873909a87d0737a854886da8249728a7b6a8d1a7b45779a787170ba7325707a6c36e48a641cd3da624e046a503ab16a4c972f6a4219285a381d7eaa2bcd0bba1f939249f9d36f59f7083209f665d639f1e214a9ea809f79e6b37349d9b0b2d9d99e6009c2db8489a2e810c99e605dd98a02c33988a940b975a855b971b0b0c960e6f8095a5e4029575775e9535e3b29462b9ff9422854893ed392e93bc194992e0a5cc92b76c1d922391349193bfe8916cbbed9117501e90bdf752904481bd8f532f108f07ff298dbb17a38d9263128d8d8c8c8d6196138c564a1f8af104c38aebb8cd8abc432d
  | 8, 6 => 0xd12c9509d0a04b2ccfa4eee7cf2bfc21cf1e1ca8cdaa8891cd8669b3cd75390ecd087d4bccf611f9ccaea0ebcc48fdc4cba16045cb4cccc0cb0bf4d2caea6e3dcaada87dc9eba3e0c88e04d1c7b2b977c6961c3bc665ab70c5d12534c5abd254c57678aac4fea445c401c7bcc3c94e1ec35c2706c31a71ffc28895cfc1c961a3c1a17268c11ea7c2bffa6377bf932072beaa9bedbe46a967be3cff8dbda79e73bcb2b5c1bc493651bbe65413bb3c7291bb314856ba5dd02cba193071b917cd8fb8d96746b873dd03b5f3d32ab2b08fa7b1209a82afe6373aafb0dd90afa9f389af18598aaec60e88ae42d19aade478c5ade1302bacd12ef0ac905a35ac36fad4
  | 8, 7 => 0xf425906ef3481209f2d2750bf2becd6af16dda4df110d2ecf0fd7c3cf0cb414af0ca0198f0c94cbff09d6ea6f0787967f02010b5efced22eefa70086eec995dded4cb68ced407379ed235708ec49cb77ec02065ce9ece1f0e9c11186e955a311e90c618ae8a34a82e7b46f4be7919837e646e807e642a797e5b9d19ce4f1973be4c3df4fe3693597e2b31bb3e2699555e1daa23be11b01c6e052c65fdd82e64bdd4e61d9dcae7700dc400327db22e5a3da3e4308d9ce1a0cd902d596d8a178c2d85ec19bd7a55292d72c1efbd7202886d702bf77d6069045d5e16ecbd5a17579d5785759d56e1b5dd544fd3ed4a765cad4029aa7d3770f2dd3261dd9d2cc32a8
  | 8, 8 => 0xffa59132ff4ee851ff1600c5fe02d276fdcbb131fdae81a5fd7c02acfd22c8dffb7f6cb6fa8ae9a3fa15893bf83aaf27f7e6f7f4f7984b9cf6b1a46cf65271f2f50052a3f4ea3e47f4d53b27f4a87c20f45aea18
  | 9, 0 => 0xfbb07c3ff98822ded292fa8ecd087d4bcbc2a3a1c439c78cbe137c31b2f317faaa179779a31aba40a11191f49222e7707b9511f56aa6156163e0daa35c4f4d0e5c19f364586cdc5d3f2081f13dd5d1c1343d60ba15d5932113753dcd
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10864900e841435084400
  | 6, 0 => 0x1a8421286000000181210804000032860900800000190c200001a80a00c600000019430480400ce82842180000003248420100000649084020000014350800006a2302a980001c03248430000000c221a400000001643080000ce8284218000084650c9300003006a0aa6000035014450c00000021805100000d4028143000000000000000000010c00880000e019242180000d5050d4300000000a1a840000700d5350c00000021a861000000043484200000286a1086000000180434800008e19242180000d426055300
  | 6, 1 => 0x700c9210c00000000000000001c0354d430000000c421a400000501a350c00000032886900000006050c200000002a9084020067414210c000000328609008000043412200000286a024600000011935080000ce82842180000000510c20000000001082020000194304804000021a6a1000000032484201
  | 7, 0 => 0x86a1840000000190388000000210421000000043412200000006c0aa400000005902880000000000000100000354d420000000c0a18400000018445480000000b2071000000042412200000006a0244000000000038400000032a4210000000404d420000000c219240000000000000080000000000010000000000000000000522840000000d4018800000000000000800006500e2000000000000002000000a414800000000060880800000000000100000000000000000002450800000001c031000000000012101
  | 7, 1 => 0x182202000000000000000001084a1000000000000002000008aa284000000000058400000030242100000000381620000000001a820200000000384040000000000000000003812200000006c02a4000000055150800000001c0a1000000042084200000000010820000000000584040000000000000000046484200000000000000400000000000080000308869000000000000002000006490840000000003504040000004031000000062115200000000a00c40000000004344000000000000008000000000001
  | 7, 2 => 0x6a02840000001884148000000000000000000000006101000006a9a84000000115008800000000000001000006341620000000070244000000101038800000000442100000003248420100000c0908400000000e018800000002a0910000000059142000000007028400000000000000800000140b1000000000000000000008282c40000000d425480000003008a900000002148420000000000000040000012018800000000007080800004040620000000000000060000000048404000002c011000000062115200
  | 7, 3 => 0x6a2284000000000304404000000000001000004350c200000006a0244000000000038404000012a03100000000000000000000001a820200000000000000000000000010000000084101000000000000200000d535080000000006a08000000000c110100000070244000000000000008000022a8a1000000000006101000000001c202000000000000c000000000000000000000000000000001082020000000000000000022a051000000000084100000006c02a40000000002104040000014421000000035084200
  | 7, 4 => 0xe0508000000000000010000000084101000000000000200000000484040000000000008000003812200000000000000200001844348000000028091000000032484200000000000000000000000000040000000000000000000000000000000a00c4000000000000000000000000001000006510d200000004a81c400000000000000800003002a9000000060484200000000d108400000000000000c00000000000080000068d4200000004c0aa40000000590288000000014421008000000000002
  | 7, 5 => 0x40000000048404000031a0b10000000354d420000000c682c4000000115450800000001c09100000000088420000000c0a0840000000000000000000308849000000035114200000000000c20200000d503880000000004208080000404122000000005108400000011825480000001082a900000000181220000000ca81c40000000842508000000000000010000045514200000008a82c40000000d50188000000310869000000000000002000000b10840000001810588000000000090800000003884200
  | 7, 6 => 0xc0908400000001a3508000000000000010000035114200000006a8284000000000000004000003442100000006050c20000000c01aa4000000095048800000032886900000000000e101000008c12a40000000d445080000003280710000000634162000000000000002000001421080000001a8051000000035105200000000000000400001181548000000000000010000002802200000006a00440000000000000040000000000010000002884200000000b1084020000000000000000012a0a10000000038d4200
  | 7, 7 => 0xd504880000000040b1000000003802200000008a00c400000000000000800003020b100000000000000000000001082020000181210800000002c42100000000280620000000c082c400000000000000c0000000070800000001905200000006c0aa40000000d8254800000013020900000006010d20000000001082020000002018800000000000001000006210d20000000ca00440000000000000000000024421000000005012200000004a9284000000000210404000001c03100000006500e200
  | 7, 8 => 0xc420a400000000a154800000000000000000000000000200000c082c400000010942080000000000000100000460c920000000c212a40000000000000000000308849000000003914200000000110840000000021548000000000420808000000000002000000502c4000000118254800000000042080800000280e200000000010820200000d405880000000000000100000039052000000000000000000005515080000000000000080000000000000000000000000000000000000400000000b0808000000000002
  | 7, 9 => 0xca182400000010d430800000002c03100000000000000000000ca8144000000000000004000000000001000006500e20000000ca01c400000000e0508000000000000008000000000001000006419240000000000000000000000090800000043484200000008c81c40000000000000080000000000010000002802200000000000000200001044148000000000000000000000084101000008a9a840000000d805480000001084a1008000042484200000000000000400000000000000000000030808000035084200
  | 7, 10 => 0x14202000011503880000001b04a9000000003884200000000b1084000000012008800000002c2a900000000548420000000421284000000000350404000012a4a1000000003812200000008c01c4000000115018800000000000001000000580e2000000000000004000000021040400000288a10000000000d4101000000d108400000009815480000003280710000000028142000000000000002000005902880000001a8421008000062105200000008282840000001814308000000000000010000000000002
  | 7, 11 => 0x710840200000d42108000000000050808000063115200000000001c2000000188414800000031a0b10000000000d410100000c212a40000000000284040000000000010000042508200000008c8144000000181410800000001c42100000000000a1010000062988400000000a05880000000346a1000000000000002000000d108402000000000000400000000000080000460952000000000000004000011404880000000040b1000000000000001000000002c200000000a048800000020a091000000060484200
  | 7, 12 => 0x2c200000010d4308000000000090800000000016101000000521a400000000000000800000000000000000000841000000000000000000000000000400000000b08080000454142000000000000004000008521080000000000000100000050842000000005212400000010d00880000000006a080000003500a200000000d1a840000000000000000000000420808000000000000000000000000000000c12108040000212011000000035002200000000010820200000d80548000000000000010000005814200
  | 7, 13 => 0x500c400000000e21080000001a8031000000000016101000006c0aa40000000000284040000302421000000036095200000004c08240000000000000080000000000000000045412200000000100c4000000188434800000032801100000000000000200000091084000000101210800000012a4a100000000000000200000000000040000184454800000003442100000002605520000000c210240000000980188000000000000010000000000002000008c0aa4000000000000008000002c09100000006510d200
  | 7, 14 => 0x700440000000d4154800000021a0b10000000605042000000009108402000000000000800003286090080000000841010000000000004000000021040400003084a900000000000000200000c422a4000000109058800000001407100000003501620000000841084000000118254800000000000001000000281520000000000000020000000000008000001c0110000000000000000000000108202000000000000800003020b100000000000a101000000000000000001843248000000000000008000000084101
  | 7, 15 => 0x8410840200000d405080000000006a080000006510d20000000000000000000002018800000002c031000000003806200000000000000200000000584040000000860800000005084200000006a014400000008521080000001906490000000000841010000000108202000000021040400000006a080000003500220000000ca192400000000a0388000000208829000000025484200000006a028400000000000000000000aa2a100000000000000100000c221a400000018d0588000000000000008000035084200
  | 7, 16 => 0xd815480000001b04a9000000000000002000004c0824000000012008800000001c42100000000385520000000000000000000000000000000000403100000006210d20000000ca0044000000084048800000012a4a10000000000000010000000000000000000000000800000000000000000411052000000000024200000000e058800000000000001000003548420000000030aa40000000000284040000014091000000000000000000000b02a400000000a05080000000b2051000000006884200
  | 7, 17 => 0x1a8202000000000000800000000000180000425082000000000000000000018425480000000006a080800006110d2000000064908400000011815480000000280310000000314c42000000000024202000000a03880000000006a0808000035016200000000002c2000000059028800000000000000000000000000300000000000000000000000008000001c0110000000000000020000005024400000000000000000003020b100000004040a2000000000000002000000e05880000001a8091000000002806200
  | 7, 18 => 0xc2020000000000000000002c0310000000050d420000000869a8400000018442480000000000000000000038842000000000000000000000a25480000001a8849000000004806200000000a1084000000014154800000019064900000000000000300000649084000000000018404000012a01100000000000000200000421284000000115450800000020882900000000000a10100000000000040000000058404000001c0b100000001640a20000000000242000000016050800000001c0a1000000063115200
  | 7, 19 => 0x182202000000005840400001aa01100000002640e2000000009108400000000000000000000242a9000000035055200000000001c202000000e058800000022842100000006111520000000000000000000000000004000000000000000006048420100000c2102400000000a210800000020a42100000000281420000000ca21a400000005902880000001300310000000000c1101000006a9a840000001181548000000328869000000063416200000000902c400000000e04880000002020b1000000000884200
  | 7, 20 => 0x10820200001090388000000000420808000042084200000006a2284000000000000000000021a031000000035015200000000000000000000002104040000014091000000000000002000000002c20200000000000000000000608808000000000002000000000000400001843248000000212031000000000000002000004290840200000d401880000000000708080000028d52000000000000004000000204880000000006a08080000260552000000000024202000000005840400000000000100000000d4100
  | 7, 21 => 0x242020000000000000000010a421000000000000000000006a028400000000035040400000000000000000000061010000000000004000001621080000003020b10000000058142000000000000004000018c4548000000000000018000065412200000002a8a840000000000000080000000420808000000000001000008c9a8400000010d0388000000212841000000000000000000000a024400000000000000400000006a08080000314c4200000004a82c400000018845480000003024210000000068d4200
  | 7, 22 => 0xc222a40000000000000080000308409000000060095200000000501c400000000000000000001300310000000000d4101000000a81c40000000003504040000000000008000042414200000000000000000000d405080000002302a9000000000012101000000b024400000000e00880000003220b1000000000000002000000018220200000004304000000000000018000003806200000008a908400000018c45480000003088490000000058d5200000000000000400000000384040000000000010000005406200
  | 7, 23 => 0x2c200000000000000000000000000000000028022000000086828400000000000000800001a84a1000000041402200
  | 8, 0 => 0x1c20000000002144000000000000008000000000001000000000000200000000504000000000000010000000055100000000001c20000000000284000000000808800000000000002000000000000000000000000040000000000008000000006100000000000c200000000000000400000006408000000000d510000000001a82000000000404400000000000000800000000e100000000020820000000000484040000000868800000000000000000000000000000000000184000000000860800000000000002
  | 8, 1 => 0x20000000000008000000000000800000000210000000001a8200000000045440000000000b0808000000006100000000012a20000000004504000000000000010000000000001000000001420000000000000040000000808800000000084100000000000000200000000000000000000070800000000000002000000000c200000000001840000000008488000000000161000000000000002000000004840400000008a88000000000c8100000000002420000000000000040000000070800000000016100
  | 8, 2 => 0x202200000000004840000000000000000000000c110100000001082020000000018400000000000000800000000000100000002182000000000000004000000064880000000000000200000000042000000000028404000000009080000000000a1000000000028200000000000000800000000a0800000000084100000000002c200000000035040000000000108000000000000020000000000004000000030440000000000000000000000c410000000000282000000000054400000000007080000000000a100
  | 8, 3 => 0x24200000000005840000000006a8800000000000001000000001c20000000000000000000000000010000000109100000000020a200000000000000400000000b08000000000000010000000028200000000032440000000004208000000000d51000000000024200000000005440000000006a0800000000094100000000001c20000000000000000000000000010000000000002000000002420000000000484000000000000008000000016100000000002a2000000000210400000000042080800000000a100
  | 8, 4 => 0x1a8200000000000000000000000000100000000c11000000000108200000000000000000000000a0800000000000002000000000000200000000284000000000000008000000105100000000002c200000000000000800000004088000000000d41000000000102200000000001840000000000708000000000000020000000000000000000035040000000000000080000000121000000000000000000000000000000000000b0808000000095100000000001420000000000000000000000000000000000016100
  | 8, 5 => 0x10a200000000000000000000000508080000000000020000000082200000000015440000000000308000000000d4100000000000c2000000000000004000000009080000000000000100000001aa200000000021040000000000000080000000061010000000000002000000015440000000006288000000000000020000000000000000000000000800000008408000000000d4101000000000000200000000000040000000000010000000084100000000001c20000000000000040000000000010000000104100
  | 8, 6 => 0xa8200000000003840000000000000000000000c41000000000024200000000021040400000008688000000000000000000000000002000000043040000000006a080000000000610000000001822020000000038404000000009080000000000e1000000000228200000000000840000000000000100000000d4100000000021a20000000000384000000000050800000000014100000000001c20000000000184040000000828800000000000002000000001c2000000000320400000000005080800000000e100
  | 8, 7 => 0x4000000001840000000000708000000000151000000000210200000000021040000000006a88000000000d41000000000000004000000021040400000000508000000000000000000000000004000000021040000000006488000000001141000000000014200000000001840000000000000000000000000020000000210200000000000840000000006a080800000001610100000000000000000000050400000000000000800000000000000000001a8200000000000840000000000b0808000000014100
  | 8, 8 => 0x200000000000080000000050800000000114100000000001c20000000004244000000000420808000000016101000000020a20000000000484040000000000008000000095100000000000000000000000000080000000030808000000000001000000000c200000000043440000000008488000000000c8100000000001c200000000021440000000000000100000000d410000000000000020000000048400000000000001000000000000000000000aa20000000002504000000000090800000000000000
  | 8, 9 => 0x18a200000000005840000000000508080000001151000000000000002000000000000400000004208000000000841000000000028200000000000000800000008208000000000000000000000000000000000021040000000006208000000000000010000000000002000000003840400000000708000000000811000000000000000000000004840000000000b0800000000000001000000008220000000003044040000000000008000000016100000000000000200000000000040000000070808000000006100
  | 8, 10 => 0x20000000048404000000009080000000000000200000001a8202000000042440000000006a08000000000000010000000014200000000021040000000000a080000000000000200000000000020000000350404000000000000800000000a1010000000128200000000035040400000000508000000000121000000000004200000000005840000000000a88000000000841000000000000002000000005040000000000108000000000000000000000000000000000004840000000006488000000000c5100
  | 8, 11 => 0x4200000000002840000000000108000000000d4100000000018220200000000384040000000000000000000016101000000002c2000000000008400000000082080000000000e1010000000000004000000005840000000002a08000000000541000000000108200000000000000800000000308000000000061010000000102200000000045440000000000308080000000000010000000024200000000000000800000000000080000000000010000000000004000000002840000000000b0808000000000001
  | 8, 12 => 0x1c200000000000000400000000000100000000000010000000000000000000001840000000000508000000001011000000000108200000000000000800000000308000000000000020000000218200000000000840000000002a880000000010d1000000000000002000000000000800000000308000000000000010000000000000000000002840000000000508000000000841000000000000000000000000000000000000000080000000c510000000001a8200000000000000800000000308000000000c1101
  | 8, 13 => 0x2000000000000800000000a080000000000a1000000000202200000000021040000000004a88000000000161000000000004200000000000000000000000000100000000d41010000000108200000000000840000000008a0800000000000002000000002c20000000001504000000000090808000000000001000000000000000000000484040000000000010000000016100000000002c20000000000000040000000070800000000000002000000018220000000001044000000000000008000000016100
  | 8, 14 => 0x1822020000000210404000000009080000000000e10100000000042000000000000004000000009080000000008410000000000000020000000018404000000086880000000000a101000000000c200000000000000000000004208080000000000000000000000002000000005040000000006a080800000000000200000001a8200000000030440000000006a08000000000000010000000000004000000004840400000000a0800000000084101000000002c200000000000000400000004a0800000000000001
  | 8, 15 => 0x1a820000000000000040000000010800000000000001000000012a200000000000000000000006208000000000000020000000000002000000000840000000000b08000000000d4100000000002420000000000000080000000608808000000084100000000001c20200000000000040000000070800000000012100000000001c200000000041440000000000308000000000851000000000014200000000021040000000008a8800000000006101000000000c20000000001044000000000050800000000016100
  | 8, 16 => 0x141000000000000002000000000000800000006a0800000000000001000000001420200000004204000000000420800000000016100000000000000200000000000040000000000010000000012100000000010820200000000284000000000420800000000000001000000001c200000000000000000000000508000000000d4100
  | 9, 0 => 0x40000000000008000000000000000000000000200000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000040000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_126 roots_126 9 s ws hint
  | 1 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 2 => checkCutEntry dom_123 roots_123 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 51 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 17 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 17 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 163 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 163 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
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
private theorem z7_1136 : ∀ i, 1136 ≤ i → i < 1148 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1136 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1148 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 z7_192)) (range_split (range_split z7_208 z7_224) (range_split z7_240 (range_split z7_256 z7_272))))) (range_split (range_split (range_split (range_split z7_288 z7_304) (range_split z7_320 z7_336)) (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416)))) (range_split (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)) (range_split (range_split z7_496 z7_512) (range_split z7_528 (range_split z7_544 z7_560)))))) (range_split (range_split (range_split (range_split (range_split z7_576 z7_592) (range_split z7_608 z7_624)) (range_split (range_split z7_640 z7_656) (range_split z7_672 (range_split z7_688 z7_704)))) (range_split (range_split (range_split z7_720 z7_736) (range_split z7_752 z7_768)) (range_split (range_split z7_784 z7_800) (range_split z7_816 (range_split z7_832 z7_848))))) (range_split (range_split (range_split (range_split z7_864 z7_880) (range_split z7_896 z7_912)) (range_split (range_split z7_928 z7_944) (range_split z7_960 (range_split z7_976 z7_992)))) (range_split (range_split (range_split z7_1008 z7_1024) (range_split z7_1040 z7_1056)) (range_split (range_split z7_1072 z7_1088) (range_split z7_1104 (range_split z7_1120 z7_1136)))))))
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
private theorem z8_656 : ∀ i, 656 ≤ i → i < 663 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 656 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 663 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split z8_288 (range_split z8_304 z8_320))))) (range_split (range_split (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400))) (range_split (range_split z8_416 z8_432) (range_split z8_448 (range_split z8_464 z8_480)))) (range_split (range_split (range_split z8_496 z8_512) (range_split z8_528 (range_split z8_544 z8_560))) (range_split (range_split z8_576 (range_split z8_592 z8_608)) (range_split z8_624 (range_split z8_640 z8_656))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 40 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 8 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 40 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282339903143726944445578561915453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [4, 11]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [6, 13]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [5, 15]⟩, ⟨.or, [10, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104888__k11_aux

theorem PEqualNP.Outside.V_meta_104888__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282339903143726944445578561915453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282339903143726944445578561915453440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104888__k11_aux.upper, PEqualNP.Outside.V_meta_104888__k11_aux.lower⟩
