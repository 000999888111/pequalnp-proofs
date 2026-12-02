import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128321__k11_aux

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

def dom_19 : Nat := 0xf000f
def goal_19 : Nat := 0x8888777788887777888877778888777788887777888877778888777788887777
def roots_19 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x808777708087777080877770808777708087777080877770808777708087777
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x88777700887777008877770088777700887777008877770088777700887777
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x8077700080777000807770008077700080777000807770008077700080777
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa055500000fff000a055500000fff000a055500000fff000a055500000fff
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa055500080777000a055500080777000a055500080777000a055500080777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_19
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (3, 19), (17, 19), (18, 19)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 3, 17, 18]
def r2sG : List Nat := [0, 1, 1, 2, 2, 19, 19, 19]
def mpG : Nat := 0xff
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_19.map (· &&& dom_19)
def goalM : Nat := goal_19 &&& dom_19
def NN : Nat → Nat
  | 2 => 3
  | 3 => 5
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xd92d69efd21d4b8202f6737b
  | 3, 0 => 0xd92d69ef7b147c0a29373b812468194f1d57fae2
  | 4, 0 => 0x2468194f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30003c000ca000a800080000ff000070007
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0xb268882
  | 3, 0, 0 => 0xb23319accd87623
  | 4, 0, 0 => 0x6c3
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 10
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 20 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x45ba6e2a2ad5d5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7f8e6e01fe01f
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_19 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_19 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_19 == dom_19) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_19 goalM u ys) : RunD dom_19 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_19 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_19 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_19 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_19 roots_19 goal_19 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_19 goal_19 := by
    have h0 : isConstB dom_19 goal_19 = false := by decide +kernel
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

end S_19

theorem low_19 : Lower dom_19 roots_19 goal_19 5 := S_19.noCircuit

namespace S_23
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (3, 19), (20, 4), (7, 5), (21, 5), (7, 6), (22, 6), (17, 19), (18, 19), (23, 19)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 3, 20, 7, 21, 7, 22, 17, 18, 23]
def r2sG : List Nat := [0, 1, 1, 2, 2, 19, 4, 5, 5, 6, 6, 19, 19, 19]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [25387937562624]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 3 => 8
  | 4 => 23
  | 5 => 10
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xee612ad4c463d07eb1ed2bef79c745a84e2dc74b46b215c5388998f728233522
  | 4, 0 => 0xf1a0e23ded56a3acd195d98ac463d07ec3e132b8c2c7ac77b81b42a1aec6463ca8acb96d7d35afa37638776c73d2cac565dcdb2a541eaf3a50e2f0cb4f46ccc44ba2125c41ed9eeb3e8364233276b03a247503291ac74ff211c09a29
  | 5, 0 => 0xc2772336bf0ce86eb9049c2f87f6a35c6de027f7521f5dd5435130c238fdb5aa2c857be21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0088f000f0880000f500f5ff0000f000ff880088
  | 0, 1 => 0xcc0000cc0088aa00aa330033cc00cc550055f700f7770077
  | 0, 2 => 0xff00aadd00dd440044f300f3ff00ccee00ee
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1240622a0c2039892832a0e66290c430188203
  | 4, 0, 0 => 0x1168d41056d41168a41154c41157341496d4149ac4115a842b4074895ed4116004115e040ada74115cd41140c42ad474
  | 4, 0, 1 => 0x308a04114074a88a04008a83114084014073114044
  | 5, 0, 0 => 0x4582daa22aded51156d0280455a90455b4eb51156d50156d3a0002280c022ac0822adaa5
  | 6, 0, 0 => 0x1156d4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 19
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xaabfff9f02000df47d559faa2aa
  | 0, 1 => 0xd0436baaeb8945dae9451ff55d55
  | 0, 2 => 0xffff6fb5042fc5fffffbe
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1f7f8201f038201f678201f7f820
  | 0, 1 => 0xe083820e6981c7f8e06591f7c7df
  | 0, 2 => 0xe69be7918607c7f8e3fbe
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
  | 3 => 14
  | 4 => 28
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xde3adff9cd02b7fbc808dc7cc66cb87594f307499356e34285bf512f84232d287fa60a114b1442b738fdb5aa1148de500facba49025dfbc8
  | 4, 0 => 0xfa59365bf5be4b03c6af4623bd2c45f3b98739f5a6dcdb7a960c0cc286d856a8796a89b47556034966d54a03623768e05ec464445885da2757e3edc8502e36474b941de34952240d3e04354f3ca2c1a8302a87e0187e48b013e0678d1261e3c9098cec75094a929604acb173002f8e5c
  | 5, 0 => 0xd0b7ba92b98739f59907ccfb8a1670c089d416e17ae2baa66874ab80155da402066c47c7
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x610000008400000410000100400000a1000000000104402008d1008003840200811008020040200400288003804200040288023040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x87636363543210
  | 4, 0 => 0xbbe99dbbc9ba9dbbbdcbcbacbba9
  | 5, 0 => 0x999999999
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_23 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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
private theorem z3 : ∀ i, 0 ≤ i → i < 8 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 23 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 7 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 23 → Z 4 i = true := (range_split z4_0 z4_16)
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
  scr dom_23 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_23 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_23 roots_23 goal_23 7 := by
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

theorem low_23 : Lower dom_23 roots_23 goal_23 7 := S_23.noCircuit

def isoMv_27 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27 : Lower dom_27 roots_27 goal_27 7 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

namespace S_31
def pairsG : List (Nat × Nat) := [(16, 0), (3, 1), (17, 1), (3, 2), (18, 2), (3, 19), (12, 4), (20, 4), (7, 5), (13, 5), (21, 5), (7, 6), (14, 6), (22, 6), (12, 8), (24, 8), (11, 9), (13, 9), (25, 9), (11, 10), (14, 10), (26, 10), (17, 19), (18, 19), (23, 19), (27, 19)]
def r1sG : List Nat := [16, 3, 17, 3, 18, 3, 12, 20, 7, 13, 21, 7, 14, 22, 12, 24, 11, 13, 25, 11, 14, 26, 17, 18, 23, 27]
def r2sG : List Nat := [0, 1, 1, 2, 2, 19, 4, 4, 5, 5, 5, 6, 6, 6, 8, 8, 9, 9, 9, 10, 10, 10, 19, 19, 19, 19]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [14392889640964]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 2 => 1
  | 3 => 18
  | 4 => 265
  | 5 => 1071
  | 6 => 1052
  | 7 => 210
  | 8 => 15
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0xcdb892d1
  | 3, 0 => 0xe5e96949e1e4e2a3b00ebb63852f322b7fb0c25f7814f0d953f0fa73514adeea4a3eefa4431555cf3ade85fc3a665a602ad9ed80295892bb206f1aee0fbb426e0fb93dff07b5e730
  | 4, 0 => 0x1dfc611a1df9d2481da872741d6fd9831d16a69d1c79a9e31b9076e71b2175671b1e8fa71aee3b2819fc89ee19fa892819931823194a318318f38c0e187ae584185ba12017402042171c00051588ee6b1546dda214e84d2a1425fefb12f50daa128a8f2611c9f44510d2c5481090092710824c650fc1eab50fb93dff0fa536fb0f59a48f0f1ac84e0ed09a300e89a7770e30345d0d7a710b0d04989d0c8fb9b60bd5bb070bc0e4440a9344210a3f9f710964c27808d8fe4e0870af37080a0a08072830e006efab0b06cc581406ca845606c293b7064d93c3063fd312062d455a061b757005e7b88d048717630478f36f03ceac87027b896301474cf100b76b02
  | 4, 1 => 0x4072d5d5405d16343f3b233f3e42f4753e4279643e0c95be3cde6b473c5a63dc3c3801683c24256a3c0e70203b8f7c2a3a2b153639ebec5239c7970a391012cf38ffa4ac38aa0ccf388615da36e554893600b4e83539927c3537651e34c18bec34b6b08c347a30c33399b28532ff130632904de1321b30cb3130a34e30a85b6a2fc063002f7254ff2f666ba22df5ab292d3fec792c6c64272c6643922c4e89e62beb6e352bd3a5372a2560062a03e58129067e442903da0928510df827e27bf926b70bfb26486e95260a0e3a2546cbad24e54df124b5ce01240b977023d8764821901e71204515881f86e17a1f84f10d1e8a42b61e2848051e23c63d1e1ae2de
  | 4, 2 => 0x74dbda5b746ad7247422d90473714b3e7214230e714fb21f7115cdda706953376ff584b86f5ee0916acf99ea6a1023cb6926a29b69000f1e68e9529b68657470681d2b9c671657fc661cca6065b78b2c64f97d1264969d2563ec75bd63898bae63759c3760a77baa5f88333a5c7e5c895a1d05d258fc04e458db99b3586091fe57c8ca565643ee4953b8b68e53b26309538ed6e352dbc3be4f6665ec4f1708c84e6202604e09cbbb4dcf409a4bfa97864a87bf5049d8cb89496e574549153f90490f591c48cf548a472d887b47248a6446b198bb46358be346166d8645c4140044cdd9b943ea741d42e0278642c074a7425152d54181003340c584b740b3a38a
  | 4, 3 => 0xcc69f966cb3fb3cdcae92677c898a601c16beb28be947e92b695c607b65fb57ab23aaf43ad1c2254ac5e48f3abb24a57ab533ffbaae5e442a7272384a5de851da4e644bca3ed229ca3ac5440a2a2dd419eabaf119ca335b79b457aa8991747a3962ef0cf95bd129894c4a9dc91b44123910466a48e9054cb8cb40fff8c1a0fa18b3f6df289caf61d886ada8d8815c1ca87df707e86a80fd586a213ee84e55017844c6a2c83d56727839af13581618c2e800733de7f5dd7ff7deae2917d9984da7d5bbb347d555ea57d02a2b67c1014627c06b1d87ba7ea467b8a61917b6936b17aefbe357ab96bf37a1520b87a0ae2ec78975d6b788b87a6757f820c74f3513d
  | 4, 4 => 0xff15cb61fd6b1c06f9eaf0d4f8f21d53eabb9d03e702f092e5e96949da0ec3b4d4d3f2ea
  | 5, 0 => 0x63dd9520629913e062058d605f6373b05de314805d12f6805bc3f24058d77880587ad8e05327cfa04fd45f504d924bd04d29d0904cd0e1704c0ac3004bfb48a04b1835004a912d80493067f0484ac0e047dbc550479df9704696ccc044269cd043e14fb0437cb1204298f1e03eef90b03e5817f03cd25c903bef12303a9abe603a2e9a8038ee03e03746fd7034b809b033f9c77030340ce02fc526a02c1b783027ca88d026fca83026b1b4b02693089026457c40258ef440257efe10254048601c9a47401c3791e01c11a8a01916760015654f000ee978100de3f3a00d0c29300cd3cef00c31b9100b76b0200a94aa800a900a400551d15002da95f002d451c
  | 5, 1 => 0xbe7781d0bd07fdf0bbdf3cd0baf0e790baed3530bae0bb30bab56430ba813df0b8e16530b6ac3df0b23c34d0b22e1fb0afe68350a9e9ce00a8768a10a687f970a0471f709f2859709d43ae409c6dc720997c940098536ba0983437c0964c27809530a880946200109336fda08fe4ec308f047f808d8fe4e08b4322308ab740d0873633a0871e9ba0854cf4e083a5e550821a2b4080a0a0808075e120806fdc107f0bb6707ec130907d3a88207c320a807976a34077e7864077788240768bc43076701230762764e07595a5b07568cfa0737476d06ba75b806869ade0680f3010680dbed067e218f06781ca60673b0ce066de701065cfa97064f56f5063fd312
  | 5, 2 => 0x1232bbd41232342e12138c7011dea02e11c9f445119d26c411972ef01188419a116372fd11545b1b115068d2114f6515114c03a011276630110ad323110078ba10dde62910ab80441078bbb51053e1371026cdbd10204f55100bf42f0fa6af0f0fa5b74e0fa32ec00f9501ce0f8edc840f7c24000f6982fc0f66138d0f6167a00f56984a0f2a57110f07f5500f032d040efc050a0ef1df6b0eb196f10ea2d6550e89a7770e3a05df0e1c80fb0e1a3a210df3a9c50dd271970dd0c8b60db8b9ee0d9ac8b00d97099b0d8fda210d62cf2d0d6248310d3f5f1d0d2c7a3e0cfe08090ceae4260cd98af70ca72e390c86071a0c47cfb70c2d7c4a0bfcb3fa0bef5118
  | 5, 3 => 0x19965a42197cc457193cadf218e2dfc618b4db1318b39d3218a1f7971896417618584d93182cc6a81822a5e81819006e1801e32e1801913d17c928de17c72eb3179d4339178b9d7417809eb817805c0017647b7917371abf1700040f16f86c2f16babfbc16b6fca016a626041699a6ad1682670c1662e82a163ea74115f7161115efee0f15e45b3215adc17715a603541592b94a157cd80d151b00d8150c1d86150aba2e1502474814d6776714b509a814a4bf51148391e21458c7e1144dd237143e5d6513f3514f13eaff3413c98c4e13ab92a913973f1e137d31381379a5ec135295a1134ea3f2133b7664133b05201325366412f50daa12d003e81241fcfb
  | 5, 4 => 0x2170e262215530f721394f36213693212119fdf02117f5f72107c4a220f749b820f3c963206605e6203ab87d203127f8202bceb3200d9b281ff6d7b61fec6aac1fe3cdbf1fd6cfe91fb411f61f7df61a1f2ea0fb1efae41a1eeb23f91ec00ce21e97d4311e9185a61e7876741e5358c31e4bea3a1e2529fc1e22a65b1e2271541dcb1c711d85073f1d81357f1d5f7f0c1d5c9ff41d59ef061d4d459d1d282fe31d27a1e01ca9fe301c9c38931c637efb1c605b421c5ed0671c4845121c313d331c0fffec1bd1cd3e1ba952881b9aecb41b9076e71b8521741b1b4dc01acadfe91ab622761aa5df921aa424b91a9f90a51a7521cd19f5bb5319f382de19c98aaf
  | 5, 5 => 0x282927e2281dea8727f201d527ef54dc27e632a927c1ba1d27acb3a7279f2ad227915896275075fc273e766b26c5fb3126b54792268fb5a82678a1fd266f55bc2649bcdd2634716b262941c6262762592612d48d25f67f4025dff55725c7380f257485252559fac825500662252dadda251dbc0c251c05be251927f82512880824a2c6422455d349244e9dae24263663242458ab2417bcf6240f742e2409778b2402ebe523d9918823d1077b23aaa9c523553e58232430f9231b8eea22dea88f22c4a10422a9a5ba226c79d4226b8ae22268bd59225486b522529dfb223e2a8122382b30221003dc21fbe75521e14c8c21b8d2f02198a64d21901e7121802535
  | 5, 6 => 0x30724e9730682fc43059554930524c3f30055ae92fe3d4fd2fe26f142fddef802fc274f02fc063002fbb68702fa326982fa2d3532f8a56c92f8660bc2f50c6d02f3b78132f1d916c2eed34062e2ae7a12dbfab3f2db9676b2d73b9902d3e590e2d2434d32d0a17ab2cb25e232cb1c2832caec4f92ca7ac082c3d7d432c309f382c126c032c123da02c09b5c42c01a8222bd1dff52ba31a8d2b8b1f332b7caf1d2b6c394f2b4eb6922b2f57be2b1f978a2af55afd2aeb54f52ab67d2c2a6358a22a4864a42a3ccd2129dc8f2e29730601296b7fa32958944b29511f46292999722903da0928f20dc728d0ea0128cae11828c9602d28a6ef3c2864ae0e2848cd43
  | 5, 7 => 0x39ed69a939ca53943988d5c339791751395df7ea392a8feb390eee8438f453ce38aaf868389f15b4387b716438780115386104b338474d1238268f4c380e9a803805b5af3775971a3770320e3756a0ab373d77fa371b7e30370dcaac36e716c536b59615364724a53634efd5363003fc36183eb335bf26fe35a8ef11359d03a435814d793537651e352deccf34efee5934e16d443481c0df347d1d463476ad5e342df674341416da3390b5453358830b334a8154334854273344786b33209dd232fc675632e8164f32dc15e032b550c731f7701b31cfc9dd31ce8f0631caf46a319431f3317c56a7317014a73147ad5c31094cfb30e11cee30cddae530b13aeb
  | 5, 8 => 0x429a877c428992f34263a5054246f1944243532241a50b5941998d384197e22841810033417aebd44134d8d54115c3d140e2ac3c409ee2bc4070f6f3403e9c33402859cd4020fed93ffb31c93fe6bd8b3fbc47653fb3b1923fb0e52a3f888f8f3f6c90783f6496473f4f968e3f41b5b63f2c52a33f24a6fb3f036dfa3ea50a043e5d382a3e3cf2853e0c95be3e0b40d53e0300bf3dd109ba3dc18f783d85894a3d61c98d3d3c2cae3d1b8eb33cf96d553cea09693cdda1863cbf068b3cbb63003c5ef4b73c4826593c1f065e3c1d744f3c00f8713bb5e3ad3b413ad43b2eb2493b24e76d3b0754ce3ac9b4113ac3e36d3a96f6853a956eed3a701a5c3a03a647
  | 5, 9 => 0x4fd748754ed383dc4e5d09844e1a257b4e13da914e0751904dfa1e074d6ebaf14d59bed94d43823b4d2dcd814cb6eced4caef5f24c822d394c803ef44c4ec2244c126d2c4bd516ba4bae70284bae31344b7e764a4b7770354b5c438f4b3d765b4b0e66f64af596294ac659724a2ec6d94a0f811349904e5e496e57454918d5da49153f904884d828487c981248319cc447f9091347f5d32b47e4cc1e47ae35c24771ee9c47523478472e25f74715e20246ed42de46c2a78d461f00e9460e4bb545cbfc5445656ed045434b64453d7ac0453d12634506c1594490cf4a4459ec894443eae7440b57ea43c499fe4372961242f79b5f42d6562442c00ffa42a4ecff
  | 5, 10 => 0x5cf63df05cd8e5355caa6e895c47c4385c13d1d35bf8a8195be2518a5bdfb6c45bdc26fc5b4c85795aad9f505a9d41275a8910fb5a77091c5a254c845a1269995a03685458f4640458ebfd9158abce93588f81a6584ce754580ab8e457e7ab53578bf333571c599256f8fd8156e0b18d56c7cdee56af85df566d9557566669d8565fe329563ebc315616288c56154f7955ab9ed85529d65e54caf8d8549c094f5493a543546fcb6a546d9606545a21e8538d5066537f314053178fc152ab341752826b35525f4de2523039ba51cbcbcb51c2faf0513c3ee05126c35a50e16de350d2d4e2509dba365080e16e50576578504dfdf0504593a75042507a503407fd
  | 5, 11 => 0x6a3db3b66a37a4946a02d9e469f4a52369f38d0c696606d96936b2e5692c34206926a29b68e9529b68c29d4d681d2b9c6791fc12677d9b4a671657fc6714db346709ffbf66e1cfc4665763616655290265d4683765a0038e65893fbb6505fd0664fd59d0646079f764545529642d3cd0642830f2641b25a96405c7f363ec75bd63c701a06344e096631049af62ffd8f462868bef624baf4661f99b7e61981e6b618abe446187d254617f65386115674d6013c82d6011294e5ff5f49b5fd5b8075fcc1e985fafe6cc5fa5288a5fa36db15f715f105f1c0caf5f05d2285f0520b55ef11e9f5ee962bd5e3d268b5e2a7e475de7774c5d8230c45d6265b35d39636d
  | 5, 12 => 0x7826d2a877f8607377cb8ec477c34b6c77a64943775c6d007755642e77229b8376c822e7761ec3d875fcddde75a134d97502a7c474fd352374f517be74b09efc74ad3d17746f1efa744889ff743f6e9b743d47637427337673de1a887362e9ee72e5a3a972ca8a6e72b8e86472b772b47252506f724724a472464e60720b936571cf029071bcec2171adcc85717713cf7115cdda70f165e570c3e9d4708136eb703e3224702f44f57025f9456f9555436f8d5ee96f833cd36eeb6aaa6eb898b66e9131596da8adb26d4fb36a6d4b7d3f6cc390316cc253c26cb275376c8bbfca6c66b9e06c52904a6bf2e9aa6b90097e6b7b1e686b6ad24d6a77d15f6a4029e4
  | 5, 13 => 0x8818fd1d87bc6785870a585686bd7334869bd964869a6c5e8651d5e685c9777d8547d22b85076bc184f6abfa84c85a95844489ed8420776d841779a383ede47883af337d834a411d82f41b9682a069fb8271f7c68155803680f3cb4e80e4085380e35e3e80a69d1e8076753180196a167febdb3c7fe3064b7fda77cc7f68a1647f50ba097f482aa17f25f60c7f1653067ef926777e6ee5ee7d555ea57d299bab7d21dae87c21be9a7c1014627be58f177bd83e937b73ac2e7b4539f97b3d81277b0167457ae05b177ad402c67a93cbe37a23d4f279fcd42679ec37d579e4a8187962e8c8794098df78d97d1278d58ad178cb212078c91c827879f44f782a8edd
  | 5, 14 => 0x9c03a5659bdb75589bc96b449bc8334f9b571c909b5379059b3d0b109a8d55249a3d95479a2f3f039a17e9d699c5a1299999b435998dde70998a53a4998363eb98980160986c262598135e5e97a91d639785e30f9769ff5a970c960a965eecfd95aea83a95252fce942d46d993f989f69396611192334f2a9216336991e56a9e916baa01914fd3f190f7db8290a38f48906a418b9054d44d8f9a5f5b8f154a5f8f1215608f10bc518f09cc988ec93c6b8e7f07338e00801a8de4c2598dbef96e8d8cf02b8c45de8c8c33a7a08b9b82f08b7f1d6c8b66ac3f8b3510e78ae9759c8ae6f9b48a2dd0fb8a0a4cba89e6cc978997eb3e888cfe00887f5fa988331151
  | 5, 15 => 0xc3a5340bc23be3c6c08256b3beef0a40bde4934ebda58c81bd64e80abb955d3eb608bf60b5317649b52c8509b4fc7f4cb41bdfa3b3d214bdb3c53155b37f3092b1afa5c6b10b18bbb0c1da55b0a2ec0ab0961e7db08ac90ab03da3ceaed66d90ae8412feae5d17beae1d32b0ae1a266dad284d7eac86f43dac64f21aaaf74025aa8b7b4caa82e7f9a9faeba6a941d0dfa8f0db27a8c14456a80c5a91a7a46ab8a6550caba651ab36a5c63bfca54ec0f6a4974958a4559af2a40946eea2f9515ba2d95851a1dc0180a1c7dad9a1c0571ea150decc9fdbd7c19f284ede9f2514b69ef4cfa09ed9e27a9e8850619e5e11fe9e1af63c9dbcbd009d954b739ca335b7
  | 5, 16 => 0xff3ee5daf90b1f43f516d0e4f483970ff0e1ce92efc2b2ffed6c5030eafdfab2eaecf489ea9d3991e9b13720e8e53afbe6d3d47be5d979d1e5295faee494ecd4e0841de0dfd4d026df91e2addf06cf26dd37445adae4f657da77df5eda469018d728fef8d5ed7a33d57c00d5d4d3f2ead3f9e05ad3855a7fd310e86bcec574f3ce6ff4a1cd8380afcc69f966cc1e6727c9e3bb27c968a193c8297a4ec6da0f2ec68565c5c5ebcb54c5a7f7bac50b027fc4aeab0ac43bc1c8c3b47802
  | 6, 0 => 0x5bc3f24059207060587ad8e0559aba105346cec0517f4bd0508c39b04ef4e1e04cd0e17049871030484ac0e047dbc550466e9500462b0d60449ba5b04362bd2042ea1fe0407a18803d1223d03c1d05603bef12303732ac50364a72a0360022503254368031131230309238102f13d2002b3f8ad02aa95ec02929a920280f063026457c4025ffa9d0257efe1022a06d201fab9ea01f2d05401d2924801c3791e01a403d4018674aa017db7bb0174bb57016ad401011fc83800f7b9a500eb0f2700e3120700d726f000d13ebc00cab9cd00c9441d00be97cf00b739ce00b2a15900a900a4008759c20080bcb5006d7ba20061e38c005ec42300247b98001d64ce
  | 6, 1 => 0xb04c0d00aedc22d0ae4825e0ae321810ac35b660a8a4eb40a2eeead0a0ab0680a059f4d0a03e2b509f7608009ee0e5d09d43ae409c96b1c09c6dc7209c39a7809b36f1f09861b93098022c7095783a30953e59e0932cf9c0904989008e4a38308cd2c840891cb200883d206087375550871e9ba086a275f08543588084b5626083a5e550839891f082f08e2080ea58f07ff066807c0faa807b800cd077681e00752e6ef074e0c27072d49cf0720d45507073fc50704084306efd96a06eb4e7b06e75c3a06c75cb906c3c3ae06c2d02506af72da06a134d7065cfa970658422f064797df0642b826064046d7063becaa06345db5063034fb0617768405f836bd
  | 6, 2 => 0x118907dd116a0928115a5cd5114f6515111ab21910f82fb010d691ea10c74a4910bb662510af3b90109582de108c470f10856b7a105287fc102cef5f1008f6b6100144e10fadb8550f6b00720f67519f0f66138d0f528fb00f456e220f0d310e0f0bfb1b0f0a69570efe6e230efbe7780ef61f850eb86e870eb06e560e5bc2b20e3a9bb30df4d7b40df3a9c50df068400ddb4a700dc4a3500d94723f0d85a96a0d7a72cd0d7846bd0d59fc0a0d1bbc8c0d11faf80d0757970cf0b1620cd5b6210cbcd20d0ca0bf240c94b33f0c8745c90c5fb18f0c57b3560c1ef7510be9d13f0b9ae2ff0b8848780b768e190b726d460b4e26ce0b12f7dc0b10335a0b057b35
  | 6, 3 => 0x16babfbc16b791a5168eb75b167f9671167e3227164932cd161ced5415fd83de15fb06b415e5c17715de514815d708f515b4877f15982d791575c3871573e5c4155987d9154f723015397972152a45d114e32b0914e17f6b14b338b414ac77a7148d04a9148c04f21469b9c61463a74f144dd23714392a991424f735141da2f6141be86d141bd5751417c37213fb74ff13f7c29313f6e81613f3e65413f0992913db48e613b95dff137a942a1359a394134855ed13399d161337f3411309aa7e12f83b3112b3f5a812b0b63912a81bdc128978f212864391123fed9d121ad4c9120ed02d1204a45a11f9edd011f3001b11c95e5311c7a37a11b0f68811972ef0
  | 6, 4 => 0x1e59afd71e50a10f1e3f79871e29e5df1e1fd7b91dfa34e61dedd7871ded542d1d87bddd1d85073f1d7f95801d65457d1d2e76dc1cd6d2541cd1c9521ca9fe301ca642361c9469691c6da9191c64bfeb1c3abc151be7e3b21bd0cad71bc286ca1bbdac021b9076e71b8933b41b8521741b716d8c1b4de6391b3ab03e1b21ea4c1b12d3491ae9aed11ae126f51aa843ec1aa6397b1aa424b91a18e8b71a0e1e011a0d760d1a017b3719c0731a196d8f16193e40b9192ad827192a05a918afb5b618a6615f1890e47d18907b5418906699183acace1826968b18212fad17f89e0017e28e2a17d8bf0b1794e343176b58e517371abf173153cf16f24c1216dbe4e8
  | 6, 5 => 0x26abf019268fb5a8267fe363267c5f24262f66e0260a0e3a25b71e3c25a6262e25832289256f68e0255a75d725500662251f76e5251e6773251dbc0c24e0452724df474624daf21d24d52ca6248060422463b4342441035624298d6924236c582404385c23d00b482396de95236f827522f7a82222f10c1322b7764922a99ccf225486b52243e269221be99c220d77ad21fbe75521c99be521c0536b21a6895d2150dd97214680d221394f36212704b4210ce16b2107c4a220e6d3f820ce5f4f207b5062204a8044202fbf56202bceb32024eaf41ff6d7b61ff68fd61fd31f2c1fbc84251f33bf081f0ac5081f0a85881f04f4641ebd8cb71e7382901e664bec
  | 6, 6 => 0x2fc33e692f9634912eb518e42e9aa8242e81b44c2e649efb2e2fcfe22df3ec172d7ff8962d5907342d2c60c42ce1ff0a2c9a21ca2c56ab272c1ec3872c0bd98a2be711222be4164f2bd1dff52bce8e692ba71cdc2ba0f3aa2b911d912b7caf1d2b571dd92b5546162b4eb6922b00d0ed2ab528432a905cef2a6807222a4864a42a1576ce29db3cad29d597f229c3318f29a354c329511f46293bda0928f3123128d3472a28c7924328c75bbd28b4a83c28ae69ed28a8ac5c2864cd182829bb3f27e4231227d1789327b9bfe127a93cf127a80e2f279c250d2795355427915896278a349b2780e5cb276dcadb27503e502749cbd9270120f126cf288c26b54792
  | 6, 7 => 0x39857f72397f991a3938a8d5391a552638d448ec38ce1df338474d123830ff1d38285db83824e1f737f17a5e376c07f43758a0b8375409433694aa3736920d293691b31d366dd775364af261364724a536407bc8362b343435d8ce3135a803f93571e9f43546ebef352d1679352342d834eaf03d34db8432349cbfc4349a0a603482e162347d1d463466de1434637c9f3462f9fd341abc953414ebf133d80d6533d168f433a39b283385d7e83315d7a832fc675632c040ea32b83323329985ba3294f1a63287c029325ff708321bd09f32073c1431faa9a731f2bf1e31add70e319e16b7319386a431255c9e30cddae5308f182f30848f6e2fd44b0c2fc72f47
  | 6, 8 => 0x442da84d43f9f7b943e9579a43d9974343664e29433e56724324b8bf430e50b542f73de342f19a6e42e0b5f642c00ffa42973adb4237b62b419101fb4182a548414df54c40c64b0240a6cdc940a33cfc4050bb40403e2e443fc1772f3fbdc28e3fb125f43f551b853f24c81e3f24a6fb3ed3abbe3eb4bd733eab5ea83e8a56bd3e8516a93e759fee3e4f75373e49a4933e0b40d53df8dc6a3dd853ca3daaf50d3da0d34f3d8944ba3d7199d43cf96d553cb171303c492ac33c2bf7d63c1d744f3c04d52f3bdd6ab63b6583fa3b2e37d43b1285923b0cbf523afe26c13ac6b7c83ac3e36d3aa316733a33b4c03a2d8c313a16aeeb3a07545339b382cf398e074e
  | 6, 9 => 0x51aefe8d5179a818511a87ca51044f8550e04cce50bd0fb95080b859505c1bb6500a7aab4f1921214ef6cc704ecdcc364e94281c4e54ed4b4e308bdf4dd79d914dd679274dc0d3ee4da435f84d18907d4d04593d4cf280764ce81bff4c97fd934c52d1e34bb75dea4bb056664b7e764a4af656f14aeff2e24ac220864a4868b349a10af3498510814951bd7a494b240d4923ac0348e1fe8f48d67def48848bcc4881335f485ea47e484ddcdf4847ad40483bf1c948319cc44818da8f472e25f7472670c9470d064d46ec4852468ab832466123a2461e5c88460e4bb5460b69b645d2b7cb45ccacdf45a46147456bffb4455d54a644ce56ea445f6f7a445df9d1
  | 6, 10 => 0x5c173e0b5be3b72f5b4bfdac5b3607505b1505705ae3dc4f5ad882045ab2d7be5ab0f8d15a7c895b59f696eb59bdc1af59bc7fc259b439b458f75aed58ef21d358c905b058c2679458b1525d588f81a6588a30a458618538583c7e2f5835482a581dd4fa581b9dca57f58c9057a41dad57889aaf577df090573f702c573d8064572fafd5565ea0cd56476d7b563ebc315616288c5600a1d655f861c055dd411155c6356e55ac9802556f7f5855304d3e54f4385d54a17c8f5497372e5493a5435431170a53fd9cbd53f9558e53b9c92353a898f1533d510453322eb453178fc153073e8652bf151252ab341752703f3d524d93315230931551e7c38651d491ee
  | 6, 11 => 0x6aecf1536ab67e1b6a54aee36a4fc4256a14ae51699d860d6983285f69809471693f61486925c4b468f6c7c0688409f1682968fe679d2b4c674d492866feb18366f5d4c366d7558c66d6125f66961f4366960ad566918b2f65e0e92a653ad06164f441c6649f63116464de7f640cb6dc63d7bfdf63534e51633877d86303c7f762ffb6df623f718661c0daf56169b13060f5265c60d83820608fbfdf608ae6596087b23d6081c57960519b68602924a86026fdc5602040336011294e5fdbe46d5fa977605fa419185f8bfe035f715f105f60a3c25ee962bd5eb2aebf5e3d268b5df775df5dc15d555d6197275d5e1ed45cf6ce0f5cd92c635c47c4385c318fb9
  | 6, 12 => 0x7ba6faa57b7e21997b064c997af0c72d7a776b9d7a61aa097a3466c27a0f4b1d79ec37d579c4fe5779829f04794059f17924cb76791d512a790fcc1b78f970cf783b8306782aa9117826d2a877c308897766c01176fde26376c323a67635c57e762ade47752a4aa3744ae4df7449aafa73eb4b3a72769650723393ba720b936571fb98f671c1b52371727510715a565f713d99cb713d109070909a58702f44f56fec7b066fe9a6886f8d5ee96f5d97466ef093736eb0a9986e708f1a6e4d28df6e45d9056e3b71716dfd2ce96dd999856da3b4166d889b0a6d5a53076d4da2b36cd4e45c6cc3fcde6c8bbfca6c652c6b6b9f6d9c6b4af4de6b1cb35a6b17bd38
  | 6, 13 => 0x8ea5022f8e878f0f8da3f5398d50b7438d4d2ee98d14e7978cb4ff0c8c33a7a08bfeab848bc476c98b4d05908b225d3c8aeec12c8a6eb9158a43345a8a3afb788a0bf74c89ed8b5e8998e6f2896ca201891f826689126773887f5fa987cc21bc87a6389387930d7b8651d5e6863508a88633466285bf69f685a091e5859a2d40855da74385505a0784c85a95837308228328a24d82ccbb3b829b50448270e16c8161e53680deb39c80af5cd1803e9f627fc2ee527f875d137f5f3d377f5dffb97f482aa17f1640d77ef39ffb7ed5a1507e5bd8737db714657da1c2f37cf1c5dc7cc1fbe47ca640777c464a557c43110c7c1fd3e27bd83e937bbbfcce7bac93ce
  | 6, 14 => 0xa6550caba6406267a5c63bfca5328e8ea522ce37a50043dba499a029a4689a66a40946eea3f67260a32a71e8a2f9515ba25fa3a0a252f922a07c35afa061532da034879d9f61367e9f5dd5099e37399c9dbcbd009dba99549da0aded9d7a49429ce61ad79ce1ba989ca335b79c15d86e9c03a5659bc8334f9ae6fee29aa4a8839a49d0579a1031c0999fe7bc998363eb99833cc898ee448198d8bf3f9878d25b97ac1aed9785e30f97454143970c960a97040e2e966c79cc95bfd2c3957a8dac93cce13892a4d7e892967d77928f8dbe924fe66492442443923bd70691ee814d910466a48fedc1748fe1f2488fa338c98f9b71b68f9a5f5b8f1215608ebad20d
  | 6, 15 => 0xc91a9387c7d33d9fc5a7f7bac5876883c32912cac274cb66c08256b3bf8e2810bedc8574bdf5a666bda58c81bd444366bd2f62d5bb3fec11bac393ecba6f202fba240f09ba1b872db98e8086b7ed3871b72246a9b617019cb608bf60b5d59669b53566ecb5317649b4fc7f4cb3f57f24b3ebbbb7b3d0d659b37f3092b376f07cb282b625b1e784d1b1afa5c6b0d6726db0961e7db07d5c4bb04ffbeab03da3ceaf059accae82de41ae77d74fae08a91fadc5e35fac55ac28ac484db6abe9507eab9c6f42ab671426ab397349ab0ca384aabbcf99aa82e7f9a9e39ea7a86fa7bda8091ed2a7b89cd3a79cc328a74f2970a6ff2d99a6f4b12fa6f2b07aa6e0e9ae
  | 6, 16 => 0xf994672af90b1973f6574dfbf12e937cf0061736efc2b2ffee22fab7ed6c5030ec8e4245ebd4ade8ea5995a1e9edf865e8bf70b9e59dc49ce0bd0580de0676fcd9b9e9a6d618137ed4e54ecdd42b46f5d1d7174cd058c2fdcc6047d2cc1e6727cbd2908acb739af6cadd1ad0c9e3bb27
  | 7, 0 => 0x1f436d281e525b981e50a10f1e2ba0b81e29e5df1e2551cb1d7d0e8f1ca9fe301c27b8bd1b9076e71b578f6c1b2ce8521b01731819d64832197d36ab18808a7e184e1a8e1843313c1826968b17aab85b1701e54115fb06b414e17f6b1463a74f13d00c0b13622b7013195c251301e52612b3f5a81288ee2a119c9bfc113bf8671070a54c0fdbc44b0e7383530df3a9c50d59fc0a0ca0bf240c6da9dc0afc43060ae759fb0a26f5fd0a03e2b509ad2c9f0953e59e0937a854083a5e5508211c8608088c3707d6cfc0078efde60755e2560752e6ef0728aace06271e19042f0bce03732ac503558ff10325436801d992f201c3791e00dfd255004cc024001d64ce
  | 7, 1 => 0x513ae4334f6731104e94281c4dc3a3e64cee56dd4cd0e5334bb75dea4ad7f59e4acb0bbc492843f747dfadaf472e25f744686d624428d30543e767d24237b62b4207508d41fd8d204188c1e540b192b83e4f75373e49a4933c94afaa39fbe7e938df28253523d7dd3467e4ca3414ebf1340a509433d80d653385d7e833445ff732ab7192329985ba327a6bcf31c1c2362f96325f2eb518e42e71161b2d2c60c42c56ab272c5545952c50a23e2c4f21532c0bd98a2b7caf1d2b00d0ed2a4d930029511f4628b679ec289999ce2822032927b9bfe12780884f260a0e3a25bdec56251e67732515df9724daf21d249ff5e022fed1a021c99be5202fbf561ff6d7b6
  | 7, 2 => 0xae08a91fabd556e2aabbcf99a8a88f5da7d24483a385b72da25fa3a0a252f922a1cb2f689e13164a9bd674b99bc8334f95d2cc119515d9ac94d5951792967d7792442443910466a48ee8f8598c33a7a0887f5fa987cc21bc863508a885d40fba85a091e584691f64839f2b3c807787027f95d5887f5dffb97f5bec7e7f482aa17eee0bb17e17e89f7cc1fbe47cab4ef27afb9d4b7766c01175ff193a748073fd7308fdf96da1c3b66d5a53076b17bd3869553660672bbb5b6410a77f62f72036620ace0861b03f6d6026fdc55f247df25c7e5c895bd2e1d65b18a81b5ab570fb58c2679458af978457f58c90573d806455e50f08551e732d545eb2a053b9c923
  | 7, 3 => 0xf75132b1efc2b2ffee22fab7eb6ff03dea5995a1dc66beb4d4e54ecdcbd2908ac33ee7e2bda58c81baa807cfb98e8086b6769e81b53566ecb41bdfa3af223068aef8a561ae36bc5d
  | 8, 0 => 0xb98e8086b41bdfa3a78f0814910466a47f5dffb962f72036599be9b23385d7e8202fbf561f16380d1e29e5df14e17f6b0d59fc0a09e2bbbd090d6eb4
  | 9, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xfff7f0f077777777f0f0f0f088887777ffff8888ff00ff00ff77ff88f7f7f8f8
  | 0, 1 => 0x8888ffffffff0000ff88ff88f8f0f8f8f7f78888777788880f0f0f0fffffff00
  | 0, 2 => 0xfffff0f0fff5ff0088888888ff80ff88f8f8f8f80000ffffff00ff88f0f0f8f8
  | 0, 3 => 0xffff7777ff77ff00f7f7f0f0fff0fff0ff88f08088007700f0f7f0ff00f800f0
  | 0, 4 => 0xfe00fa00ccccddddaaaa5555aaaa88883333ccccff00f500f5f5f0f0ff07ff07
  | 0, 5 => 0xfff5f0f0cccccccc5555555566666666f0f0f0c0f0f0f0a0f3f3f0f000ff00ff
  | 0, 6 => 0xf0a0f0a077777f7ff800f800f7f7f7f77777fffff8f8f800f0f5f0fff800f000
  | 0, 7 => 0xfa00ff008080f0f000aa00ffff007700f0f07070fc00fc00f3f3f3f35555aaaa
  | 0, 8 => 0xcccc888800008888f0f0fffffc00f00077770000aa00ff00a0a0f0f00a0a0f0f
  | 0, 9 => 0xcc00ff00f0f5f0f5888800000f0f0f0080808888cccc3333aaaaaaaaff55ff00
  | 0, 10 => 0xbbbb8888f0f3f0f3f4f4f0f077667766ff00fe00cc88cc00f0f5f0f00f0f0f0c
  | 0, 11 => 0xf0b0f0b0ff33ff33f0f0f000ff00ff0fffff33338888bbbbdddd8888cccc0000
  | 0, 12 => 0xff55ff5588dd88dd000000ff0f080f080f0c0f00ff00ff05f0f7f0f0ee00ff00
  | 0, 13 => 0xff88ff0000007777ff00fffff7f7fffff800ff00ff770000aa888888aa88a888
  | 0, 14 => 0xfa00fabb00ff00ff03ff0307070f0fc0c0f0f00f0f0f0808080f0f99999999
  | 0, 15 => 0xfc00fcff77ff777777770000fe00fefff80000cc88888800770077fff8f0f0
  | 1, 0 => 0xfc00f800888880808800ff00898989890f0f0707ff00f700ff00f000f080f000
  | 1, 1 => 0x88889999f0f0f0f700ff00f0f0f0f0f8ff00ff0adddd000088888800ffffff88
  | 1, 2 => 0x707fffff0f4f0f4f8f8000000ff0077f0f0f0800000ff88f0c0f0f0fe00f000
  | 1, 3 => 0x3333777777776666f8f8f0f0f8f8f8f0f3f30000f080f080f0e0f0e0fff3f0f0
  | 1, 4 => 0xff33ff005555ffffa8a8000088888880ff880000f0f1f0f133333333bbbb0000
  | 1, 5 => 0xeeeeeeeeffaa0000ffffffaafefeccccffffeeeefff8fff0ff11ff0099998888
  | 1, 6 => 0x55550000ffffaaaaaaaa0000ccccc8c8ffffaa88aa880000ffffccccffcc0000
  | 1, 7 => 0xccccccddffffff773333ffffff00ffaa03030f0ffa00fa00ddddccccffeeffee
  | 1, 8 => 0xccccf0f0f0f300050005ff05ff05dddddcdc00005555fafaf0f0fcfc0000
  | 1, 9 => 0xffaaff00ccccccc0ddddffffff00fc00f0c0f0c0c8c8c8c800003333eeeecccc
  | 1, 10 => 0xfafa0000444444440303ffffffccff00bbbbbbbbfff7fff7f0f0f0fca8a8a8a8
  | 1, 11 => 0xf0a0f0afffffafaffbbaaaafcfcfcfc00550055cc88cc88aa88aaaaffaaffaa
  | 1, 12 => 0xfbfbfbfb7777222272727272ffffddddccccffff555577770033003332323232
  | 1, 13 => 0x37373737f5f5000000f800f8ddddddddffff555555445544aa00aaaaaaaaffff
  | 1, 14 => 0x7777444433330000f0f0f5f5fafafafa03030303aa88aa880f0c0f0ccccc4444
  | 1, 15 => 0xeeeeffff2222aaaa33323332ff55000077447744f0f7f0f7ccccc0c0fe00fe00
  | 2, 0 => 0x8888cccc07070707a2a2a2a2fffffcfce0e0f0f0aaaaaa00222222220000aaaa
  | 2, 1 => 0xababababeeee88888888aaaaf0c0f000ffccffcccc44cc44ccddccdd77773333
  | 2, 2 => 0xf8f8ffffeeeee0e0cc88000011110000fc00ff00ffee000077777070ff02ff02
  | 2, 3 => 0x1111fffffffafff044445555ffffffee33333030dddd55550055ffff77775555
  | 2, 4 => 0xccc8ccc833223322fff0fffffa00f000fffffff0111111113333222200000f0f
  | 2, 5 => 0x33773377fcfcf8f8f0a0f000eeeeaaaaaaaabbbbffffffccbbbbaaaafffff5f5
  | 2, 6 => 0xf5f5f5f5eeee0000fa00f800ff00fa0055555577fbfbaaaaeeeeeeccf2f2f2f2
  | 2, 7 => 0xffccffeeff00aaaaafaf04040404aaaaeeeecc00ccccfffffffc0000f8f8
  | 2, 8 => 0xaaa8aaa800ff00fcf0f0f050fffff8f855555544ffffbbbb0505050522223333
  | 2, 9 => 0xaabbaaaa00002222000000ccfffa000000cc00ffaaaa2222dd88dd88ffff1111
  | 2, 10 => 0xfefefafaff00f8000000fcfcf0d0f0d001010101aaaaa8a8aaaaa0a0fffafffa
  | 2, 11 => 0x88008888fcfc8888cccccc00f2f2f0f00f0e0f0e00fc00f0ff11ff11ff03ff00
  | 2, 12 => 0x5050000cccccc8811115555ffccffff55554444aaaaaa8855775577ffff2222
  | 2, 13 => 0xbbbbffffaaaaaaa8ff44ff44fff5fff5ff00ff77c8c8ccccfefefefe0000eeee
  | 2, 14 => 0xfcfca8a8000007078b8b8b8bfffffff8ffff444433333f3ffafaffff00070007
  | 2, 15 => 0xf0f3f0fffffcf0f057575757aabbaabb22220000f3f3fffffafafaf000000808
  | 3, 0 => 0x888888fff0f0fcfc747474748888dddd88888a8afffefffeffaaf0a033373337
  | 3, 1 => 0x7070000aaabaaab54545454ffff05050000030344440000ffaa8888ffff0077
  | 3, 2 => 0xfff3fff3fcfcffffeeeeeeaafcf8fcf800001111cdcdcdcdfff8fff80000000f
  | 3, 3 => 0xffccffc0f0f0f3f300004444ccccccfffffffefeffeeffaa003300fffffcfffc
  | 3, 4 => 0xfefef0f0fafaf8f8fac8fac84444cccc0011001155555050fcfcf0f0fffff3f3
  | 3, 5 => 0xfffffffabbbb3333ffffc8c8333333ffffffff55ffccaa88fffc0000fefe0000
  | 3, 6 => 0xffccff88ffddffdd03030000aaaaaaa0004400440033ffffaa88aa0000000c0c
  | 3, 7 => 0xffeecccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x2002
  | 3, 0, 0 => 0x18703660803854c0a040d180c0419301814306170b054c04040498502612300814146110803cc1c0d06180816053010281260803818c040502180c04003
  | 3, 0, 1 => 0x40505187c3c1d3
  | 4, 0, 0 => 0x70d468154018086609407070641540700862154180142a124040bc5c2d4070080a2c40700856064010a82a124070a42a2840709c0a154010144c2540101448234070880a1540700842064070800a154
  | 4, 0, 1 => 0x103c124641a9142a124071100a0640f8080a43407108821540105480124070fc0a154070547c284070142a3d4010842a124070f076064070e872154010145c384070086e064018080a364010145c254
  | 4, 0, 2 => 0x18e80a4d40701c04064018080a52407008a2154070082a504070742a2840713c2a094070089c154010149a0a4070082a4c4010142a0440104c96124040bc5c4940112892094000080a043071200a474
  | 4, 0, 3 => 0x70ec2a284071200a594010149424401014b057407008ac244010144a154070080a06407008aa4740b8780a0640712042154070080a544010142a2340400c38134220142a1240e034261240714c0a154
  | 4, 0, 4 => 0x70080c644040083a154010142a1240701484064070082a634071880a154011040c12407008c21540701812284029802a12407008be15407178ba154070440a06401808ba4d4019700a1542d8080a5a4
  | 4, 0, 5 => 0x29082a124070080c71407014e0284378080a6e4071b4ba15401808d8054071ac0a1541d0140c1240a0142a124041a80a15407008d20940183804644070080a684088142a1240719c0a6640b8702a654
  | 4, 0, 6 => 0x70086e7a40707026794010401e154019e004054070148e77407014ec154071200a154071d40a064010141e4b40f8780a434018080a744279cc2a124070402a284011740c12401054c8124070082a724
  | 4, 0, 7 => 0x70082a834072080a1543a8142a12407204681540700900064071700a1540884c0a12401014084d4070140c7f407034041040f8f00a434071f80a7d4070081815401054e2124070142a7c4019ec04054
  | 4, 0, 8 => 0xf8088609402934506e401808201544405c3815402854fe124409142a1240721c0a15401a040a864018383c054010b870094070150a064070080a84401014660a4070780a064070085809407008aa154
  | 4, 0, 9 => 0x180826454368142a924012442a124072400a1541e0142a12401870de054070080a8f4070091c154070140c8d407009181540722c0a1540f0142a124010151424401015126e4070083a154070f00a064
  | 4, 0, 10 => 0x18149a2840700820154070092c15401a540a28420854501240285528124070080a70408854121240124c2a124010f80c1240101486464070142a284070140c9440700926064028551a1240b80c04344
  | 4, 0, 11 => 0x18080a0a40b8093615401809344d40700932064010ec0c12407260041540700854154018080a974019bc04804070783a1540f838041d40704420154018080a894010740c124072040a064070550a3e4
  | 4, 0, 12 => 0x18c00a4d4010149a6e40101470a140281850124070780c094010144aa1407008264b401015409f4012540a6e4071f8ba064070d48a154070080a9e401a740a28401809380540717934154070142a184
  | 4, 0, 13 => 0x7014c01540405c3806401014920a4012680c1240aa1412124010400c124018080aa440103c7c46401a8c049a40f8080a0f4070f00c0944403838134070f07615401014086e4012642a1240700944154
  | 4, 0, 14 => 0x70082a714018142a8d401809120940193412284018080a044018080a4d40101458124070083215401014b2a64100142a124070080a0a4070d468064070080a15401838400540701c04154018080aa54
  | 4, 0, 15 => 0x18080a33407008aa064072080a064071700a064358142a124070080a0440302450124041a80a064010149204401014666e4072a40a154070080aa842da9c52494010401e4640186c040540f9a804054
  | 4, 1, 0 => 0x88402a1240aa147c124070783a06401014e012401aa804054010142a0a4000080a0a301809264d4010141e464
  | 5, 0, 0 => 0xe0340a1509283804055a85541c055a12450a020291c2a125598080a2e5928202e1c24a85562b0010145aa0e012682a2d507008baaf0aa8395c021b8554000e100142a8ad070080a065070080a1537283804ac028555560e0105412a17010140c435
  | 5, 0, 1 => 0x7009800503283804055f92557c0e010142aa6f010142a125010142abd09283978020285556c0e012682aa0e010142abb50b809362e24a8382c051712541cba02abc2aa08018700a155070080ab924a83970020a82541c02028556eab60111d6a095
  | 5, 0, 2 => 0x5883804cb0aa839880565125404050a84992a0e0101590155070080a152328001c022085501c020a8258ea0e013185c495070080a1562a838740516a85588051712424a170700868065070080ac316a83804050330941c020291c5aa0e013040a475
  | 5, 0, 3 => 0x70140cd6142838044920a8541c0202855aaa036a0080a4950700826340aa839a6a1048a141c02029253ea0e690080a06507070040503283804d11712541c5e01015a0a0e678082a095070080ace0aa83804211712541c0202b342aa0e660145c2d5
  | 5, 0, 4 => 0x6f009ae050aa80c04052c0b541c020285458a08070085615507374040550a83804dc1c85541c021712480a0e01014ccdb50700854da24a838040512019426050a8a024a0e010145cd95070080a49382839b0020281956c026b8142aa00070080a2c4
  | 5, 0, 5 => 0x58814b02d1428080ae324b1d41ca30105412a0e010145c065071100a2e16a8000405170951620202961c4ab3010145cb55018085cb504a83874051734d404050ab8424a0e5a85412285070a492a11428380a49700a141c11028548ca0e6c0082adf5
  | 5, 0, 6 => 0x7008ba2d50a83804370a81941c0202abc0ca0e01015d01550700820490aa87c1c05030a141c021bb685aa00010145c3840180982050aa838042e0ab7d41c02738142aab6070080ae6501015a0a10928001c021b81901c0202925caae40101514495
  | 5, 0, 7 => 0x7014921576a83874052c05541caa010142aa0202bb1ac1255b03804376d2838045d0aa2541c02510b892a0301014928955b038042a0aa8390205248195d60202add42aad010142a125072040a1526a80c0a49268a141c0202855d4a0e01015d2155
  | 5, 0, 8 => 0x7009ea050aa809e8052384941c3a02855e6a11010142a125018080ab526a80c1c021b855404340281824a02028cc0c125071780405032838042e793c541c0202bc00ca0e010145aef5018080a4d37283804ee02855404991712424a0e1d0e492a15
  | 5, 0, 9 => 0x72e80a2e69a96d4e0524bd941c02108545aa0e6a0080a0650f838043402a8080a581204956c0e01015dea5b010142af650007c040521a0385c06048a1404c00285424a0e0101586495070080a4724a8385e02170b5404132285424a0e011745cd35
  | 5, 0, 10 => 0x10140ca109282006020981541c0202925faa087e0145c2d558838ea0524a83804050abed41a020981424a0e06809f4155070089c050aa87c04050a90d4060202be492a0e0101514155073707405032839f0056512541c0202b5942a0e010145cf75
  | 5, 0, 11 => 0x8203998050aa80a062e2484941c02029645aa0e014082a095000380415262038045d2c055406020296092a0e02856022855880980056828080aca0940141c02028985aa0e010141e155070080aff0aa8149e490a849474051734024a0e010142afe5
  | 5, 0, 12 => 0x70c00a490aa8388e49048a14040524c2024a0202c1c2a125070149a06142838042a2485541c05741082aa0e01125424c5000086e150920386a050ac1954e051712424a0e5d014b01550719cba2e16a8001c022705501c0202c142aa02741042a125
  | 5, 0, 13 => 0x14305c49092a040a490a849422051705424a0e0109142095010148eb561283a160202bed40aca248a024a0e011582ae15070080b0a0328086e4950849406026e0149aa0e0101512065070089c4950a8380413029b941c0202c242aa0202abc2a125
  | 5, 0, 14 => 0x588380a493fa83804e30a82541c3a028b9aca0e880145c4952f0080a1509283804051743d42e0e010e42aa03070149a285070080a4977a83804475a82541c02658b848a0e010dc2a2d50707004c10aa83804058705541c02171ce1aa0e010160e2d5
  | 5, 0, 15 => 0x712004050aab5004050a84941c02109242aa0e010142b145010141e122328b82a091404941c0202be40cb13028b89212507008260523283a24020285556c0e010160ea0e3f0080c09501838040544a8386a055a85541c020281a22a0e010b602095
  | 5, 1, 0 => 0x145c0a1509283804058b05556c0202b209aa0e010162a15500038040503203804051312556202028b57aa02028182500507008be2e69a838da020281941c02029600cab1070080c095070085ce204ab7074050a84941c0202bca02a02028549a435
  | 5, 1, 1 => 0x707004130328080a2d5084941c052785424a0e028ba1a285010b8822d092838ce5d1712541c022e8b9aca5b01015a6f65070080b1a0aa83804050a8194000e01055be80e010140cf35018096a1504aad804051746541c020296492a0e010145d185
  | 5, 1, 2 => 0x8e03804050aa8080a49269b941cb8012642aade070080ada5010142a8909285c04050a99541cba028b9aca02028554cb75070145c4216a81492061404941c35028b80ca0e010e4931b50700892a16fa8142a4d1404941c02159242aa030f8080a065
  | 5, 1, 3 => 0x10ba1a090928080ab503049404051734c24a0e0117c92a15070080a2d90a80c1c1c0104d5620e0285450a0e408142b205070080a158fa83a3c02028554040503048dca0e010145d1d5070080a4983a8380ad3808a14060e010142aa0e011585c155
  | 5, 1, 4 => 0x928080a150928382a06048a156d24028b96aa0e2e0080a155071d5b8050aac101c020285556c020291d4ca0e408142a12591838040503283822051712541c0224c0412a0e240145c155070080aca69a8380405034894000e030245080e0e0142a795
  | 5, 1, 5 => 0x701658151428380a2e958a1404057428600a02173a08300595038045d0aa8080b295084940405030488ca0e02bb02a28575838041504aca01c020285541c0202855eea0202c9c92125070080ad39328080a265ab09404057c85424aeb010142ac25
  | 5, 1, 6 => 0x5b2040a2e5aa83805300285541c027d0b82aa0e010dc932f5013d00ada09280c1c15048a141c1e010140ca0e014b80a155018080a1532a838052d5a85556202029257aab6570085c09501014b01509285c060202935562020a82424ab00101492c95
  | 5, 1, 7 => 0x70080a2e99a8380532028b941c020a8cc12a03010145ca655b0096a1504a8380a15530a141c0202ca642a0e538a45c495010b8924109283804059885541c020291cf4a0e2201492155010145cb561283804050310d41c020a825b6a0e0e03426495
  | 5, 1, 8 => 0x7009d82d04a838042e249914060e0101486a0e010142a365074d00a4724a8080ae80304941c02028545aaeb7e0080a2e5000440a150920d40a2e0a84941c0202819eca0807008ba065013700a060928089241838495620202961a0a03010149a065
  | 5, 1, 9 => 0x70080ab416a8080a159104940015048a02480e228142a285070082aa104a83a6e050a8a141c059b05450ab6070080a155011745c2d092838040524c8541c0202b4c0ca0e1a8145c2d5074d40a2e1228380a061404941c5c028b82aa050a8a024c75
  | 5, 1, 10 => 0x5b0080a2e5028080b3b0a84940a2e248f424a0e0f0145c065070085c151f2925420914049404059d05424a0202b8cb01559c83804050aaae80a2e1684941c48028b542b23010142a125010142a129c2814b0491432541c0d0101812a0e010149a6e5
  | 5, 1, 11 => 0x742c04cb122838ea051743d41d34028b85aab101014b0065070080a4d23283804059485541c020289202a0202926801250700826053ca8000a420a849004050a84a7ea0e9f0080a155070080b3d0aa80c1c0d0102541c020285678a0e0a8b412285
  | 5, 1, 12 => 0x70145c241428386a050a8194b60e01015a0a0e012e45a095011140a0f0aa838040516b814000e1a8140c8b1010acb0495a103804050aaad81c15048a140a492128424a2e2490882125010142a430928080a0f03049404051735824a0e014dc2b415
  | 5, 1, 13 => 0x70080b4750a8001c480285501c05171268ca03010149a2d5010b8924c0928380545170b541c027612412ab1010dcb0495018080a0f09280d6002028556880e408142aa0e350080a155010142af609283804051750d410022e85424a0202c3424c75
  | 5, 1, 14 => 0x70148e15142d201c02028554100e368142aa08018082a0951713c9209092ad80602029354042e1202424a0e2401492a15070080a4753283804055a1254060e1a8142aa0e013e80a155070083a2e0aa838780517019404056985424a0e010a45cd35
  | 5, 1, 15 => 0x19bc040517283874052481941c02028569aab6a60080a2e5070e80a1526a8380a4950d2d42e020281824a0e010b82af15070080a47a0a8380a0f0aa1541c0214ca542a0e014b45c2d5070080a2e3d2838ea051712541c0202d282aa0e01016922d5
  | 5, 2, 0 => 0x18080a155328006a050a8491100e012682aa0e010a492a1501124821509283804050ad394040571c358ea0e01054126e5010156a156128380a15143254b60e010140ca0e010140cd650700a6e0523a8201c1c0985541ca9028b892a05170550a125
  | 5, 2, 1 => 0x72040b510aaa202e02028554000e2e0142a81f070080a06507540040503283960020289141c02028ba9ea057185450125040088a050aa8380a492105541c8102bb05aab101014b02d507009724904a83804155b825406024a81492a02029241ec75
  | 5, 2, 2 => 0x18080b360aa83804050ad5541c48028b9aca0e01551d82d5071700a4950a8085c496f84941c0202856a6a03010140c125073300a2ea928380ad0508a14040524af592a0e409145c49507008762e0aa80c04052493541c020a8248ca0e408142aa15
  | 5, 2, 3 => 0x70780a150328380a2e24d6941c0202bb048a0eac8080a155070080b4924a83ab0051712541c0d010148eab60101594125000383c0503203805570285541cba029240ca00070082a3e407360040604a80c04450285541c020291de4b44075580a155
  | 5, 2, 4 => 0x70092a05032838055c24a854b6020285424a0202855ac1250183404052c28383c051712541cc00285450a0e012bc0c0951d0149215092839e805238a141c0202c3592a0e01015e4c950138c920963aac41c021b85541c021701812a0e010b8935b5
  | 5, 2, 5 => 0x38780503207c04050a8496a0020285424a0e010149a0650700abc050aa81493011404956c02028554ca0e010a42af65040705c499028380a06508a1562020296092a0301016ba1550b80d02050aa83826350281941c020e8142aa0e010142b015
  | 5, 2, 6 => 0x70080b2c6d2838040f0a825574052485424ab6010166c15501838040526a8380455173595b0020a82424a02029264c1255b0080a0609283838050a995404058492424a0e1e0142a06501838263502a8080a151990d4000e010742a803070092a055
  | 5, 2, 7 => 0x70080a247928095e15048494066f010142aa48028b85a125070080a49332839b00202a7d41c0224a85e2a0e011b00a155000142a85092000066f01015162582482450a0e3a81492155010142b5f09283804056831d41c1e0281886a17070142a8d5
  | 5, 2, 8 => 0x38043b0aa03970020281941c0202abce0a050aa84501259503804cb0aa84c6a050a84941c0202b6a82a02029602a6e5070080b5d12283874050a8496c00e010142aa6d2e8b892125b00080a497b28092a050a84940aec168a024aab070080a065
  | 5, 2, 9 => 0x70080a47122839b0020291d4000e01018128b10729c0a49507008ba2eb1283804580302541c021b8b848a0e010142a745070080ad380a83804050331d41c020e85486a0e010bac2095070080ae250aac5600202891404052481824a02028549a125
  | 5, 2, 10 => 0x18080a5812280c04dc02ad556c0e0136812a0e012740a065070080aec0aa8380405b30554042d5082424a0e3c0080a155070080a15b2a838052d24855404052c0b592a0eb20080a1550700934af0aa8080a2eb184941c020a824f2a02078547c125
  | 5, 2, 11 => 0x70086815832ae004050a8495100e0101512a0e010142aa655b2e80a2e5aa80c1c024e81541cd8010a82aa0202b8c48125070080a15b42839020523925556020285424a0e010142b675010161aa1092815d849140494100e0124c2aa0e3d8080a155
  | 5, 2, 12 => 0x70080a3323283804dc02d894da020a82424a022c05412125070080a0609283ad6020285541cd801015dea0e010142a7d50729c0ad350a8080a150931d41c020285682a0e010140d205010156a1521a8080b6a248494060e0124c2aa0eb48e80a155
  | 5, 2, 13 => 0x700820050aa8380405175b941d6d010140caeb028b96e285070142b2214283a980202855556020291d6ab44012540a155075b004050aa8080a58078554040595a8424a0e0101886095071b40a1532a83804059b05541c0202be6a4ab1011257a095
  | 5, 2, 14 => 0x1015c61563a838fc020981541c05248551aa0e010161a15507008932104a8080a068084956c020296048a0e01014e015502854501223283804050a92d41c02028553ea02171247c125070080ad680a8380405b7a7d41cf86e0142aa00070080a704
  | 5, 2, 15 => 0x70080a4911aa201c1c0285541c81028540ca0e01014e1225015c40a150928001c050abb5006050a93450a02028bac41250000c040544a0001c810281901c0202856e0a00018149a284070080ae30328380a15218a14000e010402a80e01015d8d35
  | 5, 3, 0 => 0x68080a122328380405ba8554060e408142aa0e0101656155070800a158328380499170b5562b6010149aa0e010148e155018080ab5032838040523dbd6e80e010142aa1f070f00a065070e80aec16adcc1c020281941c0202856e4a03010142a895
  | 5, 3, 1 => 0x283c2a280928001c300285501c02bc8142aa0e010142b78500038042a0aa0380493248556880e010140ca0e015dc0a1554400c040526a80c04052c055404051228424a020805424465070080a1564a85c1c05030a1406020292466a0e010142b765
  | 5, 3, 2 => 0x72ea6e2e24a83974050aa8543e0202854dca0e0132c5d7c5070080a06bda8381a5e0285541c1c378142aa00408142a124072e80aec16a80c1a020293541c02bd0142aa0e60c900a1550703404153228080a2d808495620e01014b4a0202b8c2a125
  | 5, 3, 3 => 0x7008680503283804051981941c020292700b23018080a155588080a58a92838057f17125404052483c8ca0ebf0080a15501014b00621a8080a2ebe8494060e0281850a17010142a4355b35d740517287c1c021d855404051738824a0e01016102d5
  | 5, 3, 4 => 0x734804050aa83804052c8555d60202ae56ea0e538145d295010145cb51c285c0a151404941c020296048a03378080a4d50b83804340aabac1c48028b941d81010142aab6072040a1550700826450aa8080a2e12ad55100e0104c0aa03010148e4d5
  | 5, 3, 5 => 0x70080a06c2a83804055785541c020292708a0e0101572d650f8380a151428080a15269b94000202934dc8050a81850125070080a2ec1a8380a4f2485540005030a02480ec10080a155070080a0650a80c1c021a0154060e0101466b44010142a125
  | 5, 3, 6 => 0x70080a0f23283804cb175894060d518080aa021a0142a125010142a3309285c04450a849562020296256a17018080a8650405c0405032838b8050ac81406050a8a024a02228140c125588080a4911a83804150499541c020283cdca0e010142b1b5
  | 5, 3, 7 => 0x70080a247b28380405c385541c028b8142aa0d010140c1255b038040593a80c380202935404050aa8424a02c30142a125072bc2a09142838380d0985541c020a8f824a0202bb05a1250003888050aa05c06020281941c020292892a00070701a134
  | 5, 3, 8 => 0x71f8041504a83804052d32541c02028b9a6a024d0b892125b98080a2ec5283804992485541c0202818dca03070080b065018080aaf26a808202e248494060d0101424a0e010142b21507624040517287c1c0d0101541c02028b542b88070080a155
  | 5, 3, 9 => 0x70080a154ba85c1c1c0101941c6f012002aa0e010145b40507008263403280cb60202855562020296048a020283c2a4d5070080b2950a83804056401941c02028188ca0e100145c495070b54209142af81c020281941d50010148ea0e928080a155
  | 5, 3, 10 => 0x101492bd11a838040569c8541c020291c9aa0e010142b385758080a2e5ba8080ab92484941c020285644a0e6c0080a665010142a12372838049a0a9354042a1712424a0e148b8922850187c04050aa8385cd3048a1404050ac1824a0e010140c2c5
  | 5, 3, 11 => 0x70080a1521a83804050781942e1c0105424a0e010145cd65018092a050aa8080a0f0ab1d41ca71492542a1c010140c1250000c049502a07c04050310d41c0202cec2aab10101494495072740a15142838049c02855404056405424a020285424465
  | 5, 3, 12 => 0x5b0080aa050a83804051763941c2e6b02450a080b870921555b0080ab580a8387405176354060e010141ea88070082a095758080a2e7428080aaf030497180e010142aa0e180142a4d5070080b0d63a80c04050a93541c020285716a00018080a4d4
  | 5, 3, 13 => 0x10145c4912a80c1c020281940602028558ea02028b96f005a10080aa050a8380405248b1404051712446a0e010142aa45010141e150928080aff0a84956202029602aa0e51809341550703404930aa8080a4d0310d42e0e010140ca020291c92125
  | 5, 3, 14 => 0x10142a0609287c04052490d4da02228142aaad070082a095000080a060920080a26248494b60e010142aa0e01014b4155071f8043402a8380405033dd40405172d4dca080b838381555b0080b0709283804050ae3d41c024d05424a0e010402a125
  | 5, 3, 15 => 0x70549a0914280c1d910101556c020285424a0ec88080a065071a8040503283804050a93543e0e0101486a0202818861255b03804050328080a498384941c020285720a03010142a125010145c49092ad80405762d5404052512592a1f070080a155
  | 5, 4, 0 => 0x7008aa2e24a8001c0249855006020285466a00018080a334071700a2e24a83804050ab1d722020285424a0e0d8080a155070080ae312285c1c5c028555625b010142aaab070080a155010149a12232838041544825404055a8556ea0e02e4892285
  | 5, 4, 1 => 0x18080a1523280c04052684940602029616aab1010142ac750f838040526a8080a4d0304941c15048a024a0e01014aef650b8080a1537283804995785540405078548ca03580080a495000080a0f23203804055aa7d41c0202892f6a1f010140c125
  | 5, 4, 2 => 0x10170e055006020293466a0202cd82a125070080aaf1628080a15095a141c0202bb05aa0e010142a335070080a15c9a85c04050785541c0202cd80ca0e010142b7b50003804990aa0380405032995560202cd82aab6010156b215
  | 6, 0, 0 => 0x7008ba2e24a8581c02029616a1560003974051705541c02bd0145c4960730648051712581c02029242b4160003804cb173c941c026e0145aa160003804050a9b95c80e01015d8496070080b951712581d0b01015d8496070086e2e6d12581c02ca0145c496072b804051705580405718b892126
  | 6, 0, 1 => 0x3804055c9255d602028b85a1260003804050aadd4000e010dc5c2d55b03804051709181c02029240c126568201c02028558000e010156a1555b0381a020285581c02028549a1260700842051712580081028b8921250101492150931d81c02028b9a0f36010155e2e0a84981c0202b4c2aa16
  | 6, 0, 2 => 0x58809b8052484981c02029256ea16588080b361712581c020289892c26000380405238b541c02029256aa16070080a2e24bbd81d97010145c496070080aaf170b5800022485412125070088a05248559bc0e6c0080a2e6016580a2e2484981c029b81492156070080b362485581cba028b892a16
  | 6, 0, 3 => 0x38040524a7d56c02028b96a4d60003838020281941c027a01724496075f804051712581c02b481594496072e004cb171258040524af5421260003804211712540569028b892126000380405640554000e010142a46507009b8051734d81c02738145cd360b839b002028559620e0101492f66
  | 6, 0, 4 => 0x5b039020517125a16020292424c760005c1c1c0105541d0b010145cd062d838040524c0581c1c010142a06600039b0020281941c02248545a0960742c040569a858040524a8424c960700826050aa8581c5e010145c2d6070080ac824a85b3002028b892126070080a2e0aa1981c02028b9e02d6
  | 6, 0, 5 => 0x3804051701941d0b010156a156070080a261712582e0517124501266f03902051712582e0e010155e1560700b28056d12581cd8010142a066070080a2e24b0981c02028b8b00660742c04cb173c99100e01014921560736004056d0b596c0e010148e156070080a2e24e6581d81010145c496
  | 6, 0, 6 => 0x70080a2e6b6299b0027a0145c126070080b5d2485582e0e4081492156070080a2e0a81996c0e6c0080ada60766804051712581c02028b9b42d6073707405170b581c02028b82a7965b03804490a82582e0e0e00892a16000080ae324b1d41c026e0e492a16073500405170b581c026e014b0156
  | 6, 0, 7 => 0x338080a2e1684981c0202abc2a0660183804051205581c027381492a1601839b0020285581d91068080a156010145c2d5084981c026e0142af360736004f402b2981c02028b892246076080405171258060e0e0080a156000380405578194b60e028b8922860003804057405541c0517125ac286
  | 6, 0, 8 => 0x1c3a028550060e010145c156758080a2e2484981c02028b96ad66070080b9c17125b360e010145c496073d00a490a8a19620e0104c0a4960736004372485595a0e01015b4496070080ae824a8581c021b8b8b0496070085ce824905800b1580080a4955b0380405173698000e0126892155
  | 6, 0, 9 => 0x183804055785581c0217124126560003804052392541cf45d0145c156071780a2e24b8581c020285424c7655ad80405172d5804dc028b9a0126070080a2e24c6d81c021b8b892156070080aaf1712581c02028b96ed66070080ad350bd981c020291cb049607009e80569a8581c02028b893076
  | 6, 0, 10 => 0x7004050a84941d0b013700a1560003804150484942e02228b8921260003804056b2855620202cb0b0496070701a052485581c020291c92156070080a2e24e758040517125b6126820380405170558100e0e0145c156070080aec16b5981c5c028b8932060742c04051701981c02028ba142d6
  | 6, 0, 11 => 0x58c2d60020292581c44028b8b049607008ba2e24ad58000e010141e1550700892a10484982e0e010145aa160036004050a84941c6f0101492156070080a490aaf581c0202c2492db656ad81c020285581c02cf0145c4962d83804050aa858b6020292542f66070080a2e7812581c020296092c96
  | 6, 0, 12 => 0x72e80a2e24ad580002028b82a125018080a5824855800b10296092285000001c022e8551b00202925421265b33c0405172d581c02658b892126070080a490ab2581c02098142b066588080a2e24af581c02028b9f22d6368080a2e0a84980405171602a1260e0080a49508498000301014b0495
  | 6, 0, 13 => 0x10145c2d094018040517126a21265883804051754981c026e0145cd660766004051751d81c6d010145c2d60704c0a490a8a19620e010b85a096016180a2e2484996c0e010142ac26000395c020285541caf17124122860707004050a8b581c02028b80c4360701492a1808a196c0e013d00a476
  | 6, 0, 14 => 0x7009e8051701981c02029242ae16338080a2e2484981cae0101492a16070080aca24a858000e010145c2d5070080aaf6d12582e0e010145cd3601015c6490a84981cb0010145cf260742c040523925804051712542126000080aaf0a8494000e0117492a15070080a0616a8581cd8010142a2d6
  | 6, 0, 15 => 0x38040524bbd41c02098156a1560b83804057c85581c020292543266016840a2e2484996c0e6c0080a156588380405173c9804055792542126070080a2e0a8b581c02608145c1560403804050aa258000e5d01492a15070080a2e16bcdb400e010145c4960767c04051712596c0e0e0080a156
  | 6, 1, 0 => 0x183804f4028b982e0e01014b0156070080a2e8512581c02028b893a36070080a2e24a2596c0e010145c15607071a8051712581c02028b893216028b8922d1404981cfc010145c2d6070080aaf0a8b581d0b0101492c960003804051743d41c05171249a28607009d82e1682581c02028b85ba26
  | 6, 1, 1 => 0x7009e8052392581c02028b85b226000385c2d048a141c021a01492066010145cb5168498000e01014b00650003a160202b4156c051712450126070080a15268cda540e01016ba4965b0380405578558000e010142a8656f03804051705581c0202bb092d66858080a2e0a84982e0e010e492a16
  | 6, 1, 2 => 0x71d404051712581cb0010b892096070080a582489181c02028b9a0a560003804056d0b54000e010142a7950749404051712581c02029242ac26070080a580a81980000070080a064918380405170b58000e010144c495720380405170b5a540e010ac5c496010145c2d5b8499660e010145cf26
  | 6, 1, 3 => 0x70080a49032858040517124250060700b4c051709181c02028b8b049607009b8056412581c5e010e40a4960700b4a051712581c02028549aa160703404130292580002028b542125070080a2e24e919620e010145d2b60700826051701996202600145c4965b0080a2e5a8498000e010142a065
  | 6, 1, 4 => 0x18380413028b981d0b010145d616070080a2e248558000e01014930759185c1c020285580003070080a155070080a2eb7925804f4028b82a1260700b5005171259560e028b8922862d838040569a858060e01014b0156070080ad36b28581c02d38145c496070080a4912055800b6070080ada5
  | 6, 1, 5 => 0x4101c020285541da9010145c49604038045d170b581cfc010145c4960003804498082541c0202abc921560700a582e248258060e0101492a16070700413171258000e7a2e80a155000080a2e6984941c02760b89209607644040517055800b1070142a285070080ae30a8498000e010dc92155
  | 6, 1, 6 => 0x70085c495302580405171256a1265b0080a2e7404981c02028b9a62d6588080a5824af582e0e010145cd66070b8b049048a18000e010145d8d582038040524a8581d0b01014922465883804052493581c051712450c765b038040516a8581c02028b968496588380a49508a180405173a05a126
  | 6, 1, 7 => 0x5b03804051734d8000e010140c435070080a2e9d125a540e010145c2d6070b89215048a180000010142a124588080a5824b259c80e010145c496070080a586d12580405171256e126070080aca24ad5800b10101492bd5001b404050a84941c02028b893226000080a580a84941c5e0101492156
  | 6, 1, 8 => 0x700a600524a8581c027a35c0a156000080a495084941c02028540c4360104c0a2e0a84980405640b892126010145c490911980002171248212504038ce05171258042e2482424c76070080a2e0335981c02171cc9212601015d8491684981c021734d42096368080a495084980002028b96ac25
  | 6, 1, 9 => 0x70080a2e2490d82e1c010b892126070082605170b581daa010145c496588080a2e2c0b58000e010142a2d50003804c10285541c02172d42a0960101492155084981c02028b8933f607008522e24a8581c02028ba52f66070080a2e24b8181c029b0b892096070080a580a8b581c02028ba76496
  | 6, 1, 10 => 0x735d740517125b560e010145c2d60003804155082540602028b8924d6070080a2e24e2d81c05248549a28604038042e24931800b6070080a155070080a498084981c0d012685c15600038040524c8541c02029245aa160f83804051701996c0e01014b0156071200a2e16add8000e013b05a095
  | 6, 1, 11 => 0x7034042e2482581c021757492096070080a2e6992581c0217125e409607009962e24a8581c0202ad42a4d6858080a495084980405741260e126010145c497484981c02028b893ac65b038040524a8581c0202b68932f6c603804051712581c02028b892f66820387405171259620e010145c246
  | 6, 1, 12 => 0x5883804490a82581d0b2f0145c4960b8080a2e16849962020296092246070080a2e0a995962d801014b04965b03a1602028558100e0104c0a1560700826050a81981c0202ca492a165887004052c12580002028b9ac125588380458248258000e0104c0a065000e80a2e2484941d0b010142a2d6
  | 6, 1, 13 => 0x70088a2e24c818000e013b092095010145c4907849804057f8b8921260003b2202028554b60e010145c2d6070080a2e16b5996202028b8b04960000c1c020981541c0202bb05a1260003804052485541d0b010e40a496000380a2e120a1404052485425006070080a2e0ac0581c020296092156
  | 6, 1, 14 => 0x7015c62e248a181c35028b892156010145cca248498000e01015684955b0380405173599d60e338080a2e607009b8050a935b5a0e010145c496588080aaf2c12596c0e1d0145c496070080a155084981c021711c920960183804130285581c02028b89a066071200a2e24add81cd8010145d416
  | 6, 1, 15 => 0x389215048a156c0ea80080a2e65b0080a2e5aa8581c75028b892f36758380a2e168a181c021481492a1600038ea051712541c0202eb892a160183804051713581c021712412c965883a16022482581c05578b82a28601015a6495084981d50010145c2d6028b9d0492104995c02028b892126
  | 6, 2, 0 => 0x101492150911981c02028540cd66070085c4904b8581c02028b892a560733c04055a85581d69028b8922860000826050a8495100e068080a15600038040503359404e3171241212607360042e16825a460e010149215607009b8051751d9d602028b892b766f03804f40285581c02029242b226
  | 6, 2, 1 => 0x70080a490a90d9620e01014b02462d83804051712581c02028b892d660007c1c020281941c0224ad542096070080aec2484981c02578b85a096d783804051712581c02028b5430165b0080a4724849800b101014b02d55b0397405171258000e012d42a0950405c1c1c171258000e010a492a15
  | 6, 2, 2 => 0x1015d0490a84981c02029242af66072c004051705581c05170b5422860403804056512580602029242a4d6010145c49030498000e028b8927f5071f804051705580405170549a1260f83804050a8198000301014924d5368088a051712595a0e010b892096000381a024d05541002028b893206
  | 6, 2, 3 => 0x70080a2e6804981cdc028b9a028604038042e0a82581c02170540c09607009e8055a12581c02028b893906070080ad32485580602028b8921265883804057192581c02028b893b06070149215140498000e010b80c095558380405239259620e010145c1560f83804051712581c02028b89a2d6
  | 6, 2, 4 => 0x1838042e0a82581c0202925426565b0145c495a8a182e0e0101492066758380405172dd82e0e010142a4d60003804050ac0541c02028b848c96070080b2c170559d60e010145cb56070080ab50a849a0802028b8921260003804050a995654b0010145c4965b0080a2e168499e8ba028b892126
  | 6, 2, 5 => 0x80aca248495560e010145c2d6070092a051712581c02028549a06607009e80524b8181d5001015b449601014920f0a84981c02028545ad66070080a495eb1d81c0202854244660742c04cb24a85962020296092156070145c580a8a18000e010149a065010145cb516add800b101014b0495
  | 6, 2, 6 => 0x742c04130292581c02028b85ac7658c2c04052c12581c026e0142a1260183804052481981da1028b892286070080aca248b58060e010142a4d601015c6490931d81c02028b8924d6072e00405170b580003070080a4d507178042e2482581c02028b893b16000380aaf0a8a141c131a8145c496
  | 6, 2, 7 => 0x70145c2d5b8a181c1c010145c246070145cb5168a182e02029242a1260719c0405760b59620e010145cd36070085c151682596c0e678080a2e6070080aec16a8588a05171245012607070042e24c8181c02028b893b265b0080a2e2484981c0202abe6c1560733c0405170b5804051716092c96
  | 6, 2, 8 => 0x10149215030499625b010145c496000380a2d508a15560e010145c496070080a2eae85581c02028b9a6a06010145ce824c0180002029240c12500038fc02028554b60e0101492156000080a15268495d60e01015d8496010145c495aaddac00e0101492a16000380a2e24a3541c020291c92126
  | 6, 2, 9 => 0x3804150302541c02029240c2d6073d00a2e0a8a18000e6c0080a475000001c020302503e0e01014921560754004052485581d0b010b85a096070080aaf1709181cb00101492a160703404055785581c020283c2a12607008ba2e249959620e01014b01560b838b805171258000e01015a7015
  | 6, 2, 10 => 0x952c404052c12581c02028b85a126071b4042e248258000e01015d81555b03804052481981c390292542286070080b2c2c05581c02029256b0165b03804050a9358b60e858080a496070080a2e24b1d81c029b8145aa16070080a2e5ac0180602029242a126000201c020a8255620e0101492a16
  | 6, 2, 11 => 0xb83804050ac8181c05171256e2860766004dc0285581c02028ba042d60719c04057612581c02028b82abd6070080b2c24a8581c8102abc5c496010145c495ebd980003070082a095070080a2e16d8d81c0202a8092a16010145ce824ad581c02b4b700a1565b3ac0405170b58100e0112542096
  | 6, 2, 12 => 0x7009b80524c0581c021712644096070080a2e744018000e010140c125010b892b504849800020285424c7507009e805173c98000e010142b415070080a495328581c024a814921565b03804051740982e0e010142a126070080ae324b2580602028b8b01560003804050aa9941c024e8145c496
  | 6, 2, 13 => 0x700ae205171258000224a8412125070080b3624a8582eb6010145cb560003804da2482540405248545a1260000004150484901c02028540c1260003804450285541c0202bb16a2d6588380405173598000e014dc0a155070080a490a935956b6070080a1560003804059b0554100e010145d626
  | 6, 2, 14 => 0x76600405170b581c02028b893b460005c1c810285541c02028b8b0246075b40405171259620e010b848096070080a2e24ecd81c024cabc5c4965883804dc028b580088070080a155070080a2e24d1d81c02029260e1260183804050a84981c0202bb05cd66010145c490955596c02029242a126
  | 6, 2, 15 => 0x700a6e051735981c0202bb092b56072e004052485596c020291c92b56073600405578558000e7a0142a285070080ab916add81c81028b9f249607070040557855804051712602126070b89209140498000007009341545583804052485581c02028baf8496070086e2e24b6d8000e01016ba155
  | 6, 3, 0 => 0x38de020285541c020291c92a162d8080a2e24b2580aaf1712450126588080a2e24b1d81c81028b892156758380405170b581c02029602abd60733c0405248558000e0e0340a1550003804052385541c02029242ac76070080a472c05581c0202bb092b76070080a2e24ed581c0202b8c5c496
  | 6, 3, 1 => 0x5b03804051736d81d0b0101492c760003826050a8a141c0202cb05c4d65b0080a2e5a8b581c020292542c96070080ad35aa858000301014b0155018080a2e24ad581c02029257aa160003804050ab2556c0e010142a126b9838040517125a8817070080a156588080a2e1684981c0202bb1142d6
  | 6, 3, 2 => 0xb8380405760b596c0e338080a2e60003804340281941c02028b8937b6070080a490a84981d970101492a16070080aaf16a8581c05171240c2860707004051734da8803070080a1560703404f402855a880e010145c496558080b361712581c1c010145aa16076d80405760b58000202b8c2a125
  | 6, 3, 3 => 0x1015d82e2484981c02028b892336000381a020981541c020292542c26070080aaf1734d82e0e011145c4960405c0405170b581c1c01014b01560003804052c09142e0e010142aa16018380a2e248a181c021a0142a06658838040565125a540e010145c246070080a2e24e4d81c02028b96a066
  | 6, 3, 4 => 0x3804055785541c02028b85b006010145c49095a181c02c30145c496070080aaf2c05581c027a0145cda6070080a491228581c02028540ca16070080a2e2c05581c029801493016018380405172d581cc47a0145c496070340413028558000e010140ca15070080a2e94a8581c021a0145c496
  | 6, 3, 5 => 0x70b892a1048a181c0202abc2b226000080aec1684940405172d42a126010166c2e2484981c02028b85b8a65883804052481981c02028b892e26076dc0405171258000e4081492155028b89215140498060e010142aa16070080a4916c0581c0202b8c92156010145c495304981c02028b892a16
  | 6, 3, 6 => 0x70080aaf1735982e81028b892126070080a1516a8580405171261a126000380a15268a141c3a02abc5c49600038040516a8556c0e010145cb560b80c04051712581c02029605aa16000080a155084941c02028b85ab765883804051758d81c1c010145cd66070080a2e5a8b581d980101492156
  | 6, 3, 7 => 0x3804059392541c02028b543226070080a2e740b5800080b8705c495070080a2e6985596202029242a1267a0145c49140498000e010145cd357583804052485596c0e010142aa16076e004051712581c02028b893066070080a2e0abd981c67010142a2d6068080a2e2484996c0e01015d82d6
  | 6, 3, 8 => 0x703404050a935804051712424c96070080ac81712581c02028b892466070080a2e24b1581c0202bb0922d6070080a2e69c898040524a8425006000001c020285501c02029242a3365b0080a495a855804051711c921260183804050a9b9800b101014b024500038040594a8541c02028b8926e6
  | 6, 3, 9 => 0x5b038040569a8581c0202ad42a2d65b038042a171258000202854244655b0395c02028b981c0202ba0930760405c0405248558040524ad5421260048c1c0202855400eb010145cb7507009ce05171258000e010142b225000001c15048a102e0e010148e496070080a2d50bd981cd8010b892df6
  | 6, 3, 10 => 0x5b038040524a7d81c02028b8920f6070080aff1712596c0e010148e2d60000c04050a93541c02029242b006070080a8a17125962b6010145cb560183804052392581c02028b82ad660000006020293502e0301014921560003804050a90d4000e010145cd65071bc04050a93581c02028545ab76
  | 6, 3, 11 => 0x80a0f0a84941c020291c922d6002c404052c05541017070080a1560b83804050a81981c0202b20b04960742c04f40285581c02228142a1260005c1c020281941c0d518080a156070080a490a9b9800020291c92125010155e2e2484981c0202b4c92a1601015d04950849a840e01015a6a16
  | 6, 3, 12 => 0x183804050a81981c02028b9a6d66070080b1a1712581c0d010142a126070080a2e2481980003070080a065070080b161712582e03070080a156070700405248198b60e010145aa160707004050a93596c0e7a2e80a2e6070080a490a91981c02028b893146b0038040524c0581d0b013700a2d6
  | 6, 3, 13 => 0xe0080a490a84981c0202925aca16000080a150304964a02028b8921260000004050304901c5c010145c496072040a2e248498005b070080a155070080a2e24c7d80017010142a125074780405171258060e010145c496072e004991712581c0202abc92066070080ae82485581c0202abc2a4d6
  | 6, 3, 14 => 0x10145c49910498002e24824501255b038040517125962020296092b565b03804050a81981cb8010155e156002d81c02028195620e010142aa16010145c490a84980002029260e1250000c04050a84942eb6070080a1565583804055785581c02029241e1560007c1c02028554000ea80080a155
  | 6, 3, 15 => 0x10145c2d6b0498000e5c0080a155002ac1c02028556900e010145c496070080aaf0a84981d91010145c496002d804050a84956c0e17124122860707004050a84981c02028ba524960003804050a93541c02028b80d016010145d3b248498000e012540a155918080a2e2484996c03070080a156
  | 6, 4, 0 => 0x558080a2e2484981c02028b893656010145c492684981c0202abdd82d6070700405760b581c0202cb08e4960003804050a8495620e0101492bd66f03804055a12581d59010145c496070080a2d508498000e2e0145c495070080a490a8b581002228145c496070080a2e123898000e010142ac75
  | 6, 4, 1 => 0x5c06020285541c0202bb0b0496000202e020285541c0202b205c15658ad81c02028558000e01015d82d5070080b36171258000e010142a335010145cb5094019620e01014b02d6070080a2e24a9981c02028b893686
  | 7, 0, 0 => 0x7009b805171256ae17070080a2e24a85c2e0e010145c49a8b83a1602028b892e170003804051712584c000700980051712580017070080a2e0ab0015a0e010145c49600038040524ad542c0e01015902e24ad5c000e010155e2e16b0016c0e6c0080a2e6000001c0202ad42aa00070080a2e24b8580000070080a2e6828000405718b892126
  | 7, 0, 1 => 0x38bc02028b892ceb070080a2e248b5c1c0202abc5c490ab800000e010148e495000380405578b892c000183804051705581c0202abc5c5824b839b002028b8921570003804dc0292542c0e0e0080a2e24855c000e010145c491230001c0d0101492156000380405170540cc000003804dc0285540000070080a2e0328383802028b8b0497
  | 7, 0, 2 => 0xb8380405171256aeab58838040517125c00b6070080a2e0ab0380405171245aa170736004f4028b892e00070080a2e0a8b580000070080a2e16a800040517125421260742c0405578b892e0e010155e2e24c89c000e010145cda24b0001cdc1d0145c4960000004051705424a000735004051712581cd4010145c5824b8001cd801015b4496
  | 7, 0, 3 => 0x70080a2e2c1242ae000736004052485580002028b892128030001c6d010145c4960003804051716092c0058838042e248258000e0e0080a490ab000000e010142a065000380405173e492c00000001c02028190000e858080a2e16b0002e0e0101492a1607009b80517125a0eb6070080a2e24a85c00000b83804050aa838ce02028b8922d7
  | 7, 0, 4 => 0x1c02028545aa0e010145c4916adde080e013700a2e24b8380405171256a2d700000040524a8424ab1070080a2e24849c0000000080a15092002460e010145c4960003804051712644c00000385c49048a140002028b892b509303a1602028b8b04970403804dc028b892e00070080aaf248558000e010145c490ab0000003070080a155
  | 7, 0, 5 => 0x742c04f4028b892e00070080a582485581c02228145c49093ad81c026e0145c49707009b805171245ae00070080a2e699258000e028b892280930016c0e0101492a1600038040517125ecc0ea8360040517125c000807008ba2e24b00004dc028b892126002c41c02028b848c00002d81c02028554000e01014922d50b2d81c02028b892b57
  | 7, 0, 6 => 0xbad81c02028b892eab070080aaf17125c000ea80080a2e24b03970d8010145c4970016c1c02028b892c00070080a2e24b5980017010145c490930001d0b01014921568205c1c02028b892e0e0104c0a2e24855c1c02028b892a180b8001c02028b85ad66000380413028b892c00588080a2e2c12580000070080a490aa8202e0e010145c497
  | 7, 0, 7 => 0x70080aaf1712424e0000038042e16825400b6010145c49093039b002028b8921270707004051712424e0e010145c490a935c000e010145c4926b0001c051712542286070080a2e2c1249ae00000380a2e0a8a14000e012bc5c4904b00000b101014b049500039b0021712412c0e5c0080aaf17125d620e010145c4950b801620e010145c156
  | 7, 0, 8 => 0x70080a2e2c12424e00070080a2e24c818000e01014921526b0201c02028b89265700000000e02854508b107009b80517125c1c02028b892b55338001c02171242a096000380405170b424c00070085c58248258000e010145c4963b001620e0101492a16000397002028b892cde5b038040517125d620e010145c495ab801560e010145c496
  | 7, 0, 9 => 0x70080aec171245aeb15b038040517125c000e010145c580ab0001c1c0101492a16000001c1c010142aa00070080a490a8498000e338080a2e16b0001cd8013d00a2e60005c1c051712450c0e010155e2e24a85c00eb070080a2e16b0001c0202b8c5c4960707004051712542e00000381a020285541c02028b892150938001c02028b892126
  | 7, 0, 10 => 0x380405761245ac00000001c020285501c02028b8b0495ab800000e010145cd35000001c02028b542a005b0380405172d58000e010145c2d5bb03a1602028b892a17000380405172d45ac000405c04051712580002228145c490930380405171242aa17000000a2e248a024a00070080a2e24a8581c026e3000a2e24b800000e010155e155
  | 7, 0, 11 => 0xc1c02028b892c0e010145c490a819c000e010145c4903305c1c02028b8921575b0380405578b892eb607070040517125c000202abc5c490930001c0202b4c92a165b03804051712584e000e0080a2e2484981c02028b8921263b800000e010145cd650b8380405578b892eb6070080a2e23925c001707070042e24b0001c0202b205c496
  | 7, 0, 12 => 0x3804059b0b892c17070080a2e24849c000e010145c49533038040557cd85c497000001c020285424a00070080a490a8b581c02028b892a1093800000e010142a4d55b0380405171242ae005b03804051712581c02028b8b04916b8000405171242a1260000004051712424a03070080a2e24855c1c0202b8c5c49093c8c2e0e010145c497
  | 7, 0, 13 => 0x1c1c010155e2e24b800000e01015d82d5
  | 8, 0, 0 => 0x16c0e010145c496000080a2e2484942e0e010145c496000001c020285501c02028b892a16070080a2e248498000e010b8920950003804052485541c02028b8921560003804051712541c02028b8b0496000380405170b541c0202abc5c4960736004051712581c1c010145c496
  | 9, 0, 0 => 0xe010145c495
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 22
  | 3 => 31
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfdbff54f6f6d5449ff03125240fb6b6fe3fd240bfffffdffffff
  | 0, 1 => 0xc6d6dabe4a495cff6dab1b7fea7b6b6fcedadbfbb600fffff6d5
  | 0, 2 => 0xfdbff57bff6d1c2424ab3fdb6ac6dffa81b5b6a8ff6da91b7fea
  | 0, 3 => 0xfdbdb56fff6d57dbff573fffc0cdb6d02125240749fffd002d80
  | 0, 4 => 0x8fd4903b9797ad5151134d0d2e17676be36d2406cbff46ffd255
  | 0, 5 => 0xedbff47b9393a2c3c344f63614449ff01127fc055bff15c02dbf
  | 0, 6 => 0x4497d00fff6ff86d4901f6ffd53ffffff1b76c0649ffee125240
  | 0, 7 => 0x87d4901125b4050034ba36d240449db023b524055bff14ababbb
  | 0, 8 => 0xea4a4e809092a46dffaa32524039292561f52404497d024d002e
  | 0, 9 => 0x8ed4901927fd1c000002ed801542424aba26250d3c3cbabff2d1
  | 0, 10 => 0xd3636bd527fc56c9ff40f6f6548ff4903391000649ff46ed803f
  | 0, 11 => 0x4497f027fd6c5449db023fd26af9b9b570b4b6aea6a6efa02010
  | 0, 12 => 0xaffcb478929bb00024aa2d802aab600423fd240749ff563f5240
  | 0, 13 => 0xcff49001252408ff6da9ffffff86d4902e4a495c3424ab0f0b2a
  | 0, 14 => 0x500b6ba1fd2409ff4914ed803f449ed02ed803f82400ab09c9eb
  | 0, 15 => 0x600b6eafff6d53dbdb55c02dbec92920329092a300925736ffc0
  | 1, 0 => 0x8ed490300090086d490309892bb92005636d2408db4901125240
  | 1, 1 => 0xc2525a9127fc0700b655127fea8ff49aba0a091c240003ffffff
  | 1, 2 => 0x3ff6dfd927fd0c009201c02495449ff001b5b6a449ed02365240
  | 1, 3 => 0x15b5b14f6b695c49ff031b7fc05129215125b40449fd0376ffc5
  | 1, 4 => 0x9ff5b14bbfbfbc001003090900c920001127fc111b1b17448485
  | 1, 5 => 0xffcfcfb648404ffffffffd3dbeffefeff3fffc08ff4b070989ab
  | 1, 6 => 0x2828247efafbfd101013b9393afbebeff040000ff6f6ffa4a010
  | 1, 7 => 0xee4e4ebfff6d517f7fbe3fdb6a13600be1f5240ee6e6efffff7e
  | 1, 8 => 0x6464a9127fc02000046bfd251ee7e7ec105040d59ff13a02490
  | 1, 9 => 0xdff5913b93910eefefee3fd240449ed0319392a0090903fd3d3e
  | 1, 10 => 0xd109210b0301017f6dbfbff250d3f3fbfffffd5449ffab0b0f2a
  | 1, 11 => 0x9b600bbffffffdbe3ebfbb7ffa200824739192ac3c2cab7fdf6e
  | 1, 12 => 0xd7fffbce6a695159db13fdfdffeedede8b2f2d110012144646c4
  | 1, 13 => 0x39b1b55a0a491400b6abb9f9fbfd3d354b0f05083c2cab5f5f6e
  | 1, 14 => 0x3d2d254448485449ff035f7fee11200170f0b2aab600ebb03010
  | 1, 15 => 0xffdfdf84f0f2e11b1b12a4a0912dbc941d27fd5ec0e4423f5240
  | 2, 0 => 0xc6464a8e480155183c13ffffff449fd034f060411818100b0b2a
  | 2, 1 => 0xd3e3cbfed2d3ec2c2ca9127240effedeab93010ee4e6ece6e6d5
  | 2, 2 => 0xc6dffabf63f14c8000000080818ed4903e4a4143dbdb567fd244
  | 2, 3 => 0x6f6faf7fffc42c1c143ffffff11b1b17b0f0d126defecf4f4d5
  | 2, 4 => 0xce4e4a846c644cffffaa165240fffff5400c0c111a1a1409002a
  | 2, 5 => 0x31b9b57bb7ffa4495903ef2f3ed3d3dbbffffffd3e3ebff6ffd5
  | 2, 6 => 0x6cbff47e4241487d49023fd2402c3c3474fafafffcfcf9567fc4
  | 2, 7 => 0x6d6dabfff654d3c3cb8a00010d7c7cba39192affffffc1b5b6a
  | 2, 8 => 0xc3c3ca9c02dbf449db03ffffff2c3c347efefff2820044464644
  | 2, 9 => 0xd3c3ebc02020000024ab64a484600a4eb460604ce765abe4e4d5
  | 2, 10 => 0xffdfffa3fd24006d6da9127bc000200074f0f2ed183c137fffee
  | 2, 11 => 0x82424aba92dbaee4c041567fc4bb600f9802d908ff4b067fd245
  | 2, 12 => 0x2820047b9393a0434307bffb7a2c2c2474f0f2e3c3d357e6a695
  | 2, 13 => 0xd7f7fbf4f0f2eaffc943bfffd18ff490319392affdfff81b1b2a
  | 2, 14 => 0xeacbee8000000d3624bffffffffd2d2544fc6efd7dffb8c00015
  | 2, 15 => 0x549ffbfb6ffd03d3c3574f0faf11010115fffefd7dff1009002a
  | 3, 0 => 0xc2424a91b7fea2c9db4319596ac2424abfffffeddb7d10c6c6d5
  | 3, 1 => 0x39200574f0f2f2c1c343e4a4950000000a02010db634bbe4a495
  | 3, 2 => 0xdffff17bb7ffaffcfcfb3b7fea0010103b9b93bcffffa800002a
  | 3, 3 => 0xeffed41127fc00404003b9393afffffffffff7e10036bfbffffa
  | 3, 4 => 0xfd9ff535f7feec7deda8b9393a0000204b0f0d1ec9ff43f6ffd5
  | 3, 5 => 0xfffffff46c6c5ff6f6fc46cfeffffdb57afab3ae929243e42494
  | 3, 6 => 0xeffedebbffbfb11200174f0f0420080405b5fefc3c080009002a
  | 3, 7 => 0x3fdbd3e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff003fffdf000ff03fffffff0000803fc0000ff0000003fc0
  | 0, 1 => 0xfffffffc00020fff0080003fc00000000000000fff00ffffc020
  | 0, 2 => 0xf00ff803fc000f0000803fc000f00ff803fffdf0ff0000003fc0
  | 0, 3 => 0xffffffc3fc000000ff003fffc0f0000803fc000000ff7fc03fe0
  | 0, 4 => 0x1c0003f8f8f9fe3e3e7c000200e0e06038c000000ff003fc01f
  | 0, 5 => 0xff03f838380e3e3643f3f1e000e000000700000ff03c03fff
  | 0, 6 => 0x1c003fffdf00000003fffdf0ffff7fc00020000ff7c000000
  | 0, 7 => 0xff0000003fc0f00fffc3fc000000ff0038000001fff1c070706
  | 0, 8 => 0xf0000800000000ffff7c00000000000003fc000000ff03ffc03f
  | 0, 9 => 0xff0000003fd9f000083ffc0200000003c7c7e7f1c1c983fc000
  | 0, 10 => 0xf000080003fc7000ff003fff1e0fc0003f80020000ff03ffc038
  | 0, 11 => 0x1f003fc7c700000003fc01ff1f1f9fc7c7e7f000083c00020
  | 0, 12 => 0xffe367c038f9000ff7fffc020fff00803fc019000ff003fc000
  | 0, 13 => 0xfff00803fffdf0ffff7c3fffdf0ff0000000000f000083c00020
  | 0, 14 => 0xf00ff983fc0000ff001c3fc01f000ff03ffc020fff00ffc0c0e1
  | 0, 15 => 0xf00ffe03fffdf0ff0003c03ffef000083c00020000ff7fc03fe0
  | 1, 0 => 0x3c000200ff0003c0c021fff00fc3fc0000000000000000
  | 1, 1 => 0xf030384003fdff00ff80003fc00ff001bc00020f000083ffc020
  | 1, 2 => 0xffff7c003fd8f000083c03fff00000003fc000000ff00000000
  | 1, 3 => 0xffff7c3f3f1ef00ff83c03fe00000000000000000fc00003fc0
  | 1, 4 => 0xff00003fffdff000083c00020f000080003fc101f1f1fc00020
  | 1, 5 => 0xffcfcfbc00020fff1c9bf83838ffcfcfbffffe00ff0003c00020
  | 1, 6 => 0x3c70726f000083c03820f1c0083c00020fe0e0e3c00020
  | 1, 7 => 0xfe0e3e7ffffff0ffff7c3fc7060ff007c070000fe0e0e3ffff3e
  | 1, 8 => 0xe0e060003fc700000643fc019fe0e3e038f8d9f00ff83c00020
  | 1, 9 => 0xfff0083f83820ffffffc380000000e003c0382001f1f1ff83838
  | 1, 10 => 0xf0000803838180ffff7fffc020f1f1f9c3fffdf000ff63c00720
  | 1, 11 => 0xfff009bc73fe6f1c1c9bf83ff8000e367f80020f1c1c9bffc726
  | 1, 12 => 0xf1fff9c07070601cff1bf8f8f9ffffffc3fffdf0001f1c0707c6
  | 1, 13 => 0xff1f7c000000f00ff83f8f8f9fe3e3e438f81801c1c1bffffff
  | 1, 14 => 0xe0e0600000000e3ff67c73fe601f001fc70020fff00e3f83838
  | 1, 15 => 0xffffffc07070601f1f180000000ffe060003fdff00e0803f0000
  | 2, 0 => 0xfe0e0e03fc01f01c1c1bf83ff8000ff03c7002001c1c18070706
  | 2, 1 => 0xf1f1c9fc00020f1c1c98000000fffe0e0383818fe0e3e407c7c7
  | 2, 2 => 0xfffffffc03f20f0000800000000ff0003c00020000ff003fc006
  | 2, 3 => 0xffff7fffffe00e3e367ffff3e0001f03f8f8f90ffff7c38f8d9
  | 2, 4 => 0xfe0e08007c7060ffff7c000000fffff8000c0c101c1c183fc01f
  | 2, 5 => 0x1fff7fc03fe00000003c70726f1f1f9ffff838f1c1c9bf8fff9
  | 2, 6 => 0xe3ff67c0002000000000700000e3ff7fc70726ffce0e0073fc6
  | 2, 7 => 0xffe063ffc020fff1cfc380018ffcfcf8383818fffffe0003fc0
  | 2, 8 => 0xf1c1c83c03ff8000e303c03fe00e3e063c7c7e70e3006407c7c7
  | 2, 9 => 0xf1c1c98070706000e063c00020f00ffffc70726fe30083c0c0e1
  | 2, 10 => 0xf1cff980000000e0ff600038c00030007c00720f001c83ffffe6
  | 2, 11 => 0x3c00020fe00080003fc0fff00fbc03fe00ff03043fc000
  | 2, 12 => 0x3f800200e3e367ffffff0e0e063c700200e3ff7fc70726
  | 2, 13 => 0xfffffffc707200ffe0603fffd90ffff7ff83838ffcfff83f3f1e
  | 2, 14 => 0xf001c803fc01ff1f009fffffe0fe0e0e03fc7dfffffffc00001f
  | 2, 15 => 0xff7fc03fe00ffe37fc707e700000003fffdff1cff80000000
  | 3, 0 => 0xf00fffc383fd80e0ff63f8f8f9f1c009bfffffef001c8007c7df
  | 3, 1 => 0x3c707270e0e363f8c03901f001c000000f000083c03fff
  | 3, 2 => 0xffff1fffffffffc1c9bf83fe00030307f8f839fffff8000001f
  | 3, 3 => 0xfffe08007ffc70e0e063f83fffffcfffbffc726000ff7ffffff8
  | 3, 4 => 0xf00ff83c03fe0f1ce08038381800003040038c0f00ff83c7ffe7
  | 3, 5 => 0xfffff9bc7c7e7f00e08007ffdffffe3e7c70020f000083c00020
  | 3, 6 => 0xfff0083fff8f90000003c70720000e0603fffdff1c0080380018
  | 3, 7 => 0x3f83838
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 441 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 441 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 441 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 441 then wireAt i else 0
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
  | 3 => 12
  | 4 => 286
  | 5 => 974
  | 6 => 718
  | 7 => 129
  | 8 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0xfeec2241d3ec63c3c66997aeabf21c159205120e715344a64d4764e143ce967a3365a9b81514268110b43a7d026baf38
  | 4, 0 => 0x19563c601922ee5f18bd782018b7d52618b162a11842095217c4624516389ad015f9a0ac1505b0f41488872514699d76146855bb14266c49135295a113298f93128978f211c15155116219701155f3c7114f9c071103bbb010550acf0f835a7b0f63bae50eeefacc0eabc4ea0e6cd86f0e280efd0e0ff3400d0a76280cbcd20d0c7543720c67ebef0c42a2810bbe973c0b20bc2709f08d0c092904a80928b372088e3f5b077901cb075026cf07388f100631b6030605e90905f0f51a05ed4b8e05e981ba05b44ba8057188c1056e43b70552b57904fac7b904f9503d04ec61c004ad98090479df9704322d97041402ee0321f30a02ea48f201d5d4d600c63f32
  | 4, 1 => 0x3c8fc3bf3c4826593b3076703ae67f8e3a149cac3a050c8738be2bbe385f0eba357bb51d347fc44433ab6acf3373485132f0e9f1323a0f2c321d55e831a90059314418b1310c748830753cad30240ab32f8b75342ec54fe52e976a702dd0820c2ce4dca62c5f26692c5ef3022c50d81a2a31c390286f640d279eaedd279d5c4d272f6906267251c9265837e82590daeb2502b09b248f9684244bb8922414136e23e7cf102374d3bd2315bd7922a693a9227697bf21c83ded21660bd220525ac71fa5f7d81f151c091f021e781ea0039c1e812e0c1dc846971c9c38931c9904551b97c7c41b7d53031ab353451aaa4ddd19e07a4719d7553619cbcd7c19805a58
  | 4, 2 => 0x6c5440ab6b0001f469e67aab696606d968e489b068c86036688f7f1a688409f16873ad4a682bcf5c67a4f19d665cfc73653c137364624ed16415a42a63f74fae63df01d86379e9fe60a976f160a0f078608fbfdf5ff7fee05f0379245dfa15f75d8eb97e5c042c435bfe62495a39d20f5a295d0c59fbcd3a57cc34df562fdf9e5616288c5537d09b553049a454c7d2ec534a17f252826b3550ebdbd94fafc5b94f6cd4e94f6972744d95f2ff4d70f63b4d59bed94d43823b4c54c1374bb71d454ae6ac8648f0cb84484689b7481c7dd345c369eb448e33ff445fcd0243c51750433cea9241b768494115c3d1408a39cb400dcf623fa6c6423dec62d43d177972
  | 4, 3 => 0xb134fbf3b0961e7dadbd7cbca9dedbd9a80d8415a725965da6bb64a0a6483fbfa4890211a402f36ba36a3b55a343e569a30a8436a2603327a0d26a3ea0a7b8b29ec60be69e668fa49e1ada4f9a3d95479a0f6abe97040e2e962e215f937c0bb79030d7388ff1d1d28d78ebe38b437b458b21003c8aa36aa5899a5c06897ed1da8721f24385b73fe585aca201842ddcdf8113ac3080a768e98031a393802bcad47fedb1f17fae30aa7f727fe67f305f067ecf0e547dac818e7ceb3b447b96d05d7a4b6af77a4aae01797740d7793b55bf7846bcc476cdd7fe75f1604d749af5e3744bf45e744169f27309166d718b16f070e3da247027d0ec702786ab6e9e0f86
  | 4, 4 => 0xf6048a62f4c84239f10409dfeee5eed1ed81b166e8e53afbe529f564e435ae29e25c028bde4c47cbdd43ea2add112119d4083624d3123d54d1781c00d0414c65cf3590d7ca8286bbc6607d5cc644d3b7c5728fd1c13729cfc018f6b4bf01471ebd81ffcfbbd028f4ba2ab3bbb8ccfd55b80172ffb259defc
  | 5, 0 => 0x6c5be1206b2bf1606b0e3bb06a7b71b06a418cc0672fd2f064c67ae0646396e0641e168061d1631060023ce05efc18705ef139505ef019505d341c505b8ea5a058cdb6b058aa1400589a7f205750e7b056f1cbb055b753705285b6104cba1e304ca5baa04a2ae070498512c0484a76e0458d0d703fde3bd0390380a038eeb35038bc538038054100371cae103554973034dd3570311312302ff9af502f20c2d02dc758602b166e702a1e5e2028d8dc9027a0d2c025dc5c701e6043f01df733d01ce7ad101ce48d401a0495a012a893b011ae7d601067c0c00e770e400d13ebc00ad24cf0075605a006c534700541227004cc024004a88ec00314379000f134a
  | 5, 1 => 0xea5dad00e91c0650e40b4f50e3d9c3d0e241fa90defa3df0dc78bd70da2d9b20d89c92b0d7774cd0d6ef8680d51c2c30d3e6e6c0d266c810cdc3d1d0cd7934d0cbcd20d0cafbeeb0c9dc1260c94a4800c81a3040c69976d0c5ebf740c47e0270c39d32b0c021f4a0be29d4a0ba47b290ba3b98e0ba2111c0b6bce140b65faf40b12f7dc0b083fe80a54c4340a25548d0a0245ee097925b4094096bf0937a85408f96ae008d93bcb08d8015408beeedb08a851ad08a56ff5089e449a089105130858c0eb084c53810849a86a082bb2f9080f91790803678e07c2237e07a5fcce079e852f0781c701076b6d6807563bb1074d2728072a43e40710f41d06f5a057
  | 5, 2 => 0x162d842a15e395db15939da1155eb82e15533a2f1526d9a91521891c14e17f6b14d2641914bcdf9914b2903a14897cd61485fcff1484734114431391143d897614301da1141f582413dbeffe137a942a13654b68136307181332e20e1302018512e0748512d1b7ee12ca5b2412c3699f12ba1aff12b3f5a812b1f27412a81bdc12624a8f124c6f3c1218211d12026b2511c7f2d911996401118ce9e01145909111100850110dd44510e473bd10dce91b10d691ea10ad9146109dbcb810713d2d1068aae8106612a010182b85100cb0bc10033f45100144e10fed7dc10fbbc75d0f939aff0f835a7b0f6b00720f4efc0b0f374fde0efddf9f0ef07b740ecebafa
  | 5, 3 => 0x1c3abc151c2f545d1c278e981c109c611c06a9a91bfd81fd1be7e3b21bce88e11bb8894f1ba705991b899fa31b5a96701b345a181b28fcef1b0dd9211b05ee071a9d674f1a92a5a41a8d8fdd1a5b3e2f1a2e259a1a18e8b71a0d32521a08d7a819dbfb9119d16c1c19be6c2f198cde25197d36ab196d8f16195ecc8b19563c6019513f5b193ef1e21932d1a519312d3b190dec0518ff88f318fd617418f61c8818e2f3fd18df7b4e187e73f3186ff5f0185cf4fa1823fcee1821ba7517f89e3b17f20b8417db5c6917bfca4317bf4ca217ac2d6f17a291221764285e17512aa01725890316cf7e2216cd65a216b9814c16a586f6168ad843164f6fee163b3e70
  | 5, 4 => 0x250876f124e0dd0824687af02434bac6242ecdbc242a661924236c58241f94a223dee0d723c755bf23906ff123832e7b236fb3db232734f122f369fc22ef705f22dfc8ca229add2f22946fe122339dbb2214ec2721b8b216216bd392214680d22121e126211e65a920ce5f4f20bd8b3620a7e74420a71b7d20a0aad91fe1e2a41fba66521fae19e31fa8a2761f87dcae1f7cde351f76dc401f75c0731f5eb7051f4574b21f16380d1ef5c3c21ed1bd751ecf88561e989b501e81346b1e7087011e664bec1e5bf3c21e522d5a1e42a8a11e26b02b1e22a0e51e03a33b1de09f081d9e6da11d8386f11d48167a1d13d4911cf440ea1cd98be61cb3cd091c8bfac0
  | 5, 5 => 0x2c7359ad2c6568bf2c5ddb762c50adb02c2cabb82c1bcd4a2c0b3cd92bedb0542b8d77fd2b8a0e1b2b643d692b1526d12b06d8822a7ba1952a75842029fb9f8829fb759329f2227029c1ead029a1e5c9298772db297191812969116a293bda092931a1fd28f91cb128dc7db828d974fa28d3511a28cc8cd328c095bf28bf5f7328bf11b6289c3838288871c128706c4428527d99284cc07c28240c7427f86e9727e4211227e3df4f27b9bfe12792ec59277d917927532339272c4b392728012c2701fc1f26ac492c267f508d26450db72640438226361dd3260a0e3a25f41cd325b8de242583efd3258396f425793304256f33d32559c752251f76e52515df97
  | 5, 6 => 0x349a0be13462f9fd345a112834301c763427f4b0342656d8341a18cf33fdffd633ec6b2033d168f43385d7e83365a5303338f6c632f7d6a632e9708032c033c23275d9a5324570033215589e31ba19b231b8b3fd318a12cd317c0cbe31709647316398be313a3c8a31236ce430dcffa030d6fdab30baad2830a6c3a2308eb1a430848f6e306303b23057c68330309e6130130b783009e59b2fbe7f8f2fbb4eca2fb8a9c22fa4fabd2f8f2d3e2f4d7f362f4762a62f2a65c72f10695d2eb98a1b2e9120c52e8e3e8b2e44101e2e25d9142e2214272e0c8d642dec6acd2dc182552d99f1962d7834f82d7434b42d6d014f2d4820542cba8f3f2ca1df012c868274
  | 5, 7 => 0x3d2050a73d0092f13cf8119c3cc7a06e3cc4d8733cb3caff3c95f7243c576fe63c492ac33c07e55c3c06cf463beb09ce3bead95b3bde8bc63bc47cd13b78a6dd3b3933743afe26c13ae67f8e3a6557033a40950b3a34295839fc7cc639da462039bab45039980d62398e30f8396586523929d80039280ab5390ab81839020c3438b99a4638b3e23538a4c603387e8619381e56cf381497a937f0ad4237ebccfa37d7a2aa37963d783775ad34376c276e37522f623726378337258a8037160e17371115673701d8ae36e0a19636d772c93699e1263683a0f53670cb5e3640132a362f75eb362075ab35f439ec35b97634350e58cc3507690334fbcd1734f234e5
  | 5, 8 => 0x49147d774900a2c149004f8e48fdad4348a849b74844fb3a483986cb47c5d1654780d635471b308a4680427e466cf3594665e8ac463e14244613446845db679d455ba98345495ed24536c897451c49c7446613c74443a02b444325904441acb344344ba3440752e943c5175043b029af4393fe124393613442316480420c5b4c41c83a8a41a86f32419e3a5f4197304a40f5a63240dd51ad40d43ffb40c04d8b40a84ea2407e38f5405d576d40583bc8403dcb0840347533400d5f333ff3ff603fbdc28e3fba415d3fa6c6423f9d21ac3f9829db3f6fba1c3f14726f3eab5ea83e47f6d13dcb9cb23dc66d753d9b1fff3d88b0413d51e5df3d37188c3d25320a
  | 5, 9 => 0x53debab35364a078534a17f2533586df5316ca6a53073e8652f6de4852f33a3e52f2a91152c6d23052b9fb645285efe6526572f35209fdad51e7c38651c26ca45152e6565137404950e72f3950cc73165099056f505492fc501db9004ffac1964fecc7774fe79dde4fd3f2874f8e8e404f6731104f48fb384f3314d94f2078bf4f1d13204f18529b4ed66cd34e8553754e826deb4e6195274e216c3e4dd8c9c84d4847bf4d437ed44cc4e0614cb8b6c24c9b00b64c8600a94c7c20c04c17d1b24c0d917c4bb71d454b7695974b0e0d384ad6eec04ac220864a86f6864a11c12e4a0895e649e7f65449b41f5b49a10af3499cbaa4497708de4951e0eb492843f7
  | 5, 10 => 0x606f09866068f6426064c318602924a85ff5046c5f259a5a5f235d975ebeacaf5eb902135ea91dfd5e9d99825e5852065e531dce5e519a385e407e805e1eba5a5e0bbb295e066cfa5e05a6e55de53e8e5db8caec5dacb5a55d9061bd5d637cf55d4762405d4069835d17e9925cd7b1af5c81c60a5c7e5c895c56bb535bfe62495bd73a895b93c5345a9de5215a7c895b5a1ef81459290a1e590764f758ad38b458a7ec0a57eab39357c1df1257973d435737475e572fafd5571ead1d57122d3156f5746b56d9925e568506cc561be145560f514855298b69551c33be551ad0d35500a32354c4415254adc199549af849541c9f62541a89c353f9558e53f340bb
  | 5, 11 => 0x6b0a41136ae159e86accf5186aab69876a943b576a2bd5606a129a3b6a03c34369b8c6ba699d860d695a056d693844026933aea868e489b068a4159a68a37f1168a2868d685e7bd5684cd99c682842126827ab43681bdb79678e552d6757893e672bbb5b6724037566feb18366d6125f668425db6677f99c65e0561065d74fa7656e45ca6547fe8d654190e764d0ec7664abdead649f63116451005f63d7f04a63c53abd63bf17f0639d53fb635a5de3633552106328baa9632610d262e4558f6295f9c2624d593d624903fa623f718662186a1561b0deb1617fd71d617c727961723bce61245beb61240ebd60fee2cc60f5265c60af4155608fbfdf6087b23d
  | 5, 12 => 0x7adb1c6a7ac6a5367a13952879ddb6547977217378d95e21787b6d677829c826781c8905778e0cec7777e7377759f3fc76cb78767698f3047694eefe7684a134762a536175fba60575e0430475a333757583d866752500da74ff3de7745ea5a0744bf45e73de201173898d19733b8219732192db72bfc4af72477f92724405ac71fd616d71ede9da7196c70c7172751070fc9e0270e3da2470ccd64a707e4b066fe64ad56f7effd86f6ebe6c6eff40696ee8aba26e813cc46e571a996e45d9056e1c4b746daee9636d9483c86d2b62e56cc3fcde6caeede76c80d4f86c6f13c16c5e19346c5893df6bedb2876bea9a7f6bb0bc0e6b66abb16b55bb936b442395
  | 5, 13 => 0x9d5dc8319caa04cd9b5d5c1c9a76a0589949138e97ac1aed97a78d7896817068958ad334954a6079951ead1994fdc9b794dd7b8592eb3f8b918be05d910466a490ab5b5e9081c8de9002650c8ffbaec38fe7a63f8fdc061e8ee2277a8ea5022f8e6a0c458e5242a68e25525e8d3eace88d2df6258ce87005899a5c06891f8266887b0e8a8871a838879c9c1686e0878586df9bd586698fbd85d7f2ab8528ce51842d2a0f8426bc9883b327a78363197782da13a281d0b089801464187f95d5887f8209db7ed166b77eb10ed07e9cf4657e55b45e7e54713c7dd06f277d69d37a7d395c027cccb5ac7c7656dd7c5ccf197c504c317b6303527b4d9e097afb9d4b
  | 5, 14 => 0xd429893ad3b1ec19d251e1a8d12e2823d0317b67cf463ca1cbb5f486cb209e45ca38310fc93870e7c8ed4b0bc88aba27c7d33d9fc7671ac1c759b486c41a413bc3b2ae6cc38d8686c20bb31ac03689c3bfb61603bf7736edbf55ea1abebed994bd2a60d5bcf97094bce9b03dbca93bd9bbd028f4bb3fec11bb3759a8baf6ae0fb8ee109ab44415f5b4174eceb376f07cb1c59a75afeafc5baf77dd3baf2bf8f8af1aec1daed17512ae82de41acb1d505ac4025c6aa4125c6a90d44aea8be3e8ea7d75f84a70db24ca68cb6eda581255fa5716508a4ff64f1a329c73fa300cc21a1e3eac4a1b00e95a0f743faa088d6bba05b5d8ea00a5d749fbe4ea79f964ecc
  | 5, 15 => 0xfe1377e3fb1109edf994672af3c4cdf3e8b0cda9e81c7200e39ddafee1c43472dfbd0976dccb78fbd7bf3455d6847d66d6530d16d4e54ecd
  | 6, 0 => 0x78f3c3307864237078043a90736c0620728aace06e6c1d206ca58fd0696a89d0675b4ea0663b0240658a6ad062e5a6e06289bd106271e19060de89705ee31b205b8196305ac37af05a575f60578eca70575ddce0566b9c6055d4681055409fa04aac46d0496729d048f49570455a31c04519789043c24ca043b7792042f0bce03c6217203b86fbb03b526d203746d52035f4dfa0336d243033350e503265e8e03110f5002f920e902deea2202b166e702a1e5e2028e9fcd0263b1dc025dc5c7020bd3a701eff17a01d992f201c0ae8f01b593b40191f7cb018426f0016c70440166476d0156038501496f4200ecfaff00e9e49100548321004cc0240011d301
  | 6, 1 => 0x107734ac1070a54c1068a5c21066ab5e1029168110273c720fe281f20fe263470fc10f660fbbc75d0f690af50f3a22960f1c13080edcab7f0e97e0e60df12a080de81cf50dc07dda0dad0d270d6be9a80d2b81f70d02b7ca0caec5ce0ca4cc5f0c7b10340c6f3d410c6ba2500c4f397e0c4d842a0c1baa160c14f5d50c089e730bf6ce140bc9d2520bbee0140b55b5f80b4b2d6b0aeb08590aea6c850ae759fb0ade87150addd8b70acc88530a97c8980a80f2340a6110d40a09a33009ec53e709e2bbbd09b3068009ad2c9f0974d4bb095f6f720937a8540935e22e0917f5e3090d6eb408d8769f08beeedb0884965a0854effc0833871107b7eebd07b624d9
  | 6, 2 => 0x17bb3bbc1792c8a71791d099175b5c7a1743637d171bb45e170b7d6b1704a66416f7a78616e00480168cdff31656d1d8163424e81631d75e162a946a160ccec115e753a615b1772f1566bf241561ec3915461fa61540d8ab14f258ee14e6517814d7b51a14ac1c1714a74cdf1495c97614731b461443139114334030142cad691406f3c513711278134f0b73133c9b87133a9fba1333796213195c25130995df13066aee1302018512d1b7ee12c3699f12b8615112a8ee77129dfe451288ee2a12565b5612564ce21201859111c4836511ac64ea11929912118ce9e0117fcf9b116b83c6116b79041149d023113bf86710e9d43d10d02a8710a69b3b10a097b2
  | 6, 3 => 0x20fd10f420dcb0bf209a6ae92075e4d5205f4d0c2052a2e6204e41f8203f1f311ffc4ecf1fe165191fd128c61fc6b0041f9db1c61f8726571f5eb7051f4f98ae1f4be8851f3c282e1f16380d1efc89331edbe74e1ec18af91eac90f91e8bef141e7cc9a81e5a30a41e525b981e43dc321e2bc0db1e2ba0b81e2551cb1e22a0e51dee001f1ded261c1de474961d7f08f31d7d0e8f1d39514a1d0d7b201cdaf0e11c9ff0f71c8bfac01c7bddae1c3723c71c27b8bd1c0f60a91be11d8c1b899fa31b7e3b361b578f6c1b4ac88a1b2ce8521ae554c51ae49aed1a7f94081a2e0af91a048a0619cbcd7c19b34550197de8f8197d36ab1943591218ce8c0b189da5cf
  | 6, 4 => 0x2c4520992be349442ba9d55d2b5199d62b3724822b25634e2b0f472d2b0390432ad488542ac7ba1e2aa85f2e2a7e879829d57b0529d2476f2992f3a6296f2d85291f354b29141a6229109ff02905695129019eb528d281d328cc8cd328c0a7b6289e87ba289c3838288289992866e18228526206283a9252282791e927e229492749068226f90e4826d4a9992683fb5926792b22264f9a5c25bdec5625b95ee12588810f2554d964254f218d24cb56f3249fe8b5249b183d248bac872442023a24133d5a240d8b8823df3a6623bafcd52393b7f323838b21235ed6af2316471122f1cff8228901b4227960cb21cb459b21a8620b215f04ed210e68ac2104986a
  | 6, 5 => 0x39ab2092398e30f8395e67b73949cca138f9d46738c0c70e38584ab23857a0fd37d313a7371115673623390136099562356aaa2c3554502c352f2a303515855534a462df346fb8d33432c951340a5094331f7a9e32f3ca5832d3405c32a5b1403292551532559be532519b9531f5e56f31e8e3c131d2e23a31bd080c317dbf243152f94b314418b1313b98a8312dc6ea30eb7d8930e4b5d73084056f306741673014fc942fe39c9c2faf67692fadeba62f6d956d2f61f1a42f541d1e2f4c3cfd2f430bbf2f2115aa2f1339232f0915632ed453c82ea1a60e2e714f322e71161b2e0ed91b2e099d422da820352d87391b2d5ca2672cce0db92c5e954a2c4f2153
  | 6, 6 => 0x48fdad4348fa91e047f5801447dfadaf47c5d1654721ff8046d97f3746a7f74a468606aa4682ce0b46759330463eadf04579fd48456d0ba04535ec664523fb85445890b944533c7743f9deaf43c48c8843bd59f9431deb0142f5126142e8a1c5428d03544276300441d1188c41ae5c7341a5dff24188c1e54169a65940fdbf6140e4396e40dd51ad40bdfbd740b4c07440accfbe3ffa69e23fd9bb9f3fc0b1d83f70b99e3f5d635b3f40ca6a3f23b6913f1826db3ee601e03e8876823e1495e83d4075763d1433643cd8c4db3cb00a2f3c94afaa3c5ced3a3c45895e3c22e08b3c0a08393b5c084c3abccfae3aa6b79b3a28febc3a01d00539fbe7e939ae5ff1
  | 6, 7 => 0x581ff8bb580fb53357aea94b577d2b3957715f43572d32ff5673f08655e50f0855d16a3455b299f7556b85ef554f6acd551f1e9054ea5b3954c03ec2543051b3541ed8c05402e85053f019d053e0597953d382ad53b9ddd2539caf86538d0378538c6ae15316ca6a52c6d23052899e1051b5d4685171b7b95122f20251038a2e50b391f450a60a2b505492fc50321f924fef61944fe384424fe315494fa4d6cc4f6731104f1b7b1b4e4baecb4dfc7b314dc7e76c4d8796cb4d67988a4d2fc3374c7b51494c67d2ee4c5fb0ae4bba6df54b6e0de54b3c01114b3507834b0b41fd4ad7f59e4ac391e449ea50f149c04ff549a52f424975830c49492b11492843f7
  | 6, 8 => 0x6c79498f6c0bf1076b8784d76b6fb8c46b66abb16b0c2b6b6add4a646a149b6f698d0c2f6874cda56856af0267d1ce1167a77f1d672bbb5b66d4d2f8662d966965c820fb6554e91f653da8c06534b39564cff18e63fc720b63f4caac63afa3d7630302a062f7203662e9ad8e61c3901461af845960c0382e60b298fe60a891c2609daab8604f8afc60439dfb603fd900603544eb5f4013645f3ff98c5eb1ea6b5e97d1415e434cd05da5d0005d9061bd5d8c409c5d4069835c7e5c895c2dad305ba44ac45abd08845ab570fb5aa3dacd5a7c30515a3d037f5a288e6659f6b9fb59ce329359c346e259c0120a59b5a0c4599be9b258c15e0c58af97845852b86e
  | 6, 9 => 0x916b566190b3b74b8e6a0c458e573dc58e477d6e8d2df6258ba6b98e8b1ab5e98afd054c8adcf7268aa5ce2c8a5ef176882a85d7878089a38706e7af86f1bf0e851141278492012483f7b9de839f2b3c835c0cb282a0ca88827ee24d81d69f5c81a35194807ad9d7804078107f95d5887f4cea3f7eab3e337e667ce37cab4ef27c61f1177b6303527afb9d4b7ac6224a7a48a34179772173792fe1c678aecc5a76f70c6476b40db07627cb1775ff193a74f8dff874d352ec7466f74273f3c34a738b5d7d736c0bfb7316c80a7234ab5171afac6771ab3c257188a11770cd9a2f7084f9aa6fd0091f6f7717e56f0625746eec6cd76e9002396d7e778a6c8032fa
  | 6, 10 => 0xd37b2948d36b68f1d251e1a8d1725206d03ea16ccfa901b3cb63b748cb12645acb025c17caa7c88dc88aba27c7a00261c5fd9e63c5e586b0c2449abac06f7163c005b32cbfcbeb1bbf8eec64bf8267b0bb8a0661b803f3d9b7f5db25b6ce7e24b5fc91deb5d1472ab41bdfa3b281f0ceb1386c8eaeb27c42ad99ae17ad8eaf9ea8f7262ea80d9911a78f0814a690455ca6841dc0a671209aa3bc118aa3650b98a33bcfcca23f864ca1c42900a0e389579eb20ede9ea170819e7a7c519e334f309e13164a9d6e27239d1a2e5b9c35f1129bd872909b383dea9b2fa3359820ffd697a78d7897a18fab94c2b52494357b25939c72a99398e024929678d7919456f4
  | 6, 11 => 0xfd90d141f74a156bf52be004f489cb05eba23326e5307e86e01f5944dccb78fbdc9724ded8e8c029d6b84277d5d7a2ced44fe58dd4329c6c
  | 7, 0 => 0x428d035441690f40415bb2804119170640dd51ad4093c2374043c9fd3fae35903f4a3df73b26db903845e13f361f6a7a361a5168346fb8d3341309da32d3405c3216e1eb3161aefe2fe39c9c2f36eac22d87391b2b7ff88c2982f0a92941749e29014be2281e720c264668cd2429127222f1cff822c1e954227960cb22474c8e21a8620b205f4d0c1fc249c41f7d4f3f1f16380d1b25f3a91ad5fb6f19b88af7162a946a151f25271495c97612d00b3f116b7904105d54731058cbbe0fec26080fbbc75d0fb522fd0f837eb50e8cab400c74e5bb0c5ebf740b9f98b209e2bbbd0974d4bb090f6918090d6eb407c232ef070d327e055409fa02a1e5e2019d2ee6
  | 7, 1 => 0xeba23326e88e01badf155b97d6f12a17d5d7a2cec88aba27c41b66cbbfced975bf55ea1ab6e4533cb2b1ba1ea78f08149a7d73b993b7475f9398e0249267748591cd3e9491863ebb90b3b74b8bf7695e80407810770f4e3f764585d5736c0bfb704feb476f367d346e312aad6c6f13c16be43cfb6b0c2b6b6add4a6466bb133664ecb13863f4caac636bbcda625700df62446dd5618cfab15f84236f5e5072d55aa47af95a9c45fa599be9b257b612d95767f31d57661a9f57647bd9569c8b90564c935655b0396252b9fb6450ce08e54f6aa5084e0ae47e4c67d2ee4975830c47c5d1654696b5484523fb8544e04f8d4490575343e3189343932059431deb01
  | 7, 2 => 0xfe96cb13
  | 8, 0 => 0xd5d7a2ce569c8b90564c935621a8620b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa49a220180b2012100c00006480c403511000e301689a02018024440038c02824280860148314043000b08007180104c8100c000064880400161000a3014a8242018025412100c04004888040290310043010888007180254c4010c02902001c600051200430100192201008008c10080aa064880600c9048403006482420180a5440038c01a848880603493444030048824201800008d100809922001c600d524440301
  | 1 => 0xa099220180d4040038c049009080600401400a3010502420180d20c5010c052860080600d4048403006289020180304c8100c050209080602800100e301a408220180254c4010c05222001c602951000e301a418020180b2012010c00a80880c60016244403006a02420180b5412100c02a260080602d134040301001920210025005010c04900201c6000003840202001222010025040038c012862008600161000a300
  | 2 => 0x6488007180c20d0100c00800501c602d142040300a41880218031508010c008248080602c4320043006a08005180b4108100c0400090804034810404300a41a22018034012100c0120090806029431004301000800510114440008c04006480c400d142040301a418220180a4412100c05022001c602100100a301488080118032004038c02a22001c6000000040102a41a00218000040018801020900860240048c9301
  | 3 => 0xa41a220180900d0028c00800501c60095340403016402420180b1440038c01aa48880600851000e300689a00218035040038c01aa42880602c834040300408080718080000010409906808060314310043010408007180b00c8100c062a03004601141000e3016899020180254d0100c001009080602c81000e3002019007180520d0100c00086800c6014830404300a80800518080040038801000201c600941000e301
  | 4 => 0x1a220100b0412100c04006401c40200420c1201001220210080080010800000400c40000314c4201001800410080004038800000000c200403400a3010010a20101544c9100c05aa2001c600480100e301001920710012012010c040809102602d51000a3016081020180b5412100c05aa2001c602d104840300a41a02018085840038c0400090804009004840300a808005180000400388069068808602c81000e301
  | 5 => 0x10a02100000c803880000408084020030440200000102010010050008c04004881c400001000a200001a00210035085010c0400648084020024004200001900210020412100c0000030144020030040201001022010000012010804002001440200410812000018a0210080002028804000800c4000031004201001220110000085038800008400840200340402000002203100800c8008800000001c20000410c1201
  | 6 => 0x80510001012310c00004018240204048813000010201100800d1100800004200c4035131004301000800310080048100800006418a402c01000a3010018260100000810108000062008400000000000060880071808008103880000420084020020440201002102010080080100804008400840000000021010012201100800d0010804000201c4020032040200002080490080041100800008018a4000021404201
  | 7 => 0x689a00218081002028c040005004400003200620000180021008005000880400640084020024404200020246298000100214800004201c4020040085201001a202100000901008000024008402000080e200001906210034440018c00222001c6020001002200001a202100800851008040062808400000000000100000010810010420480400628804000031440201002102010000004008805022001c6000012004200
  | 8 => 0xc0110010050038c040064080402000180e20002004071800004110080400680804020004804200a09880218085891100c0400628044000020440202000140710010012104c000060014400000400a2010018201100000100288000028804402000200420000100071000000801080400280044000030040200001822010080000324404006480440000420c42018a80403180000410108018a0201460200400c5201
  | 9 => 0x6a08220180000c8310804006201c4014530440300001a201100d4040038c028064880602003140e2016802420180801081048040040804400c01000e300001820210080008100804006800c4000024406201000100110094404008c00006481c402000280e201488800318000005010800000800c402003040a2000b0080718080011018801800908060000000000020a024201800008500880400428804000014402200
  | 10 => 0x2088005180800c1010800000200440416340403010018260100d14c9010c040064082402000100a201000000508100004028808000101c402000000e101000a20710000048018800006289040200018022010001c02101540c9100c0400420804020021402200001a005100900d0018c00008218240000020062012088007180000c40088040042008400d41000e3010000c0710081050038c0082090806000032402201
  | 11 => 0x4288080000018404000001020000000c410100082051000000020440400629884000000041101000006408000000028404000100c40200000c4100000006488000000028400000301440000000c1101000000208080000100404000000820000000c0100000002008000041100809a8200146011501802301a090a02180801091008002c68880602002040e20100090029008009010080400420084040012002201
  | 12 => 0x3081000c50088040000190202003100220000082071008000001440400000902000000806200000002088000000204400000000a200003040a2010010a0310000041018804006201c402003100a2000000060880000000204040000092202000440e2000000a0210080010038804000101440000000c51000000062880800d1018800000000420000000c01010018a0310000085038804006200c4020000085100
  | 13 => 0x2440e201
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x30281208038180a04018080200
  | 4, 0 => 0x1208c44211007c3c1d0e02c361a0c844300f0b8581c150a04c24110803c100e03034180b
  | 4, 1 => 0x200fc503e120f4783b1d0e470371b0d46833008c86230178b85a2c158a802291409c4c25
  | 4, 2 => 0x1954a85329020a250279389a4c220182a4b141288a49190c49002239188a440890c8441
  | 4, 3 => 0x25834d456349a0ce662219436640d86cc6063112800610f180be5e2e970b65a2c960ae56
  | 4, 4 => 0xb9dcec753a0a846031c9cce4380e0a0e2701081c9e13039bc0a6e139988a15119b4d86b
  | 4, 5 => 0x4208c468341204f60640128c62a0e1fcfc00141acbe443e94cf87b3d04cda7903028f007
  | 4, 6 => 0x42021181244020508b221a91487119fd0c893ea20881a140882e873121900324294cf871
  | 4, 7 => 0x112187c153c91108010304cba8a041a8fe9047800341b019f51c600082d18130095d1a13
  | 4, 8 => 0xc440b8290e2625068041a4a06c081a0985504931408ca21a49244126d2217c8e28
  | 5, 0 => 0x5508d52a8539894c855295548a35128456a04fa78c40f4ea71369a4c9f42e983125d2c95
  | 5, 1 => 0x57aecc4ba5c85570b7411c96ab60a2d4bab45993d64b1010544e2755ac15e4f572b558ab
  | 5, 2 => 0x4c10944cb6504446963132584c863a918cc56229caac3612758244602fc46be5caad7abc
  | 5, 3 => 0x11b7836dd3126196dc6636db4d96c35dae146b355a8d369345a0cf6133846af57b359882
  | 5, 4 => 0x742fd9ae77315550ac4332dcae44107446b52eb8dc4c17098846d75708cc4e06f82d66d0
  | 5, 5 => 0x25311889b313c53ef00aa1588ef69bb948115ebb53eb042bb180e875b69d4e95e259ca98
  | 5, 6 => 0x740451e157d3e50485623442acc65ab42af87411104f7743d9ea5d4dbd0c4bb79bc99aa8
  | 5, 7 => 0x7138c2aaf81404aa7d4cc0104ff7f3f4aa1d663f18efb26afd8abb70135c6df31291a60b
  | 5, 8 => 0x604242ac25c2a1930865b40aa115441caa1b83abd048f569b60d055fb895b047440d92d7
  | 5, 9 => 0x8902e231087c3a12d68682d94ad31188aaa4523a2181785a8158bb4131214da528c1501b
  | 5, 10 => 0x8f989a0855247a3a6254c22380b0ac6dc6bb8d36973194fc60c5170aa7e2d158a41d0513
  | 5, 11 => 0x9334e4b185cb32491a91c2244da7484642da2218976ad6bb25b50808acd451a903a1d024
  | 5, 12 => 0x42989a3203138e52e3522be512786c6540f542b14aaca7327da2af8431114825238dd0a4
  | 5, 13 => 0x7188d1ee62ab59b4cb70368c52f278465d205e06a5a420e41e58b8224adc6155404c892a
  | 5, 14 => 0x519566c23632e1a0157d215acd24f88cc5358d27c4134664ce64829889da0e2651118b30
  | 5, 15 => 0x8591148c69f4f6788584425933b08a9c49264798997209d4e671009b88e33197626cc535
  | 5, 16 => 0x6808d5d07a120984858cca90aa356a090ab3924cd0aeba084680236bc848a624c4fc28b8
  | 5, 17 => 0x742d42ac88c3428c826204422a47413d4ead5411c26d07408e8b21a22923a0ba188e10e8
  | 5, 18 => 0x6d52c4615a5525b4d703a09a0c07438c50c564cce900b31468c547601553e968391148c5
  | 5, 19 => 0xa78a188d0369543a9fa4a15a023a74ca48da314669b304118a32c47d2b5a14c782e454e8
  | 5, 20 => 0x55a0822da73461888510330bf5342a14c552202a2327c2e88d7e7242891490705d46a0a4
  | 5, 21 => 0x4355db4eca1ab63a8508c255f56682163e85aa87648a405988c4d0aa1890a15682081685
  | 5, 22 => 0x8d486b4d05827d92e6a62fc2a8242afc16b856912b31c1198a3aad08c617223ac044c462
  | 5, 23 => 0x429544685a1ccc17248eae15a6286a08c432ae214232c8e28862864137d50c4ad9889ac4
  | 5, 24 => 0x42956beb83121692d00b93ebcda11b69b519119890aad11cc58ebe5cd62babc0a2169615
  | 5, 25 => 0x2ab48411509113b6022466bc2b8c20846b82ec702e2331188c52d31188aaa059955730c
  | 5, 26 => 0x56a150a15095890a1568259710092055ed13742bdb4c456215a01141585635008ae18862
  | 5, 27 => 0x4427cc4a48c854c4ad742e5888c5218884626b9564044b19c888ac523cc890a42c659919
  | 5, 28 => 0x6d2f2ca445f989a05511988c56405bc8aada48af5d01542b10c444693102aad4108c160b
  | 5, 29 => 0xd956d00bb3cea48791218a3e628d27c2a5542c91b4da61485a085b30550b2d42a90172c
  | 5, 30 => 0x148246d5aa3a1705ba2d2822a828e462
  | 6, 0 => 0xaadc2936b4aa852b6d50dc6d655b5af24ca1b7a86e10668ae2df6eb5db5beb750db2d662
  | 6, 1 => 0xb6db9d175ba35da0d0b6b417324555b6e173b73a198d0b7aae1ae8aa5ca7108214b1d170
  | 6, 2 => 0x7c5b5476eaa28d9095925c90abcbcd56f0d074342dd72bbdb5aebf685d9916eb7315a023
  | 6, 3 => 0x69df9596f9234ee776b5dbefa15b5df2f6b842ddadb6b745eaeee86fdb8c4ab6098aa96b
  | 6, 4 => 0xa83a15b81b9db6df80223a1b4e9beb41d17c74256a96d53e0150d07d5fadf6f26dfed6a8
  | 6, 5 => 0x51de31300c4551a16ec3ba2ed6dc35bf0b6f7a286f96e315aee6f6685b708e8c1a93056b
  | 6, 6 => 0xb6db95aafb5d0edcccc2b5da124ba5ada082b7b22e695b5dc9f4e8addadd0d0b5db1a176
  | 6, 7 => 0x50db6d78a685af016e54b41716d4ae16d76f0aa15a0a9c2c195385b7912dd00b6d531085
  | 6, 8 => 0x904830ae8b75fae6628346b1b7ab7286358c95623098bc05b9d171b7b6adb6d685e12ad0
  | 6, 9 => 0x923b2dcd0bf63da0e8b7611d0237410ae8a150b430a8256109d185aa988858e50ba2db85
  | 6, 10 => 0xc85ad4320b5e12fd6db63410ad0bbba3095452469a0d0b7492d7545e3a1d16f645fda0a1
  | 6, 11 => 0xb95bb0b088464aa126b5c69d11ab83a30ae7c8dbed76bb7a56a96eb72551ed0b9dbedd20
  | 6, 12 => 0x525bada44b6deb29188c342a0af7444f26e8745b57f6f50b197f76b788edb2931342df85
  | 6, 13 => 0x645f99197b73ad50e8bf98adca1a4a570ae822423097cb6b414713bf285e9742265aa995
  | 6, 14 => 0xb5e20c531743420d76c2cb30acccbe6730e7746170ab8bf8441773bf5b52d79745f9d16f
  | 6, 15 => 0x74e1488dab9369a19a08a55a1854ad517885c45ac2a85b69118a95682150afabf342dd6b
  | 6, 16 => 0xb5c1ae71cb7c71d18fba3a15862ce98adcb8ce342d6d0222873788c7b42aae8682c6e96b
  | 6, 17 => 0x7410990b842daea8c1aa552dd0657db94329b76781623aa616a96f5e5508524c2dc54355
  | 6, 18 => 0xbbab6d75768a85a10d685ad42c891156336bb7a860d9f835ae48ad223224970685ae3285
  | 6, 19 => 0x62b42d61542a15056b684934124225c9d0aeb7342dca142daf2f24222c2d754415530895
  | 6, 20 => 0xb5b5da0d086d0edea1c2e7db4d011a8e58445091178a1bf5f888a3312614262abb22aeda
  | 6, 21 => 0xb7154ab6b05dc1a124cfb42d76eb9a62d76b8fa56dd72bbb4200c2395aea96b225f32f72
  | 6, 22 => 0x248a15228542a1b5a0ae6a14fba2af6b
  | 7, 0 => 0x68341a0e8686231154c2ba1d154bf5d9d197b7c91d184cb341a0e8bb341a0a1643a2d6e8
  | 7, 1 => 0xbf65a4996b7341a184923a2e17e645bf0f546865da17eb7c91d124b9e020c95b7daedaa1
  | 7, 2 => 0xba551a187683a1a10674341a16b835ae48d0685d1a0e8685ff0b7eb7611d197cbb41a0d0
  | 7, 3 => 0x50c91a16e745aef0e868255d0d050de9916cb5b41a0d0b5ba1d0a1b85d9a0e8685aea8d0
  | 7, 4 => 0x124
  | 8, 0 => 0x74341a0d0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_19 roots_19 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_19 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_0 : ∀ i, 0 ≤ i → i < 16 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3_16 : ∀ i, 16 ≤ i → i < 18 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 16 = true)
private theorem z3 : ∀ i, 0 ≤ i → i < 18 → Z 3 i = true := (range_split z3_0 z3_16)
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
private theorem z4_224 : ∀ i, 224 ≤ i → i < 240 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 224 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_240 : ∀ i, 240 ≤ i → i < 256 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 240 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_256 : ∀ i, 256 ≤ i → i < 265 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 9 256 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 265 → Z 4 i = true := (range_split (range_split (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48)) (range_split (range_split z4_64 z4_80) (range_split z4_96 z4_112))) (range_split (range_split (range_split z4_128 z4_144) (range_split z4_160 z4_176)) (range_split (range_split z4_192 z4_208) (range_split z4_224 (range_split z4_240 z4_256)))))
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
private theorem z5_848 : ∀ i, 848 ≤ i → i < 864 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 848 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_864 : ∀ i, 864 ≤ i → i < 880 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 864 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_880 : ∀ i, 880 ≤ i → i < 896 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 880 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_896 : ∀ i, 896 ≤ i → i < 912 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_912 : ∀ i, 912 ≤ i → i < 928 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 912 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_928 : ∀ i, 928 ≤ i → i < 944 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 928 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_944 : ∀ i, 944 ≤ i → i < 960 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 944 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_960 : ∀ i, 960 ≤ i → i < 976 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_976 : ∀ i, 976 ≤ i → i < 992 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 976 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_992 : ∀ i, 992 ≤ i → i < 1008 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 992 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1008 : ∀ i, 1008 ≤ i → i < 1024 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1008 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1024 : ∀ i, 1024 ≤ i → i < 1040 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_1056 : ∀ i, 1056 ≤ i → i < 1071 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 1056 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 1071 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 (range_split z5_496 z5_512)))))) (range_split (range_split (range_split (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576)) (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640))) (range_split (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)) (range_split (range_split z5_720 z5_736) (range_split z5_752 (range_split z5_768 z5_784))))) (range_split (range_split (range_split (range_split z5_800 z5_816) (range_split z5_832 z5_848)) (range_split (range_split z5_864 z5_880) (range_split z5_896 z5_912))) (range_split (range_split (range_split z5_928 z5_944) (range_split z5_960 z5_976)) (range_split (range_split z5_992 z5_1008) (range_split z5_1024 (range_split z5_1040 z5_1056)))))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1052 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 12 1040 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1052 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 z6_240)))) (range_split (range_split (range_split (range_split z6_256 z6_272) (range_split z6_288 z6_304)) (range_split (range_split z6_320 z6_336) (range_split z6_352 z6_368))) (range_split (range_split (range_split z6_384 z6_400) (range_split z6_416 z6_432)) (range_split (range_split z6_448 z6_464) (range_split z6_480 (range_split z6_496 z6_512)))))) (range_split (range_split (range_split (range_split (range_split z6_528 z6_544) (range_split z6_560 z6_576)) (range_split (range_split z6_592 z6_608) (range_split z6_624 z6_640))) (range_split (range_split (range_split z6_656 z6_672) (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768)))) (range_split (range_split (range_split (range_split z6_784 z6_800) (range_split z6_816 z6_832)) (range_split (range_split z6_848 z6_864) (range_split z6_880 z6_896))) (range_split (range_split (range_split z6_912 z6_928) (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 (range_split z6_1024 z6_1040)))))))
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
private theorem z7_208 : ∀ i, 208 ≤ i → i < 210 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 208 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 210 → Z 7 i = true := (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split z7_112 (range_split z7_128 z7_144)) (range_split (range_split z7_160 z7_176) (range_split z7_192 z7_208))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 15 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 1 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 9) : ∀ i < NN s, Z s i = true := by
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
def RootG (s : Nat) : Bool :=
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 10 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S_31.noCircuit

def isoMv_61 : List (Nat × Nat) := [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)]
theorem low_61 : Lower dom_61 roots_61 goal_61 10 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 1, 3)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (2820612397991799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_128321__k11_aux

theorem PEqualNP.Outside.V_meta_128321__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2820612397991799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2820612397991799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128321__k11_aux.upper, PEqualNP.Outside.V_meta_128321__k11_aux.lower⟩
