import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95556__k11_aux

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
def goal_63 : Nat := 0x757077757577777075707775757777707570777575777770757077757577777
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357777703577777575777775757777703577777035777775757777757577777
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x377037777777777077707777777777703770377777777770777077777777777
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xf5f0fff0f5fffff0f5f0fff5f5fffff0f5f0fff0f5fffff0f5f0fff5f5fffff
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0x3ff03ff03ffffff0fff0fffffffffff03ff03ff03ffffff0fff0fffffffffff
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x357037703577777075707775757777703570377035777770757077757577777
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (29, 28), (60, 28), (31, 30), (62, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 29, 60, 31, 62, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 28, 28, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xb2ffe054
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ff00ff00ff00ff00ffff0000ffff0000ff00ff0000000000f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x34a886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3ffffff401480fd0fca7f07f83ffc041ffe208fd0fca5005202beabf9eb5f9cd65d65e5ae5ddcbdcf6bfef7f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3fffffe000000f80f807f07f83ffc001ffe000f80f8000000001e01f9e31f9cc64c6164a6148c0cc720c672d
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 7 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 7 := S_63.noCircuit

namespace S_95
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (15, 13), (29, 13), (15, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (90, 26), (29, 28), (92, 28), (31, 30), (94, 30), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (90, 74), (92, 76), (79, 77), (93, 77), (79, 78), (94, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 15, 29, 15, 19, 21, 19, 21, 23, 27, 29, 27, 90, 29, 92, 31, 94, 67, 67, 71, 85, 71, 75, 75, 90, 92, 79, 93, 79, 94, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 13, 13, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 30, 30, 65, 66, 69, 69, 70, 73, 74, 74, 76, 77, 77, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [34218524606721]
def xsM : List Nat := roots_95.map (· &&& dom_95)
def goalM : Nat := goal_95 &&& dom_95
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x1def408d
  | 6, 0 => 0xdc0183aa
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff0000000000ff00ff00ffffffff0000000000000000ffff000000000000ffff0000f0f0f0f000000000f0f0f0f0cccccccc00000000ccccccccaaaaaaaa00000000aaaaaaaaff00ff000000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x2668d6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 19
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 96 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfa8ff07f83e0ffffffd40000fffac47ffd08af2f8e796b9c5cdd7be6d6f7c5773fabfffffa8ff0540000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf00ff07f83e0ffffff800000fff0007ffc000f0f8e78639c0ccc69665252c03316818dadf00ff0000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_95 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_95 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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
  scr dom_95 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_95 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_95 roots_95 goal_95 7 := by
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

theorem low_95 : Lower dom_95 roots_95 goal_95 7 := S_95.noCircuit

namespace S_111
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (45, 13), (15, 14), (46, 14), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (106, 42), (67, 65), (67, 66), (71, 69), (71, 70), (75, 73), (75, 74), (106, 74), (108, 76), (79, 77), (109, 77), (79, 78), (110, 78), (99, 97), (99, 98), (106, 98), (108, 100), (103, 101), (109, 101), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105)]
def r1sG : List Nat := [3, 3, 7, 7, 11, 11, 44, 15, 45, 15, 46, 35, 35, 44, 39, 45, 39, 46, 44, 43, 45, 43, 46, 106, 67, 67, 71, 71, 75, 75, 106, 108, 79, 109, 79, 110, 99, 99, 106, 108, 103, 109, 103, 110, 106, 108, 107, 109]
def r2sG : List Nat := [1, 2, 5, 6, 9, 10, 12, 13, 13, 14, 14, 33, 34, 36, 37, 37, 38, 38, 40, 41, 41, 42, 42, 42, 65, 66, 69, 70, 73, 74, 74, 76, 77, 77, 78, 78, 97, 98, 98, 100, 101, 101, 102, 102, 104, 104, 105, 105]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [87202046476545]
def xsM : List Nat := roots_111.map (· &&& dom_111)
def goalM : Nat := goal_111 &&& dom_111
def NN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2e66ff02
  | 6, 0 => 0x8166842f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff000000000000ffff00000000ff000000ff000000ff000000ff00ff00000000000000ff0000000000f0f00000f0f00000f0f00000f0f0cccc0000cccc0000cccc0000ccccaaaa0000aaaa0000aaaa0000aaaaffff0000ffff0000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | 6, 0, 0 => 0x356886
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
  | 0, 0 => 0xfffac0fffd40facff0fea7f0facac0fea540af8f8c57e7cc5d7d7feb5ebfc7373f39dbbfffffff800000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000fff800f00ff0fc07f0f00000fc00000f8f8c03e7cc0c6c6ae3162ac3131518c995ffffff000000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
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

def symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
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

namespace S_125
def pairsG : List (Nat × Nat) := [(21, 5), (44, 12), (29, 13), (45, 13), (21, 17), (21, 20), (29, 25), (29, 28), (60, 28), (92, 28), (44, 36), (45, 37), (53, 37), (44, 40), (45, 41), (53, 49), (53, 52), (60, 52), (60, 56), (61, 57), (85, 69), (92, 76), (108, 76), (93, 77), (109, 77), (85, 81), (85, 84), (92, 84), (92, 88), (93, 89), (108, 100), (109, 101), (117, 101), (108, 104), (109, 105), (117, 113), (117, 116), (124, 116), (124, 120), (125, 121)]
def r1sG : List Nat := [21, 44, 29, 45, 21, 21, 29, 29, 60, 92, 44, 45, 53, 44, 45, 53, 53, 60, 60, 61, 85, 92, 108, 93, 109, 85, 85, 92, 92, 93, 108, 109, 117, 108, 109, 117, 117, 124, 124, 125]
def r2sG : List Nat := [5, 12, 13, 13, 17, 20, 25, 28, 28, 28, 36, 37, 37, 40, 41, 49, 52, 52, 56, 57, 69, 76, 76, 77, 77, 81, 84, 84, 88, 89, 100, 101, 101, 104, 105, 113, 116, 116, 120, 121]
def mpG : Nat := 0xffffffffff
def pool6G : List Nat := [137977921864965]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033330000333300003333000033330000cc00cc00cc00cc00cc00cc00cc00cc0303030303030303030303030303030308888888888888888888888888888888b3333333333333330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
  | 6 => 22
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc14ffd0af93ebf93f5e6f9ee6fceffffffffff9da799d8fdfffff00200
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc00ffc00f83e0f83f0c631ec63ce31cdf31faf8da398d85dfffff00000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 40 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 40 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_125 == dom_125) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 7 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 7 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(44, 12), (46, 14), (90, 26), (60, 28), (92, 28), (62, 30), (94, 30), (44, 36), (46, 38), (44, 40), (46, 42), (106, 42), (60, 52), (62, 54), (60, 56), (62, 58), (122, 58), (90, 74), (106, 74), (92, 76), (108, 76), (94, 78), (110, 78), (90, 82), (92, 84), (94, 86), (90, 88), (92, 88), (106, 98), (108, 100), (110, 102), (106, 104), (108, 104), (122, 114), (124, 116), (126, 118), (122, 120), (124, 120)]
def r1sG : List Nat := [44, 46, 90, 60, 92, 62, 94, 44, 46, 44, 46, 106, 60, 62, 60, 62, 122, 90, 106, 92, 108, 94, 110, 90, 92, 94, 90, 92, 106, 108, 110, 106, 108, 122, 124, 126, 122, 124]
def r2sG : List Nat := [12, 14, 26, 28, 28, 30, 30, 36, 38, 40, 42, 42, 52, 54, 56, 58, 58, 74, 74, 76, 76, 78, 78, 82, 84, 86, 88, 88, 98, 100, 102, 104, 104, 114, 116, 118, 120, 120]
def mpG : Nat := 0x3fffffffff
def pool6G : List Nat := [139081745697804]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x2aaaaaaa800000002aaaaaaa8000000055550000555500005555000055550000aa00aa00aa00aa00aa00aa00aa00aa0141414141414141414141414141414142222222222222222222222222222222255555555555555550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xffc157feafe0fabf07cfffffffffed6b78f7fb6b5b9eb59bfffff0854
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffc007fe03e0f81f07cc631ff39fcc637831fb294b9eb59bffffe0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 38 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 38 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (7, 5), (21, 5), (7, 6), (11, 9), (11, 10), (44, 12), (15, 13), (29, 13), (45, 13), (15, 14), (46, 14), (19, 17), (21, 17), (19, 18), (21, 20), (23, 22), (27, 25), (29, 25), (27, 26), (90, 26), (29, 28), (60, 28), (92, 28), (31, 30), (62, 30), (94, 30), (35, 33), (35, 34), (44, 36), (39, 37), (45, 37), (53, 37), (39, 38), (46, 38), (44, 40), (43, 41), (45, 41), (43, 42), (46, 42), (106, 42), (51, 49), (53, 49), (51, 50), (53, 52), (60, 52), (55, 54), (62, 54), (60, 56), (59, 57), (61, 57), (59, 58), (62, 58), (122, 58), (67, 65), (67, 66), (71, 69), (85, 69), (71, 70), (75, 73), (75, 74), (90, 74), (106, 74), (92, 76), (108, 76), (79, 77), (93, 77), (109, 77), (79, 78), (94, 78), (110, 78), (83, 81), (85, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (99, 97), (99, 98), (106, 98), (108, 100), (103, 101), (109, 101), (117, 101), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105), (115, 113), (117, 113), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (122, 120), (124, 120), (123, 121), (125, 121)]
def r1sG : List Nat := [3, 3, 7, 21, 7, 11, 11, 44, 15, 29, 45, 15, 46, 19, 21, 19, 21, 23, 27, 29, 27, 90, 29, 60, 92, 31, 62, 94, 35, 35, 44, 39, 45, 53, 39, 46, 44, 43, 45, 43, 46, 106, 51, 53, 51, 53, 60, 55, 62, 60, 59, 61, 59, 62, 122, 67, 67, 71, 85, 71, 75, 75, 90, 106, 92, 108, 79, 93, 109, 79, 94, 110, 83, 85, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 99, 99, 106, 108, 103, 109, 117, 103, 110, 106, 108, 107, 109, 115, 117, 115, 122, 117, 124, 119, 126, 122, 124, 123, 125]
def r2sG : List Nat := [1, 2, 5, 5, 6, 9, 10, 12, 13, 13, 13, 14, 14, 17, 17, 18, 20, 22, 25, 25, 26, 26, 28, 28, 28, 30, 30, 30, 33, 34, 36, 37, 37, 37, 38, 38, 40, 41, 41, 42, 42, 42, 49, 49, 50, 52, 52, 54, 54, 56, 57, 57, 58, 58, 58, 65, 66, 69, 69, 70, 73, 74, 74, 74, 76, 76, 77, 77, 77, 78, 78, 78, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 97, 98, 98, 100, 101, 101, 101, 102, 102, 104, 104, 105, 105, 113, 113, 114, 114, 116, 116, 118, 118, 120, 120, 121, 121]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 25
  | 6 => 303
  | 7 => 1372
  | 8 => 964
  | 9 => 60
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf9467ffa5472b3a13b5aa46c
  | 5, 0 => 0xf9694b81f93237b0f00f1f7be4416635df02984adcef1768d3a89871b6e1ec6ea5a76ce38bd715648966f7576eea2f626d2b460a6a8f0e8d485114283907168c31dd266630d799ec2a4f29be13bdede11278d55a08b7ac4807a5b38d064df4f7044bf355
  | 6, 0 => 0x3546924634e9753d344cc89e32b5acb231c37bd130d6b87e2fb6c9ef2ef694452ea60acb2dd3d8852d87ab322d6c59962c96b1b02c0753bf2aeffa082878a635270d9af626f302d826a236bb25fda7be2554cb7b1f1a01241ed5952e1eb77d231e9d18f91d4435ca1cf29ce21c4d09ff1c1f07511ba63e831b46a79a1ac313551a785afe19cfee6c1968809417f6bf5a16acae3815149bae1486977c133958aa12ea5e5612ba51b412b221a111da83ec0e9ff2bf0cff335f0cd3393f0b724a1807f1578407905e7d0761ee7e06f5103e068387bc060ef05604e28faa0464e657044c4d72043ebd270425aabe03eb20ac039d6e0103897dc702a7ea0b00635adc
  | 6, 1 => 0x7331b679715ed8267110fb366f6609b36cbc6f656c96fe996ba3b9d16b2900b26a59596e685b53b2682b82fb66d779906583939a64f2d271648e1d1964654edd643a5ed963f785cf6304938560d9342e6049b9f85f278b2e5e5ba72b5e2c31db5e1271765e0cd01e5cb52d155ac957a25a1ebaf959341d40591270ca58da6ccf574b6406564b8a3755f1f0d754639ca450e1d97650672185501b15a74f21b2104e5d17a64d05880d4c3d43a44be7ca3f4bca73f04ba70ed04a219f0045fe7a3142fde116416cc3fa3f1db52a3edf2a173c5539893b97bf303b01b09b3aa493923a7f170239517879384bebff37e1ea7f37dbcef537341124372df8693701c371
  | 6, 2 => 0x9f66c8329e0eef909d922efa9d1619699bac502a9b9faa739b4328c798582e2897d710a597193ea0965048c594df19ca94065b9f93d2e51992496f0e915a94a690de054990b9e85690952a708deee2728d2df13f8cf978fa8cdb9e198cd57c008c785ef78c52ee2b8bf576e88b72df238a994e178a00e45088d7c62188d13063885a35f6875f66468756b3688727c9ce871c2455871bdfb18708e65c858214c6832ab33e829ea70d829c5bdf8138a7b4808fdd197fc6f6717e3e17297e1796bd7dd29ccc7cbf413079cd74b17910cf7f78ecd4ce789afcba78486a1977a0188e776c478a7653fb86762da6fc75fdbdd8756cf263753841ca752128087512d0fe
  | 6, 3 => 0xd12d4ba0d0cf9dbcd015d2b4ce82f015cac0a033ca063351c9a91648c8d700e7c7b06eedc6d2baefc6c58ccbc61427ebc549d3c7c405e489c4009e3ec35cd409c332a38bc26390b8c14ff72ac11692f1c053ba44c001035dbfed1033bf66a05abe337917be09b446bb5b749cbaafad36ba3ed30fb96108cfb8abb5cbb77ef341b6d6140ab573bb69b4f9ba6bb445d7e4b3baf0d1b3369279b2d1f135b2519643b1c02771b1a95ba2b020c4e3ae8f8f77ae595bcdadf4fb33acc70000acc20d9bac9c4b6dac68a204ac65b500abf2865eab6c18dca9bebcd8a8d47122a5baec7ba53dd529a536db5fa4416bbaa376b3f9a1bed46aa13c44aea0988685a038174b
  | 6, 4 => 0xfed3f6a6fc4b8911fc451007fbaa4129f60e23d5f5f30112f59428f1f531b60ef5095b03f32e6ec4f1385e23f0822416ef65fa5fee9c26a6ec0a0d47eb6ea8f7ea9d7a4fea26b556e9908b35e9233dafe85a39c3e704dad0e41f5cbfe40bfa86e3ed4d18e2d46689e1432d7fe0b00d6ee0a76b4ae0874606df4548b4deee5000deaac96bddb322dcdd31576adc8d36cbdc3019c2db55f9d7da013ff6d90aa544d89a9b8fd6ec2bf8d5dbe9ccd51b3af9d3fb6c7dd3945027d26ab654
  | 7, 0 => 0xa4850980a35e04f0a240c480a21bcd40a15f3e709ec861709d580e2097f3202097cea9c0975d7d20969606109380fd40932ec630891d3ec0863fbfc07fc5a4d07ef270a07c91ea007b4a9cb07a040240794bd630752c675073a9fcc072f7f9a06e6829306a4cf6106702c4b064302cb061fa53005d95f5205b16ddb05af99e505a4cc0905a109890562d82e04c274a2048d32430484cc9b046b4bbb045ad5920458b3a30431d8e104107b1403d14905037f1b6a037872b20307533202efcfed02d6b59702c3a51a026c8328025d31940249834b023408b50203915201f097fd01db182601c0a2e7010daddf00f7f11000ef0bbb00e3454100635adc00241436
  | 7, 1 => 0x18a974001827dd85173498bd16db87d5169401cb166030cc15ff762c15ea385a1556814514e9bf22146ac20b137d159a13303a8d12ea5e5612c994d3129fd575129fbe1b12942db31268587c1246b2cf1244e0e21242b86c12373fbc122f385d1212276e11b81b06114ef7811129b4bb10ffcc9c101efc050fb9238b0fb609380fa26a3a0f65d64a0f370a1d0eff823a0eee0ab80eccf1400ea666300e6fa2b50e150fb00dba4b770d6fc8200d5bd43e0d3c89580d3120af0cd661dd0cd582ae0c7135af0c5fedb60c51f0e90bfe39940bfe21200be2231d0bc5b6ea0b93d92c0b7efc6a0b7620ce0b6c7e5f0b09dca10ab86a1a0a8cae460a6e173a0a5b2c6a
  | 7, 2 => 0x23daaaca23bc22c323a7ad8b233bb58922ee67972277646122646c6f22324d6c22296db421fdaa3a21af3d442174f911213bbbe82119934a20d44a1520a3afea20a29e1c207c9ad7206a9523202586ca2022f7f5201b7f3d2014f6c61ff62ddd1fdd55ed1fa05fb21f951b0b1f87ffb41f5c86281f4567e91f3b29621ec5cdd51ec295651e853d0e1e2997161df8bd821dd253aa1d9019571d6545191d2f111f1d13e4871cf51ab41cefb7121cd4044e1cbdc7791cbc460c1caf01861c3f3a7e1c3b05ca1c1b4f211c0afee41bf5e1041be5404a1be51b771b7574581a4e79d31a2f70fa19dea58d19a37236199a189d1974aa80193520121931313f19011df9
  | 7, 3 => 0x2ebb922a2eaadba52ea2529b2e50538c2e2f85f92e0faafb2df7d7e62d9f5eaf2d4714432d3947e42cfc51a92cd3970b2cc663a72c5edd722c5a46332c211c172c0bc31d2bbf38c12bb6b1d82b8c9e672b30777a2b146c892b1141ad2aec0b4e2ac939fc2aaf75172a9d14172a30658a29e3487529a875a92977411829410d6e29018c1128f9a48f28e7344628c747de28ab0abf28a985ec2891e9e22871bbbb27953eed275e829b274327e327144a7d26f60a9426eefae126bde4b626a07b01268dc746267a268c2650a4c826284f68260dfeb826089d152604191425de164a258e4f99254d36b02547761d24c04e9a24b2ba81247db3ba2460eddc23f41423
  | 7, 4 => 0x397d0e0e3972c01e395d73d239529d45391b2ab8390150a338ef14a438876ce5386d33a4386bbf53386169bc38452399382a0789380b670e38087fa737e3cd1737a50d97378655d436dc3d4e365596863648cb9a3643263d36247687362339d535c7f3193591d75e352b7019351270d734fd8f9434b36ef2349f19da347febe23468a50d3465f9fa33fc6cf833a2557d335a973e3315346132cc4e9032b8a8ba3299c54832836293328181fc3277e6c132699c3931e4c37631d099fe31bcdfd330e893b330c18748309b925230773b9f3052beca303a7b7030004b782ffe65202fe16c0c2fa440a72f91b0f82f8e3f632f3605002f2ce4cc2f0fa6db2ed0eb08
  | 7, 5 => 0x4490c7e9448f6a41446036eb43c390384384788b4367ef91434123f7432f07b142e5da0542aa1d8c428bfec141e127b141cb0420415977994131d7c84128b85840efa07f4096889440856ff24062af31404fa587403c2c193fe037683fdd73f33fdd1e233fbe81843f73813a3f66c3a93f63c4053edfd4b83ea758833e820acf3e5784fc3e466f023e4485aa3df43b073dda4dfa3dcec4d33dbcd7213da2fd273da1925e3d6d90453d5c3d6f3d57ec1e3d1f406c3d1282f63c37a8cb3c26095c3c1464d73bfe44923bf207ad3bdb4f3c3bce382f3ba10b093b8824803b3b6be53b0067963afb50a63aaaf1933a9dbba63a7458cc3a22559e39ef9572398c0966
  | 7, 6 => 0x5465500e543c072f5428944e53fe502253e2c52953be1ef953b35936534e456d533f520a52b0354c52566dfe524136d651eb5c385143c95d5105921750ceb41550be1b8650b290c5508fbf73508af9a85059db6950145d9c4fe7f0b84fdeef984fdc9dd44f95f2914f7f80cb4f3dc68f4ececa0b4ebea1d94e84aa4f4deb8f024d9f7b7d4d4fb3564d0d4c4c4cd6719a4ccd239a4cbf4ce24cbe08404cafc42b4ca055284ba260f94afd84554afa39924ad2a4e44ac9823c4abd17144982a83a49230de648fcfd0048eba98648e1b98148e19c7d48d1af4748a0f85a48471d16477ff63c473d2f164730400246c385fb461fc1d646163cbf4537fad144d73dfa
  | 7, 7 => 0x60504ce860376cae5feac0205fe8db155fd6b6d05f9523c05f57bf115f4393855e33b91b5e1271765e0a8f7e5e0501665dfc1d035de2752f5dd1ec855d92dd205d81b6995d3e28165d2039a05cc9d68f5c3876e55c1c1bfd5c09abb45bf685265bf3cfaa5be9bf4c5bc1c96e5bc0aead5b9ac02b5b5bdba75b3d70d55b0245275af9d14a5af6fac45af1f5905a90a5b85a25d2055a206e6359eaab6659ea3ab959df87b459b96e7759485807593f69f95857deec58562b895819090b578796bb577cac46577ac042575e41745744d1d6573837f3573168165717cb6356fee7b2566cd1dc563dab78560b7c0555e5f96d55a7f18355a30f0d5522da2d547db12e
  | 7, 8 => 0x6cf2899a6cc268496ca771dd6c8a5b1b6c49f5e96bdbbe3f6ba3b9d16b9178b06b533d296b4a48576b41f6b46af397156acb82e96ac0348c6a9f48b86a6a65436a31dc9469cb97e769c458036983ba1368b4945968afb55267dc0ae867d461dd679e922067864cbb6760805466ec538866cc6720668c65166629239b660b6b3d65a3f96a6524d4b464e7d4c564e4a61b64b8a975648e1d19647e4f7463d279b563b5e6316369829e6341eb64632d2c436322c2e6630fd22d62f9466b629bae856289c89c6284f4e462636f9761f39bf961f3953a61ce288261c4ca0961b8fef3617bcd026145a5536101f15c60c1d61d60b4ef9f60927ba860780fe76071770a
  | 7, 9 => 0x79a807f87911f3f078d1c25a78ac543d786ac26e783e0bd277d0a06477a84a1477a1ec9777919002778d8f2f77825953773e988977322ee87655c9c176517f1f763c333675ae762f758df98c753053d475275c097480cfe87473effc746f70fc741f12cf73fad5ba73f4cb46731b1b1d7318b35072edbd66725cb801722e46e5721c273a7205036b71f2b97871f0a60171d767d871d572e17197f393715ed8267144c58c713e2b8270ebbd0570e52afe70dab2b370bc95de708c04e07086a13e707bda92705a60a27029254a6ff10ca46ef9a8326eedb2f56eb8d1a76eb621ab6e7d88a06e295eb96e11022a6df643806def1a866dee6d9f6d416b106d069cc0
  | 7, 10 => 0x84b54a5f8496e31e848f9194847892e4846f8e6784554d61842b7a7b83e9d2f583d55b4e83b3d1098395fa128328b1c483289b2483273451831cc39282af60f18278101e82483f6781dcc1df81d7a2ad81cb20df816145a28159c9f0813648db8122161680f6a1f780b0623380a4e93180980f6f80761e00803e2e71802d20f97f7740317f6643967f4c97f87f496bc37f480f877f33ff137f2dd79a7f0d5c5f7ebd748f7e7d88217e738c597e1cb1007e09bf007e0913087dd0fff87dc6c8fd7dc6b32f7d8f9bac7d6c15fc7d65569f7cf9b6de7ba6b1a07b72af877b6994847b4fc9747b4e07a07b4b0c7d7ae2c92f7adfc5867a78805a79fa29a779e783ce
  | 7, 11 => 0x8f37f5358e923ad28e4e7d848e4c0b0f8e4a8ecf8e1d882c8e112fb38e00db288deb1aab8de348168dd20ff78dc7c2078da15e9c8d8912f08cf3e6278cd57c008cd40c6b8cc2358d8c939ae38c785ef78c4fa5918c384a368bdc0dc58bc0f1b58b6504ff8b58c5d48b22f7b48b21d3018b02c9b08a9595e78a7dd16c89e494cc89acb83f89a4f14a8973e9a4892a843a8916932e890769538903e7df88c23656885af1e1883581158828d9ed8822531b881e37f987ef607b87e64047875cc5a7875bae1686f2950e86e6d8c386953e188694873c868e905286573f7f8653e302862eae2a862db45185c6b465855ff925853763cd85325e868524b87e84da7792
  | 7, 12 => 0x9c542b6c9c1cda999c1267809bc40be19b64706c9b02a3d69ab5d2bb9a5a1d339a552cae9a1ae87b999f2ec49982f66d995bc4f1994cd34e993a6305991a769d98ee363e98d1428798b4b7cb987e154598640f4297f187de979656a29778b84d9687521c965daa89963e4554962e593b9613e70b960465df95b7921b95a3c70c9575994b95738f3a94b7a00d94b41c9b93eb18af93ab894c938f29a2938c4e49937441ff936476a793646bf092fd555e92a8f0ed9248a43492366989920424a691e934f291c827d091b13f5891945fd99125cd829113a2ba90faa97290f1ec0990de160990db2ffb90cc33c790a95c39903084ac8ff38e718ff1716e8fa3d0dc
  | 7, 13 => 0xa97aad3aa8e14650a8984b13a89574a1a86f5cd3a8564541a852ecffa83e9595a82e5aaba7d5eef3a776da72a75ee906a73b2015a72663dfa6d3d539a696b787a659c14ca616e4bfa5c41861a5b70c88a5576b93a5317235a5131d6fa50c7fa5a454e127a44f2b4aa4497af1a4257755a3af0e4da376b3f9a36057d6a2d4b0bba29e7d11a27ab3e9a27a91eba1f05e96a1d88848a13bc272a0caf2dca0c294faa0708637a06a4b90a0537a37a02c1f6aa00816c69f5a71269f4f3b7b9f3147899f2dd7079ef5815a9ec982f99ebf4db09e5a14da9df28d6e9dede79d9dbfc3e49d279aa99d1992669cbc98229ca0039b9c93e72c9c8743729c8253ef9c744ad6
  | 7, 14 => 0xb30b0eafb2df2d80b2de4f3db2da7db1b2b7c11cb2b322e4b285ef2ab2789a5bb25f9167b1caa347b1c24a7fb1845d69b17be717b11cd10cb1085c93b0f42113b07dc9feb07990e8b03607c1b0179cefaff5c543afd126deafb30629afa095e0af489187af347a3faf209550af1a5cb3af153b88aec4d780ae999dc1ae996afaae536968adc0bf04ad89a750ad59dc9bad3830c9acdd54c4acb8abf6acab2d72acab0d94ac9d4b7eac5bd2c7ac564c50ac52b293ac34a959ac31101aac2c6002ac1dc4f6abf439c8abf2865eabd3d6c8abd232e4aba17a17ab8d39dcab392a54ab2b35feab1a4f76ab00f988aafa63baaa3beeb7aa1d5a1ca9de45e6a999d69a
  | 7, 15 => 0xbfafb9a4bf43690bbf153675beb14a20be7b3d42be4b30a0bdb80d55bda6d551bd816734bd6b62d8bd39ea6bbc5c52a1bba115f6bb5f80babb555d47bb4d6851bb0557aaba7e2584ba48efb4ba3f7f97ba23614bba190668b9ff00ceb9b7c4beb9aea48ab89a4bd5b8994b17b890124bb864182bb85ceb7fb84bc6d0b8466fe0b7fcef00b7d8a3b2b7bea545b7ae08a2b7a1f54db78e6097b777c4cfb7156339b6fad843b6c80653b6b87180b6ac7acfb6925245b68e8f1eb66fe1b0b6410378b5f12616b5e44287b5d2bb44b5b23738b5a4d64fb5a043ffb58c4533b55bb435b538a613b4e29900b47ff5d5b458c049b3c7609fb3bb369cb3b55aebb3823670
  | 7, 16 => 0xcb0631c0cb02c748cad582b5cac0a033cabe6fb9caaf67a4ca9be243ca70cbecc9f7de49c9e8694bc952a32ec945605bc861f688c83e3575c7c78b64c7adb006c78bef9bc7699c7ac72e71cbc6f4f36dc6af9efbc671ebdfc639282cc6356f90c60939eac56630fac562edf7c560cd58c5464492c53766f3c50edddbc5035164c4ffd09cc4f95f80c4715530c45af3f8c3e3d4c8c3db7f2cc3c5bf56c36a7cb0c332a38bc32a6d77c2c1de76c294980ac284d85dc25a6ca3c24e5a2fc1ef4465c1e36010c1d4f210c19b1954c18604b2c1609695c0c99b53c0a57a9ac07bc497c05b6139c0584cebc04b40b8c047c27ec038cd43bffec577bfc77b96bfba1f23
  | 7, 17 => 0xd827909cd8046750d802c73ed8012362d7c3d499d7a57b10d755e02bd74b9fccd72631afd6cee20ad664b981d633f60ad6188c5ed5f1802ad5dac71ad5723b89d538babdd4a27a0dd4840f3bd46da0e1d40d082cd4098521d3b847c3d3621b8bd356bc8cd317b4a8d2a0df49d23315a7d22174a7d1bfd57bd1b39b2cd18e86aad17678aed12a6335d0e5aa67d09b85f1d090a10ad051454ad04f8df4d02833bacfa4cb5dcf9b1b1bcf755e53cf407144cf007eb0cee1f6a9cecd8243ce59e5b8ce143b7dce0f6a86cdd53e1bcdd46bcbcd97494dcd88a925cd679067cd310203ccf20270ccc49161cc9c318dcc6abd50cbae7dbdcb738c44cb48cbdbcb214f4f
  | 7, 18 => 0xe3fbb466e3d9d697e36cade1e329c42fe2712dbce243d4c0e211faa6e1fe6c04e1e8d1bfe1e00132e1843e2ce168fa23e123dac1e0a88dabe0466f40e02ea024e0277a65dffab773dfdda78adfda8412dfc9c29bdeee5000deea97d0de6b731ade6b536addf0bf48ddde13f9ddbde593dda7b50cdd93f7e4dd6ea5dadd545abddcfc8497dca3a57fdc9f5b07dc69614cdc3e8f5edbef145fdb6cb036db6407e4db57c61adb4c28afdb3d6d18db3caf0fdb38df26db316b99db2d59dedb15adefdae8fa02daa84752da877331da3c2a01da208f12da12f315d9ec8cf9d9c529f5d9b02a17d981bc13d969bdaed92f797bd8c49050d8c02ba6d8ac235ad85bfd9e
  | 7, 19 => 0xef65fa5fee9f484bee8dc377ee5d2287ee5c41c7ee587d50ee0badebeddf6401edb1d2a7ed97d746ed87a325ed4b5bdbecdf39d3ec951fcaec4689c7ebc76511ebba789aeba6de57eba35667eb50b2f4eb1c1147eb0ec20ceae5d354eab89a10eaae9416eaaa3863ea86bbddea653816ea58768eea57d1d5ea4dbb54ea2dcb4aea2c7e8ae9e49872e9d2a346e9cd3fa4e9c55343e9b1d2dae96fc3b0e90618cae8cc06c2e8bdf12de824142ae806f20be7e61875e7bf7392e74bdd42e73c13c8e7289e1ce68b6b72e6036a68e5f53b92e5d3c32de560b635e53b8396e53031e4e514bc35e4e25765e4d3fea7e4cb9d88e4a791c3e485ba91e412214fe3fe676c
  | 7, 20 => 0xfb244aa9fb0dc49efae8c4a6fab290fcfaa06856fa7ade33fa1f2d9afa0ad5f1f9ff19d6f9deadd5f923a70bf905cab7f8ff485ef8aa079bf89666f9f88a6de2f878033ef7aedcd5f778a92bf75b52dcf75b0221f74c6068f72e953df729319bf6cbb5a7f55246cef5337584f52da651f504a1f3f4cad83af4a87c20f494a606f48dc47df481db33f417d57ff405ac07f3e928d1f3991c26f3667e36f35e7998f35013a3f2f92d24f2ec0243f2c02665f2acc63cf287ca2ff264f621f24f846bf1fdc921f1992999f1970a58f189779af174b058f16e1346f1279127f0f817f0f0c94cbff0af8180f09c7637f09ba2f8f08e6990f0804fb8f008d9a9efb97255
  | 7, 21 => 0xfff47b90ffd52eb8ff8b23f4ff7ee44bff0e5f39fedec560feaacb72fe55af46fe042ddcfdc5db20fd7dd44cfd6d0455fd5d7a22fd0886c5fc6db308fc6ae0b8fc699d43fc5978d2fc45edc6fbb3eaeffbabf493fbaa49f4fb7b65c8fb763187fb70e3a1fb44f4a7fb3a3182fb33ed66
  | 8, 0 => 0x10fb98ac10cf47f7102591bf101efc05100673930fd78a7a0fc3b1df0f8bd8ba0f0eb80d0ebf39420e76db430e0815b50dcb36fc0dadfa5a0d82bce40d3268a60c773f860c5d09e50c51f0e90c041ed40bfe0a830b0609310ab35a530a7b81a90a79ceff0a6e173a0a39349c0a332f510a1fa6d609de22d109d68ccf09c00ece0933bcb008f35af208e88cc907fa4b2507db97c807c4f17b07a686a9078c230207601098072f7f9a069910f806932413068a02260653c13a05dedabf04cc466d04c06354046acab20449746d03b7b653039fa6b5030b9f2e02c99fc802c61e3b029f3d03012c9525011ae94c00ddf2a300cfb35b0028e6e600274461002734cd
  | 8, 1 => 0x214e365b213adaef211ed87820d44a1520b83af5209f67772073dbac1f598dcd1f233dd11ec5cdd51e3e88b51dedaf2f1d6846c41d62658a1d29cf891cf51ab41cefb7121cd5a4781cca14431cb620801c923b1e1c4f9d401c429a3b1bfa5e071b7a5e6c1b5837d81b23c1681afe2ed51ac0a6871a69146e19adf71319a1e1161959fc7a194af0fa19056fde18d249fc180f4c4a17beeb92177b98cd173498bd168f19c11651137815ecdf7b159d845c155c76d3153db50e1526407d14e4c63813e03d4013b9b299137f559c13741cbf1365c6e613172ba712f6841612afea60127e0843120d0f3e1203cd3d12034bf411f2fca411aa665d11a74fbc118dea88
  | 8, 2 => 0x333a7a1732f7a62632c0555332a656e6326090e2321af598320ae77e31a908833194b8c5316461b03157935130f8a76830f503c130ef0df930be63352f91b0f82efa42272ee480802ecb0af82eaf12402e8161812e5ad0f42e4d59812e1d54c32dc2dfc42d85324f2d5bffcb2d0125432c54b4db2c07c3d52bf00e342b7606152b1fd4852adb030f2a92cbe42a709c152a4383fa2a2fc9032a23fcd82a134ad929cf964b29c1469029bd37e22946da27292cd5a028e43b1e28d33cda27c5066527b71d742792145527700177263c19f42629e4ba2617efd52603f20d258b0893254a64ef25050bbd24582c842406283b23c8f7f122a83ace22646c6f224ab559
  | 8, 3 => 0x451c491b44fac76444df8fea44a1f91243cc31804328eb01431145a44273a13c4210a9cf41dca50e41a4c5f7416b83fa4129e34b4123d2d440fbaa5140bb7374404f1c0b404bf1993f6bf1183f20088e3ea9d6383e95daab3e70b6583e1a552c3dd5d1c13d5b38783d421e443c82caf53c5a87423c1a0eb13bef7fd43ba10b093b6409d33ac240543a93fdb63a5d6d8d3a2319be39dce9fb3991ba143958a0f3394fb8b4392c4c5d38e1339038b59803379bce5137839df33758d8c136c21e2336b8da2f3688c79736703f8936650291360b263135d682b2357fa902357573b8356cfdb3351f28e73517af4534fd8f943415ef4933c660013396ca933380ffa7
  | 8, 4 => 0x56f6dacc56e4d518562eb611562090c755cccda355c2959055b56957555817c95554c4da54faa4b65497707f547a381d52ffcd5b52f4ce4052d9dbb352c7434052c2d7205288adbf524063bc51b693ab5169f3c250b290c54fd860234fb656414f47666b4f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974ea4dd984e0b92d54d8b8bdc4d625a1e4d1f0d0a4d0926484cbc900b4c976bcf4c197ce34beff0934b8bd0864b7de2204a3e12424982a83a48fcfd0048c49ed048b87995488128734824c61847aa8650479eb2bf4747e7a84729fcca4719203d467d24f3466ebc01465f8381465b3de5462e36a1460f732745ec0c414553225e455186bb454ab35b
  | 8, 5 => 0x657e3cb1653f8376650d0185648b31c7640b0b2163edca6b63e0daa3634f8431632cf8986322c2e662fb681962e4a82462d211796256236e623d59bb61c4ca0961aab76f615fcb7161437d3a611f4c9560f9e00960de9ed760c1d61d602335375fe8db155fbbd8765faa0f485f4393855f42f66a5f0070025ee1b02f5ed814615ec4e5225e76f40d5e48a0085e46c38d5e33b91b5e10b92b5df314645dd1ec855d220a4f5cf92bd15ccd19515c99a7b05c4f4d0e5c1c1bfd5c09abb45be9bf4c5b642e405b104e755abc8ed05ab1743c5a659f515a3189ca5a2a1e4759c2f26f58d9d41758afec955886daca586e33b0583b584c57a264895783654a5709eed6
  | 8, 6 => 0x7506df3b744b2fc67433b9e773f2d57473effae773d6544573c806ee739aba4d72f0848b723112c2716e180b7168e670711983c970c409cc709f29e0709007b36ff842d26fe72bac6fe334a96efb5b9c6ec382776ea32dac6e9f6f316def1a866ddf9bf86ddf391b6dc9ac696d7021b16ce1db266ccba2d86c9dac1a6c6fb5386c5c61f96c3fb0cc6c2af9786c21c35c6bdfc9916bc50eb06b6945db6aad1ab56aa615616a7dfc4669be7a4869a020e96990f250698745fb696c7d4d686b79bd67fd978d67f4ec4c67c383356731f4e2670c27f966f4c00466a00faf66963696668492776633c4bb661c891c65b7cff065a9e55465a3f96a658d4dec6589e6d0
  | 8, 7 => 0x845112028379858d82912c538245fc6c81a96b4a81825f1680f8674380f84f0980bf2f2980761e008059a2527fdacc907fd0a08c7f3218677f07cb617eb1fcf27e66cd0b7e439ce07e29b6107e29734e7e1cb1007ddf8e827dbe67387d5434c97c5139427c0430ef7be7163e7be224367be06ce07b6994847b560a617b4f81ea7b4b0c7d7b34b1e67b0689127b0410d47a7d51517a72d5957a4a86af7a0189a879eed83c79eac4a4796de2c779413ee278c1e0ef78b37b62789c2ad6781bbe8877b1e1af77a3a0f8776da1b87761408c775fe21d7703944876f5200b76ce827376517f1f7610422375d9148e75ae762f75a338447588bd35757c98e975799391
  | 8, 8 => 0x95f6170295beaa369575775e9415222e93ef512a93b4f316936e5d7d92e0a5cc92b76c1d925f47ca925af4c5924c0e4492251e7691b13f58916cbbed913ca0a890cc628290bdf75290bb5efa9089b0019016997d8f7e85b78eb3789d8dd20ff78d8d8c8c8d7d2b808d2c92838cf9d90f8bf9ac1f8bd5dd3d8b44b64e8b313f378af104c38abc432d8a74a4cd8a5b384a8a59084f89cdffe4898adeb08978759b891d8b73890870db887fc3178836d17687d44ae6878f7c00873abcfc873a781286c9d4be86c9be12869920c38679d8ee8677b9c9863e8dca863dcb348639c55f85e9baae85618e7785096e7584bd328384a4eb09848e733984833e2e84554d61
  | 8, 9 => 0xa776da72a75b7a56a741f7d4a7325707a6c36e48a69ea38aa641cd3da6132c8fa5fc1e2aa5b90342a5979a20a54897d8a53320f5a5131d6fa4219285a391f60ba2dc573ea22ad984a1f93924a1227608a11191f4a0cdf1f5a0953c5ea0580e3aa02f27bea01ea3699fe86e8d9fdffdca9fa8003b9f7083209f665d639e6b37349e5105519e3da5289ddc40279d99e6009d7dd3be9d5ec7469d5b548d9d4346a79d058f449cc887c49c702a6a9c1f487c9af6d94b9af4a6149ac5a49b9a74c3bf9a6fb1559a24df759a1ae87b99f3538199e605dd99a889eb9980045f98a02c33988a940b9856c76d984cf6ba983b62c4980b9786971b78fa971576b396bfd52d
  | 8, 10 => 0xb777c4cfb7730209b7304f88b6e81122b6b87180b6ad522db624cd16b5f3d32ab5665fceb4fa3f4db4cd11d0b458c049b3c7609fb398956eb36f1e86b359fd8cb34f9867b3491b5db3294770b2eae545b288bb04b2840b19b12b8a76b0ede802b0ba412eb07988ffafe6373aafb0ccd5afa9f389af86cb7baedf1bd4ae13f666adfd6214adeac070adb40031ad3efc7baccc7517ac905a35ac857047ac0707d9ac040c56ac03c689abf439c8aba938e9aba72f48ab8dad2dab8d39dcab8343f3ab623f55ab5143c1aaab0016aa83b7faa9dcb0daa9950cc8a8d2b317a854886da850758ba82ec5e4a8249728a7d6ccb2a7b45779a7a34756a787170ba77df1ec
  | 8, 11 => 0xc8056c20c78ef939c6d9260ec6a0e381c647bb61c5abd254c584359cc56e85b2c4fea445c4c3a943c423cc4ac401c7bcc3c94e1ec397ce49c35c2706c332a38bc31a71ffc2bc3d74c25a6ca3c24a4dcbc1c961a3c1c7c6d9c1a17268c05ae385c01f313fbffa6377bf64b0b0bf153675bf043721be9151c1be7b3d42be46a967be3cff8dbe33af47be309d07be137c31bdd5bfcebdb80d55bdadf2e6bd9dfabbbd29a123bceb6dddbcb2b5c1bc61b383bbe65413bb8c1028bb73ec4ebaf6b536bac7e909ba7e2584ba6a3759ba6412eaba5dd02cb969bc70b94a71c2b917cd8fb91526ddb903213fb8cd6844b8a6039ab806f20db7fcef00b7f3667ab7df36a2
  | 8, 12 => 0xdb1011a3daa5403eda5a1057da3e4308da3bba91d980a4dad92f797bd8bf007fd8a058a1d843c6d2d83ae811d7eb251fd76b586dd7575791d744e4e4d7202886d70629ebd6d9413cd6a54b75d6860126d64c5e49d63dc9fbd5ee8211d5e9f6c8d5a17579d5785759d56e1b5dd54d50f2d4faffb6d46d5c29d4029aa7d3360f72d3261dd9d303e22ad2ef6187d292fa8ed271b2e9d134612bd0cad57cd0a04b2cd0512d86cfa4cb5dcf7e006acf2bfc21cf23b8d0cecd8243ce24560ecddad769cd75390ecd3d5fe9ccaea0ebcbed43b8cbc2a3a1cb9ed109cb4cccc0cb0bf4d2caea6e3dcaa8a944c95ae30ec92832a7c926dd4dc8f62405c88e04d1c87414b8
  | 8, 13 => 0xe98d012ee98519f3e980cfd8e955a311e90c618ae8f8b3cbe8ed1c5be8b01f58e85b1d81e8509b6ce815afe5e7b46f4be7ab06f8e7a23e5ee7919837e7484ecae68b6b72e6666fb2e646e807e60659a2e5b9d19ce5b3348ae5439b84e5039f0ae4f1973be4ee52bee4b34988e48b24f7e3db6be9e39c45fae2b31bb3e2b1e16ee26d1c3ae2699555e1daa23be1b418c1e145aa89e052c65fe02ff8c6dffc3c88dff6d8e6dfe85ed1dfdbee33df7e4a35df752a01df632782df333469df3041e7deea97d0ded08536de2370f6de19c3cdde08c5adddcd7784dd836026dd75a262dd2676c2dcdb46dbdcae7700dc69614cdb9cc1d4db78bcafdb22e5a3db1f1e4f
  | 8, 14 => 0xfe1aa226fe02d276fdcbb131fdae81a5fcfd74c7fcb2d280fc967103fc959272fc481500fbd7cab9fbb7c077fba678c4fb8c9ad2fb7f6cb6fb615ed6fb443382fa3b72c5fa15893bf93689f3f9305a69f886cad6f7705476f6ba45b7f6b1a46cf65a6128f5fca222f5d284e5f589f083f50052a3f4a87c20f43ab31cf3f7ad9df308b9fff2d80fa1f2d2750bf2721ab8f2301733f1ba713ef1b3c92ff19e7e90f1551f9cf0fd7c3cf0c94cbff0a5c57bf00f0daaefced22eef8f5aa1ef602a22ef56e089ef463ff4eed3e918ee9ef714edaeb856ed4cb68cecbf1979ec4689c7ec2c772dec02065ceb9a0147eb6e52dfeacb8008ea37daa7e9c55343e9c11186
  | 8, 15 => 0xffcce61bff42f187ff1600c5fea82cdd
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92fdec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faac905a35aa83b7faaa179779a31aba40a11191f49222e770904481bd85e9baae7be7163e7b9511f56ec382776aa615616992b6f763e0daa35c4f4d0e586cdc5d4d8b8bdc475dbbe84328eb013f2081f13e1a552c3dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272eaf12402a92cbe4227957f719d9378515d5932113753dcd12859ef0120d0f3e11f2fca40f8bd8ba0ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffaaffaaffaaaaaaaaaaaaaaaaaaaaaaffaaff00ffaa0000ffaaff00aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaacc88cc88cc88cc888888888888888888ffaaffaaaaaaaaaaffaaffaaaaaaaaaaf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ccccccccccccccccccccccccccccccccffaaff00ffaa0000aaaaaa00aaaa0000
  | 0, 1 => 0xffff8888ffff8888ffff8888ffff8888ffffff00ffff0000ffffff00ffff0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffaa0000ffaa0000aaaa0000aaaa0000ff00ff00ff0000000000000000000000ff00ff00ff00ff000000000000000000ff00ff0000000000ff00ff0000000000f0f0f000f0f00000f0f0f000f0f00000
  | 0, 2 => 0xff00ff00ff000000ff00ff00aa000000ffff0000ffff0000ffff0000ffff0000ff00ff00ff000000f000f00000000000ff00ff00ff00ff00aa00aa00aa00aa00cccccccccccccccc8888888888888888ffffff00ffff0000ffaaff00aaaa0000ff00ff00ff00ff00ff00ff00ff00ff00ffffff00ffff0000aaaaaa00aaaa0000
  | 0, 3 => 0xfcfcccccfcfcccccfcfcccccfcfcccccf0f0f0f000000000f0f0f0f000000000ffffffffffff00000000000000000000ffff0000ffff0000aaaa0000aaaa0000ff88ff8888888888ff88ff8888888888aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffff0000000000000000ff00ff00ff000000ff00ff0000000000
  | 0, 4 => 0xcc33cc33cc33cc33cc33cc33cc33cc330000ffff0000ffff5555ffff5555ffffffaaff00ffaaff00aaaa0000aaaa0000ffffffff00000000ffffffff00000000f000f000f000f000f000f000f000f00055555555555555555555555555555555ff00ff0088008800ff00ff0088008800ff00ff00ff000000ff00ff00ff000000
  | 0, 5 => 0xffffffffffff0000f0f0f0f000000000fff00000fff00000fff00000fff000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffaaff0000000000ffaaff0000000000f0f0f000f0f0f000f0f0f000f0f0f000ffffffffffffffffff00ff0000000000ffffffffffff0000ffffffffffff0000ffffffff00000000ff00ff0000000000
  | 0, 6 => 0xffff0000ffff0000ffff0000ffff00ff00ff00ff00ff0fff0ffffffffffffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff00ff00f000f000000000000000000000000000ffffffffffffffffffaa0000ffaa0000ffaa0000ffaa0000ff00cc00ff00cc00000000000000000033333333333333333333333333333333
  | 0, 7 => 0xff00f000ff00f000ff00f000ff00f000f0f00000f0f00000f0f00000f0f00000ff88ff88ff88ff880000000000000000ff00ff0000ff00ffff00ff0000ff00ffffffaaaaffffaaaaffffaaaaffffaaaaff00ff00ff00ff00ff00ff0000000000ffffffff0000000000000000000000000ff00ff00ff00ff00ff00ff00ff00ff0
  | 0, 8 => 0xffa0ffa0ffa0ffa0a0a0a0a0a0a0a0a0ffffffffff00ff000000000000000000ffffffff00000000f0f0f0f000000000ffff0000ffff0000eeee0000eeee0000ffffffffffff0000ffffffffaaaa0000ff00ff00ff00ff00f000f000a000a000fcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0fc00fc0000000000fc00fc0000000000
  | 0, 9 => 0xf0f0f0f0f0f00000f0f0f0f0f0f0000000ff00ffffffffff00ff00ffffffffffa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ff88ff8800000000ff88ff880000000000ff00ff00ff00ffffffffffffffffffa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a500000000ffffffff00000000ffffffff33333333333333337777777777777777
  | 0, 10 => 0xffff0000ffff0000f0f00000f0f00000f0f0f0f0f0f0f0f00000000000000000fffffffffffffffff0f0f0f000000000ffff0000ffff00000000ffff0000ffffcccc0000cccc0000cccc0000cccc0000ffffccccffffcccc0000000000000000aa55aa55aa55aa55aa55aa55aa55aa55fc00fc00fc00fc000000000000000000
  | 0, 11 => 0xffa00000ffa00000ffa00000ffa00000fcfcfcfc00000000f0f0f0f000000000fcfc0000fcfc0000f0f00000f0f00000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc8800ff00ff00ff00ff55ff55ff55ff55ffff000000ff000000ff000000ff000000ffffff00ffffff000000000000000000
  | 0, 12 => 0xffaaffaaffaaffaa0000000000000000ffffffffff0000000000000000000000ff00ff00ff00ff008800880088008800ffffffff00000000ffaaffaa00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaaffffffffffffffffaaaaaaaaaaaaaaaa55005500550055000000000000000000f0f0f0f00f0f0f0ff0f0f0f00f0f0f0f
  | 0, 13 => 0xffaaff00ffaaff000000000000000000aaaaaaaa55555555aaaaaaaa55555555aa00aa00aa00aa00aa00aa00aa00aa00ffffff00ffff00000000000000000000f00ff00ff00ff00ff00ff00ff00ff00faaaaaaaaaaaaaaaa0000000000000000fc00fc00fc00fc00fc00fc00fc00fc00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
  | 0, 14 => 0xfff00000fff00000f0f00000f0f00000ffffff0000000000ffffff0000000000000000ff0000ffff000000ff0000ffffff00ff00ff00ff00ff00ff00aa00aa0000ff00ff00ffffff00ff00ffffffffffff00ff00ff00ff00fa00fa00fa00fa00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a0f0a0f000f0a0f000f0a0f000f0a0f000
  | 0, 15 => 0xcccc3333cccc3333cccc3333cccc3333ffaaff00ffaa0000ffaaff00ffaa0000fcfcfcfcfcfcfcfcf8f8f8f8f8f8f8f8ffffccccffffccccffffccccffffccccffff000000000000ffff000000000000ffffffffffff0000ffffffff00000000ff00ff00ff00ff00f000f000f000f000ffffffff00000000fafafafa00000000
  | 1, 0 => 0xf0f0f0f0f0f0f0f0f0f0f0f0a0a0a0a0ff0fff0f00000000ff0fff0f0000000000550055005500555555555555555555ff00ff00ff00ff00fa00fa00aa00aa00a8a88888a8a88888a8a88888a8a88888fcfcccccfcfccccc000000000000000000000000ffffffff00ff00ffffffffffffa0ffa0ffa0ffa00000000000000000
  | 1, 1 => 0xfff0fff000000000fff0fff000000000ff00ff00aa000000ff00ff00aa000000f0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffff00ff00ff00ff00aa000000aa000000aaaaaaaaaaaaaaaa5555555555555555f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0ffffffffaaaaaaaaffffffffaaaaaaaa
  | 1, 2 => 0xeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee88888888888888888888888888888888ffffffff00000000aaaaaaaa00000000ffffccccffff0000aaaa8888aaaa0000ffff0000ffaa0000ffff0000ffaa0000ff88ff88ff88ff888888888888888888fafafafafafafafafafafafafafafafaa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0
  | 1, 3 => 0xffffffff88888888ffffffff88888888fff0fff0fff0fff0aaa0aaa0aaa0aaa0ff00ffff0000ffffff00ffff0000fffffcfc0000fcfc0000fcfc0000fcfc00000000000000ff00ffffffffffffffffffff00ff00ff00ff00a000a000a000a00000ff00ff00ff00ff00ff00ffffffffffffffffffffaaffaa0000000000000000
  | 1, 4 => 0x55ffff0055ffff0055ffff0055ffffff00ff00ff00ff0000ff00ff00ff00ffffaaffaa00000000ffaaffaa00000000cccccccccccccccc333333333333333300ff00ff00ff00ff00ff00ff00ff00fffcfcccccfcfccccca8a88888a8a88888c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3c3ffffffffffaaffaaaaaaaaaaaaaaaaaa
  | 1, 5 => 0xffffccccffffccccaaaa8888aaaa8888ffffffff00000000f000f00000000000fffffffffffffffff0f0f0f0f0f0f0f0cccccccc33333333cccccccc33333333fff0fff0fff0fff00000000000000000cccccccccccccccccccc8888cccc8888ffaaff00aaaa0000ffaaff00aaaa000099999999999999999999999999999999
  | 1, 6 => 0xffffffff0000000000000000fffffffff8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ffff0000aaaa0000ffff0000aaaa0000ffffffffff00ff00aaaaaaaaaa00aa00ffff0000ffff0000ffff0000aaaa0000f0f0f0f0f0f0f0f00f0f0f0f0f0f0f0fff00ff0000000000f000f00000000000aaaa0000aaaa0000aaaa0000aaaa0000
  | 1, 7 => 0x5555555555555555aaaa5555aaaa5555aaaa5555aaaa5555fc00fc00fc00fc00f000f000f000f0000055005500550055ffffffffffffffffccccccccccccccccc8c8c8c8c8c8c8c8fffff0f0fffff0f0fffff0f0fffff0f0ff0000ffff0000ffff0000ffff0000ffff00ff00aa00aa00ff00ff00aa00aa00
  | 1, 8 => 0xffffffffffffffffaaaa0000aaaa0000ffffffffffffffffffaaffaaffaaffaa55555555555555550000000000000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffff0000ffff0000ffff5555ffff5555ffccffccffccffcc0000000000000000aaaaaaaaaaaaaaaaffffffffffffffff
  | 1, 9 => 0xf0f0f0f0f0fffff0f0f0f0f0f0fffff0000000000000000ff00ff00ff00ff00ffccffcc00000000ffccffcc00000000ffffffaaffffffaaaaaaaaaaaaaaaaaaffffffffffffffff00ff00ff00ff00fffcfcfcfc00000000fcfcfcfc000000000000ffff0000ffff0000aaaa0000aaaaffffffffffffffffff00ff00ff00ff00
  | 1, 10 => 0xf0f0f0f0f0f0f000f0f0f0f0f0f0f000ffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ff00ff00ff00ff00ff000000ff000000fff0fff0fff0fff0fff0fff0fff0fff033333333333333332222222222222222ffffffff00f000f0ffffffff00f000f0ffffccccffff0000ffffccccffff0000
  | 1, 11 => 0xfff0fff0fff0fff0f0f0f0f0f0f0f0f0ffffff00ffffff00ffffff00ffffff0000000000ffccffcc00000000ffccffccffffffff00ff00ffffffffff00ff00fffcfcfcfcfcfcfcfc000000000000000000f000f000f000f000f000f000f000f0ffffffffffffffffffffffff00000000ffffffff00330033ffffffff00330033
  | 1, 12 => 0xffffffffffffffffffffffffaaaaaaaa000000000000000055555555ffffffffffffffff0a0a0a0affffffff0a0a0a0affffffffffffffff000000000000ffffffffffff00ff00ffffffffff00000000ffaaffaaffaaffaaffaaffaaffaaffaaffffffffffffffff00f000f000f000f0fffffffffffffffff0f0f0f0a0a0a0a0
  | 1, 13 => 0xffffffffffffffff00ff00ff00000000ffff5555ffff0000ffff5555ffff0000cfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcf0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0cfffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000fffffffff0f00000fffffffff0f00000f0fff0fff0fff0fff0fff0fff0fff0ff
  | 1, 14 => 0xffccffccffccffccfcf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0ff00ff00cc00cc00ff00ff00cc00cc00ffff0f0fffff0000ffff0f0fffff0000ffccffccffccffccffccffccffccffcccc00cc00cc00cc00cc00cc00cc00cc00ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000
  | 1, 15 => 0x5555444455554444555544445555444400000000fcfcfcfc00000000fcfcfcfc05050505050505050505050505050505fa00fa00fa00fa00fa00fa00fa00fa00f0f0f0f0f0f0c0c0f0f0f0f0f0f0c0c0ffffffffccccccccffffffffcccccccccccccccc00000000cccccccc00000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 2, 0 => 0xfff0fff0ff00ff00f0f0f0f0000000001111111111111111111111111111111100ff00ff00ffffff00ff00ff00fffffffe00fe00fe00fe00fe00fe00fe00fe000f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5f5500550055005500550055005500550000007777000077770000777700007777aaaaaaaa00000000aaaaaaaa00000000
  | 2, 1 => 0x5555000055550000555500005555ffffffffff00ff00ffffffffff00ff00f0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a0ffffffffffffffffaaaaaaaa00000000000000000000000000ff00ff00ff00ffff00ff00f000f000ff00ff00f000f0000000000000000000fcfcfcfcfcfcfcfc00000000ff00ff0000000000ff00ff00
  | 2, 2 => 0xdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcdcffffffffffffffffaa00aa00aa00aa00ffffffff00aa00aaffffffff00aa00aa0000ffaa0000ffaa0000ffaa0000ffaaffff0000ffff0000ffaa0000ffaa000000000000000000000f0f0f0fffffffffffffffffffffffffaaffaaffaaffaaff000000000000ffff00000000ffffffff
  | 2, 3 => 0xff00ff00ff00ffffff00ff00ff00ffffffccffccccccccccffccffccccccccccffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa00f0f0f0f0f0f00000f0f0f0f0f0f0000ffaaffaaff00ff00aaaaaaaa0000000003030303030303030303030303030303ffffffffffffffff8888888888888888fcccfcccfcccfcccfcccfcccfcccfccc
  | 2, 4 => 0xfcfc0000fcfc0000fcfc0000fcfc00ff00ff00ff00ff0fff0fff0fff0fff07070707070707070707070707070707ffffffffffffffff0033003300330033ff88ff88ff88ff88ff88ff88ff88ff88ffffffffaaaa0000ffffffffaaaa0000aaaaaaaaaaaaaaaaffaaffaaffaaffaaffeeffeeffeeffeeaaaaaaaaaaaaaaaa
  | 2, 5 => 0xffffffffffff0000aaaaaaaaaaaa0000ff00ff00ff00f000ff00ff00ff00f000ff00cc00ff00cc00ff00cc00ff00cc00ffffffffffffffff00000000aaaaaaaaff0aff0aff0aff0aff0aff0aff0aff0affffffffffffffff000f000f000f000f00003333000033330000333300003333ff0fff0fff0fff0fff0fff0fff0fff0f
  | 2, 6 => 0x33333333333333330fff0fff0fff0fff0fff0fff0fff0ffff0f0f0f0fcfcfcfcf0f0f0f0fcfcfcfcffffffff000f000fffffffff000f000fff00ff00ff00ff00aa00aa000000000000fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc00fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8
  | 2, 7 => 0xf0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ffffffff03030303ffffffff03030303fffffffffffffffff000f000f000f000ffff0000ffff0000ffffccccffffccccffffccccffff00000000000000000000fffff000fffff000fffff000fffff000ccccccccccccccccddddddddddddddddffff0055ffff0055ffff0055ffff0055
  | 2, 8 => 0xffffffffffffffffa0a0a0a0a0a0a0a0000000000000000000000000ffffffff00000000fff0fff000000000fff0fff0f0f0f0f0f0a0f0a0f0f0f0f0f0a0f0a00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a00000000000000007777777777777777f0f0f0f0f0f0f0f0f0f0f000f0f0f0008c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c
  | 2, 9 => 0xffffffffffffffff0000000000ff00ffffffffffffffffff0a0a0a0a0a0a0a0a0000000000000000ffffccccffffccccffffffffff000000ffffffffff0000000f0f0fff0f0f0fff0f0f0fff0f0f0fff00000f0f00000f0f00000f0f00000f0f0000000000000000ffaaffaaffaaffaa0f0f0f000f0f0f000f0f0f000f0f0f00
  | 2, 10 => 0xffffffffffffffff333333330000000003030303030303030f0f0f0f0f0f0f0fffffffffffffffff000000ff000000ffffffffff0f0f0000ffffffff0f0f0000ffffffff000000ffffffffff000000ffffff0303ffff0303ffff0303ffff0303ff00ff00ff00ff00fc00fc00fc00fc000000fff00000fff00000fff00000fff0
  | 2, 11 => 0x33330000ffff000033330000fffff0f0f0f0f0f0f0f0f0f0f0f00000000033223322332233223322332233223322afafafafafafafafafafafafafafafaf0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0accffccffccffccffccffccffccffccff00cc00cc00cc00cc00cc00cc00cc00ccffffffffffffffff0000aaaa0000aaaa
  | 2, 12 => 0xff00fc00ff00fc00ff00fc00ff00fc00f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0c0f0f0f0f0f0f0f0f0f000f000f000f0008f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8ff0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0ffff0000ffff0000ffff0f0fffff0f0ff0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaff00ffaaff00ffaaff00ffaaff00ff
  | 2, 13 => 0xffff0000ffff0000fafa0000fafa0000ffff0000ff000000ffff0000ff000000fff0ff00fff0ff00fff0ff00fff0ff0000ff00ff00ff00ff0000000000000000f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0a0affff0a0affff0a0affff0a0a000000000f0f0f0f000000000f0f0f0f00ff00ff0000000000ff00ff00000000
  | 2, 14 => 0xfffff0f0ffff0000fffff0f0ffff000000000000ffffffff00000000f0f0f0f000330033003300330033003300330033ff00ff00ff00ff00ff00ff00cc00cc0000000000ffffffff00000000ff00ff00ffffffffffffffff0000f0f00000f0f0000000000000000055ff55ff55ff55fffff0fff0f0f0f0f0fff0fff0f0f0f0f0
  | 2, 15 => 0xffffffffffffffff00aa00aa00aa00aaffff0f0fffff0f0f0000000000000000ffff000fffff000fffff000fffff000fffffff00ffff0000ff00ff0000000000ffff0f0fffff0f0fffff0f0fffff0f0f0f0f00000f0f00000f0f00000f0f0000cfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0ffffffffffffffffffafafafaaaaaaaaa
  | 3, 0 => 0x5555ffff000000005555ffff0000000055555555000000005555555500000000ffffff0000000000ffffff0000000000ffaaffaa00000000ffaaffaa0000000000000000fff0fff0fff0fff000770077007700770077007700770077000000ff000000ff000000ff000000ff0000ffff0000ffff0000f0f00000f0f0
  | 3, 1 => 0xffffffffffffffff0055005500550055ffffffffffffffff00ff000000ff0000ff00ff00ff00ff00cc00cc00cc00cc00ffffffff00000000ffffffff00ff00ffff00ff00ff00ff00ff00f000ff00f00003033333030333330303333303033333005500ff005500ff005500ff005500ffffffffffffffffffeeeeeeeeeeeeeeee
  | 3, 2 => 0xffff0000ffff0000a0a00000a0a00000ffffff00ffffff00aaaaaa00aaaaaa00ffffffffff00ff00ffffffff00000000000f000f000f000f000f000f000f000f00000000777777770000000077777777ff00ff00ff00ff00ff00ff00ffffffffffffffff00cc00ccffffffff00cc00ccffffffffffffffff00cc00cc00cc00cc
  | 3, 3 => 0xff00ff00ff00aa00ff00ff00ff00aa000f000f000f000f000f000f000f000f00ff00ff00ff00ff00ff0fff0fff0fff0fffccffccffccffccaa88aa88aa88aa88ffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f0f000000000f0f0f0f00000000f000f00000000000f000f00000000000fffffffffffffffffafafafafafafafa
  | 3, 4 => 0x5555ffff5555ffffffffffffffffffffffffaaaaffffaaaaff00aa00ff00aa00ff00aa00ff00aa00ccddccddccddccddccddccddccddccdd00550055005500550055005500550055ffffffffffffaaaaaaaaaaaaaaaaaaaaffffffff00000000ffffffff0f0f0f0fffffffffffaaffaaffffffffffaaffaa
  | 3, 5 => 0x545454545454545454545454545454540000000000000000ffffff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ffffffff00ff0000ffffffff00ff0000ffffffffffffffff2222222222222222ffff00ccffff00ccffff00ccffff00cc00ff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0f
  | 3, 6 => 0xffffffff00550055ffffffff0055005500000000000000000000ffff0000ffff0000000000ff00ff0000000000ff00ffababababababababababababababababfefefefefefefefeaaaaaaaaaaaaaaaaf0fcf0fcf0fcf0fcf0fcf0fcf0fcf0fc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00
  | 3, 7 => 0xffffffffffffffff0303030303030303ff0fff0fff0fff0f00000000000000000000000000000000ffffffffff00ff00aa00aa00aa00aa00ff00ff00ff00ff00ff00ff00ffaaffaaff00ff00ffaaffaa00ff00ff00ff00ff00ff00ff00000000aaffaaffaaffaaffaaffaaffaaffaaff00000000000000005500550055005500
  | 3, 8 => 0xffffffffffffffff0000333300003333ffccffccffccffccccccccccccccccccffaaffaaffaaffaaff00ff00ff00ff00ffffeeeeffffeeeeaaaaaaaaaaaaaaaa03ff03ff03ff03ff03ff03ff03ff03ff88ff88ff88ff88ff88ff88ff88ff88ffffffff00ffffff00ffff0000ffff0000ff00ff00ff00ff00ff00ff00f000f000
  | 3, 9 => 0xcccccccccccccccccc88cc88cc88cc88f0f0f0f0f0f0a0a0f0f0f0f0f0f0a0a0ffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000000000aa00aa00aa00aa00aa00aa00aa00aaff03ff03ff03ff03ff03ff03ff03ff030000000000000000ffffffffffff0000faaafaaafaaafaaafaaafaaafaaafaaa
  | 3, 10 => 0x5f5f5f5f5f5f5f5f00ff00ff00ff00ff00f000f000f000f0fff0fff000000000f0f0f0f000000000fffafffafffafffaaaaaaaaaaaaaaaaacccccccccccccccccccccccc88888888aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000fffff0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5
  | 3, 11 => 0xffff000000000000ffff00000000eeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaae0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0eecceecceecceecceecceecceecceeccf0f0f0f0f0f0f0f0f0f00000f0f00000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0fafafafaaaaaaaaafafafafaaaaaaaaaffffaa00ffffaa00ffffaa00ffffaa00
  | 3, 12 => 0xffccffccff00ff00ffccffccff00ff00fafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaffffffffffffffffcccccccc00000000eeeecccceeeecccceeeecccceeeeccccfffcfffcfffcfffcfffcfffcfffcfffc
  | 3, 13 => 0xaaaaaaaa00000000aaaaaaaaffffccccccccccccffffcccccccccccceaeaeaeaeaeaeaeaeaeaeaeaeaeaeaeaffffccccffffccccccccccccccccccccffffffffffffffffc0c0c0c0c0c0c0c00000000000000000ffffffff00000000ffffffffccccccccccccccccccccccccf0f0f0f0c0c0c0c0f0f0f0f0c0c0c0c0
  | 3, 14 => 0xf0f0f0f0f0f0f0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcf0f00000000000000000ffff0000ffff0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaaffffffffccccccccffffffff0000000044444444444444444444444444444444ffccccccffccccccffccccccffccccccffffffaaffffffaaffffffaaffffffaa
  | 3, 15 => 0xffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff033330000333300003333000033330000fff0fff0fff0fff0ff00ff00ff00ff00f0c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0ffeeffeeffeeffeeffeeffeeffeeffeef0f0f0f0f0f0f0f0c0c0c0c0c0c0c0c000000000ffff000000000000ffff0000
  | 4, 0 => 0xfefefefefefefefefefefefefefefefeffc0ffc0ffc0ffc0ffc0ffc0ffc0ffc0ffffccccffffccccffff0000ffff0000ffffffffaa00aa00ffffffffaa00aa00eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaafff0f0f0fff0f0f0fff0f0f0fff0f0f0fffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffffff000000000000
  | 4, 1 => 0xfcfcfcfcccccccccfcfcfcfcccccccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaaffffaaaaaaaaaaaaffffaaaaaaaaaaaaffffffffffffffffff000000ff000000fffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff000000f0f00000f0f00000f0f00000f0f0
  | 4, 2 => 0x33333333000000003333333300000000ffffffffaaaaaaaaffffffff00000000fffffcfcfffffcfcfffffcfcfffffcfc0000ff000000ff000000ff000000ff00f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a000000000ffffffff0000000000000000ee00ee00ee00ee00ee00ee00ee00ee00ffffffffffffccccffffffffffffcccc
  | 4, 3 => 0xffccffccffccffccff00ff00ff00ff00fafaf0f0fafaf0f0fafaf0f0fafaf0f00000cccc0000cccc0000cccc0000ccccfffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000000000000000000000ccccccccccccccccfffffffffafafafafffffffffafafafaffffffffffffffffcccc0000cccc0000
  | 4, 4 => 0x22222222222222222222222222222222fffffffff000f000fffffffff000f000ffffaaaaffff0000ffffaaaaffff0000eeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaafffffafafffffafafffffafafffffafaffffffffcc00cc00ffffffffcc00cc00ffffffffff00ff00ff00ff00ff00ff00ffffffffffffffffffffccccffffcccc
  | 4, 5 => 0xfcfcfcfcfcfcfcfccccccccccccccccc00000000f0f0f0f000000000f0f0f0f0ffffaaaaffffaaaaffff0000ffff00000000ffff0000ffff0000000000000000ffffffffffffffffffccffccffccffcc50505050505050505050505050505050ffffffffffffff00ffffffffffffff00ffffc0c0ffffc0c0ffffc0c0ffffc0c0
  | 4, 6 => 0xaaaaaaaaaaaaaaaaffffa0a0ffffa0a0ffffa0a0ffffa0a0fafafafafafafafaaaaaaaaaaaaaaaaaffffffffffffffffcc00cc00cc00cc0033003300330033003300330033003300fffffff0fffffff0fffffff0fffffff0ffccff00ffccff00ffccff00ffccff00f0f0f0f0f000f000f0f0f0f0f000f000
  | 4, 7 => 0xececececececececececececececececffffcc00ffffcc00ffffcc00ffffcc00fffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff00eeeeeeeecccccccceeeeeeeecccccccc30303030303030303030303030303030
  | 4, 8 => 0xffffffffffff0000ffff0000ffff0000faf0faf0faf0faf0faf0faf0faf0faf0ffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff033333333333333330000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeeefafafafafafafafaf0f0f0f0f0f0f0f0
  | 4, 9 => 0xfffafffafffafffafffafffafffafffaffffffffa0a0a0a0ffffffffa0a0a0a0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfc00000000cccccccc00000000ccccccccfcfcfcfcf0f0f0f0fcfcfcfcf0f0f0f0
  | 4, 10 => 0xffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff0000000055555555000000005555555500000000fffffffffffff0f0fffffffffffff0f055550000555500005555000055550000fafaaaaafafaaaaafafaaaaafafaaaaaffffffffc0c0c0c0ffffffffc0c0c0c0eeeeeeeeeeeeeeeecccccccccccccccc
  | 4, 11 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x24080040740180201404400c02004004
  | 5, 0, 0 => 0x24020040500141606c020040d5038030080105141800801068195058180080504d41605c02014135058020540101541200801014145048110080504d412008010140a500c110080104140f024020040d5038030080103540900805030045024080040502d406008010140a5
  | 5, 0, 1 => 0x6008010141950600800405065416084020040d50801f07805065416024020040750441f0780507540e0240200407505c020141c04d40600801034055
  | 6, 0, 0 => 0x58090080105022603809008050c00a6058110082f0040560b809008010140a6090110141c04c2d605821008010140a60582c008010140a6058090ac010140a60382a008010140a60a41107c1e01419605828008010880a60901600827014196090110080504c26605809008010142560901607c230140a605809008010880a6
  | 6, 0, 1 => 0x580900805050306024010142d0dc0a605809008050501360583c0080101419605828008050c00a60ec16024020040d60583a0080108839609016004050e019605809008050c00a6024020040d0143760901600801014366058090080504c0a6090160d434004056058090040d0142d60cc32024020040560580900801014316
  | 6, 0, 2 => 0x583a008050c039609011008050704860b80908c01014196058090080101447605809008010884660583a00845004056090110084401413603803008010140a610c1604402014136090160084200405609011104010141c605840008010140a6058180080108819605803024020041460903f0f8010140a605809008010143d6
  | 6, 0, 3 => 0x90160d0010142d6058010142d1380a605809008010680a6090110085306852602402004050700a6090160080114419605809008010145060580913c010140a605818008050c0196058020040d0144e60901608c011340a60584c008010143d612c16024020042260901604401128196044020141c04c49603c09008010140a6
  | 6, 0, 4 => 0x17c09008010141960901600c0200414612c16024020143060445e17401014196058091705b01419605809008010145a6090020d001014376008010144e0dc0a6090590ac01014586024020040507014604409008050701360444515c0101456605809008050c04660582000855004056090160e8020141360901100801014546
  | 6, 0, 5 => 0x902e08c010140a6090110081c04c6a6090161a46813419605809004050b46760481100801188056080090200101419605809008220c00a60c809008011880560580900801014666058090080101465605864008010141460c809004050b419605863024020046260580900801014616058111800101419604402114010141c6
  | 6, 0, 6 => 0x44090080101410605802004051cc196090161c8010147160901107c020141d603809004050b40a605809008010346d60c80917001014196090161c0010146f6090110080507013605811008011b8196090161705b1b419604409020010146c602402004050dc6760380900801034056090161ac01014196024020040d0140c6
  | 6, 0, 7 => 0x5809004050502d602402004050dc0a61e8160087900405605828004050b40a60c802004051381960c8090085b01419605809004050b40a604478008010141c6024021dc010140a605817008011880560902007c0201419605809170010146761d8320080101419602402004051d40a60580900801034056090161d002014136
  | 6, 0, 8 => 0x90160440220c8261ec2013c0101419605802004052040a605809008010148060240200405050376090110087f0141961f80900801014196090161c0010140a6090111f4010141c60901608c0101447609020020010141961f018008010141961ec1113c010141d605802004051386760a002004050dc0a6058090085b014676
  | 6, 0, 9 => 0x90162240101414605818004050b41961d8590ac0101419622016024020040d6090160448701413605886004050b40a61f009008530140a60e802004050dc3960580900801014856058090080d0140460901608002004076024590200101419609011020010146c60583a004050b4396090162100200405605809170010140a6
  | 6, 0, 10 => 0x588e008010140a609072008010141c605809004050b4466038030440200462610c110080507013609011234010141962301100801014196090160083400405605802004051380a6058090085b0140a605809008010148b609016044020048a60581800801188056090110080101410605809008010886160584000801014506
  | 6, 0, 11 => 0x581b008010140a60907e0080101419612c0900801014376058090080101498605809008972580a60583a00801014956090110081c04c226090110080101494612c16024010142d60c8090080101467602402004050dc46624c090080101419605802004050504e6058090080101492605809244012400a623c2e08c01014196
  | 6, 0, 12 => 0x2402004050301960441e0f8010141d60901608c010149e60580900801014676090161700101414605809008010146f605809004220b40a627409008010140a60249c008010140a6048110080101419626c16024020040560c80900801014196058090080103422605809008010149a603809008010146760580200405264396
  | 6, 0, 13 => 0x58a50080101414605803024020040d603809020010140a6058090080d0143060801e0f8010141960901100805030046090161e4010147160580907c020140a60901604402014a46090020141c04ca360901604402014a2602402004220dc0a60c809008010140a609016044a1014196058090080128005627c16044020040d6
  | 6, 0, 14 => 0x5809008010140a609011008aa0141c6058a9008010140a602402014300dc0a605809020010140a609016044022a0196024020040529c19603809008010141460240215c010140a60900f044020040d605809014300b40a60907708c010140a6090200ac010141960901600801014a6612c16008010144e602402004050300a6
  | 6, 0, 15 => 0x901604401014b26058022c4010140a60ec09008012c00a605828008010141460580900801014146090160083400422605802004221380a605874008010149560901100853014af6058022b8010140a6058182b402004056090111f405070136024590ac0101419605811008ac0141960902e08c01014ab6058090d4680140a6
  | 6, 1, 0 => 0x58180080101419605886008010140a60a4160083400405605809008011340a6090160083401430605802014301380a6058092d8010140a62d420008010141960383a008010141960580900801014b4605c02004620141c60584c008010140a60583a008010141d6090b3044020141360381800801014196090571e401014566
  | 6, 1, 1 => 0x582c008010146f60243f0f801014196090200080106819609011008bb0141c605809008010886762e8090f8010140a6090b900801014196090162e0020040d612c0e024020040560383a008010140a609011008010681d605809008050100a603809008010140b60c80900801088196090021e4010141c60581100801014b76
  | 6, 1, 2 => 0x9011008012f81960905d2f401014196058090080103496605809008050c0676090160e841004056090590ac010140a60909c08c010140a6024590080106819603809008010880a60c809008050c01961e811008010681962f0160240200405612c16024020040561e8160440201413605809008010140b6
  | 7, 0, 0 => 0x9016320010142d029c2404402004050dc1d70580900801014b0029c16044020040531c497090163180200405051c2405811004220b4c5705886044010142d065c7c0440900853014197058021e40101449065c24310020040530c197090c20440200405065c2403811004050b4197090110080101437305c24058112b4050c05670001602402004220298c00901604402004bf7
  | 7, 0, 1 => 0x90d00440200422065c2404402004051d41970901604401014cf065c24058ad0040528c56709016044ce004050b5c1633411008050c0197090110080103405031c2405820004050b41970901604402004cc015c24038110080118805709016008050c0cb28dc330581100845004057090160082301430029c16044ca00801088197090160440201430161c240440200462014c97
  | 7, 0, 2 => 0x90110080108837315c16024d4008010141970901604462014300b5c2405811008010149e7090160800200462015c2404457004050b4197058110240216c05065c24058020143028c1970901600801014a3161c24058111880504c2d70901634c2301430065c2405869004050b4197090160080504ca3065c240581100805348197344160440200405065c2404402004050dc677
  | 7, 0, 3 => 0x901133802004050ddc24044050c02d0dc1970a424044020041a065c2405802004053680a7090200080101437065c240c81117001014197364160240200405029cd80581100801014197090161a40200462015c240581135c01014197058090080114c05029c160440225c9612419709016044010142d32dc2432002004050dc0a7058cd00801014a3065c1604409008d6014d57
  | 7, 0, 4 => 0x581100801014dd065c24044021880504c37709016044010142d065cdc0581100801088197090690080101437065c1602402004050b40a7058112380200405065c2405801188050b4a37090161a4020040536dc9f058020040528c1971e816044010142d065c7605811008010140a709016044020040d1b5c240440215c011880570cc240581100801089c160444117801014197
  | 7, 0, 5 => 0x90110080107022065c1602459004050b4197058090087900405065ce3058020040528c1970901100801014cb0ddc1638809008050c01971e8160440200462015c33090160442b004057090010142d28c37065c24058020040528ce170901100862014300ddc2405811008e00040570580937c0200405029c160440924401240197378761640200405065c240581113c01088197
  | 7, 0, 6 => 0x58091640200462015c240581100801014e67090160445c0040519dce505811004050b4197058090080101496029c1604402004051380a7090110d46801437065c330588f0440200405709016008050c0a3029c24058110d468014db70900200462014a30ddc240581100801014e470cc240b81100801015c24058110080103405705811024020040531dc24058110d468188057
  | 7, 0, 7 => 0x901604402004222adc240c8110085b01419709016044010142d029ce90581107801014197058110240225c96065c16044010882d124197058113280201430065c24044021dc010140a7294320440200405065c33090160e802004057090163a001014da065cd9058110080108839739c24058110080504dc0005809008050c00a60449c0080101449065c240581100834004057
  | 7, 0, 8 => 0x90de1640200462015c110080108837124197090d000801014a3065ceb0441e004050dc1970cc24058110080504dc3204402004051241970901600801014a33bdc1606c1100801014197090ee0440200422065c16328020040528c19709016044ed014ec065c1604402004620884973ac160441e00462015c240ec11004b00b419709016044ea00405065c2437859004050b4197
  | 7, 0, 9 => 0x901604401014140b5cdc05811008050c01970cc163341100801015cd90583a00801014397058a5044020040519dc1604402004052fc497058090089700405029c243d011004050b4197090160444100462015c330901604402014307090110080101437029c16008792c4010141970900f00801014a3065c24058f33c8050b4197090f104402004223c1c160443511401014197
  | 7, 0, 10 => 0x274110240200405065c240580208c01014ab70588f04402004052adc110249c0080101419709016044010142d149c24058f608c010141970cc24058d308c01015c24058f3008f21880570581107c0201449065c160440200405124c17090111040101437065c24058f5008010140a7090160444f01430065cdc058020040532ca370902e04402004052adc240581117001014197
  | 7, 0, 11 => 0xcc24044010142d0ddc1604409004220b4197090110080118805099c240584f0040528c1973e816044f90142d065c243cc023c8050dc1973701600801014a3065c163e00200405124197090110080507030065c24058f7044020040570a47b0440200405075c1604402004051241d70cc9f0581100801015c24044020141c04c1970cc24058020040528dc24058110085b014677
  | 7, 0, 12 => 0x9011004620141c0b5c2405811008013fc19709016044011342d065cfa05811008f9188057090163882b00405065c24008010141c28c1973641604402014300e5c2404402004050dc5270581100801014fe065c2405811004903f4197090163f00200405029cfa05809008010140a7090160440206830065c24044020040505037705811008010144919dc24058113ec01014197
  | 7, 0, 13 => 0xa47b0800200405065c16044ce0080101449705811014300b449065c160800200405124197090160440101503065cfa044023e4050dc1970901600801068a3065c33058e202402004057058090080103405065c160240200422408197058c80080101449029c240581100862014487058110240200462089c240440200405404197220160440240030065c160440200422124c57
  | 7, 0, 14 => 0x90110080113437065c11008570040512419709016024020040d015c240581100801134db70901604402014302adc3b05809008010140a7058110086201413125c160440900801014bf7038200240200405065c161a402004051241972201600801400a3065c24044b6004050dc1973641600801014a30e5c2405811170010140a7044090080108837065c320440900801014197
  | 7, 0, 15 => 0x90160440200405215c16024010142d0640a704402014300dc49065c24058d308c01014ab7090160440203405011c240581100907004057090160440225906065c16044020040532c4973701600801014a3029c160440907c02014197058110240200405305c240580200405414197058010142d28c49065c240590400801014197058090080101430029c1604402188050c0497
  | 7, 1, 0 => 0x58110d46801449065c24058020040542c0a7090164280200405029c240581142402004057090110083e00405075c1616402004051381970580200462014a3125c24008571e401014197038110240800405065c330581132802004057058110080101508065c163e00900801014197090f104402014303c1c24058e20086d0c01970901600801014a32adc1604409008010141d7
  | 7, 1, 1 => 0x90160440200422185c0900801014370640a7058110240200422315d0e05809004050b4197090160450d00405065c243c4020040528cf0709016024010142d029c8809016044020040d70907c0440214c05029c330900f0440200405700801014a30dc49065c16024020040d0140a709016044020150c0c1c1602402004620140a70cc243401100801015c160440900801014677
  | 7, 1, 2 => 0x90200083e00405065c2405811008010148b7438160240200462015c16044ce0240200405709016008010150c28dc1604409014300b419736424058110080504dc160800900801014197058cd3880200405065c240583508c010140a70381102402004051b1c1629411008010140a7090160087900405065c242e8110f801188057058c80240200405029c2404402004b043c197
  | 7, 1, 3 => 0x581102402188050c1c160240200462014147438090080101437065c240440200405450197044090085700405065c33090160444f004057091130440200462015c2402402004050dc0a705811024021880504dc240581100801015127058c80a00200405029c2405811008014440570ccdc0581100801015c160246900801014197058110080101510065c24058110085b0140a7
  | 7, 1, 4 => 0x9016044680151a065c1102402014300dc19709016008010151928dc291ec11008010140a70cc240440200405071c1604402004051240a70907c0440214c05149c16044090200101419709016460023c805065c160440900801014cb7058030440900801189c240581100917088197058110080101508029c16024010142d28c1970901604402015160c1d15058020040528c197
  | 7, 1, 5 => 0xcc240581100801069c16044410040512419705811024351a005065c164740900801014197090160449100490029c240580200405458a3709016044010151c065c0e04409008010140a70ec11008012c049065cde164020040512419705809008011880528dc7605811008010881971f0160240200405029c2405811008010151b7058a90440200405065c2405811004050b4467
  | 7, 1, 6 => 0x9016044020141c04dc2405923008010143d70581102402004051b1c332201604402005007488160440200405029c240592104402004057090160087900405029c0900801014a30dc1970909c1a40200405065c243782000801014197090160440200520015c240591f00801014197090160440200405249c24044021100118805710c160440200462015c1647809008010140a7
  | 7, 1, 7 => 0x5811008010884e065c16044020040512452709016008220c0a3065c240580200405498197090160440215401089c4b09016044010142d7090160440101525065c16044020040505049705811114010142d065c240c811008010146770cc16044010142d125c2404402004050dc4670901608c0101490029c76058110ac01014197090160440200405491c163cc023c805124197
  | 7, 1, 8 => 0x12c2404402004050ddc1604409008010140a70901604402004bf1a9c16044b600405124197090164a0010142d029c3309016388020046d7044021140101437065c3304402004050dc4970cc240592300801015c2405811008972580a709016044020149636dc24058f8008010146f7058110084500462015c240443527068014197090110080101527065cc00901604402004227
  | 7, 1, 9 => 0x58094b40200405065c2405811008010342270581100801014494b1c240592b004050b4197090160440200405269c1604428008010140a70901604402004054a9c240440214c054a4197090160800200405075c1604409104010141970ec1102402004b0065c1100801188050704971e816044ad00801015cde0245900801014197058110080113449065c2405811004220b4197
  | 7, 1, 10 => 0x90160442b00462015c240581100801014bf70900e0800200405065c160440900801014147090160441f00805209c240b811004050b41970cc1604409004050b5c7605811008050c0197090160083400405065c760581100801014587058020040513819029c2404402004220dc1970901604402004054bdc240581100801088db7058f3024023c805065c240592e00801014197
  | 7, 1, 11 => 0x9016044010882d029c1602402004050dc0a7090160080101532065c240583a004050b4197090164c40200405065c76058020040528c197090111045d00405065c240b81100801188057090110ac0101437065c24058df08c010141970581100845004053c1c240581100801015307058110240200405149c1623c11004050b41973ac160240200405029c240449c008010140a7
  | 7, 1, 12 => 0x901604402188301a9c1618c09008010141973002405811008050c1c240440200405324197090160e80200462015c29058110085500405705811008050c04e065c8f04402004050dc1970901604402188131a9c16044092d8010141970901604402154050c1cba0443e004051241970900e0440800405065c33044090080101437709016008230040d015c1623c1100801188057
  | 7, 1, 13 => 0x90160440504c2d065c16008010144e28c1970900e04402004051b1c2405802004054d80a70cc2405811008220c1c2404402004220dc0a709016008550040528dc240c811008010140a7058114d40101449065c240e802004050dc1973441600801014a3065d3405811008010141970901604402004a0015c1102402004620141c705811024020044d065c240581100801015337
  | 7, 1, 14 => 0x901634c0101536065c1633411004050b4197058110e802004050e5c24058010142d32ca370901608c010142d029c24058113380200405709016044050c02d065c240581117001088197091380440200405065c240582000801014197090160440201537355c2405811004050b4587038091640200405065c24058020046228c6a730024058020040528dc1602402004680140a7
  | 7, 1, 15 => 0x27c16044010142d065c24058f8008010140a709011270020044d065c24058010142d28c1970901604402034050c1cdc058020042228c197090112b40101437159c24058110086201430709016044021880504dc00090110080507013609016044024e462015c330901600801088a37090160d4691a005065c240581107c020140a7090161a40200405065c24058df08c010140a7
  | 7, 2, 0 => 0xcc244f01100801015c2400801014cb28c3770901634c2300462015c24058c8008010141470900208c0101437029c2434011008010153b709011008050c037065c244e8110f801014197090110080101437161c2405811008050c0db7090160440800405065c240581100801014cb7090110080504c37065c160440200405124467058cd0440200462015c240580304402004627
  | 7, 2, 1 => 0x90020040528c37065c24058020040528cdb70907c0440214c22065c2434c23004050dc197058110600200405065c000580900801034056090160453f00405065d3e058110080101419709016008010340528dc2403811008010140a72e8110243e00405065c24058f3008f2014c1709016008011880528dc2404402004050300a7334110080101437065c24058024f4010140a7
  | 7, 2, 2 => 0x90160440216c22065cf105809008010140a7090110085700405029c331d81604402004057090161a40200405029c24058110040550c197090160440200405509c4b0581100801014497090160454100405065c1638809004050b4197058a50440200422065c2405811014300b40a7090160800200405029c2405811015400b419709011004620142d0ddc9f04402004050dc197
  | 7, 2, 3 => 0x581100801015460e5c16044020042242019709011008050c037029c160440200405514197090160440201430315c24058115100101419700016024010142d029816008451e4010141972200e0440200405065c160447800801188057058640440200462015c2405811008d6088d5709016004050b4a3029c163880900801188057090320240200405065c24058110080504cf07
  | 7, 2, 4 => 0x90112702300405065c2405811004055201970901600801014a3315c0e044090080108819705809008010141919dc24058110d4680140a705811328010142d065c880582000801014197090160445c01430065c291ec1100801088197058092b40200405029c24058110080551c307058110080108849065c160440900801014467388090080101437065c24044020041a064f07
  | 7, 2, 5 => 0x37016008050c0a3065c240580208c5b014197058113280200462015c160442b00405124197058091640200405029c24058020040551ca370900f044010142d065c0002402004050dc0a6058d30240200405029c163e02c00801014197058110081e00405075c2434011004050b4197090111642b00405065c3305811008010144e70cc24058020143028dc2400801014a30dc0a7
  | 7, 2, 6 => 0x914d0581100801015c3309016044010142d7530160240200405065c4b058110240200405705809008010146d029c2e0440200405124197044ca0080101437065c240580200405264197090d00440200462015c24058110040552c19705811328020040536dc240580900801014677090110f8010154a065c2405949044020040570901617001014a3065c24058021e401088197
  | 7, 2, 7 => 0x90165440200405065c240440200405540197058110080108849029ceb05811078010140a70583a0080101449065c160800207801014197090161a4020044d065c24058021e40101456739c160440200405255c2405811008010154f7090160447d00462015c24044020040507013737016044010142d065c2405811004050b54e709011008011881c1a9c240581100801014147
  | 7, 2, 8 => 0x58a500801014a3065c240581107c2301419709016044010682d065c245481100801014197370110080101437065c240ec11008012c00a7090de1640200405029c330901100801014377090160444f00462015c241f00214c0528c197058110240200422065c24044010141c0b4197038090080101419029cdc0581100801188057058e20245c00405065c1629411008050c0197
  | 7, 2, 9 => 0x22016044014002d065c160440201413124197058110242b00405065c160440201430420197090160440200405555c0e0442a00801014197090163cc023c805029c16044280080108819736416044010142d0e5d5405811004050b419754c160440200405065c2404402004620141c709016044351a04d065c16044ad004051245670901113c0101437065c240581100801014af7
  | 7, 2, 10 => 0x38110240201430065c24058ad1e4010145670b8110240200405065c2405811008050c1577058090083e00405029c24038590080101419709016008d6014a3355c1600801014cb28c4971d8163880200405065c1604421008010141970a47b0440201430065c1600823004051240a7090160085b014a3065c160440201430124197090160440101556065c160440200405124587
  | 7, 2, 11 => 0x90160087901430065c2405811008055741970a47b00801014a3065cd904402004050dc397090161d00200462015c1600801014a31241970901604402004052d1c2405811004050b4ab709016044015715b065c240580256805564197058d308c0101449065c2404402004050dd587058020040528d08065c24044020041a0dc197090112700200422065c2405811244900c0197
  | 7, 2, 12 => 0x44010142d0dc49065c24058020056001419709016044b600405029c24044020040557c1970901648c010142d065c24058910049028c1970380900801014a3065c160c8090080101419709016044ad57801015c1604409008010880a70583a0240200405065cfa05811008f90140a70901604402014c70c1c8804402005000dc197488160440201430065c1604401188050b4497
  | 7, 2, 13 => 0x90110080101495071c2404402004050dcab7091620440200405065c240449c078010141970901600801014c728dc240581107c0220c1974881600801014a3065c2405811008011340a7058e2008010144e065c16388090085b0141970a4240441f00805065c33090160445c004057090160443515401015c243c411004050b4f0709016388011b42d065c240581158401014197
  | 7, 2, 14 => 0x90160440201404029c16044090080504c19709016044ad004051c5c0005802004051380a6091230080101437065c240c8110080108819709016008014440528dc333701600801014a3705811024ad00405159c1604402014301240a709016044010150c0b5c240581100405590197090160443558c05065c1100801188050dc4970a4243e00200405065cde05809008010140a7
  | 7, 2, 15 => 0x58020040528c49029c16024020040532ca37090160080101568029c1602402358010140a7090164742300405065c2405828008010140a70901659c0200405065c160240208c010140a7090160456600405065c240581100801088bf7058110240201430065c160240200405050197090e2008011b437065c160440900801014587090160096500405029c000901600834004056
  | 7, 3, 0 => 0x90160240200405051c2405811008010881d70580900801014a3065c1604428008050c0197058691000200405065c330907c0440214c057058110780101569065c1634c0908c0101419709011008010150c0ddc2405872008011880570901604401015190b5c160e809008010140a7090160441f00822065c240581100801088c170901600897258a3065c2405820008010140b7
  | 7, 3, 1 => 0x44021145700405065c160a0020040528c19704409004050b437065c240581100801088677090ba0443e00405029c165b8090080101419705809008013c805029c33058a504402004057090161a40201496065c240583a2b402004057090165b42300405065c1602402004050656c70901604401015160b5c24058115ac010141970581102401188050b5c245a811004050b4197
  | 7, 3, 2 => 0xcc160440200405421c241f01100853068197058110240201430029c165c009008010140a70901100801015160ddc110240200462014377090163200200422029c240456f008011880570901100801015190ddc33090160440216c057090160441f07805065c240443f0f801014197438160240200405029c0f04402004051241970900e0440200422065c240449c008050c0197
  | 7, 3, 3 => 0xcc240581124401241c330381102402004057090110085700422065c2404402004050dd727090160440218813089c240586900801088197038160240200405029c24058e2170011b41970cc291ec1100801015c330581100801014497038030440200405065c24270020040528c1970901604402004055c5c24058113380200422709016044220c02d065c240582000801088197
  | 7, 3, 4 => 0x58110080101576065c2404402088300dc1970cd220581100801015c240c811008050c01970cc24058021e401015c240581100801088cb709016008f201575065c240597400801014197220160240200405029c24058010882d28c1970a47b0444f00405065c1604402004055cc1970580900801014a3029c240580208c010146770581113c0101449065c240581100862088307
  | 7, 3, 5 => 0x903200801014a3065c163cc09008010140a7090160440201430305c2405811004055e4197058110080106849065c24058110d468088197090160457800801015c240445900801068197090164a00200405029c2405811008052fc30709016008011882228dc7a0581100801088197091770443e00405065c24058110080504cbf7044020040507049065c240581100939014bf7
  | 7, 3, 6 => 0x901600801014a3305c240581800801014197058e2294020046d065c33090160440225c967058110084500405029c7a0581800801014197090160442b00405065c24058f8008050c01970917b044010157a065c2405811008050c01d70901600801014bf28dc160245900801088197058cd0440200405305c000c8090080101419603c110240200405065c2400801088a30dc197
  | 7, 3, 7 => 0x90160440208830315c24058020040532c0a71d816044010142d065c24058e20085b1b419709016044230044d065c160440200405124ab7044ca2700200405065c2403811008050c01970901600801014a3075c2405811008010349670cc160440900801015c24058112240118805709016044020143019dc240581121c01188057058115f00200405065c240581f0080528c197
  | 7, 3, 8 => 0x900e00801014a3065c2405811008010880a700016024020040519d82405811338020143071d8160440200462015c2405820008050c0197090160e80200405065c33058110a002004057058090080101419119c24058020040528c677059230080101449065ceb0581107801088197388320240200405065c24058c8008050c00a7058110244f00405065c245f41100801014197
  | 7, 3, 9 => 0x1d8110080101437065c243785900801088197090161a40201430065c24058020042228cc5710c110080118805071cba05809008010140a7090c20440200462015c110240200405070197090160080101582065c2416402004056041973c41100801014493c1c240440200405600197058e2008011b449065c24058020040528d7f709016044010142d5f9c24044ad15c01014567
  | 7, 3, 10 => 0x58110080101584065c2405811008050c0cb709016044011882d1a9cc009016044010142d7090160442b00405029c16044010142d13819709016338020040528dc24058050c02d28c1970cc240449c00801015c160440900801068197058090fc0200405065c2405811008010142570901660c1100801015c2405811154010142d7090160444100422065c240440215c050c0197
  | 7, 3, 11 => 0x58110080118805139c3309016044010882d7058110080140186065c2405802188050c0a37058e2024020040519dc7a05811008050c01970902e0440200405029c24008570040528c19709016044024e405065c24058021880504ca37090de1642b00405065c240581100862014d27090163cc023c822065c1604402004056141970582a0240200405029c2404402004052c01d7
  | 7, 3, 12 => 0x901100801188371a9c2405811009880141373002404402004050ddc160440900801014ab70901600801014cb5b1c16044020040561c197044020040513837065c24008050c0a30dc197058110080101519125c2405811008010885270901100855004050ddc24058020040532ca37090160082300405029c0e38809008010141970588f0440200405029c240581100801050227
  | 7, 3, 13 => 0x901604401188050b5c0003809008010140a6058090080101422029cfa05811008f9088197090160d468014a3065c240598b008010141970901600801014a3065c16044020040545849709016044020158a065c24058351e4010141970901634c2300405065c1602459008050c01971e81600801014a3065c4b0901602402004057090160e80200405029c240580200405624197
  | 7, 3, 14 => 0x438160240200405119c24044010142d0dc197090112b40200405071c24058022f401014197090160440200405385c16024020058d01419709016044010142d36dcf10440900801014f07058e2024020046d065c33090110080108837736424058021e401015c24058110040d0142d70cc240c81100801015c1648c0900801014197630160440200405065c2408002004052c0197
  | 7, 3, 15 => 0x58cd0440200405029c240440200405070bf7058e20240200405065c33090163e002004057090160440201430029c24044020040d0143770901100801188050ddc1604402088301241973ac160441e01430065c24058110080504c0a70580900801014c3065c33090160441f008057058092440200405029c24058020040528d8e7090160082300405051c240440200462070227
  | 7, 4, 0 => 0xcc240381100801015c16044020040564c1970901634c2300405029c1600801088a31241973ac1607801014a3065c2405992008010141970903b0581100801035c240ec11008b00c0197090160444f00405075d91058020040528c1970901600801014a3641c2437859008050c0197058ca1a40200405065c24378590080101458709016044020040563dc2404402004050dcdb7
  | 7, 4, 1 => 0x901610401014a3065c240581100805050137058110240200405459c240ec02004b028c1970901604598004051c5c24044020040551d977090160e80200405355c1602402004220640a7000160240200405029824058110080101596727c160440200405029c16044090080101519709016044022a862015c24058020040528c0a7654160240200405065c240582300405650197
  | 7, 4, 2 => 0x90160240200422029c2405811008050c05270cc240586900801015c0005828008010140a60901604401015470b5c160443532868014197090ba0443e00422065c24058111f4620141370901604402014140c1c3309016044050c02d709011008010141c0e5c24044010142d0dc0a70cc240582000801015c163cccd008f2014197090160099900405029c2405811004050b4c57
  | 7, 4, 3 => 0x59231300200405065c1604409008220c019737016004050b4a3065c000580900801014146090110080101437315c2405811008010159c7090e20c8020046d065c240581117001188057058e20240200405029c240580200405050a3766c16044010159a065c3309016004050b4a37438160240200422065c33090110085700405709016104bd00405065c240582013c01014197
  | 7, 4, 4 => 0x3e816008f9014a3065cdc0580200462014a370901667c0200405065c240440218805070307090160440213430065c2405928004056781970cc24058110d468015d9505809008010140a7090111700101437065c240440218805070137090166740200405065c24044020040551c37737016044020040532dc1600c09008010140a70901600801014a3149c3309011008050c0377
  | 7, 4, 5 => 0x901600801134a3065c16044ca008010140a7090160440200422119c2405811008051c4137370020040528c37065c3305809164020040570580900801015a3065c241f01114c050b4197090160444f00405065c24058b60040528c1970901604402005a2015da105811008010141970cc2400801014a30ddc16024020042228c197370160440200405065da00580900801014197
  | 7, 4, 6 => 0x90161a40200405141c1604402004621246a7300160440200405125c2405811009a4014197058020143028c49065c2403c11008010140a70a4110783e00405065c241f01100853188057090d00440200405029c24058e2008011b4677058a5044010142d065c240b81108c01014197090160f82300405029c2403c110d40201419709002004620141c28dc240581100801014477
  | 7, 4, 7 => 0x12c240581100801089c240ec1107c0201419705811004050b508065cd9038110080101419709016044020040569dc160440211401088197000160e802004050e583305811008010884970cceb0581107801015c240582a008010140a7091a60440200405071c2405811358050b4d57058096940200405065c1602402014300640a7058a50440200462015c240581116c050b4197
  | 7, 4, 8 => 0x438160240201430065c2405802004056a4197090160444f00405029c29090110ac010141970cc240ec11008012c1c2405809008050c00a70cc243785900801015c2405811004056a0567370160440200405029c24038e2008010141970a47b044010142d065c16044010142d124197090161d00200405065c242e8110f8050c0197090160440216c62015ca504402004050dc197
  | 7, 4, 9 => 0x58110080103405125c291ec1100801188057090ba0f801014a3065c1604402004620144970901604402005af065c2404402358050dcd57091ae0581100801015cd90582000801014197090166b40200405065dac058020040528c1970901604402014306adc1604402004620150870a4160240200405029c0e04409004050b4197090110085b01437065c246a8020040528c197
  | 7, 4, 10 => 0x90166c00200405065c4b090160082300405709016044020041a029c1102402004051d4197090160fc0200405029c00058180080101419604402004050dc49065c160440200405124db7038110240200462015c24058110040531c2d748816044010142d065c1100801014374201970cc24058f3008f2015c24058110d402068197090161e4010142d065c2404402004050700a7
  | 7, 4, 11 => 0x90163e07000405065c333e816044023e4057090160440201430119c2400879004050dc197220160444f00405065c24058110ac010881970901604402005b3015c1604409008011886a7220160440200500029cc00581102402004057090166c801014a3065c16024020143028c197090112440124037065c24058021e40118805705811328020044d065c16044023e4056c4197
  | 7, 4, 12 => 0x90160440200405169c1604409004050b41970588f0440200422065db705811008010141970901100801015b63c1c3309016044b6004057058090d40200405029c240587200801014197058a50445c00405065c2404402004050701470902e0440200422065c240581125c960b41970cc160440900801089c1602402004056d419705811004050b449029c2405811008016d0197
  | 7, 4, 13 => 0x58110084501430065c1602402005b90141970cc160440201430125c1100801014371240a7058110240200462015c2405811008bb188057058110080101449315c2405923008010140a709016044020041a149c240583a008010881970001602402004051198240581100801015b87090160445c16c05065c16044ad114010145670901600801014a3119c3309016044020044d7
  | 7, 4, 14 => 0x9016044010142d6f9c241f011008010141d7058111700101449065dbd0901604402004057058110080101547125c24058116f002004057059bb0080101449065c2405802004056e819712c2405811008050c1c240440200405070d57090110089725837065cdc058090080101419705811024020040d015c24058e2008011b40a7058110a0010142d065c160240200405408197
  | 7, 4, 15 => 0x4b0580900801015824059c00080101419712c24058020040528dc240449c004050b419709016044ad00422159cdc05802004055a01970580211401014a3065c243081100801014bf70cc1600801014a3125c240581100801015727058110a00200462015c240581100801015bf70901600879004053c1c8f0b81100801014197044090080101437065c160440900801014db7
  | 7, 5, 0 => 0x58cd0440200422065c2404598008010141c7090112700200462015c24058020042232ca37058090080101490029c1604409004050b40a70901604402005c4015c240580208c010880a7090160440208830065c24058020046d68c1970901600801015c3065c240580200405708197704160240200405029c240581100801088587044280080101437065c240581100813088197
  | 7, 5, 1 => 0xcd0e0580900801015c24058110ac01014587090167280200405065c242cc11008011880570901634c2300422065c240449c00801014db7724240581100801015c240581172001240197058a50440216c05065c241f0200080101419709016044020040571dc1602402718010140a7059c50240200405065c24058111c0010141970cc242e8110f801015c240580215434004057
  | 7, 5, 2 => 0x5811024020040551dc24044010882d0dc19709032044010142d065c2405863044020046270902e0440201430065c24058e2008010141470cc1604409008050c1c1102402004050dc0a7058110240200405315c2405802005b972c197090160440201413159c2405811004620882d7364240581110401015c24058110ac050c01970901600801088a3065c7c0440214c05124197
  | 7, 5, 3 => 0x90160440273c62015c330580900801014a370901100801188220ddc240c8110080118805705811008d601449355c2434c2e08c01014197090162e00200405029c7a1f0110080101419709016045ce00405065c160440216c051241970901604401014bf0b5c240581100405735cc7058110245c00405065c240582b0040528c197090160440200405195c1623c11008050c0197
  | 7, 5, 4 => 0x90160440274c62015c2405811004050b41d70901604402005d2065c290583a008010141970588f00801014a3065c7b0440200405744197058e20240200422065c240581122401014197090160440208830029c1634c8f08c01014197090160448700405065c240581174001014197090160441f0142d065c240583a008050c01970902e00801014a3065c2405811004050b4c17
  | 7, 5, 5 => 0x9016044010142d19dc1604491004901241970901600801088a3029c240581100801015d770901600801015d6065c2404402004052fc377090160441f00862015c1604402754010140a71f0091640200405065c24058f8004050b41970901604402005d4015c240581100917014197
  | 8, 0, 0 => 0x901604491004050b41980901604402004f90140a80901604435008680141980901604402768010141984381604402004051241980901618c11008010141980901604402004051240a80901604402004054a41983e824058110080108819809016045d90080101419805811008013c8051241980901604401014220b4198091d80581100801014198090161ec110080108819809016008010142d28c198000760581100801014197
  | 8, 0, 1 => 0x581102402358010141980903b0581100801088198058110240208c010141980901604491008011880580901604402594010141980002405811008011886a7000c0090160440200405709016044027700101419800016044020040513819700024058020143028c1970901100801014220dc1980901604402004680140a809016008010149628c198000240581100855004057090160440276c01014198378160440900801014198
  | 8, 0, 2 => 0xcc240581100801014b080901678011008010141980002405811004050b41970581102402004050640a8058110080101449064d5809011008010143777c1982201604402004051241980901124402004050dc198090f105811008010141980003309016044020042270901604402004220c01980901604402778010141980581100801014a3124198090160451800801014198090160440277401014198090112b40215c01014198
  | 8, 0, 3 => 0x4381604409008010141980901604402004056d81980901604409008010140a8000240581100801034057058f3044020040512419879024058110080101419809016044020046208819800024058110080118805709011008010143778c19809016044ad008010141980581102402004f20141983ac160440207801014198090160440225c050c01980901604402005e201419809016044020055c014198090160440278401014198
  | 8, 0, 4 => 0xccd909016044020040580901604402004052fc19809016045e6008010141980cc24058110080114c0580597004409008010141980901638811004050b41980a4241f01100801014198090161ec11008050c01980901632011008010881980002404402004050dc19709016044010142d064568091e505811008010141980901634c110080101419809016008970040528c198090160444100801014198000240581100801014db7
  | 8, 0, 5 => 0x58110240200405064d5809016044e8008010141983e824058020040528c198090e204402004050dc19822016044090080101419809011008010143706456805811024020040528c1980002405811004050b40a7090161ec020040528c1980901638811008011880580cc2405811008010142d8038160440900801014198090f105811008010140a80901604402004620145683e82405811008050c01980901604402004055a4198
  | 8, 0, 6 => 0x2404402004050dc0a70901634c11008010140a8090160440200422064c5809016045c800801014198000240581100801014c570cc24058110080101496809016044b600801014198090160440200422064f080903b05811008050c0198090164a0110080101419809016044027a0010141980907c05811008010881980901679c11008010141982e816044020040512419809016044020040561819809016044ad008010140a8
  | 8, 0, 7 => 0x9016318110080118805809016044021880504c198530240581100801014198000330901600801014a370901604402004051b40a809016008010143028c19809016044027a4010141980903b058020040528c19809016044ce0080101419800024058111700101419700024058110080101547766c2405811004050b41980901604459008010140a8058f30440900801014198090160440200405650198000330901604402014307
  | 8, 0, 8 => 0x241f011008530141970a42405811008011880580cc2405811008970040580913a058110080101419809016008011880528c1980901604402005eb0141980cc247a816044020040580901638811170010141980581100801014221241980901632011008050c01980a42405811004050b41980901604401015000b419809016044020040532c198090160440258c01014198000dc058020040528c1970901604402188050c0198
  | 8, 0, 9 => 0x901604402004056c4198091a60581100801014198090de05811008010141980581100801014497bc1980901604402620010141980001629411008010141971e82405811008010141980a42404402004050dc198091ee05811008010141980901100801015000dc19809016044027b401014198090ba044020f80101419805811244020040512419809016320020040528c19809016044027b0010141982e8160440900801014198
  | 8, 0, 10 => 0x901604402358010141983ac2405811008010881980ccfa0901604402004058090160440208c01014198090160440201430064f080901604435004050b41980901604402004227c81980901602459008010141980002405811008d6014d570907c05811008050c019809016044020f8010140a800024058110085b0141970cc240587b04402004058090167c41100801014198058110a80900801014198091f00581100801014198
  | 8, 0, 11 => 0x39c2405811008011880580002405811244012401970000e04409008010141970581102402004050881980901600801014a3064f080901604402004220dc198090163cc1100801014c1809016044027d0010141980901604435008011880580907c058020040528c198090160443a00801014198000291ec1100801014197058e229411008010141987cc240581100801014198000160440200405124197000160440200405420197
  | 8, 0, 12 => 0x901604402004f90881980581102491008010141980581100801014490645680cc2405811008010143080cc2405811009f700405809016045f600801014198000240581100801014c77090de05811008010140a80012205811008010141970cc240ec160440200405809016044020042212419800024058021e401014197090110d402004050dc19809016388110085b014198090160443500801014db80cc24059f504402004058
  | 8, 0, 13 => 0x900e0581100801014198090167e811008010141980901604401014900b41980901604402005f901419809016044020040532ca380901604402358010140a8090160440208c010140a80901604402004050501980581100801014497e0198090165c011008010141980901604402004680881980cc2405811004050b4198090160440200405528198058e204402004051241980901604402004056a0198438240581100801014198
  | 8, 0, 14 => 0x901100801014900dc1980901604402014307f4198090167f011008010141980901604402004f20140a80cc24058c8044020040580901604402578010141980cc2404402004050dc19800016044090080101419722024058110080101419809016044027ec0101419809016044020040528c1980901634c1108c010141980002405811008972581970901604402004056781980cc2405811008011880580001604402004051240a7
  | 8, 0, 15 => 0x901604601008010141980901604402004051c4198058e204409008010141980901604402014300dc198058110240200405064568090163cc11008010141980901680011008010141980901604409008010881987fc2405811008010141980001604428008010141974382405811008010140a83ac2405811008050c019809016044020040551819809011008011880507019809016044ed004050b41987f8240581100801014198
  | 8, 1, 0 => 0x9016044020040528c0a8090f105811008010881980901604402014301241980901604402004057441980cc241f0160440200405809016044010142d3b0198092050581100801014198810240581100801014198090160440200603014198058030440900801014198090168081100801014198090160459800801014198000240449c00801014197058112b4021140101419809016044020ac010141983ac24058020040528c198
  | 8, 1, 1 => 0x90ba05811008010141980901602402004050640a809016008013e40528c198090160443e08c0101419800024058110080118822709011008010143782019809016046070080101419809016044ad008010881980901604401014b00b41980901600801014a31241980901681811008010141980002405811004220b41970001604409008010140a70a41604402004051241982202405811008010140a80901600801014a30dc198
  | 8, 1, 2 => 0x240581100801014c17090160440114c050b41980901604402078010140a8090160442a0080101419809016044ad00801014568000240581100801014bf782824058110080101419809016044590080108819809016008011a00528c1980002404402004220dc1970901634c1100801088198000240c811008010141978242405811008010141980907c05811008010681980901604402004053f4198090163cc11008010140a8
  | 8, 1, 3 => 0x901634c0208c01014198058d323c11008010141983642405811008011880580a4160440900801014198090e20c81100801014198090160440200453188058090d30b81100801014198090160460b0080101419800024058f8008010141970901604409008050c01980002405811008010141d70901600801014a372c198000240581107c020141973642405811004050b4198090160095a0040528c198058110d40200405124198
  | 8, 1, 4 => 0x901604401014960b41980cceb090160440200405809011008010142d0dc198090160443f0080101419800024058c8008010140a7090f105811008050c0198220160440207801014198000240581100801088c5709016024020040528c1983642404402004050dc198000240381100801014197090ba05811008010140a80901604402004620142d80a424044020f801014198000240581100801014677090160440200422064398
  | 8, 1, 5 => 0x83424058110080101419809016044ad008050c01980901638811008010146780cc240581100801014378000240581100862014137090f1058020040528c1980901604402004054681980002405869008010141970cc1604402004051241980901604402004054dc1980901600801014a35a01980920c05811008010141980901604491008010141980002405811338020040570002405811014300b4197000240582000801014197
  | 8, 1, 6 => 0x901634c11008050c01980901604402844010141980cc2405811008010144980901100801014960dc1980901604402004620141c8840240581100801014198000240581100801014cb705811024350080101419800024058010142d28c1970a424378110080101419809016044020f801088198000240581100862014307090160460f00801014198058110080101490124198000240440215c01014197090168381100801014198
  | 8, 1, 7 => 0x90c405811008010141980901638811008011b41980cc2405811008011a005809177058110080101419800024058110d4680141970901648c11008010141980002405811008010141970901604402004050880a80901604402014300646a8000240580200462014a370007a05811008010141970cc2405811008013e40580907c0ec1100801014198090162b4020040528c1980901604459008050c01980002404402014300dc197
  | 8, 1, 8 => 0x90160440284c01014198090110d49c00801014198090de05811008010881980901604491008010140a80901600801014a30646a80001602459008010141970901604402004056041984382405811008010144680901604497004050b419805811008010144906612809016164020040528c198090160441e0f80101419809016044020058d0141980002400801014a30dc19709016044020146d0c01980901634c020040528c198
  | 8, 1, 9 => 0x581102402004052401980901100897004050dc1980901604402358010881980901600c1100801014198090160440208c01088198090de058110ac01014198090161ec11004050b41980921505811008010141980901638811008010141980cc160440900801014198090160440225c0118805809011008010143785019809016044020143006439809016044010142d065cc809016008010146d28c1980917b05811004050b4198
  | 8, 1, 10 => 0x581100801014b0124198858240581100801014198090160440213c010141980901604402004220640a80002405811008010140a7090161ec11008011880580cc2405811024020040580001604402004221241973e82405811004050b4198654240581100801014198000eb05811078010141970901600801014a3064398090163a0020040528c1980901604402004055d41980a42405811008010141d8090160441f00801014198
  | 8, 1, 11 => 0x9016044b80080101419800024058f3008f20141970903b05811004050b41984382405811008010881980a42405820008010141980cc243c4160440200405809016044010142d5e81983e82404402004050dc19809016044020061801419809016044020f8050c01980901604402004f20881980002405811104010141973e8240581100801188058000240ec11008012c019709016044020143085c198000243785900801014197
  | 8, 1, 12 => 0x2405811008010145270901604402004620141380903b05811008011880583641604402004051241980901600801014cb28c198864240581100801014198058110080114c051241980901600823004050640a8000240581100801014147090160083e0040528c1980907c0440200405064f080003309016044010142d70901631811008010141980901638811008010140a866c2405811008010141980901604401014300b4198
  | 8, 1, 13 => 0x1604409008010881970901100801014300dc1982202405811008010881980901604401188050b4198000fa05811008f901419709016044020042228c198090de05811008050c0198090de05811008010145880903b04402004050dc19868024058110080101419805811008010142d1241980901600823004f20141986542405811008010140a80901604402004620143080cc2405811008018680580cc24058112b402004058
  | 8, 1, 14 => 0x90160440208c050c0198090160461c00801014198090de058020040528c198090160440286c010141980002404402004620141c70002405811008011341970901632011004050b41980581102402004052c0198090160440200422064d5800024058112d8010141970a42405811008010141980cc24058111640200405809016044020040568c19800033090110080101437709016044f6008010141980cc24058d304402004058
  | 8, 1, 15 => 0x58110240200453014198090c804402004050dc19809016008d60040528c19809016008230040528c19809016045a5008010141980901604402014300640a80901100801014378741980901632011008011880580901100801188050dc198000160440201430124197090163cc1100801088198090160d469008010141980581100801014961241980cc2405811008010146d827c2405811008010141980901604402358050c0198
  | 8, 2, 0 => 0x581102402004050b41980a42405811008010140a80922005811008010141984382405811008050c01980901604402004054000a80907c05811004050b41980901638809008010141980001602402004050640a70901604435008010141980901600801014a30640a80901604402004053681983641604409008010141980901687c1100801014198090160440207801088198090160461e008010141980001600801014a3124197
  | 8, 2, 1 => 0x58110089700405124198090ba0581100801088198090160440200462014f080002405809008010140a743824058020040528c1980901604402004620149580901634c1100801014ab80907c0581100801188058092230581100801014198000242e8110f8010141970cc24058113380200405888824058110080101419809016008013c80528c19839c24058110080101419809016044010142d064f08090168841100801014198
  | 8, 2, 2 => 0x901604435008010140a809016044020143089c19889824058110080101419809016044352b4010141980901604402004056d419809016044020040543c1980a48805811008010141980001604409008050c01972202405811008050c019809225058110080101419805811024020040525819809016044020143028c1980907c04402004050dc1980cc24058110083e0040580901604402890010141980010e0580900801014197
  | 8, 2, 3 => 0x3702405811008010141980901604402004054081980901604402005b9014198058f333411008010141980cc243781604402004058000240581100801014467090160440271801014198090163cc11008050c01980901600801014a3064d5809228058110080101419836424058112b4020040583e81604402004051241980901600801014a30656c800016024020040528c19722024058020040528c198091c10581100801014198
  | 8, 2, 4 => 0x9016044f5008010141983ac2405811004050b4198000330581100801014497090168ac11008010141980581100801014301241980901604402004058a81980901604491008010881980ec16044020040512419809016044023b4010141980cc2405811008d6004058058110240225c010141980a41604402078010141980cc2405811008230040588a42405811008010141980901604402078050c0198090163cc020040528c198
  | 8, 2, 5 => 0x901604402718010140a809016714110080101419809016044028bc010141980cc2405811008013c80580581100801014498b81983ac24058110080118805809016044010142d0dc198090ba05811008050c01980901604402004052400a80922d05811008010141980901100801014370662c8091c105811008010140a80004b0901604402004057090160081e0040528c1983a4240581100801014198000160440211401014197
  | 8, 2, 6 => 0x92320581100801014198058c8044020040512419809016044013e4050b4198090ba058020040528c198000240581100801088197090168c4110080101419809016044020046201437809016044010142d12419809016044fc008010141980cd0e09016044020040580901604435008011341983ac2404402004050dc1983e816044090080101419805811008011880512419809016044028c001014198090160440200405820198
  | 8, 2, 7 => 0x3305811024020040570901604402004681880580581102402004050c01980cc8809016044020040580901604402004220645680cc240581100801014a380901604402006350141980901100801014371241980ec1604409008010141980901604402004054301980901604402006340141980901604402004058cc1980901604402004f918805800024058110ac0101419709016044011a0050b4198090160440200462014498
  | 8, 2, 8 => 0x90160440200405464198090d005811008010141981f016044020040512419836424058110080101419809011008011a0050dc1980907c04459008010141980001623c11008010141970cc24058110080101637809236058110080101419837016044020040528c1980901604402014220c019809016388110080108819809011008013e4050dc198000240b811008010141970901604401015cd0b41980903b044020f801014198
  | 8, 2, 9 => 0x901604402004052c00a809016044df008010141980901604409004050b41980901604402004054581980581102402004620141980901604402004050b41980cc24058f3044020040580901604491008050c01980900f058110080101419809016008010142228c1980002405811008010880a709016044020040542c198058110080101449064f08090de058e200801014198000240583a00801014197090160450a00801014198
  | 8, 2, 10 => 0x240581100801014587058c804428008010141980923b0581100801014198090f105811004050b419800024058110080504c197090168e8110080101419800024058112b4010145670901604409008011880580cc24058110081e004058090160443508c0101419809016244020040528c198090160440200405418198090163880208c01014198058c8044090080101419809016044028e4010141980901604402004058e0198
  | 8, 2, 11 => 0x24058020040528c1970901604402004050b40a809016044ad004050b41980cc242e8160440200405800024058d308c01014197090168f01100801014198090f105811008011880580901604401570050b41983642405811008010140a80901604402004530140a800016334110080101419700024058020040532ca37000240580208c010140a70002405811008050c01970901102402004050dc19809016044d400801014198
  | 8, 2, 12 => 0x9016044021e40101419800024044010142d0dc19709016044ad008011880580901634c11004050b41980901638811008050c01980591e04409008010141980901604402014300645680a4240581100801088198090c4058020040528c198058110240200405064f0809016044df008010140a8090f104402004050dc1981f01604409008010141980002405811004620142d70923d05811008010141980009f0581100801014197
  | 8, 2, 13 => 0x9016388020040528c19809016044028fc01014198090160445900801188058090160440225c010141980901604402004052580a80002404402004620143770923e05811008010141980901634c11008011880580901600801014a3064568090112b402004050dc1980901604423004052401980901600801014a330c19809016044010142d0646a80901604435008052581980901604402004058501980901604459004050b4198
  | 8, 2, 14 => 0x90160443500801088198364240581100801014d5800024058020040528c0a709016044010142d0643980cc2405811008010142280581100801014371241980901100801014370646a8090160464000801014198090d304402004050dc1980917b0581100801014198090160440200462014bf80001638809008010141970901604402170010141983ac1604402004051241980002405811008050c00a709016044010146d0b4198
  | 8, 2, 15 => 0x9011008010143706439809016044010142d66819837876058110080101419809016044ad00801014f0800016044ca008010141970cc2405811244020040580901604402004620143983e8240581100801014198090160440201430066438908240581100801014198090163cce20080101419809011008010146d0dc198090164a011004050b41980581100801014494201980924105811008010141980000005809008010140a6
  | 8, 3, 0 => 0xcc24058110080108819800033090160440200405709016044027dc010141983ac1604409008010141980903b05811008010141980a42405811008050c01980901604402015000c0198090160440200645014198090160443e004050b41980901691011008010141980901604402154010141980901604435078010141980002403c1100801014197090160440225c010140a805811008011a005124198000243401100801014197
  | 8, 3, 1 => 0x9016044020040d014198090de05811004050b41980901604402004224081980901604402004620141980002404402004050701970924705811008010141980901604646008010141980901604402004058b81983e82405811008010140a8000240581113c010141970a424058020040528c19809016008010150028c1980581102402004050dc198000dc058110080101419709016044020f801188058090161ec11008010140a8
  | 8, 3, 2 => 0x8805811008014001970901604402004228a81980903b05811008010140a8091a60581100801188058000d90581100801014397090de05811008011880580901604402620011880580581102402004680141980901604435008050c01980901604402004054d81980581100801014499241980901632011008010141980002405811008010681970901604648008010141980cc24058e204402004058090160449100801240198
  | 8, 3, 3 => 0x92c240581100801014198090160440235801188058090160440208c0118805809016044010142d56c19809016044010142d0640a8090160d4020040528c19800016044010142d124197090de04402004050dc1980901600801014a33681980a42404402004052c01983e88805811008010141980901604402004050c00a809016044d6004050b41983c41604402004051241989282405811008010141980901604423004050b4198
  | 8, 3, 4 => 0x110080101437124197058d3044020040512419800024059230080101419709016044352440101419809016044020040d0140a80907c058110080101419809016044024f4010141980901604402004620140a809011008d6004050dc1980901100823004050dc19809016044013c8050b4198000160440200462014497058112b40200405124198000240581100801014ab70901600801014a3564198090163e01100801014198
  | 8, 3, 5 => 0x43824058110080118805809011008013c8050dc1980901604402014900c019809016044200080101419809016044020040551c1980581100801014490646a80901632011008010140a80cc2405811008050c01980901100801014370640a80901604402004f2188058090162b4021e401014198000243c41100801014f0700024058e2008011b41970581116402004051241984382405811004050b4198090164781100801014198
  | 8, 3, 6 => 0x1604409004050b41970907c058110d4020141982202405811004050b41980924c058110080101419809016008010149028c19809016044010142d28c1980cc2909016044020040580901604402004620141480cc2405811008010150084382404402004050dc1983c416044090080101419809016044010142d6781980cc24058020040528c19809016044690080101419805811008010146d1241980002405811008010150c7
  | 8, 3, 7 => 0x37024058020040528c1980901647411008010141982202405811008011880580901693c110080101419809016008016e40528c19805811024ad00801014198090160440200462014a380907c05811008010140a8000240581100801015197058110d4ca008010141989382405811008010141983642405811008010881980a4240581113c01014198090160464d0080101419809016044010142d064d58090160440200453088198
  | 8, 3, 8 => 0x58110083e004051241980cc24058110d402004058090163cc1100801188058090165b411008010141980581102402004050646a8090110080101437064d580581102459008010141980001102402004050dc197058d304409008010141982202404402004050dc198090163cc11004050b41980901100801014a30dc198090160440200462014d580002405811008010151670001604409008011880570901604402004220b4198
  | 8, 3, 9 => 0x901604402078011880589502405811008010141980901604402014b00c019809016044020042294c198364240583a008010141980901604598008011880583ac2405811008010141980907c0581100801014528090f304402004050dc1980901604652008010141980002405811008220c01970901604402004620147180581102402004051b4198090160441e004050b4198944240581100801014198090160440294001014198
  | 8, 3, 10 => 0x3642405811008050c0198090163cc11008f2014198090ba0581100801188058090160452d0080101419809016044020040531c1983781604402004051241980901604402004054201980901600801014b028c198090de0445900801014198090ba05811004050b4198092570581100801014198090110081e004050dc1980901604402014308cc19800024058020042228c197958240581100801014198090160440200422954198
  | 8, 3, 11 => 0x36424058020040528c19809016044020065a0141980901604402014308e0198090160080114c0528c19896424058110080101419805811024020f8010141983ac2405811008010140a84882405811008010141980901604402014300b419805811008d600405124198090ba04402004050dc1980925805811008010141980581100823004051241980cc2405811008010149080a4d90581100801014198090160440225c01088198
  | 8, 3, 12 => 0x901604402004050dc0a80901604402568010141980901604402004057341980581100801014490640a8
  | 9, 0, 0 => 0x160440200405124197090160440235801014198090160440208c01014198090de058110080101419809016044020f8010141980901604402004050643980901604402004051b41980901604402004050646a80901604459008010141980002404402004050dc1970901634c110080101419800024058110080118805709016044ad008010141980002405811004050b4197090f10581100801014198090160440900801014198
  | 9, 0, 1 => 0x2405811008010140a7090163881100801014198090160440200405064568000240581100801014197090160449100801014198090160440200405088198090ba0581100801014198090160440207801014198090163cc1100801014198090160440200405064d5800016044090080101419722024058110080101419809016044020040528c1984382405811008010141980901604402004f20141980901604402004050640a8
  | 9, 0, 2 => 0x3e8240581100801014198090161ec1100801014198090160440225c0101419800024058020040528c1970002405811008050c01970901604402004052581980901604402004050b41983642405811008010141980901604402004530141980901604402004052c01980002405811008010881970901604402004052401980cc2405811008010141980901604435008010141980a4240581100801014198090160440200405400198
  | 9, 0, 3 => 0x901604402004680141980901604402004f90141980901604402004051241980901604402004050dc1983ac240581100801014198090160440200405064f080907c05811008010141980901632011008010141980901604402004620141980003309016044020040570901604402004050c01980903b0581100801014198
  | 10, 0, 0 => 0x240581100801014197
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 44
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
  | 0, 0 => 0xfffffffffffffee5f73ddbff7bfffffdb3fff6f11ffffed3fffda2315f1e78ae787f3979cf64bfdefeb9ab975cde4fbd496a4ba36a977ffffffe2bdf5ffffffffb6fffffd7957e2bcbfc38afa57f3f2d7e7173572eb9bc9f7eb2f597c6d72efffff6cfffdbc45cbee30b7fe608
  | 0, 1 => 0xfff469fffb6bffffe535ffff5bfffffdb3fff6f11ffffed3fffda23fffffffffffffb97dcf76ffdeffffe040fff49445cbc020b7fe208fa8f967d46de0200100049000007d47cb3ea3ffc100080024800003ea3e580012500fe87f2890029015e5568af2db042be95b4fcb5688
  | 0, 2 => 0xfa8f967d46de03fa1fca7fe0b407ff8103ffd2511fff0083fff8823ea3e59f51b780d686b29b402901f51f2cfa8fff05c02e10b7c0f605cd5cbae6f27dea4b525d1b54bbffffdb3fff6f11ffffed3fffda23ea3e59f51ffe0fe87f29ff83fc1ffff6cfffdbc45cbee30b7fe608
  | 0, 3 => 0xfff5ebffff6ffffffd75ffffdbfd7957e00024800afa57f12005203fffffffffb78880040012400001ffe040fff49445cbc020b7fe208fedfdfa22db5dffebfefb4b5efbe2ba34f15cb0fe72f29ac97fadfffffffffffffff80040012400001f51f2cfa8dbc07f43f94da01480
  | 0, 4 => 0x59a5a22cd727a3a95d5071aacb40007efc002daee8d0ff7d20077dffffed9fffffe8b97c0416ffc411ffffff00092807ffffff4801480aa0a945507f8015a0aca7e40fc01d41c30ea30f018d0c6136804203ea3e588016d60fe87f28d283bc1f51f2cfa8dbc07f43f94ffc1680
  | 0, 5 => 0xfffffffffede235f5afe6d00a407fd0103fe92511ffa0083ffd082143540ea1a01e3a82d40606940c7ffff6c00092807ffffb44801480af2ab45797f8215f4ada7e5afc47ffffffffffffffd0fe536805203fffffffffb788ffffffffffed11ffffff00092807f43f944801480
  | 0, 6 => 0xfdf8005b5dc001fef8000efb82b834c15c003e52f29ac97fadffffffffffffffffffffffffffffff51f2cfa8fff06b43594da0148000000000000001ffefffb6ffffffff8103ffd2511fff0083fff8823ea1609f51dbe080040012400001465468a321b040a685341c94688
  | 0, 7 => 0xfa8a947d47fa03fa0aca7fe0fc05790102bc92410afa0083f2d0823fb7f7ffdbfff780040012400001f51f2c057928fff43f94483f49ffffc79fffbebffffe73dffff7bffd47cb3ea3ffc1fd0fe536805203fffffe001250080040000000000ab4ad455a00fe54aaa68037407c
  | 0, 8 => 0xffaffe7fd7fff245523c5b5a78e7ffffffea3ffc100080024800003fffffe0012500d7d6bf89002901ffe040fff49447dbc020f7fe208fffffffffede23ffffffffffb447d47cb3ea3ffc1ad0d653fa07e03fffffffffffffd7d6bf9fd6bf39f51f2c00092807f43f944801480
  | 0, 9 => 0xaf2afc5796d8215f4afe7e5ab4402b834fffdb5fe02f01aedffadff15f1e78ae787f3979cf64bfdefffdbfbf00092807fd7fdf480148005706982b8007dffefffb6fffffcad4bd2568f33922a91e09ad3c70000001ffedaff00000016ffd6ff465468a321b042b695b45c95688
  | 0, 10 => 0xfff0207ffa4a235f40107f5a10457957e2bcbfc3800000024000003fffffffffffffd7d6bf9b402901ffe040fff49444001fdf9201df75cd0002e6a0203aca00071b50007ffaf5ffffb7ff0008002480000300304180078603801c204b81ec1f51f2cfa8fff040020009200000
  | 0, 11 => 0xffa0207fd24a23ff40107ffa1047fffffc0024a01afad7f12005203ffc081ffe9288d7d0041fd684115e55f8af2ff0e2be95fcfcb5f9c5cd5cbae6f27dfacbd65f1b5cbb82b834c15c003e8ff47bd20fc27fea0001f509280fe80001ff80401ffff6cffffff440020009200000
  | 0, 12 => 0xfffffffffffffe00100049000007ffffffea36f0100080024800003ea3e59f51ffe0a80540166812c1ffffff00092807ffffff4801480fffc79fffbebffffe73dffff7bfffffffffffffff72fb9eedffbdfcea0e187518780800400124000015e55f850d9271abe95fc4b4b4e3
  | 0, 13 => 0xffffb67fffffa2001000490000062be3ccea1450072f39ee480100300304180078603801c204b81ec1ffff6cfffdbc440020009200000aa5a95d52ff80d5aaacbfe45fc1e2be3cf15cf0fe00000000000003ea3e59f51ffe0fe87f29ff83fc01801900c0e40a21810c8e021914
  | 0, 14 => 0xffa0207fd24a235f40107f5a1047fffdb00024a01ffffed120052000001260004877000009600012eff51f2cfa8fff07f43f94ffc1fe005706982b921fc05e03592ff5bffd47cb3ea3ffc1fd0fe53ff07f82bcabf15e5fe1c11508f16969e395e5568af2ff042be95b4fcb5f88
  | 0, 15 => 0x5cda142e6a9203aca28a71b52407fffdb3fff6f11ffffed3fffda23fffffffffffffffffffffffffffffebd7fffedffffffaebffffb7ffff02000000003ffe01024000007fffffffff6f11fffffff6805203ea3e59f51ffe0d686b29fd03f01ffffff00092807ffffff4801480
  | 1, 0 => 0xaf2afc5797f8715f4afe7e5afce7d6fcbc0024a01fd5fe5d2005200000000000000046823089002101f51f2cfa8fff07f43f94ffc1fe0c57469e2b961fce5e53592ff5bffffaf5ffffb7ff00080024800000000001ffedaff01780d76ffd6ffff5ffcffafffe40020009200000
  | 1, 1 => 0xffaffe00049403ff5ffe2400a407d47cb30026a01fd0fe51b705a02bc948f5e4936b57d5447f9684d7ffe040000243bfffc0204800977fa8f967d47ff82e010005be010062be3cf15cf0fe8d046112004202bcabf15e5fe1c57d2bf9f96bf39ffffffc57bebffffffff6dfffff
  | 1, 2 => 0xddfdfbeeffe7ffedff7df3fffbfa22a24d11490ee525292c85aa5dffffffe0012500b97dcf60000801ffebd7fffc9c45cbea6bb7fe208fff0207ffa4a23ffe0107fff1047f6fefffb7ffef525a92ecdaa5dfbdfbf7deffe7f7ffbffffbfffff0a50f08523c0e08a847824b4f1c
  | 1, 3 => 0xffffffa22db5dfffffffb4b5efbffd7ff3febfff972ab9e2dfd3df3ea3f7e0016d77fe87fbe9003befffe040fff49447ffc020fffe20800000002b8007dffefffb6ffffffd47cb3ea3ffc12009042da03c0015c1a60ae001f01780d64bfd6fffffffffffffffc0020009200000
  | 1, 4 => 0xfdf8005b5dc001fef8000efbfd47cb3ea3ffc102f81ae48f807ffffffe0012500ffffffe9002900b9ab975cde4fbca6a5348e9468805706982b8007c05e035801f00ffffaf5ffffb7ff72fa9aedffadfc300320181c8144302191c043229fffffffffffffdcbee7bb7fef7f
  | 1, 5 => 0xfff5ebffff6ffee5f535dbff5bfffffffc0024a01ad0d6512005203fffffffffffffd7d6bf9fd6bf38b9ab97a3289847597acb5495208ffaffe7fd7fff200100049000002e6ae5d73793efd65a92f8daa5dffffed98af3508fffff68dbfed10ccac9b665273b96d4b4f396a9f7
  | 1, 6 => 0xffffff8004940200100012ff5bff7bf7efbdffcfefff7ffff7fffffffc0818ae1008fff8040dbfc411fffffffa8fff05cbee7bb7c0f60fff0207ffa4a23ffe0107fff10457957e2bcbfc38505280e452818fea3e580012500d686b2890029018ae040c5708041cbc02025fe208
  | 1, 7 => 0x11a08c2240084062b9d3315e2a1072fc69097fca23ea3e59f51ffe0d686b29fd03f0000000000000003ffdfff6dfffff5cd5cbae6f27dfacbd65f1b5cbbfffd7e3ffffd39fff57f3ffffe73ea0127f509297fe80097ff8042ff51f2cc00beb07f43f946dc1fe0
  | 1, 8 => 0xfffffffffffffee5f0105bff1047ffffffffffffffffffffffffffcea0e18751878080040012400001ffe0d3fff494ffffc06bfffe21f05702002b8002005e010001f0047ff8103ffd2511fff4693fffca23fb7f7ffdbfff7800400124000018af8f3c573c3fbffdfff6dfffff
  | 1, 9 => 0x50d503a86927dea0b50181a54bb80000000000000fd07e51b707f83fb7f7e0012500ffaffbe9002901fffffffffffffdcbee7bb7fef7ffffffffffffffe05f035c91f00fffffffc0024a01ffffffd2005200003f7e0016d770005cb60001aeffffffffffffffff43f94ffc1fe0
  | 1, 10 => 0xaf2afc5797f8215f4afe7e5afc47fffffffffffffd65eb2fcdae5dd73572eb9bc9f780040010400001f51f2cfa8fff07f42000ffc0200ffaffe7fd7fff3ff5ffe7ffaffe51951a28c86c1020a10c05251823fffffe0a5251cffffffe906a939ffebd7fffc9c47fffaebffff208
  | 1, 11 => 0xffaffe7fd7fff35f5afe7f5afce7fffdb3fffffd1ffffed3fffffa0000001fdadaf700000016fd56efffffff057928ffffffff483f49ffffffffffffffe00100049000000290340148003802a01a000d0073ffffffffffffffffffffb402901ffffff01292847ffffff4815488
  | 1, 12 => 0xfffffffffffffffffffffffffff800000000000008d04611b7feffffffffe80b2563ffffffe92969c7fffffffffffffc0020009200977ffffff82bc947fffffffa400a407ffffffffffffffffffffffffffffffffffffffff81540d12468039fffffffffffffebeb5fcfeb5f9c
  | 1, 13 => 0xfffffffffffffe05f035c9000007ff9d33fff2f11fffc693fffca2173572eb9bc9f7eb2f597c6d72eea1aa0750d00f1d416a03034a063ffffffd797fc73fffffffe5afce57957e2bcbfc38afa57f3f2d5a23ffffff5e5b708ffffffff96ad115ef5fbaf7ff0fabfd5fffcbff9f
  | 1, 14 => 0x1feafefb6f5ffbffd7ff3febfff9ffafff3ffd7ff3ea3e58b11ede0fe87f29d683bc1ffea47fff49c47ffea23fffe208fedfdfff6fffdffebfeffff5ffbac42c1162393c1d40ea038d06583ffffffffffffffffc041fffc411ffe040fff494440000009200000
  | 1, 15 => 0x3a81821d460e031a18406d008000000003ffdb5fe0000002dffadfc420408210018080040000400001d41d28ea0ff303f41f94fdc1fe0af2afc5797f8715f4afe7e5afce7fffffd737dbeffffffffadaf7dd73572e0010100eb2f5968002001ffff6cffffff47ffffb4fffffe8
  | 2, 0 => 0xffaffe7d47ff835f5afe6d00a4011010208800c000900410600020015c1a60ae487f01780d6007d2fff51f2cfa8fff07f43f94ffc1fe050d503a868078ea0b50181a50319d41c30ea30f018d0c6136804200002e5800125000006b2800029018af8f300010001cbce7b0000400
  | 2, 1 => 0x386000414000018c200008407ffffffea3ffc1fffffffff07f82bcabf15e5fe1c57d2bf9f96bf39fffffffffffffdcbee7b92004000000000000000005e035801f00ffd47cb2a83fe01fd0fe53f207e0000000000000007ffbffedbffffe000000fa86d700000000b7c0b60
  | 2, 2 => 0x7ed7cfbf6f3fdfbebde7fdb5cfbffffffffffffff700b842df03d83fffffe0af251fffffffe907e93e001fbf000b6bb8003fdf0001df7fff0207ffa4a23ffe0107fff10400000000000000505280c97fadfffffffffffffffb97dcf76ffdefe000000000243b800000025feb7f
  | 2, 3 => 0xfa8f967d47ffdffa1fca7fe0ffbff6fefd737dbefff5ff7fadaf7dffebff9ff5fffcffd7ff9ffebff8a1aa0750d00c05416a03034a000fffffffd47ff82e5f73dc9002000000000000000000000000000003fffffffffffffa92d49766d52effdbfbffedfffbffd7fdfffebff7
  | 2, 4 => 0xfdf8005b5dc001fef8000efb82b834c15c003e52f29ac05f81fc420408210018080040000400001fffffffffffffc02a0209214008fedfdfff6fffdffebfeffff5ffbfffffff15e6a11ffffffdb7fda2315f1e78ae787f7ffbffedbffffffffffffffffffdcbee7bb7fef7f
  | 2, 5 => 0xfffffffffede22e5f73ddbff3047d47cb3ea3ff01fd0fe53ff07e03ea1609f51dbe0fe87501ff836c1fffffffffffffc002000b7feb7ffadf97fd6fff8ffabfcbffe5ff1ffffffffffffff005800e482800c00285000024000000a280000901f5bf2ffadfff1ff57f97ffcbfe3
  | 2, 6 => 0x53429a064a3442afab5d57c03ff52fa9ac0df81febcabf1ffffeff57d2bf9fffffffffffff0059281fffffff480b483fa8f967d47ff82e01708490020002b834c15c003e02f01ac00f807fea3e59f51ffe0fe87f29ff83fc1fffffffffffffdcbee7bb7fef7f
  | 2, 7 => 0xaf2afc5797f8715f4afe7e5afce7fffffc0024a01ffffffd2005203fffffffffffffd686b29fd03f01ffe040fff49447ffdaebffffb7ffff5ebfffe4e2200100049000007ffd5a3ffffd11fff56d3ffffe2173572eb9bc9f7efaf79fd6d73efffe040fff49447ffc020fffe208
  | 2, 8 => 0xfffffffffffffe45523c5b5a78e00000000000000000000097fadfc000001ff4dafc00000016fe96f95e55f8af2ff0e2be95fcfcb5f9c50d503a868078ea0b50181a503180000000000000ada56d13255a22bcabf15e5fe1c57d2b69f96bf10a9aa9754d24fbd496a4b236a977
  | 2, 9 => 0xfffffffffffffe001000491f00fffffffffffffff505a80e4d2818c00000000000007ffb5d6dbff6fffffffffa8dbc07ffffffffc168050d54ba86807dea0b52581a503b800281c00002c6000a80c000018c00000000000007ffbffedbffffea1aa0450d00f05416a00034a060
  | 2, 10 => 0xfffffffffffffe53529a4d0024000000000000000505280c052818ffffffffffffff8004097240002fffffff50d92c07ffffff4b4b480ffffff8004945fffffffa400a4bfff8103ffd2511fff0083fff8823ea3e59f51ffe0fe87f29ff83fc0001fbc000b6ba0003fdc0001df4
  | 2, 11 => 0xa140001b1dc00028a00006fbd7957e2bcbfc38afa57f360052028ca8d1464360814d0a683928d11abfaf7d5f3cffdcbee7b27fef7f405401a028018ca0a50180a5031aefaf5d77f93ffd6febaf8dfe5fc11412608a00170128096005402ffffffffffffffc002e5b9200d77
  | 2, 12 => 0xfa8f967d47ff83fa1fca7fe0ff057957e2bcbfc38afa57f3f2d7e72bcabf15e5fe1c5682b29f903f00a9aa9754d24fbd496a4b236a977af20e8579768715f48747e5ad8e7ff8103ffd2511fff288ffff89aebcabf75e5fe1f57d2bfff96bf3f8ae0d3c57080f9cbc06b25fe21f
  | 2, 13 => 0xfff0207ffa4a23ffe0107fff1047ff8103ea12501fff0083ff00803febed9ff5ffe8ffd7f69ffebfd00ae0d3057000f80000000000000af2afc5797f9fd5f4afe7e5affffffa10fffd25d7fff288ffff89ac000000a1a00e3000000006940c60ae0d3000000000bc06b0000000
  | 2, 14 => 0xfffafc7ffeda23ffeafe7fffb440000003ffdb5fe0000002dad2c70048080024000800500400028011f51f2cfa8fff07f43f94fb41de00000007ffb6bfc0000005be05b07fffffffffffff000d7724807650000000000000047fa3de907e13fff5ffcaf2ff8e7febffcfcb5f9c
  | 2, 15 => 0xfffffffffffffe05f035c91f00ffffa91fffd27d700080024800003ffc087ffe928bfff8047fffc417ffff6cfffdbc47f43f94da01480fff523fffa4faffff511ffff135a868001434010150500000d2800173572eb9bc9f7a82d40706940c7fffffffffffffffffffffffffff
  | 3, 0 => 0x1d432bdc00000049004bb8000000ea1050000000024800000000001ffedae800000016ffd6d0000000fff6d7f8000000b7feb7f00000000000001ff4ffe36faffe0090100048001000a0080005002000012600000170000096000002e001fbf000b6bb80035dc0001d94
  | 3, 1 => 0xfffffffffffffe00100049000007fffffffffffff02f808248f8023ea3e59f51ffe0ea07501e6832c1ffffff00092807ffffff483f49ffa8f967d47ff83fa1aca7fe0fc000050a000048000001450000120000012600000170000096000002fffffffffffffffdbfefbf7fff7f
  | 3, 2 => 0xfff0207ffa4a224540105b5a1047fffdb3fffffd172fb8c2dffbda3fffffff51ffe0fffffffb40290000a00300500018014003000a0030000005dd24a200000004b4a1047d47cb3ea3ffc1fd0fe53ffffffffffffe08b2517ffffffe905692ffffffffffffffc09604b922a017
  | 3, 3 => 0xfa8f967d47ff83fa1fca7fe0ff0284281142003c1500a8000d00183ea3e59f51ffe0feaff2fff97fc7fdbfbffedfffbdc96e5bb7eaf77ffffffa86c978fffffffa5a5a71a86a81c0000201505a80c0000002a82a5000124005682b289002901fffffffffffffffffffffffffff
  | 3, 4 => 0x11a0fefa400efbfffffffffffffffffb9effffbdffea3041f50fae0fe81c21ff81ec0b9ab975cde4fbf597acbe36b9770000000000000000000000000007fffffffffffff72fb9eedffbdfffffffe0012500ffffffe92969c7fffffffffffffffffffffffffff
  | 3, 5 => 0x3a83861d461e031a18c26d0084000000000000000fff7ed1b7fffa3ea3e59f51ffe0fe87f29ff82d01ffffff05792847ffffff483f488fffffffffffffe4152184b4a3047ff834fffd253ffff01affff887c15c1a60ae000801780d6007c01000000000000001414a03014a063
  | 3, 6 => 0xffffff80049403ffffffa400a40000000000000000007f7c00077dc0000000ae001f0000000007c03f8af8f3c573c3f9cbce7b25fef7ffffffffffffffee5f73ddbff7bfd7bd7eebdffc3eaff57fff2ffe7c000001464120800000002928411f51f2cfa8fff07f43f94ffc1fe0
  | 3, 7 => 0xfffffffffffffe00100049000007d6fcbfeb7ffc70008002480000000000000000007ffbffedb83fc1801820c003c303f41f946dc1fe0fa8f967ffffffffa1fca7ffffff82b834c15c003e02f01ac000000315f1e78ae787f3979cf64bfdefe000000000000023411844801080
  | 3, 8 => 0xfffffffffffffe00128a49002407f6fefffb7ffefd65eb2fcdae5dfffffffffffffffe87f29ff83fc1fffbf7ffffdffdcbee7bb7fef7f05706982b8007c05e035801f00fa2ba34d15c90fe52f29ac85fa5fffffed9fffffe8fffc041fffc411f51f2cfa8fff07f43f94fe81f80
  | 3, 9 => 0x5cd5cbae6f27dfacbd65f1b5cbbd7957e2bcbfc38afa57f3f2d7e73fffffffffffffa82d40726940c6a1aa0750d00f1c002000020000005706982b8007c05e035801f00ffd47cb3ea3ffc1fd0fe53ff07f8000000000000007ffbffedbfed11defdfbef7ff3fbffdffffdfffff
  | 3, 10 => 0x1baadc3a4a587182b834c15c003e02a01a000d0073febff80012500d7d6bf89002901fffffffffffffdcbee7bb7fef7f5cd5cbae6f27dfacbd65f1b5cbbe2bf3ef15cf8fe72f3dfc97fbffc0000000004877000000000012ef5e55f8af2ff0e2be95fcfcb5f9c
  | 3, 11 => 0xfdf80049400001fef8000a406efefdf15ef2fff6ffbed97ffdfe34a3e11a5f81c53529f1c96be39b9bbb7dcdfcfbfd97edbe7ebf77af2afc5797f8715f40107e5a10457957e214af838afa57f1b2d7e73bdfbf78af7c7f7ffbffedbffffffff860fff7d747ffce30fffef68
  | 3, 12 => 0xfedfdffd47ff83febfefffe0ff077bf7eebcbfc38fff7ffff2d7e73fffffffffffffffffffffffffffffffffddffefffffffffeffffff000c598001a1dc00072d80006bbffffffffffffffd65eb2f480400377d7afbbfd9fffb7f5d7cfff6fffffffffffffffffffffffffffff
  | 3, 13 => 0x62b961fc00000012ff5bffffaf5d73793effffebafadae5df35f3e79aff87f7b7bdf7cbffeffffebd7fffedfff597acbf36b977ffffffffffffff0c18647910c8a00000000000000fff7ffd2005203fffffeb9bedf7eb2f597c6d72ef5e55f80c0f60a2be95fce821d94
  | 3, 14 => 0x15f4afe365afce7ffd7e3ffffd39fff57f3ffffe7000000000000007ff8040dbfc411bbf8f3ddf7c7ffdbce7be7fef7fffffffae6fb7dfffffffe500a400c40c106230301840c2030804003fb572ffdbdbf7ffaf597ffd76effffffffffffffffffffffffffff
  | 3, 15 => 0xffffffff6fffdffffffffff5ffbffffffffebfff9fffffffffd7ff28c8081464120814d00403928411ff5ffcffafffe7f43f94ffc1fe0ae0adc5707f8515e0aee7e50fca7ffffffffffffffffffffffffffebcabf15e5fe1c4302191e043228000000fff49440000000b7fe208
  | 4, 0 => 0xfffffffffffffffffffffffffffff47ef3fa3ffe9ff0ff73ff87fd3ffd7affffdbfffffc041fffc411ffffffc00beb07ffffff6dc1fe0ddfdfbeeffe7fee5f73dd3ff7bfffd57e3febfd39ffa57f3ffd7e73ffffff5e5ff1cd7d6bf9f96bf39ffffffffffffffffe020da00000
  | 4, 1 => 0xffffffae6fb7dffffffff5b5efbffffdb3fffffd1fd0fe53ff07f83ffffffffffffffffffffffffffffff8f3c573c3ffffce7b6dfef7ffffffffffffffffa10007fe01007fffffffffffffffffffffad7e73ffffffffffffffffffffff83fc00015b8000b60a00015dc0001d94
  | 4, 2 => 0xa32a340000900053429a04002407ffffff15efaffffffffd2005203ffffffffffffffffffffffffffe001f2c000b6b00003f940001de0af28785793e8715f423c7e5a78e0000003ffdb5fe00000024800003623649b11f9e0fa07d21cf83ec1fffffffffffffffffffffffffff
  | 4, 3 => 0xfedfdfff6fffdffa1fca7fe0ff077bd7e3bdffc38fff57f3f7ffe7000172e0014977000759600032effffffffffffffffffffffffffffffffffffffffff5f50107f5a10400000000000000d656b2d85ae5dfffffffdefff7fffffffffbfffffffffffffffffff596000f36a000
  | 4, 4 => 0x8128304090c020414218024a3047fffffea83fe01ffffffff207e03fff1e7ffeb288fff9cf7fffcc11bbfbf7ddffcfffdbfefbe7fff7ffffefdfffffbffffeffffffffffffffffd623dbc1fffffffad07783fffffff51ffe0fe87f29ff83fc1fffffffffffffffffaebffffb7f
  | 4, 5 => 0xffffffffffffffacbd65f9b5cbb8000002bc9b4380000002d2d2c73fff1e7ffefafffff8041fffc410001fbf000b6bb80020000000000fffffffffffffffebfeffff5ffb9501420a830c008d046136004203fffffffffffe8ffffffffffffd1ffe1d0fffed4e7ffd0e8ffffb1c
  | 4, 6 => 0xe5e73d92ff7bffffc3c3ffdf539fff11e3fffbc73bdfbf7deffe7f3979cf76bfdeffffffffffffffff503a80f341960a20a145100d80052028a0e403407fffff3ffffff9ffffff3ffffff3fb7e59fdbffe0ffaff29ffd7fc15e55f8aa0ff002be95fcfc81f80
  | 4, 7 => 0xddfdfbeeffe7ffedff7df3fffbffffad13fffb7d1fffea83fffeda3ffffffffffffffffebf9fffff39ff5ffcfa8fff07febffcffc1fe0ffffb67d47ff83ffffda7fe0ff07ffffffea3ffc1fffffffff07f8377f7eeb9be9f7fb7fdf7c6d7aef465468a321b040a685341c94688
  | 4, 8 => 0xfffffffffede23fff0107fff10477977e3bcbfcf8ffa7ff3f7d7ff3ffffff8af7d7fb97dcf64bfdefffffffffffffffffebffcfff5ffca32a345190d82000000008000007fffffffffffffffffffffffda23fff7efffffbffffffdf7ffffeffdefdfbef7ff3fabe95fcfcb5f9c
  | 4, 9 => 0xfffffffffffffffffffffffffffffffffe14afa39ffffffdb2d7e73ffebf1ffffe9cd7d2bf9fd6bf39fff5f8af2ff0e7ffd5fcfcb5f9cffffffae6e9603fffffff5b5a407ffffffffffffffffffffffffffc000000b9ac8f7000000146d52efffffffaf2ff8e7fffffffcb5f9c
  | 4, 10 => 0xffffffffffffffffffda7fffff47fffffebcbfe39fffffff6005200ea0e180010500c6863089002101fffffffffffce7fffffffffff9c3a80001d420a031a00006d0000077be3cfbddf4fefff39eff7fbdfffffffe181ed14fffffffd043b29bbfbf7ddffcfff597acbe36b977
  | 4, 11 => 0x7ffe3cfffdf5ff72f39eedffbdfffffffffffffffffffffff6d7beffff5f8fffff4e7ffc020fffe208
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf03f38f818e0b460631c8063396f81f803c0c0001f83fc00031800300f0e3806382d1818c72018ce5a000000000e0e000000000000000f03f38e018e0b7f07f9c806339687807e03c3fc3807803f3f0c7e7033030c199c1d2e327185c6530a5e07e00f0300000c0c60000c6000
  | 0, 1 => 0xfff0007ff80003ffe0007fff0007fff803ffc0001ffffc03fff8003c0fce3e07ffed1818c72018ce5be06000f0300000c0c00000c6000f00f007800000000000000000007807803c03ffc000000000000003c03c000000000fc07e0000000001e00000f0000001e0000fc30000
  | 0, 2 => 0xf00f0078000003f01f8000600007ff8003ffc0001fff0003fff8003c03c01e00000000000000000001e01e00f00fff00c0060000c07200cc0c30667074800000000000007fff803ffc0001f83fc000318003c03c01e01ffe0fc07e01ff83fc1fffe00fff00000c0c60000c6000
  | 0, 3 => 0xfc0c307e7074b8f9c617f9cc2907807e0000000007803f00000003ffffffffe000000000000000001ffe000fff00000c0c00000c6000f00f0000000003f01f800000000601800300c000030300000318003fffffffffffff00000000000001e01e00f0000007e03f000000000
  | 0, 4 => 0x3303c819f0737837c1ef18bc268007ffc003ffffcfcfffffce7fffc0fc01e07ffe01818000018c001ffffff00000007ffffff00000000000000007f8000000007e00fc01fe1e38ff38fa5cfce71bfce634bc03c000000000fc07e000000001e01e00f0000007e03f00ffc0000
  | 0, 5 => 0xfffffffff800000f007e00000007f80003fc00001ff80003ffc0003c3fc0fe1e01e3fc3fe06079c0c7e07e0000000007e0ff0000000000f00000787f8000f00007e18fc07ffffffffffffff80fc000000003ffffffffe0000ffffffffffc001ffffff00000007e03f000000000
  | 0, 6 => 0xfff8007fffc001fff8000fff87f87fc3fc003ffffffffffffffc3f03fc1f9ffdee3e71fdfe73fbde01e00f00fff00000000000000000000000000003ffffffffffffff818003c0c0001f830003ff18003c00001e01c1c000000000000001e67e79f331f168e6c73d1cd67ad
  | 0, 7 => 0xf000007807f803f000007fe0fc007800003c000000780003f0c0003c03c01e01ffe000000000000001e01e000ff000ffe03f00003e01ffffc38fff8e0b7ffe31cffff396f807803c03ffc1f80fc000000003fffffe000000000000000000001fe1ff8ff000fe7fe3ffc03f007c
  | 0, 8 => 0xf00f387807ffb000001c00003867ffffffc03ffc000000000000003fffffe000000003c01f80000001ffe000fff00007d9c000e3ee000fffffffff80003ffffff80630007807803c03ffc000000000001c003f03fc1f9ffde03c01f9f863f38000000000000070038000000000
  | 0, 9 => 0xf00fc078000000f007e7e1800007f87ffffffffe07f03ffffffffc0000e0000380c00000700000e19e01e0000000007e03f0000000000ff0ff87f8007ffffffffffffff98619d8c30739dc84e4e80c21d38000001fffffff0000001fffffffe67e79f331f16ffffffffffffff
  | 0, 10 => 0xfff0007ff800000f00007e1800007807e03c3fc3800000000000003fffffffffffff03c01f80000001ffe000fff00000003fff0001fff0cc000066000038c800071940007ff861bfff83a4000000000000033f331d9f838321be0d8c01f0e64000000000ffe000000000000000
  | 0, 11 => 0xf0000078000003f000007fe000007e07f8000000007803f000000003f00001f8000003c0001f860000000070000ff060000038fc01f8c00000000070703801c007180c2007f87fc3fc003fcffe7fffcfe37fc00001e000000fc00001ff80001fffe00ffffff000000000000000
  | 0, 12 => 0xf03f38f81fffb400000000000007ffffffc00000000000000000003c03c01e01ffe000000000000001ffffff00000007e0ff390000000f03c38f818e0b7f0631cffe3396fffffffffffffe30318e40319cb4c00c00601c7c0000000000000001e01f8f0f00f181e00fc03ce063
  | 0, 13 => 0xf03f00781fff800000000000000601e1c4ff38fa430318e7fce634b00300180038201800c000180e41fffe00fff00000000000000000000f003807ff80c00e001fe07fc1e01e1c700c705a00000000000000000000001ffc0e007001fe03f801801800c0e00801800c0e021810
  | 0, 14 => 0xff00007f8000000f00007e180007fff8000000001ffffc0000000000003fe001ffff00001fe0003fffe01e00f00fff07e03f0000c07200ff0ff87fffffc0fe07fffffffff807803c03ffc03001803f307e803c03f01e1fe1c00000700000e18000000000ff000000000fc01f80
  | 0, 15 => 0xccf3c8660f8b78c839ef1943d6f81f803c0c0001f83fc03ff180003f03fc1f9ffde03c01f9f863f39ffe186fffe0e97fff8c2ffff852fff00000000003ffe00000000007ffffffffc0001ffffffc0000003c03c01e01ffe00000001f803f01ffffff00000000dec6fd0000000
  | 1, 0 => 0xf00fc0787f8700f007e0000386787f81c0000001f87fc0c00000003f031c1f80012e7e738dfe731a5e01e00f00fff00c0060000c072000000000000000000000000000007e06183f383a400000000000000000001fffffff03f81fffffffffe01e70f00fff600000000000000
  | 1, 1 => 0xff0ffc00000003ff1ffe000000078078030000001f80fc0003000003c3c0e1e001e303c7e07f8600c7ffe000000fffffffc0000001ffff00f007807ff806000000060000601e1c700c705bcfce71bfce63483c03f01e1fe1c0000071f803f19ffffffc031c16fffffff00c672d
  | 1, 2 => 0xccfcfbe67fe7ffecff7df1f7fbf8000000000000000000000000003fffffe00000001818c720000001ffe186fff00000c0c00000c6000fff00078180003ffe0007fe30007807803c03ffc0000000000000033cf3f39e7fe3d1bd8dfbf9eff7a0000700001c060000038000070c
  | 1, 3 => 0xffffff80000003ffffff80000007f87fe3fc3fff830018e00301cb3c03ffe001fffffc07ffe0003ffe1f80000fc000071f0000ff3800000000007f8007fffffffffffffff807803c03ffc000000000001c003fc3fe1fe001f03f81ffffffffffffffff03fff680000000000000
  | 1, 4 => 0xfcfff87e7fffc0f9fff801cffff807803c03ffc007f03fc00f807fc0fce20000000fc1fe7200000001981860cce0e90e6c73d1cd67ad0ff0ff87f8007c0fe07f801f00f87e06183f383a400000000000003f0ff03f87c0311f18f83c1cf063fffffff03fff68c0c63900c672d
  | 1, 5 => 0xfff0c37fff074860600000630007fffffc000000000000000000003fffffffffffff03c01f9f863f38198186f331f16f1938c21cd67adff0ffc7f87fff00000000000000066061833383a5c6400038ca0003c0fc018060000fc1fe00018c000660608330030002601041c10080
  | 1, 6 => 0xffffff800000000000007ffffff87807e03c3fc3807803f3f0c7e73ffc0018060000fff8000018c001fffffff00fff00c0c63900c0720fff0007ff80003ffe000006300007807e03c3fc39f87fc0c0f3818fc03c00000000000000000000001806000c0300000c0c00000c6000
  | 1, 7 => 0x39f9ce37f9cc696019e3b00f8fa4303e718031e348000000001ffc00000001f803f001f818e0fc00097fffffffffffff0cc0c3066707480c00607010c087ff87e3ffffc39fff03f3ffffe73c003ffe00001ffc001ffff8003fe01e00c001c107e03f0000c0720
  | 1, 8 => 0xfffffffffffffc60600000630007ffffffffffffff83fce7ff1ffb4ff0f1c7f9c7d200000000000001ffe1fffff000ffffc0fffffe01f0ff00007f800000fe000001f0007ff8003ffc0001fffe71bfffe34bf33f0df99fff200000000000001807871c031c16ffffffffffffff
  | 1, 9 => 0xf0ff03f87ffffff0ff8181e7fff80000000000001f80fc03ff07f83f33f0c0000000ff27f840000001fffe71ffffff68c0c63900c672dfffffffffffffc0fe07f801f00f87e07f80000001c7ce3f80000000003ffe001ffff0000c720000e5bffffffffffffffe03f00ffc1fe0
  | 1, 10 => 0xf00fc0787f8000f007e7e18fc07fffffffffffffc64e30b8ca614833030c199c1d200000000000001e01e00f00fff07e00000ffc0000ff0ffc7f87fff3ff1ffe7ff8ffe799f9e7ccc7c5a30318e40319cb7fffffe1e0001cffffffe0060039ffe186fff00007fff8c2fffe000
  | 1, 11 => 0xff0ffc7f87fff00f007e7e18fce7fff803fffffc1ffffc03fffff80000001f99fff20000001ffd3fe5ffffff0ff000ffffffff003e01f0fc0ff07e7ff78000000000000007807e03c0003807803f000c0073fffffffffffffffffffe0000001ffffff0330006fffffff001600d
  | 1, 12 => 0xffffffffffffffffffff806339680000000000001cfce71bfffffffffffff8060021ffffffe018c043fffffffffffff80000000001fffffffff87f8007fffffff8000000781f9c7c0fffdbf83fce7ff1ffb7fffffffffffff03c01f80060039fffffffffffff81e00fc000070c
  | 1, 13 => 0xfffffffffffffc0fe07f80000007ff9e3bffc0001fffe71bfff8003f3ff0ff9fc1f3ff3ff87c7df0e601800600c00e170138020308042ffffff8787f873fffffffe18fce07807e03c3fc3807803f3f0c0003fffffe1e00000ffffffff8600001fe1ff0ffff0f81fc0fffc3ff9f
  | 1, 14 => 0x3fc9fe17ff4ff907807e03c3ffb9c78e3f3fcc7f73c03c00001c1c0fc07e01c603081fffe07fff00007ffff03fffe000fccfc37e67ffcbfc9fe17ff4ff900000000038381c00e0038c06103ffffffffffffffff8001fffc001ffe000fff000000000000000000
  | 1, 15 => 0x3fc0c31fe7074b9f9c617f9cc2900000003f3ffbc0000003fce7f78c30c0c61801c2e4272040610085801800c00ff100c00600fcc1fa00f00fc078700400f007e7e18c087fffffc33383a5fffffff8ca614833030c0000000e3271840000001e07e00f03fff07e0ff00ffc7fe0
  | 2, 0 => 0xff0ffc7807ff800f007e00000001981820cc00c00098041070402003fc3fe1ffffff03f81fe007ffff801800c00fff07c03e00ffc1fe0ffffc7fff807cfffffe381ff0399801800c038f81c80e403fc06300003ffe001ffff0007ffe0003fff80787100000000c0c6390000000
  | 2, 1 => 0x3c700071f48001ce30000c697ffffffc03ffc1fffffffff07f803c00e01e1fe0c03c0071f863f19fffffffffffff8c0c6390000000000000000000000fe07f801f00ff807800003fc01f80fc03f007e000000000000000e3e71fdfe73fbc000000f00fff00000000ffc1fe0
  | 2, 2 => 0xfc0c707e71f4b8f9c637f9cc697ffffffffffffe30018000301c83fffffe006000dffffffe000c01a001e71000fff68003f390001fedfff0007ff80003f060007fe300000000000000001f87fc0fffffffffffffffffffff1bf8dfe01fce7e000000000ffff8000000fffffff
  | 2, 3 => 0xf00f007807fffff01f807fe0ffffe67e1833383a5fe4ff0b8ca614bc03ce1e01ffecfc07e71ff83fd9e1fe07f0f00007e1ff0303ce000f03f38f807ff8060631c8000000781f807c0c00423831c040318087fffffffffffff000000000000001981860ccffe971938c2ff29fd2
  | 2, 4 => 0xff0007ff78001c7f0000fef07f87fc3fc003fffffffc0ff81ffc3fc0fe1e01e3fc3fe06079c0c7fffffffffffff806c03d001600df00f007807ff83f01f807fe0ff07ffffff00c0001ffffffc031800300f0e3806382dfc1fe73ff8ffdbf9fff7fcfffff8c0c63900c672d
  | 2, 5 => 0xfffffffff8000060631c80630007807803c03fc01f80fc03ff07e03c00001e01c1c0fc07001ff83081fffffffffffff800000000c672df03f00f81fff87f07f80ffe3ff0fffffffffffffe007000c003800c003cf20003e2d0000e7a0000f5be1fe07f0ffff1fe1ff03ffcffe3
  | 2, 6 => 0x73639e8e6b3d6fffffffffc03ffffffffc0ff81fc3c03f01f9ffde03c01f9fe73fbdffffff00f0001fffffff000e003f00f007807ff80600300000000007e07f83f0003c07c03f800e007bc03c00001ffc0fc07e01fe03f801f81fe0fcffef0000038000070c
  | 2, 7 => 0xc00f80607f8700c007c7e10fce7ffffffc0c0043ffffffc0318087fffffffffffff0000001f803f01ffe000fff00007fff8c2ffff852fff0c37ff8000000000000000007ff8003ffffc01fff0003ffffe0033030c199c1d2e7e738dfe731a5ffe18efff00097ffc0c6fffe012
  | 2, 8 => 0xfffffffffffffc00001c0000386000000000000000000003ffffffc000001fe1fffc0000001ffe3ff81e01f8000ff0601e00fcfc01f8cf03f00f8180787f07f8081e303080000000000001fffffffffffffc3c03f01e1fe1c03c0001f863f0001800600c00e170138020308042
  | 2, 9 => 0xfffffffffffffc000000001f00ffffffffffffffe303180403180840000000000000ffff185ffff0a5fffffff0000007ffffffffc0000f0fffff87807fff0ffff81e703f800781c00003c6000fc0c000018c0000000000000fc1fe73ff8ffdbe1fe00f0f00f07e1ff0003ce060
  | 2, 10 => 0xfffffffffffffc73639e8000000781f807c0c0043f87fc0c0f3818ffffffffffffff00001fe000003ffffffff0f00007ffffff03ce000ffffff8000007fffffff800000fffff807ffc0043fff1c07fff8087c03c01e01ffe0e007001fe03f80001ff8000fffe0003ffc0001ffc
  | 2, 11 => 0xf3c8007fffc00039e8000fff87807e03c3fc3807803f00000003c0fce3e063e2d1c18e72398cf5be1fe77f0f1cf7fe1ff3b03ce76fc03c00e0180084606300806301087f87fc3ff83bfc7fe3ff8cfe17c33030c198001203201840050025fffffffffffff8000639000072d
  | 2, 12 => 0xf000007807ff03f01c007fe0fe007806003c3fc200780303f0c7e403c03f01e1fe1c0000001f803f01e1fe07f0f00f1fe1ff0303ce0630f00c0078700400f00607e18c087ff8003ffc0001ffffc0ffff818c3c03fe1e1fe1f03c01fff863f3f9fe1ffcff000f8dfc0ff00fe01f
  | 2, 13 => 0xfff0007ff800006f60007e7b0007ff8003c000001fff0003ff00003fc3c01fe1ffe0ffc7e01ffe3fc01fe1ff0ff000f800000000000000f00fc0787fffc0f007e7e18ffffffe007ffc0043fff1807fff8084000001e1e01e30000000079c0c61fe1ff000000001fc0ff0000000
  | 2, 14 => 0xfff0fc7ff80003ffe07e7fff0000000003ffffffe0000003f0c7e700cc0f2066000d00d807a002c01be01e00f00fff07e03f00e3018400000007ffffffc0000007fe0ff07ffffffffffffe00003f00007e700000000000000e7ff3fffe7f1bffe1ff80f0ff0e7fe3ffcfc31f9c
  | 2, 15 => 0xfffffffffffffc00601c8003006ffff81fffc03c600000000000003ffc00fffe0003fff8007fffc007fffe00fff00007e03f000000000ffff03fff8078fffff81ffff031f878003c3c0001f8700000f38003f3ff0ff9fc1f3fc3fe06079c0c7fffffffffffff8dec6fd00c672d
  | 3, 0 => 0x1fe7fffc0000007f9cfff8000000ff38fa40000003fce6348000001fffffe00000001fffffc0000000f03fff68000000ffc7fed00000000000003ff1ffe7ff8ffe07f87fc3fc003e07f03fc00f807c0003fe000001f00001fe000003e001fff000ffff80000fc0001f9c
  | 3, 1 => 0xfffffffffffffc0f8063001c0097ffffffffffffe07f000000f8003c03c01e01ffe0e007001c603081ffffff00000007ffffff003e01ff00f007807ff83f000007fe0fc0781f9e7c0c7c5a3831cf40319eb43f03fe1f8001f03e01fe007003fffffffffffffffd9fefbe3eff7f
  | 3, 2 => 0xfff0007ff8000000000000000007fff803fffffc030318000319c83ffffffe01ffe0ffffffe000000001e00700f0001801c003000e0030000007ffffffc0000007fffffff807803c03ffc1f80fc03ffffffffffffe1980012ffffffe0050025fffffffffffff81900c20028012
  | 3, 3 => 0xf00f007800e083f01f807fe03907807803c0003c1f80fc000f00183c03c01e01ffe0fc3fe07ff9ffc7f99f86fccfff90c0060000c0720fffffff878078fffffff81e7031f87f81c0000001f87fc0c0000000000000000000000000000000001fffffffffffff8dec6fdfcf7fbd
  | 3, 4 => 0x39f9fffff9cffffffffffffffffffff18e7fff9cb7c03001e003820fc00c01ff80e401f818e0fce0e971f38c6e3398520fc0c707e000480f8063001c0097ffffffffc705a30318e40319cb7fffffe0000000ffffffe079c0c7fffffff03fff6fffffffffc7fed
  | 3, 5 => 0xfc0c707e71f4b8f9c637f9cc6900000000000001ffffc03fffff83c03c01e01ffe0fc07e01ff80001ffffff0ff00007ffffff003e000fffffffffffffc60631c8063396fff861bffc0025fff030bfff80483fc3fe1fe000003f81fe007c00000000000000007e1ff0303ce063
  | 3, 6 => 0xffffff87e0004bffffff801c00900000000000000000fffc0007ffc0000001fe001f0000000007c03fe07e71f031c168e0c73900c672dcffcffe7fffffc60631c806339687e07f83f3fc3c07c03fbf0e7e78000001e663e2d000000039acf5be01e00f00e0e07e03f00ffc1840
  | 3, 7 => 0xfffffffffffffc7063808063010f87f81fc3fffc6000000000000000000000000000fffffffff83fc1801800c001c107e03f00ffc1fe0f00f00781fffb7f01f807fe3ff687f87fc3fc003e07f03fc00000033ff3ff9fe383f1bf8dfe01fce7e00000000000007203900ff018c0
  | 3, 8 => 0xfffffffffffffc00039e80003d6fe67e1bf33ffe5c64e30b8ca614bc0fce3e07ffedfc07e01ff83fc1fff9f7ffffcff8c0c63900c672dfffffffff800fc7fe3ff807f01f87f87fc3fc003e07f03fc00f807ffffc01fffffe0fff8001fffc001e01e00f00fff07e03f00fc01f80
  | 3, 9 => 0xcc0c30667074b801c007180c2007807e03c0701807803f3f0c1c33ffffffffffffffc3fe06079c0c7e1fe07f0f00f1800000000000000030388018003400601c8003006f81f807c0fffc3f83fc07ff1ff840000000000000ffffffffffc001807871c03ff168c0c639fcc7fad
  | 3, 10 => 0x3ffffe3ffffc7987f87fc3fc003e07803f000c0073fc3ff0000000003c01f80000001fe7ff9ff3fffe8c0c63900c672d0cc0c30667074b8c9c610000000601f9e700c7c5a3031cf40319eb4000000001ffff00000000003ffe1f81fe0fcff0f01f00fefc39f9e
  | 3, 11 => 0xfff80000000001fff8000000667e7df00c705bf67fbec0319cb43003e0181f81c03001f1c043e39999986cccfcf97d93ec2e3e9f720f00fc0787f8700f00007e1800007807e0000701807803f00001c333cf3f3806382d1bd8dfa018ce5bfff800fff1c107ffc600fffe720
  | 3, 12 => 0xfccfc37807ff83fc9fe17fe0ff0679e7e43c3fc3837b1bf7f0c7e73ffff0dffffff2fffff85fffffe5ffffffccffcfffffffffe3eff7f000c388000e0b400031c8000396ffffffffffffffc64e308000000333c30d99fc1d2fb3f185c7df0a5ff9ffeffcffff7ff3ffefff9ffe
  | 3, 13 => 0x6018e0b40000000063396fff861833383a5fffe30b8ca614b30f3e3987f83d1b18df3c1cfe7bffe186fffe0e971938c2e329852fffffffffffffc0c00607010c0800000000000001ffffffc0000003fffffe199c1d2e327185c6530a41e01f80c0e00801e00fce021810
  | 3, 14 => 0xf007e7e18fce07e07e03f3fc39c7c03f3fce7e700000000000000fff8001fffc00199f871ccf1c16fd9c639e3ee72dffffff8667074bffffff8000000066061833383a5c64e30b8ca614bf3030df99c1d2ff27185ffd30a5fffe71ffffff6fffff39fffffed
  | 3, 15 => 0xfffffffe67ffcbfffffffff4ff97fffffffc3fff9fffffffffc7ff3ccc001e6600001cd800039ac001fe1ff8ff0fffe7e03f00ffc1fe00c00c00607f8400c00607e10fc87e7ffdff3ffffffe7ffefffbfffc3c03f01e1fe1c0300181c043020000000fff00000000000fffe000
  | 4, 0 => 0xcffcffe7ffffffefff7fffffffffe07e03f03ffe1fe0ff03ff87fc3ffc30dfffc1d2fff8001fffc001ffffffc001c107ffffff00c0720ccfcfbe67fe7fc60631c8063396ff807e3fc3fc39ff803f3ffc7e73fffffe1e1fe1c03c01f9f863f39ffffffffffffffffc0000000000
  | 4, 1 => 0xfc0ff0667074b8f9c7f7194c297fff803fffffc1f80fc03ff07f83ffffffffe382dffffffffffce5bfff871c031c16fffc63900c672dfffffffffffffff000007fe00007fffffffffffffffffffff0c7e73ffffffffffffffffffffff83fc00001f8000ff0e00000fc0001f9c
  | 4, 2 => 0xf33f3c8000000073639e80000007ffffff00c705bffffffc0000003ffc3fdfffffdeffff1fdfffffbc001e00000fff00003f000001fe00f00380780e0300f001c7e183860000003ffffffe00000000000003003001801f9e0f807c01c783ec1fffffffffe0e97ffffffffff852
  | 4, 3 => 0xfccfc37e67ffcbf01f807fe0ff067987e33cffc3837b03f3f3dfe7000030c001c1d2000718400030a5ffffffffffffff1f38feff39fdefffffffffffffc0f00007e1800000000000000001c64e30b8ca614bffffff9e7fe3dffffffff9eff7bffffffffffffff190000e328000
  | 4, 4 => 0xc03c38e018e0b460631c8063396ffffffc003fc01ffffffff007e03fff0e3ffe0000fff8c73fffc001807871c03fcf6fc0fe39e3c7f6dfffcfcfffff8f7ffe37efffffdeffffffc0038381fffffff8c06103ffffffe01ffe0fc07e01ff83fc1fffffffffffffffff8c2ffff852
  | 4, 5 => 0xfc0ff07e7ff7b8c9c617194c2900000003c3fc380000003f0c7e73fff0e3ffe382dfff8001fffc000001fff000ffff80000000000000fffffffffffffffc9fe17ff4ff907806203c38c200780313f0c6243fffffffffffe0ffffffffffffc1ffe180fffe0087ffc0c0ffff810
  | 4, 6 => 0x60631c8063396fff81c3ffc7019fff00e3fff9c333cf3f39e7fe3d1818c72018ce5bffffffffffffff003800e301840f00f007800f8807003800e603d07ffffe3ffffff9ffffff3ffffff3f33c01f99ffe0ff27e01ffd3fc01e01f8000ff0001e00fcfc01f80
  | 4, 7 => 0xcc0fb0667e77b8c9c7d7194faf7ff8003fff8381fffe003fffe103ffffffffffffffff81f9fffff39fe1ff8f00fff07fe3ffcffc1fe0ffff007807ff83ffff807fe0ff0781f9c7c03ffc1f83fce7ff07f8333f3ee199c1d2fb3fdf7c6530a40600780301f06006003c1c1078c
  | 4, 8 => 0xfffffffff80003ffe0007fff00067867e33c3fc783781bf3f3c7ef3ffffff806382d1818c72018ce5bfffffffffffffffe3ffcfff1ffcf33f3cf998f8b400000000000007fffffffffffffffffffffff8003fff3efffff9ffffffdf7ffffeff9e79f9cf3ff1e81e00fcfc31f9c
  | 4, 9 => 0xff3ffcff9ffff7ff7ffefffbffeffffffc0007019ffffffc0001c33ffc3f1ffffe1c03c01f9f863f39ffe1f80f0ff0e7ffc0fcfc31f9cffffff86600003fffffff1940007fffffc3f3ffbdffffffffce7f78000000199c1d20000001c6530a41f81fe0f0ff0e71f38fefc31f9c
  | 4, 10 => 0xffffffffffffffffff807fffff07fffffc3c3fc39ffffffc0000000ff0f1c0000000e7e738c0000001fffffffffff0e7fffffffffff9c3fc0001fe000039f80007f9c000679e1c73cc705a37b18e7f3d9cb7fffffe181c010fffffffc04302199f9f7ccffcfff1938c2e329852
  | 4, 11 => 0x7ffe1c7ffc705a30318e40319cb7ffffffffffffffffffffc6530a5ffe1f8fffff0e7ffc000fffe000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 603 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 603 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 603 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 603 then wireAt i else 0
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
  | 6 => 46
  | 7 => 511
  | 8 => 365
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xfffb05a0fc7c266df726d57af3284a41f28c4943e9d0f7d4e824142ae526a018dcca1451d755e02bd1df8b0ed0baaf58cfa4e5dcc6f4f36dc369651cc184d4f9bed54a83baa99e4bb7d8a3b2b169cf96abf6b7cf9d590f9a9181a40a904e4e458d1a849b827ecc0f8234e49a811e5f1e7e33f6857ba5442374abf0ba733683b36718baaf670ef6895cc735da59b30492484ad5463b4b009432f3518a3102a9682bec239829bf623d27c5dda01d7b666a12a861900755712d
  | 7, 0 => 0x1c923b1e1c71e4881c6f07e31c2ddfdb1b81a0291b5428471a8af6b41a8a717919f6988818de9818182bcf8317e67a601720c06616d9da46165ad6cc1520f49f146f22371451c20913a9910b134569fd1339c75f12a9999b12a98643127e3685120d0f3e118dea8811279cb4105b50d9103c93000f8bd8ba0d69f8b30c52c6710b9a2f320b1c73410b07908609bd3968098bc15f097dd11a085814c607c4f17b07a686a9079868840796f16d0760109806f32c2d06cb4f900657949e0653c13a0628d9b0060a6a3f05adbcb60587632c05521b8604bc78390488472a0466bdd003bff9d40380f97502dd7276018d32b2012c01f600ffc2f100ddacaa002734cd
  | 7, 1 => 0x3c5a87423bdf2d313b4aeb913a410260390c942a3812d84c37a74cf03789353e3702fde2357fa902356cfdb33550415f350afef9349c32e3341521d833215d3932f7a62632c0555330f8a76830be63352ddb2bc12dda6e3f2dc2dfc42d0125432c8ff57a2bb7946e2bac62152ba14e5f2b6264c42ae907422a5397032a2fc90329c4d57129aa0b90298a8c99294a90af29019fa527b71d7427af2f06279bda77276891f8265d7657258bd4d22564635c25018efc24a340dd24a1ae6b239816802355f38723283cb8231f235d231151c222f79af42249f87d211c5a1e210621ad200418631fe298bf1f15f6551ee4e95a1ecc99401ec7629f1e3e88b51e107f42
  | 7, 2 => 0x5738c0dc55eca32755d730b65554c4da554f9bc45497707f54907275548979ee547ddd8e5476faa353b1fdf553a0f3b6532dee8452ffcd5b52c2d7205205269551b27c0b5105728150c39b6d508cb81250833f63505711a45046531d4fd24aa64f794c924f0792e54e1cfbd54e04f6154cbc900b4c30b8a94bd606374bb74f5d4b2966cb49dd75b748a6f855485aadf0483e998a46692393462b4d6945ec0c4145553f88449cab7f438269694349625443028fb842b00e4f4262d82b42502cdc421dfd1941dca50e41ba6c9040f555e2407b7d1c406ff8b6405479233f2e2fdc3eb6b6643e1b6f9e3e1a552c3e06d4c33dab0aa53ce7aa563c7aba583c6c869a
  | 7, 3 => 0x7ae2b7417a7d51517a3bd33579f6d084792b006d78a110107827639378273e6277fcaf7477b1e1af74db275074d1db64744b2fc672c706b572b06053729db5047168e670715367b170c409cc709007b3708539496f2fc79b6ec382776e1219f96dde0fed6dc9ac696d73fae46b7def1f6a66296f6a5d6d8d695fc0e7677801c766f4c004664bf56966411bde65cc2a0564b2fce3640b0b2163e67dd563e0daa363d7187c638a34b96333ab2062fb68196237f40361c56d4a613ae8b16075211c5fab0ed95ee1b02f5bcfa0de5b6f40065acaf7bb5aa9b1995a7504915a659f5159ff99ab59c2f26f59b50b9859927b0c58d9ebc65886daca582d2a595783654a
  | 7, 4 => 0x9a74c3bf9a5d01ff99e8769b99a96ef699a7df6a983266ba9805368397acbdb1979aec339734bba097332a149602e4ce95519d4a95100f30943f0d8693b4f3169334d6a192bfb62792857c2b9236fb1a919ee872913362cd9110fd659058e3418fef2ab18d44168d8c5bedf68b7973b78b313f378b2028188ac0a3d98abfe65b8a5b384a89fc154189ce6f0d890870db87acb5788698f625867edc2c8639c55f85c8c0fd85ad787d846045eb845c7eec840328a082b1280282649a2081f1649781ab1ba080a5fdcd805cd3f87fddfc057fd73f5e7fca414b7f0138717e0d3a0f7ddf8e827d7f39fa7d6d98b07cfd474b7c4b8e447c0430ef7b694c667b33ed93
  | 7, 5 => 0xb73af671b710088cb7032904b69d1d95b69d0daeb678c9cab6595b28b6038571b5c738d6b5422f97b4cd11d0b413a0f0b398956eb3505bc1b34f9867b2e65019b2a49e13b288bb04b26d1c33b12b8a76b0f0de3aaf8f6a00af4ca8e9addb032bacb714c1ac65e7a8abea5b09aa2adcf2a8d2b317a890d603a80d0559a7a34756a743bb96a70b3beaa6af84d0a668c145a638dc61a610798ba4a713dea43b8c30a4108148a30438a1a2ad8f41a25243aca20951b7a1bba7cca1a089eca11191f4a0d8e4b19f9ed0dc9f4858649e7e74ea9e7462ac9e724ad99e58e0729ce06c6b9ccc546a9ca4ddc49c4f8db89c1303029c0371299af6d94b9a9a9c9d9a962891
  | 7, 6 => 0xde2370f6dba99926db78bcafdb47a8dbdae6dadddac56bb6d70629ebd66d3753d64c5e49d60f97a1d5669d3bd4faffb6d4d51b5ed43ee6d4d411b917d3e910a0d39c51fed33149ccd271b2e9d1e0950bd130158dd06ee304cfe10574cf7a7f36ceb9b6ddcd8b460ccd886acdcd3d5fe9cc57ed5fcbbbebbacbb0b154ca351ed0c926dd4dc8e47fdfc87414b8c653f241c647bb61c61e73d1c55a2346c5321e52c522a6e1c4a68e92c4843f77c3517098c2ac82fec2931cfdc1322c55c120a13bc0d4ca20bf9f4a40bf96f89dbf5818adbf2e94b3befd5c2bbe31eb63be1b4ed0bd4fc407bceb5bf7bc2d3522bae5cfe9bace1b3bba9b00b4b934e840b7df36a2
  | 7, 7 => 0xff15231afe3e28e3fd9c6aa0fd3aee6dfcef2995fcd3209dfc792c06fc0610bff9fe96e8f9edf692f9882daaf8718d19f85763bff737edbcf72cb833f5aa601df523895df50fedf3f4cd34f4f4b52652f477ebd1f3d87f7ff3730772f2eaf353f209b1aff19545e5f0efa983f0759afdefe4621aef964aa5ee8ec002ee5d5774eda1b045ed555438ecb0f16cebcdba36eb0b6a65ea37daa7e85b1d81e8058559e668c321e619fd63e575d4bfe4c8613ee49b4d37e48d0c5be3f062c0e3abdd9de399324ee2b1e16ee16fcc64e117fbcae08d3bc3e01c9ac7dfc005fcdf7e4a35df752a01df2f56a6df108b66dedfcd84debad3e1dea2a43dde98d7ab
  | 8, 0 => 0x28c93b4a281f5435279ec6622740100c24ebbc0224bbdf592337f35b227957f72197367120e76f1520d53b2f1f6c42e51f1de2f31e57e5a11d6cc1251aea0a4d1a8a871e1a300a0519d9378519cec221191da05118391aa4179e92531795e897166637bb165c071915dc6f6415d5932115c9f8f4143b447a13d5d67113753dcd12859ef011f56dd811984aaf1134d98b11337061111e3cd80fccaf800f3fa5900ebc67fb0dd52f760c0d30c80a944c7d0a7c280e09b19a3509362f25090539cd089092cb0833f081074f616d06f173f90542e9eb053879fc04d926380417da740335e21d02aad2c502364b0c0207384501dbcf0801203cb500e490f200e34df1
  | 8, 1 => 0x5259d3f651e8ca485146eedb50a5f51e4ec5b8574de322984d654bd94ca88dbe4c8095824b68370a4a0329c54999d4f8493fdda948729a87485d335648262bfc475dbbe84732c7a146710d204518904744bce07c4464ac9d43007ac4426ce24241bedf3841a5e61041579f7d4127055141063c8740c7e7073ff68f7c3f3c68383f2081f13ef803273e8e344a3dcde5873d4653de3cecc7523b7a38d33b26574a3ad1ad2e3ab90383378e462f376d5ad8375cae6736749073365182c5362d840b35758c3a353ad8eb34f24128343d60ba340a2dc331e4c1ee31cd2cc231caa44b2de250752dbc729b2d35ae4d2b6edaf12b61d08529d9da5e299e18fb298a64c9
  | 8, 2 => 0x7df89e587d7af2fe7cd1c3137bf5a68f7ba151157b9511f57b71e4607a915ed17a73dcc578bbf1df78684b4e769239d87656ba3b758352767546e97a74c2d76b74b9889f74b531aa74a6dd50748f851c74755ecb7432ac4a73f5bfea712eded3712464306ffb47d66ffad12e6fdeeb236ee24f846ecbe70b6db13d6a6c7230226be59fe46ba28d8669dfb6346992b6f76905f1de68e0a2f368cac957687be4eb6673a3f364fe0ced62c0d36d61ea5a3f619d587e60e283725ffebdc45e9e16115e1b5cf35dfdfb1f5d9313835cd9d496586cdc5d5843cc1457071c3856cab36256bc14ea55eec6f455ce8c7e55ca6f1f53af9a6d53a138d5536d36bc53064a72
  | 8, 3 => 0xb54ee1f2b5416367b3a73663b2f317fab270e6dfb1c03c6db1b9b89cb1835a13aec60e88ad2b887faa8f5ebaaa179779a9167427a8c21fe0a87d0737a7451c10a3bc95ada390573ea31aba40a2856c099ea809f79e7fde839e2ebeaa9d88b8ae9d74f3089d31aa1e9c2db8489c2c93259b27299199563c299953801d973ed5bb96d0746a95cf9faa95a5e402948ea47793ed392e92e93b1e92271bc39222e770904481bd8fd5b8278ed83cbc8e6174548dbb17a38d7050208cf5db518ca08ee28c564a1f8bfe1f158a80765f8a31c075878bfb7786ca8c4985d2e5c48552cf17847d64f584515c6283f51b858335bccb81cb3c718065fa4a805cdfa17f4e6f71
  | 8, 4 => 0xdfdc66f4df995cf2def13f23dec9a6b6de2301cddde4342cdd4e61d9da67937ed9ce1a0cd8a178c2d85ec19bd4950c5cd3c19d67d3803890d2ef3c3dd2e7ae7fd2cc32a8d220727dd1bae1c4d170931fd12c9509d0a58c92cf539ec1cee4c0d7ce88a557cdfdc547cd087d4bcbf8a2e1cb56f0a8cb166e46cad798a1cacc134fcaada87dca75c846ca247a61c93813c2c7b2b977c74fc98cc749d4ecc6961c3bc665ab70c5d12534c2f82f95c28895cfc2838668c25b793ec23db30dc2054b3fc1809138c1162fb5c0b1d38bbf932072bf203be4beaa9bedbca76cc7bc493651bbec2fc5ba84f501ba15e17db8d96746b8c5c946b87c35b6b873dd03b6c6f64c
  | 8, 5 => 0xff4ee851fbb07c3ffaea3f8cfad91c3efa8ae9a3fa6618c0f9e8ea12f9cf5244f98822def8213c27f7e6f7f4f7022c30f52384d6f4ea3e47f4d53b27f412b20ef4062968f3b5d1abf3481209f1585dc2f11ca230f110d2ecf0cb414af0ca0198f09436cef08bbb4af023cf4bee43f5cfee40ed3bed407379ec49cb77eb937f53eb6ceaeaeabf0ec8ea6b2033ea52f08fe9d0a27fe9b0e5b2e9ac4e8ae6c9add1e6b6c017e682d354e548998ee3e7eb29e04b7191
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x6a080350402982050c1016a080350401a82014c1006a08053040a18202d410086080b5040298204d41006a08043040698204d4100a6081350402982050c1016a08035040298204d41006a080530402982054c102
  | 6, 1 => 0x1a82010c101a6081530409a82014c1026a080430405a8200d4100a608153040a98204d4100
  | 7, 0 => 0x200002000020000040000400003000010000000000800000000000000080000600000a608100000c00008000020000000000c00008d41000000100000400008000010000080000c0000600000
  | 7, 1 => 0x180000000006000020000100000c000040000400000800010000080000000000000010000030c10100000000000000080000400001000008000000000200000800008000030c1010000000000c0000400002
  | 7, 2 => 0x100000000006000028608080001000006000020000180000800006000000000100000000004000030000100000000002000010000135040000002000020000000000c000054c102000010000040000600000
  | 7, 3 => 0x180000800008000030000180001000006d41000000200000c00006000000000080000400008000000000180000000002000000000235040000008000040000100000c0000600004000010000040000000000
  | 7, 4 => 0x400004000010000080000400002000010000000000c00000000020000143040400006000030000180000000000000020000080000400004d410000000d304080000000004000000000000000600000
  | 7, 5 => 0x6a08000000800006000030000100000800002000030000180000000004d41000000080000400004000010000200000c0000000004000000000080000600002000020000040000600001000018000000000200000
  | 7, 6 => 0x8608080000800004000030000180001000008000030000000000c00008000010000180000800004000000000100000400002000030000000001000004000020000180000c00006000006a0800000000000200002
  | 7, 7 => 0x11a8200000046a08000000c00002000040000080000800000000030000253040800006000030000200000400006000016a0800000000000400000000010000000000000001000010000040000200004
  | 7, 8 => 0x6a080530408000060000100001000008000094c1020000000000800006000010000100000c00004000040000080000c000070c10100000000001a82010c1010000180000000006000020000100000c0000800002
  | 7, 9 => 0x53040800006000020000100000400004000030000100000000002000030000000001000000000020000080000800006000020000100000400000000030000080000400008000030000000000e9820400000
  | 7, 10 => 0x2000011a82000000100001000000000000000200000800004000014c10200000800000000060000300002000011a82014c100000015304080000000000a60810000080000000002000000000080000000000
  | 7, 11 => 0x1800008000040000300001000004000020000100002000000000000000200002000000000040000200001000012982040000200001000001a8200000006a08000000000000000040000000000c0000200001
  | 7, 12 => 0x1d30408000080000200000000000000000000000000000010000050c101000000000000000000004000018000000000000001000008000080000600004a60810000000000200003000010000100000600003
  | 7, 13 => 0x180000000004000026a08000000800006000030000000000c0000400003a608100000800004000020000080000000002000020000100000a1820200002000018000040000400002000010000100000600002
  | 7, 14 => 0x1000006000020000080000400006000030000180000400002000010000000000c00000000020000080000400006000020000180000000004000000000080000c00002000040000000000c0000600001
  | 7, 15 => 0xc00004000010000100000c00000000020000000000400004000030000000000000004000040000200000000006000000000000000e18202000000000180000000008000030000000000a9820400001
  | 8, 0 => 0x80001000002000020000200000c00008000040000200000c00008000010000080000000000000000000200001000008000030000000000c0000800003000010000100000800000000008000000000600003
  | 8, 1 => 0x80000c00000000030000180000800008000010000000000000004000000000000000800004000030000100000000000000010000080000c0000400004000018000040000000003000010000000000200003
  | 8, 2 => 0x200000c00004000030000200001000002000010000180000800008000030000180000c00004000000000180000c00000000040000100000400006000020000100000c00006000010000100000c0000200003
  | 8, 3 => 0x400002000030000180000800002000040000180001000004000030000200000000004000020000000001000008000030000180000800004000010000080000000002000040000180000c0000000001
  | 8, 4 => 0x80000400008000020000000000800002000030000180000c00006000040000000000c00000000030000200000800006000000000180000400008000010000100000c0000000004000008000040000200003
  | 8, 5 => 0x180001000004000000000080000c00002000020000080000000002000040000100000c0000400004000018000100000600003000010000080000800001000008000000000600003000008000000000400001
  | 8, 6 => 0x180000c00008000030000200000c00004000030000100000000008000030000200000000002000000000180000400002000020000200000c00002000030000180000c0000800002000010000080000000000
  | 8, 7 => 0x80000400000000030000000000c00004000000000180000c0000200004000008000000000400000000008000100000600002000020000080000000004000000000000000800003000010000080000400002
  | 8, 8 => 0x100000800002000020000200000000002000030000000000800002000040000180000400008000020000180000800002000040000180000c0000000000000008000040000000004000018000100000000000
  | 8, 9 => 0x800006000010000000000400008000000000180000c00008000020000000001000004000010000200000000004000010000200000400006000000000000000000008000040000080000c0000600002
  | 8, 10 => 0x80000c00000000030000180001000000000040000180000400004000010000180000c00004000010000200000000008000000000100000c0000600000000008000080000000000000020000080000400003
  | 8, 11 => 0x4000020000040000800004000018000000000800004000000000000000400000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 1 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 4 => checkCutEntry dom_125 roots_125 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 21 (i % 32))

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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 25 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 25 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_288 : ∀ i, 288 ≤ i → i < 303 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 288 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 303 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 (range_split z6_112 z6_128)))) (range_split (range_split (range_split z6_144 z6_160) (range_split z6_176 (range_split z6_192 z6_208))) (range_split (range_split z6_224 z6_240) (range_split z6_256 (range_split z6_272 z6_288)))))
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
private theorem z7_1360 : ∀ i, 1360 ≤ i → i < 1372 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 1360 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1372 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 (range_split z7_256 z7_272)) (range_split z7_288 (range_split z7_304 z7_320))))) (range_split (range_split (range_split (range_split z7_336 z7_352) (range_split z7_368 (range_split z7_384 z7_400))) (range_split (range_split z7_416 (range_split z7_432 z7_448)) (range_split z7_464 (range_split z7_480 z7_496)))) (range_split (range_split (range_split z7_512 z7_528) (range_split z7_544 (range_split z7_560 z7_576))) (range_split (range_split z7_592 (range_split z7_608 z7_624)) (range_split z7_640 (range_split z7_656 z7_672)))))) (range_split (range_split (range_split (range_split (range_split z7_688 z7_704) (range_split z7_720 (range_split z7_736 z7_752))) (range_split (range_split z7_768 z7_784) (range_split z7_800 (range_split z7_816 z7_832)))) (range_split (range_split (range_split z7_848 z7_864) (range_split z7_880 (range_split z7_896 z7_912))) (range_split (range_split z7_928 (range_split z7_944 z7_960)) (range_split z7_976 (range_split z7_992 z7_1008))))) (range_split (range_split (range_split (range_split z7_1024 z7_1040) (range_split z7_1056 (range_split z7_1072 z7_1088))) (range_split (range_split z7_1104 (range_split z7_1120 z7_1136)) (range_split z7_1152 (range_split z7_1168 z7_1184)))) (range_split (range_split (range_split z7_1200 z7_1216) (range_split z7_1232 (range_split z7_1248 z7_1264))) (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360)))))))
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
private theorem z8_960 : ∀ i, 960 ≤ i → i < 964 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 4 960 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 964 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split (range_split z8_112 z8_128) (range_split z8_144 z8_160)) (range_split (range_split z8_176 z8_192) (range_split z8_208 z8_224)))) (range_split (range_split (range_split z8_240 (range_split z8_256 z8_272)) (range_split (range_split z8_288 z8_304) (range_split z8_320 z8_336))) (range_split (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400)) (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464))))) (range_split (range_split (range_split (range_split z8_480 (range_split z8_496 z8_512)) (range_split (range_split z8_528 z8_544) (range_split z8_560 z8_576))) (range_split (range_split (range_split z8_592 z8_608) (range_split z8_624 z8_640)) (range_split (range_split z8_656 z8_672) (range_split z8_688 z8_704)))) (range_split (range_split (range_split (range_split z8_720 z8_736) (range_split z8_752 z8_768)) (range_split (range_split z8_784 z8_800) (range_split z8_816 z8_832))) (range_split (range_split (range_split z8_848 z8_864) (range_split z8_880 z8_896)) (range_split (range_split z8_912 z8_928) (range_split z8_944 z8_960))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 60 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 12 48 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 60 → Z 9 i = true := (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48))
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

def target (x : Fin 7 → Bool) : Bool := (4439484090461623507934433728945158007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [13, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95556__k11_aux

theorem PEqualNP.Outside.V_meta_95556__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439484090461623507934433728945158007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (4439484090461623507934433728945158007 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95556__k11_aux.upper, PEqualNP.Outside.V_meta_95556__k11_aux.lower⟩
