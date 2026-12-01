import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105439__k11_aux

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
def goal_122 : Nat := 0xffffffffcc00cc00cc00000000000000ffffffffcc00cc00cc00000000000000
def roots_122 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xfcf00000a0000000fcf00000a0000000fcf00000a0000000fcf00000a0000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffffffee00cc00cc00000000000000ffffffffee00cc00cc00000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffcc00cc00fcf0000000000000ffffffffcc00cc00fcf0000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffee00cc00fcf00000a0000000ffffffffee00cc00fcf00000a0000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_122
def pairsG : List (Nat × Nat) := [(10, 74), (26, 58), (26, 90), (32, 96), (34, 98), (40, 104), (42, 58), (42, 106), (48, 112), (50, 58), (50, 114), (56, 58), (56, 120), (64, 96), (66, 74), (66, 98), (72, 74), (72, 104), (80, 112), (82, 90), (82, 114), (88, 90), (88, 120)]
def r1sG : List Nat := [10, 26, 26, 32, 34, 40, 42, 42, 48, 50, 50, 56, 56, 64, 66, 66, 72, 72, 80, 82, 82, 88, 88]
def r2sG : List Nat := [74, 58, 90, 96, 98, 104, 58, 106, 112, 58, 114, 58, 120, 96, 74, 98, 74, 104, 112, 90, 114, 90, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [90375141870176, 90272465313866]
def xsM : List Nat := roots_122.map (· &&& dom_122)
def goalM : Nat := goal_122 &&& dom_122
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x4d7b0e5f
  | 5, 0 => 0x53eefe43
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28002800280028002800280028002804040404040404040404040404040404a0a0a0a000000000a0a0a0a0000000141400001414000014140000141400020002000200020002000200020002005050505050505050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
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
  | 0, 0 => 0x318c7398c6d7003ff1f07c1800063ffe000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x35ad73b9ced7ad7ff5f07d194a563fff5bd
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_122 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_122 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_122 == dom_122) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_122 goalM u ys) : RunD dom_122 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_122 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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

namespace S_63
def pairsG : List (Nat × Nat) := [(13, 29), (15, 31), (20, 52), (21, 29), (21, 53), (22, 54), (23, 31), (23, 55), (25, 29), (26, 58), (27, 31), (27, 59), (28, 29), (28, 60), (30, 31), (30, 62), (36, 52), (37, 53), (38, 54), (39, 55), (42, 58), (43, 59), (44, 60), (45, 61), (46, 62), (47, 63), (48, 52), (49, 53), (50, 54), (50, 58), (51, 55), (51, 59), (56, 58), (56, 60), (57, 59), (57, 61)]
def r1sG : List Nat := [13, 15, 20, 21, 21, 22, 23, 23, 25, 26, 27, 27, 28, 28, 30, 30, 36, 37, 38, 39, 42, 43, 44, 45, 46, 47, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57]
def r2sG : List Nat := [29, 31, 52, 29, 53, 54, 31, 55, 29, 58, 31, 59, 29, 60, 31, 62, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 52, 53, 54, 58, 55, 59, 58, 60, 59, 61]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [56174334057780, 56191444923450, 29786457650205]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 6, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00f0f0f0f0f0f0f0f0ccccccccccccccccaaaaaaaaaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 6, 0, 0 => 0x2c6886
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xfffff0000ffc00fffcf03f0ff03003cff0ff0f33ccee2ccaaa0ddb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffaab4ffffffffffa3f0ff4ba5fcff5ff5f33ccee2ccaaa5ddb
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_123
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (32, 96), (33, 97), (34, 98), (35, 99), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (48, 112), (49, 113), (50, 58), (50, 114), (51, 59), (51, 115), (56, 58), (56, 120), (57, 59), (57, 121), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (72, 74), (72, 104), (73, 75), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (88, 89), (88, 90), (88, 120)]
def r1sG : List Nat := [10, 11, 25, 26, 26, 27, 27, 32, 33, 34, 35, 40, 41, 42, 42, 43, 43, 48, 49, 50, 50, 51, 51, 56, 56, 57, 57, 64, 65, 66, 66, 67, 67, 72, 72, 73, 73, 73, 80, 81, 81, 82, 82, 83, 83, 88, 88, 88]
def r2sG : List Nat := [74, 75, 89, 58, 90, 59, 91, 96, 97, 98, 99, 104, 105, 58, 106, 59, 107, 112, 113, 58, 114, 59, 115, 58, 120, 59, 121, 96, 97, 74, 98, 75, 99, 74, 104, 75, 89, 105, 112, 89, 113, 90, 114, 91, 115, 89, 90, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [80509618768480, 62858076965434, 90276777058378, 80381038190681, 80381275093578, 56192454516794, 90340798974816, 62789356511290, 73852822188362, 47396194705466, 80381038185049, 91505137705049, 72748613974624, 90272482156874]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 4 => 5
  | 5 => 79
  | 6 => 168
  | 7 => 44
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x94722609941865c189d999207de93b360f72459f
  | 5, 0 => 0xe2b47150e24f52deda6df61fd247e3feca9a5e8fc8f86d1bbc400e67bc2ac1c1bb366a0cb9dd3565b3a1dfe7b108a8f9b0fd4d51aeb1b934a5acf94ba4ccf194a392786ba32a6cd1a256026c9f0d1e519c462ae4950f52ee9397584c925364438d9564c08c3faa16857212a17a81747977ddf837714a187c6bb70262695be49968cc0947624e01e6611e75795bfcfd4e5697198e552e178f51180888482457bc44a0981c427e8eb140dd079b3f6a54c238d0d48837851c1f34c292d4317913182fad05372f6a5b2b2e4427142d4fcf5f2adf5c0029beccfa28ca75452500cd77246a4eae2316b2a41e91588a124bf5b00ff0ec630e5f90370e5eccfe05e37052
  | 5, 1 => 0xfad7d5c4fa9085dcf99c2e27f8af1077f859bdfef70013f5f3193b8dee5bf29bec9ad9cceba003f0e9f1bfd0e8e01ed2e8157fb2e6b721f8e5ad19c7
  | 6, 0 => 0x5cb6eefa5c5772a55b96ae205a8f51925a504900579063e2569c0c2d55b280305548aee354c47c1954af1e8553081d8652ff57d2517146764f22d4904d73d5954b4ae380488ef4d54819b5bd43c44d2d435caf9d42d9417541e4e9c040a0c0f23fbcc3833db772c03cf7e42b3a6bb2233992de3f38bbc30437abcd053341d9a732ea681a2de06ae12d4fcf5f2c3c2ef52adad744291c484a28ca7545289f2e832807da852712f18a22ac8011202033551ff75add1f5beff41ea163201be574751ab4746418a6fbb815e7169a145d3e5b1368e6a610c68f3a0e0656430c076f2d0868e51506f8bd6406af3784012ff42d0103a953006bb0cc0006692b00036e50
  | 6, 1 => 0xbcde4446bc9bb3cbbb9cb4cfbb366a0cbad819c4ba73cf4cb8f93e9fb82792ccb71ac66cb350dd2cb2cd59dbb2a159f2b1f9aa30b12d60a5b0142933ae29c769ac2eb2d4ab6dd8bea8d83e35a8515acca82368bca500a0ada22e638ca06594479edcd3239e5d4a479e511044998fa1109662dc6194c5e564936c464f931a93be92fbb26a927b31d392263c098e2dc6118c6510fe89a922538922bc2b884d855287ed1f4e849e699d84589637821714f27f14f5127ea131737d3b66707d0f120e7ac742837493b562739f5dad7373bd037335fce171a78fe47063da316dc929406adc34a5696640f26568570f62b20a1861c9809d6191650a5ebc9a965d4e3641
  | 6, 2 => 0xff3c51d0fefb92acfe6b19b2fc45a9d0fbaf2b07fb3c217ef9f77045f6b6c764f3ef82caf36f0619f3193b8df040754aedf9ddc2e9f1b767e9e206b9e735c8bcdffa5d8cdfe43b56df4f4114dead62f0dd4895a6dd284cabdbc9888dd80c29a9d717d1f4d4cce91ccf9e9a57ce0e5e46cd9a3aa5cd1a0691ccdeb539cb526f9bca5e17e6c7c87d5dc5a0cef4c2e4e049c2e0e9d6c024fb2bc015c6afbe4972d8
  | 7, 0 => 0xe388f41bdf0605d7daef8eb2da6193ead717d1f4cd1a0691ca5e17e6c8bc1351c8901368b313b80cb25c8577a097e2039c90aff192263c0990717f2f7dacd9be7d4e94aa739f5dad61c9809d60d528e860128e285f6186d85ae762a9595bf14b569c0c2d4e9cd50441e4e9c0418bafcc3f074be33a0d165439f6e67134901c96344d270631d42deb2a4cf9df23b408a9202033551a1e1dce17019fdc11d9147d0d8d18330d6fd83d05e26ce301e41728
  | 8, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xe000c000e000c000e000c000e000c00c0c00000c0c00000c0c00000c0c0000e0000000e0000000e0000000e000000f0f00000a0000000f0f00000a000000f0f0f0f000000000f0f0f0f00000000e0c00000e0c00000e0c00000e0c0000c000c000c000c000c000c000c000c00f0f0f0f0f0f0f0f0000000000000000
  | 0, 1 => 0xf0f00000a0a00000f0f00000a0a0000c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c00f000f000f000f000f000f000f000fc0c0c000c0c0c000c0c0c000c0c0c00a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f0a0a0a0a0f0f0f0f0a0a0a0af0000000f0000000f0000000f000000f0000000a0000000f0000000a000000
  | 0, 2 => 0xf0f0f0f0f000f000000000000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0ef0f00000f0f00000f0f00000f0f0000e000e000e000e000e000e000e000e0000000000f0f0f0f000000000f0f0f0ff000f000f000f000f000f000f000f001010f0f01010f0f01010f0f01010f0f5050505050505050505050505050505
  | 0, 3 => 0xf000f000f000f000f0000000f000000a0a00000a0a00000a0a00000a0a0000f0c00000f0c00000f0c00000f0c00000000000000000000f0f0f0f0f0f0f0fe0e00000e0e00000e0e00000e0e0000c0c0c0c0c000c000c0c0c0c0c000c00e0c0e0c0e0c0e0c0e0c0e0c0e0c0e0c30f030f030f030f030f030f030f030f
  | 0, 4 => 0xf0f0f000f0f0f000f0f0f000f0f0ff0f00000f0000000f0f00000f000000f000f00000000000f000f0000000000e0e00000a0a00000e0e00000a0a0000f000c000f000c000f0000000f000000a0a00000a0a00000f0f00000f0f000010f010f010f010f010f010f010f010f0000f0f05050f0f00000f0f05050f0f
  | 0, 5 => 0xf0f00000f0f00000f0f00000f0ff0f0f0f0a000a000f0f0f0f0a000a00c0c0c0c0c0c0c0c0c0c00000c0c0000f000f000a000a000f000f000a000a003030303030303030303030303030303a000a000a000a000a000a000a000a00a0a0a0a0a0a0a0a0000000000000000f000f000e000e000f000f000e000e00
  | 0, 6 => 0xe0e0c0c0e0e0c0c0e0e0c0c0e0e0c0ca0000000a0000000a0000000a000000f0f00000a0a00000f0f000000000000e0a0e0a0e0a0e0a0e0a0e0a0e0a0e0aa0a0a0a0a000a000a0a0a0a0a000a00e000e000e000e000c000c000c000c00f0f0f0f0a0a00000f0f0f0f0a0a0000f0f0000000000000f0f000000000000
  | 0, 7 => 0xf0f0f0f0e0e0e0e0000000000000000f000f000f000f000f000f0000000000f0f0f0f000000000000000000000000f0f0f0f000000000f000f0000000000f000f000f000f000000000000000000f000c000f000c000f000c000f000c00a080a080a080a080a080a080a080a08e0e00000e0e00000c0c00000c0c0000
  | 0, 8 => 0xa0a0a0a0a0a0a0a0f0f0f0f0f0f0f0fa0f0a0f0a0f0a0f0a0f0a0f0a0f0a0ff0f0f0f0c0c0c0c0c0c0c0c0c0c0c0c5050505050505050000000000000000f0f0f0f000000000f0f000000000000e0a00000e0a00000e0a00000e0a0000f0f00000e0e00000f0f00000e0e0000f0a00000a0a00000f0a00000a0a0000
  | 0, 9 => 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0ff0f0f0f0c0c0c0c0f0f0f0f0c0c0c0cc0c0c0c000000000c0c0c0c000000002020202020202020202020202020202c0c0c0c0c0c0c0c0c000c000c000c00f0f00000f0f00000f0f000000000000f0f0f0f0f0f00000f0f0f0f0f0f0000e0e0e0e0a0a0a0a0e0e0e0e0a0a0a0a
  | 0, 10 => 0xf0f0a0a0a0a0a0a0f0f0a0a0a0a0a0af0a00000f0a00000f0a00000f0a0000f0f0f0f0f000f000f0f0f0f0f000f00f0f00000f0f00000f0000000f000000f0f0f0f0f0f0f0f0c0c0c0c0c0c0c0cc0c0c0c0c0c0c0c0000000000000000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c5000500050005000500050005000500
  | 0, 11 => 0xf0f0f0f0f000f000f000f000f000f00e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a0000f0000000f0000000f0000000f00f000f000f000f000c000c000c000c00f0f000f0f0f000f0f0f000f0f0f000ff0c0f0c0f0c0f0c0f0c0f0c0f0c0f0cf0f0f0f0a0a0a0a0f0f0f0f000000005050000050500000505000005050000
  | 0, 12 => 0xe0e0a0a0e0e0a0a0e0e0a0a0e0e0a0af0f00000f0f00000c0c00000c0c0000c0f0c0f0c0f0c0f0c0f0c0f0c0f0c0fe0e0e0e0e0e0e0e0000000000000000f0f0f000f0f0f000f0f0f000f0f0f00c080c080c080c080c080c080c080c08f0f0f0f000000000c0c0c0c00000000f0f0f0f0f0f0f0f0f000f000f000f00
  | 0, 13 => 0xf0a0f0a0a0a0a0a0f0a0f0a0a0a0a0af0f0f0f0a0a0a0a0a0a0a0a0a0a0a0af0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0000000050505050000000005050505f0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f0f00000f0f0000c0c0c0c0c0c0c0c0c0c0c0c00000000f0f0f0f0f0f00000f0f00000f0f0000
  | 0, 14 => 0xf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a1010101010101010101010101010101f0f0f0f0a0a0a0a00000000000000003000300030003000300030003000300f0f0c0c0f0f0c0c0f0f00000f0f000000000000a0a0a0a000000000a0a0a0af0f0f0f0e0e0e0e0f0f0f0f0e0e0e0ef0f00000f0f00000000000000000000
  | 0, 15 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0af0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6200804061c3004061408040610080406080804
  | 5, 0, 0 => 0x624d0b00a0ca990201418f240402831e487005062459800a0ca9402014195283802832a0459750624b0100a3c90e26014a941c4c028324388805062409000a0c78e1a014189182c028a06240805
  | 5, 0, 1 => 0x65540e00a0c08b4e0141920a3802834c0458052a9470b2ea0c2121c01419b2838028324907005062409e00a0d18e16014e03444872832a390805064872000a0cf8e3c01419d022c029c0648d8e5
  | 5, 0, 2 => 0x380c7921ca0ca8e640158b02438029c0654a0e5066c70d00a0ca0e5e0157032a04028312507005062470b2ea0c92d3c01419558040283246d58052a0551300a0c48100a541921038029c062408b5
  | 5, 0, 3 => 0x2af870b7aa55e0e16ed41ba0c2c02832a05c805068890e00a0c90e700141926e180283246c08050648d8e00a0caaa300141950e3802831205b005246c71300a0da921c014189680402832a059805
  | 5, 0, 4 => 0x10c90e3c0141928404028325087005070490e00a7019502a941940a38028312045805060552f00a0c7925601418902a8028380487005120459300a0ca9456014192043802832a4873f5
  | 6, 0, 0 => 0x6549481c01819524a958062a485ab2601819524d0080606549341c018ac324385806140c7921c01819d24385806380ca922c39a3832a48700606549191c01819516ac680606549141c0181951d18680606549451601819524380446
  | 6, 0, 1 => 0x140ca92560181891c045806000c7921c01671525345806065492b98018195252c5806000ca941c014e032a4871e60654b141c0181ca24385806065491b1c018195242d580692c090e16018195243a3006064871e5e0181921238f006
  | 6, 0, 2 => 0x64872f00a581921238029606549531749819525447006380c90e16bd8195022c6806065470b1a018e03242470b6065408b00ed8195243a80060654910560181951ca86806064870b4e018195243a78062a3858d260181a624385806
  | 6, 0, 3 => 0x65492c1c01ac832a487006065490eb001819512045806065490154018a92022c98062a4870b260181d72a487006380ca921ca581d624385806140ca8e1a01aa832a045806064aa0e16018195245958062a4872a260181953e385806
  | 6, 0, 4 => 0x65490ebc0185032a480806140ca921c018a921c4098060654b0e1a01819524795806064870bba0181951d7058065c0ca921c01851524389806076c70b1a018195b4045806065490116018a927838580606547101a0198832a487006
  | 6, 0, 5 => 0x65496216018a921d84580606549161c018195c0385bb606485ab5e018192122d58060648d8e160181921239b0062a48b0e2601aa954a385806076c90e160180032a0550050656f8e16018195240480068e701952439819524305806
  | 6, 0, 6 => 0x648766160181891c2c6806065728b1a0181891c2c03b62a4871e260181921d3d7806065492d1601819524380646078c48e1601819524685806065492b00a58195242cc006380ca9216ad81951e487006065471e1a01819524580806
  | 6, 0, 7 => 0x65470154018195243b7006aa0c48e16018003246c700507b4906160181922c6c7006065490ed8018e032a3858d6d65490e16f581952404f00607a890e3c0181b02438f0060654969160181e82438580606549671c01818e16357806
  | 6, 0, 8 => 0x380ca921c2d8a921c4c0296380ca921ca98192022d780606487063c0181921c2d7806385490e164d819212045806064848e1601819525945806064872a5e0181921239500624385af260189091c2c9806065470d00a58195de487006
  | 6, 0, 9 => 0x380ca921c418195242fa006000c481160141f3243858062a48713e40181921c41780638281952439819212388006065490100a5850324397806e20ca921c0181957c38580607a890e17c185032424700606549371c018e032a4808b6
  | 6, 0, 10 => 0x65490eec018195243807560648b0e5e0181952438597606484961c01818f243858060655d0e1601819528385806
  | 7, 0, 0 => 0x6549531c2c03832a4870b01c1c195b44870b00e0ca921c2d7807380ca921c2c03832a4848e1601ea832a4870b00f3819524385807000ca9216ac03032a4870b1a01c195243858076e0ca921c2c9807078ca921c2c03832b8090e1601c195ee4870b00e0ca921c2c0527
  | 7, 0, 1 => 0x65490e022c038006549161c0181f82a4870b00e0019524388006065490e1601eb80140ca921c0180032a4808b00c001952438580606549161c2c03832a4874d1601c19524385ab00e0019524395006005490e164c03032a4928e1601c0032a3858d00c2819524385807
  | 7, 0, 2 => 0x65490e0c2c0380065490e00a5a4832a4870b00e0f69524385807007019524385b00064870b5e018003242470b00c0f5152438580706558121c2c03eb065490e1601c0032a4871e00c0ca921de45807
  | 8, 0, 0 => 0x19524385806
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x601e07f1e000078007800000600007c000007fe0064000007ffff801e000678007c00000001e07bfffff8000000
  | 0, 1 => 0x198007fe00641e01e079e67b1fc1f87e07801e000079e07b19b99665956619b997ffffe6e0000780007c000007800064
  | 0, 2 => 0xe03e000000001fb9f67df77fffc007fe007c00380601f07ffffff800007fe03e0781f87fe07ff983ff83e646699a6a99
  | 0, 3 => 0xe03e0780007c198006640064fe0007f8007c000007ffffff1f80067c007c00000079e67b1e39e679f67ffffffffe1f84
  | 0, 4 => 0x1ffff87fff83e00007fe007c00000781f8001980067c0064e0000780007c198007fe007cffc7f9fe0f80e67ff801ff9b
  | 0, 5 => 0x3ff801ff83003807ffffe61e01e078007800380781f866e1fe1f86198400380601906619b99000000000380781f87f
  | 0, 6 => 0x1f81e67de67f000006000064198007fe000019b99665f57f00380665956600380001e07b198007ffffe4000007fe0000
  | 0, 7 => 0x1fb9f0000000e03e0781f80000000000000000000781f800e03e00000000e0000781e07f1839866194661f8000780078
  | 0, 8 => 0x19b997ffffff1ff9fe7f97e61e01e079e67be64668000000000007fe000019800664007c1f8007fe007c198007e40064
  | 0, 9 => 0x19bffe65ffe71e01e7fffffb00000079e60001b8160411041e01e001e07bffc007fe0000ffc007fffffc19b9967df766
  | 0, 10 => 0x19b997ff9566f98007e4007ce03e07ffffffffc00780007cfffff879e67b1e01e00000001fb9f079e67be00601806819
  | 0, 11 => 0xe03e0781f87f1fb9f6659566003e0001f803e03e0001e07bffc1fffe07fcfe3fe7f9fe7f19b997ffff80e640019a0018
  | 0, 12 => 0x1fb9967d957effc0007800781fc1f87fe7fb1fb9f0000000fffe07fff87f18018061e47b00000079e600ffffff81f87f
  | 0, 13 => 0x19b997e5fd6619b996659566ffc1e7ffe67fe64668000019ffffffffff80fffffffe007c1e01e079e600ffc007fe007c
  | 0, 14 => 0xf9bf97e5fd7fe0460982088019b990000000e03e07801804ffc1e7fe007c19b9900000661fb9f7ffffffffc000000000
  | 0, 15 => 0xfffffe659566fff997ff957e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6a9aa6a9e07f5e0002f8a0786a9006a8a07cbdd007fea06c95655fffffa87e9006f8a07c4a0aa2a9e07bfffffd575fd7
  | 0, 1 => 0xbdd007fea06c5e0be2f9e67b1541585607805e0aa2f9e07b39b996659566bdfddfffffeeea9007a8a07ca89007a8a06c
  | 0, 2 => 0xfffffd575fd77fbbf6fdf77fffd007fea07c6abaa6a9f07f6a9aa0000057eabea7a9f87f806ff9035f83c646699a6a99
  | 0, 3 => 0xeabea7a9f87f399006648064fe9007f8a07c000002a8a0287f9006fca07c5e0be2f9e67b7ebbe6f9f67fb5f55d561f84
  | 0, 4 => 0x156ff8575f83ffd007fea07c802407a9f8283d9006fca06cea9aa7a9e07f399006eca06c954559560f80422ff8015f93
  | 0, 5 => 0x2ff8015f83bdfddfffffee5e0be2f9e67ba8bc87a9f86ea1f41d06198428b88621906639b994451546eabea7a9f87f
  | 0, 6 => 0x7f9be6fde67f289006208064bdd007fea06c7bbbb6edf57f39b9966595666abaa6a9f07fbdf55fffffec954007fea028
  | 0, 7 => 0xfffffd575fd7eabea7a9f87f95655d575f8095655fffffa8eabea5015857ea9aa7a9e07f38b9866194667f9006fca07c
  | 0, 8 => 0x39b996edb56e3df9de7797e6df6ffffffffbc64669124a9195655fffffa87b9006eca07cffd007fea07cb99007eca06c
  | 0, 9 => 0x39bffe65dfe7df6ffffffffb140142f9e62821b0140411045e0be2f9e67bffd007fea07cfff55ffffffc3db9d6fdf76e
  | 0, 10 => 0xbdf997ffb56efb9007eca07cffffffffffffffd007fea07cffffffffffff5e0be05146537fbbf6fdf77fc20621886819
  | 0, 11 => 0xffffffffffff7fbbf675d777002ea0015803eabea7a9f87fffd15ffea7fcfebfe7f9fe7fbdfddfffffeec640019a2018
  | 0, 12 => 0x7fb996fdb57effd007fea07c5f4bfaffe7fb7fbbf4555757fffea7fff87f5a0ba2e9e47b95655fffffa8ffffffffffff
  | 0, 13 => 0xb9bd97edfd6ebdfddf77dfe6ffdbe7ffe67f420220000011ffffffffffffffffffffffff5e0be2f9e67bfff55ffffffc
  | 0, 14 => 0xfbbfb7edfd7f804409020880bdfddd575fc6a0b405001804ffdbe7ffe67f289880000046ffffffffffffffd005560054
  | 0, 15 => 0xffffff77dff7fff997ffb57e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 122 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 122 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 122 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 122 then wireAt i else 0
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
  | 5 => 6
  | 6 => 30
  | 7 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xf522285cb34946bf821714f25a82bd51477fb9fb1afb8416
  | 6, 0 => 0xfd0a4722f832fa7deff76e00ee0e3d00df0605d7d4ccd2b4d1a44cfacc6704b5cb1180a7c19369e0ba12d2b8b37edee2b25c8577a98cc05784574ada83d3314b7dacd9be7c11cded7a82c5b96b8fccd760d528e8595bf14b5003671131c799aa2a91b45b2630013825f99cd31ec4965406d6224f06381e05
  | 7, 0 => 0xce6c705eacf257f68dcd670d8048d7964b992bdd2748436a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x40100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x3fffff7f
  | 7, 0 => 0x3f
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 1 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 5 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 0 = true)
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 79 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 79 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_160 : ∀ i, 160 ≤ i → i < 168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 8 160 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 168 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 32 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_32 : ∀ i, 32 ≤ i → i < 44 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 32 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 44 → Z 7 i = true := (range_split z7_0 (range_split z7_16 z7_32))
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 9 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 9 := S_123.noCircuit

theorem low_126 : Lower dom_126 roots_126 goal_126 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x50505050505050505050505050505050, 48, 52)] (by decide +kernel) (by decide +kernel) low_122

namespace S_127
def pairsG : List (Nat × Nat) := [(10, 74), (11, 75), (13, 29), (14, 78), (15, 31), (15, 79), (20, 52), (21, 29), (21, 53), (22, 54), (23, 31), (23, 55), (25, 29), (25, 89), (26, 58), (26, 90), (27, 31), (27, 59), (27, 91), (28, 29), (28, 60), (30, 31), (30, 62), (30, 94), (32, 96), (33, 97), (34, 98), (35, 99), (36, 52), (36, 100), (37, 53), (37, 101), (38, 54), (38, 102), (39, 55), (39, 103), (40, 104), (41, 105), (42, 58), (42, 106), (43, 59), (43, 107), (44, 60), (44, 108), (45, 61), (45, 109), (46, 62), (46, 110), (47, 63), (47, 111), (48, 52), (48, 112), (49, 53), (49, 113), (50, 54), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (56, 58), (56, 60), (56, 120), (57, 59), (57, 61), (57, 121), (64, 96), (65, 97), (66, 74), (66, 98), (67, 75), (67, 99), (68, 100), (69, 101), (70, 78), (70, 102), (71, 79), (71, 103), (72, 74), (72, 104), (73, 75), (73, 89), (73, 105), (76, 78), (76, 108), (77, 79), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (82, 90), (82, 114), (83, 91), (83, 115), (84, 116), (85, 93), (85, 117), (86, 94), (86, 118), (87, 95), (87, 119), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124)]
def r1sG : List Nat := [10, 11, 13, 14, 15, 15, 20, 21, 21, 22, 23, 23, 25, 25, 26, 26, 27, 27, 27, 28, 28, 30, 30, 30, 32, 33, 34, 35, 36, 36, 37, 37, 38, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 46, 46, 47, 47, 48, 48, 49, 49, 50, 50, 50, 51, 51, 51, 56, 56, 56, 57, 57, 57, 64, 65, 66, 66, 67, 67, 68, 69, 70, 70, 71, 71, 72, 72, 73, 73, 73, 76, 76, 77, 77, 77, 80, 81, 81, 82, 82, 83, 83, 84, 85, 85, 86, 86, 87, 87, 88, 88, 88, 92, 92, 92]
def r2sG : List Nat := [74, 75, 29, 78, 31, 79, 52, 29, 53, 54, 31, 55, 29, 89, 58, 90, 31, 59, 91, 29, 60, 31, 62, 94, 96, 97, 98, 99, 52, 100, 53, 101, 54, 102, 55, 103, 104, 105, 58, 106, 59, 107, 60, 108, 61, 109, 62, 110, 63, 111, 52, 112, 53, 113, 54, 58, 114, 55, 59, 115, 58, 60, 120, 59, 61, 121, 96, 97, 74, 98, 75, 99, 100, 101, 78, 102, 79, 103, 74, 104, 75, 89, 105, 78, 108, 79, 93, 109, 112, 89, 113, 90, 114, 91, 115, 116, 93, 117, 94, 118, 95, 119, 89, 90, 120, 93, 94, 124]
def mpG : Nat := 0xfffffffffffffffffffffffffff
def pool6G : List Nat := [56174334057780, 84865218928714, 94756076663904, 62875320011322, 30061335622941, 84779151417433, 101284878967114, 56204398828852, 56192521625658, 93653055660084, 95860234543690, 51879700405600, 84778613033561, 63046684390429, 93703756528180, 56191444923450, 94687708537162, 91376288686154, 29889971183674, 56294926785888, 63046684401753, 84864766981216, 95859831884384, 91444657140832]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 3
  | 5 => 26
  | 6 => 373
  | 7 => 1460
  | 8 => 823
  | 9 => 47
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd294c787cad7e1e496548295
  | 5, 0 => 0xf6052ec6e6981d88e26895bbd9428e5acce12bc2c1b99acfbc0e4117b665cbfda95bf2e4a17282c296caa6208793f32c7ee7926f663f686a65323dd053cd8ebb4ebbaf16400f74763f2257672304d964202b027c17775667158b0d291160792c0dc5eda90b63b571
  | 6, 0 => 0x222debe12199be161f45fbb01e13e50b1d996a511ca7590f1bde7f8c1ba385621ab7c5fe1a12e4fc1a04ed1719bd7afb19160a37190401e317f6bf5a16bfea0e162438711616782e158b0d2915601328146de57c13db521e13d034a81374966b12d35ce9125e92571250ccd7123a1861120ec923100e58180eed2fb10e5ae9000e3b57f50cfa14800c70d6520b39fd0f0b2cbf290b151ba30aa64aaa09dd5c2c09be91b708e454a40863b3ff08621c510808b1a8080250c207e3a1c90752ae6706fcafed06e46e1a05e6434704ebce8604a7a69403eb20ac0399081602fb6514022ffac602081123014acbf401219ede011f1a86010185fd00bef6510094a7b9
  | 6, 1 => 0x4ffc6e7e4febebbc4f51bcdd4de2c35f4dc54daa4cb546054cb3511e4c1d55c14a9bab1e4a0393fe4868b76b4712074446f2ac164648c9b945c4bd83455c8fcf451d319444d79c8d43ac03d642d03735423904f1423038334196b75d417d606e4160c15a3ffb1fad3d9b85283d5c99593c279c9a3b82b2803b49e89c3b24c8303ab1e579396809fe37ffb29037b555da3701c3713618fb753614c1333604105234dae8ce343574fc3420832f340def0033d8c03e32c2aacf30d6b87e3017fb3d2fab7f4e2f71d9be2f6540ec2efaf5062db2f07e2d9bc07b2c1c2a9629923ba32986294d27ffb37b26ebbd4a26ba059f25e3d0482595c21124ff3a7522ab49f6
  | 6, 2 => 0x7e98d8417e3ab7357dd947b47b5e8ff67af654ae7a7f1f7f7991fef1789afcba783f90547839ae1f778bd4f6758fcc6f7577c29b73b7d4aa731f87ec72e5d07f72e207f47009635a6f9e36496f173d306effccc66eccf87e6eadc2756e61eaf86b64a5156b23e5b16ad7cd48697a3cfc68223d0b67b553d067a0e497671a0b6266a95b5065c2203c657ce8a0651e2330647c72606431294963a85e7963582ed263562bd4600f235a600862765f3556a65e0cd01e5d0868715cb45a425bc752e75b222ae95a5f06865948ef3a590af4f3590126e258b8397f58b45c7f582a5edd56c6cf595671ae675573babd544e84f15268731e520797155192a1694ffc8522
  | 6, 3 => 0xafbbf4ecaeb91515ae014539ac7093ecac702f36abd9a06eaad9e5b4a92d742fa8b243dda8204995a725475ea71fe5b6a623f830a54c0bafa4df380ea4a33371a4814d76a29efb859f7580bb9eff4a099ebbfd919e871c839e6a4ff59d24994a9cfa0e329b9122249b55669e9b1d5a119aabe5bb9a6f30e699fc20d299a49ff999a1eade98217347954cc2f695144a9a94e8becf94ad24be92a0a6528f5c2b7f8f5ba8c48f54e99d8ebbb25c8d817df48d6c38678d133eef8cdb9e198b72df238adc82fb89c79990890e09fe88521057881aec09874c89d3868029cf85aaeeaf8543873884f4c81b8210632c82038d5c80a79a67808213eb80371eae7f298cbe
  | 6, 4 => 0xda4170acda2bed41d7cb3584d68bc355d5e26988d59e8438d548a012d4dca2e6d4c4d7aed434528ed18caeb5d0d6501ed09992a9d07e9df3cfa1caaccea29907ce3e4236cd3c28c6cce65792cbdd043fcb5c71a2cb21e7e3cad5abb0cab23545ca81fef1ca7492b3c9bfff38c9439cb4c9432388c85693b8c77fc5a7c74ebed6c6e4d4dec69da9a5c5d69b55c4e2ea01c405e489c3390253c2d6224fc214bec5c13e023fc035b65dc009b375c001035dbfd86ed2bf70a5f0bea32e35bd559667bbc4f864bbab6229bba7aac4bb746f17bb533072bae5f043b96108cfb59a7deab3523930b1c02771b1bb3701b14650f6b138776db088981cb04f315cb01b2aa9
  | 6, 5 => 0xff4db170fed3f6a6fdb72b8dfc7e140cfc659af6fc492e09fa4bd933f96dceeaf953d7c2f8c7dfb9f8b8b0c5f8683c32f818ee87f71fd714f6de033af6bcc2bcf6386eebf5c92de8f54fe163f53e3bdff51ee0b1f21e06aff211666af1e2949fef08bdb7eecdd997ee3ed74eee31b70fee0255feedfaf3c4ec221862eb071cfbea049afce8d703b1e84a6a51e7ac0757e7449f5de704dad0e60e52f0e468c864e45a75e5e3c731ece2f315abe11d200ce116ac66e0a272b6df97470bdf4548b4df13e64adc83aa9edb8943b5dacc9010da425d24
  | 7, 0 => 0x98bc15f09892a5e0979dcf509380fd408ff05a508f60d5c0894db8b0891d3ec08860e51086cb65f085d631f0854b3340845c539083dc17407f001d107cf8fa4079798d6078f1ee80763a90806e6a5af0693111506477c68062a64c905d63d4305cb050505b5f86d05b0d54a05a057010508f76c04da03b904c2ea5104b758f4047e33be044f8bc2042c0e040402218f03d8d98203d7999b03b4ae7b03ab2eb5039d8bc8034829b80313303703121f5602ebaa3b02cd2a110285c8da02608f56025be6850217f6ea01db3ac101d9bbc601c8edaf01c0a2e7019d61e4019b0ddb01844485016eee09016d22d90135b611010d376b010903cc010419830013caee
  | 7, 1 => 0x1610978315efc27f15e7beba158ea45c157447001536f5a01519bf4e150e0c8d14ec006314415da413db80c413d5607813b7452f13a9910b137d159a134bd769130fd46b13093ac912d65d8612b5d2ba127d75521268faa01217d09b11ed677b11cf74ed11523d8b1145afce11427efe10f0ded710856c47107ee1450fa5401f0f944e600f645b660f544ec70f3ec5f50f2f0bd20f1780f20ed8dae80e9ae28d0e977a600e0758090d634f9d0d1cb5990cf472090c7697f70c3a54940c33e2950c0893570b4e86960b37ca880adcfb320ac65b250ac27edd0a9cbbfd0a91bd830a91929f0a8559900a606dbb0a5779500a44ae240a448bfe09cbe13e09c48322
  | 7, 2 => 0x223317b121f97daf2192358f218e6eda217042062141864720b904b820ae554020a5f1212086e9f02006dc45200418631fb56d7a1f951b0b1f83d1e61f5186ed1f3a81811efb0e661ef904a91ee633fa1ec9a6f71e6fda161e4bb9171e294cbd1e22fe391e01f7391dba9bd51daf3f791d69b1791cd9d5571caf01861c9b82401c9097a41c8e841f1c463f541c1b4f211baa94c31b93884a1b9301401b77b3c31b72578c1b6db82a1b1bdf051ad32a771acda2741a8c94241a3cd7d119f6988819edad7f19796659193f4ae418e5510c18d7ba7018c6294d17b4472e179f56e0178e88c9175e0d31174f322d174672a616e0664516d9da46165ad6cc163044fe
  | 7, 3 => 0x2e7661542e31ebd12e2d98992e1b1a982df7d7e62df55b692dd1e7c02d8fa4172d4b4a562d0125432cbc75032c8b66352c4f33532c46766c2be623ac2ba14e5f2b92157d2b87e9732b743f682b4d2cc72a9d14172a529f2e2a01efe629ffda8d29e3487529c92c4f299da084295f0b20293cc1c128b8c32028a985ec2891e9e2285c4dd9285584aa2839bed82829122c27dc8a7c27b0a806279a935827951007278b7ca5277ca5ed2757fe68274327e327081a1826bde4b6267a268c2604191425ba81a22543d5b824dbb8c024d2d63e24b2ba81246cacb8245d917e245a8f772409cb5223d66c0123a2aace239587482303c0fb227764612271615e22508b89
  | 7, 4 => 0x3a12801f3a04e496399419c33985b8d03969f3d6395d73d238d5e33938ae67c7386882fa382f996a37fc627937dc438737a11a96375409f4373c43c53721c64736ee023836ae2358367e9fd2365c1b03364a8554363e06d3363581d9362166ce3601a23235f7c69d35f51fdb3588fc95352a8716351722073506e00b34fe19b334d71e5234c1eb7a34c0a98034b1ebf234a3e2ec347febe2340361eb3352c3963347d5dc33153461328181fc325712c7325632be3235ea0d3233e70f320592b631fa49f931b1172130ff854030fe9cc530cc821c30c18748307d7e7c307cf70f3065364c304603d92fd41c552fce003c2f3605002f30353c2f2ce4cc2ea2529b
  | 7, 5 => 0x46171ff546000fd245f0d7524594ea5f455c8fcf45553f884546a410453a480944f1f74244e90a1544c3d0ab446036eb44557dd6444e344d4434ab204409e929436df6ca434e2aa442b626ee427466a44234e402421ddd71421a610e41fd432741ee1c4e41e127b1417d606e4128b85840d7e2fa406ff8b6406732c94062af3140438986401f9e553fa462ac3f90c2953f8ec7693f46b1463ea6761b3ea0d5ee3e80882b3e5784fc3e466f023e4151ca3e0eeced3dff59f23df1af803dc8c2183db910c83daab3b93da1925e3d6d90453d459d153d3fa6333d306db33d0073ef3cef233b3c510c743b989cbb3b8dcaae3b801cbc3b41eb9b3b24c8303af7f12a
  | 7, 6 => 0x512a4ed85127d968510e3f3a510786b550dcfa9550d842ac505c8c79502950cc4fda3d5c4facaa874f9ad1f84f794c924f2f8ef04e8a9fb74e47d9084e070daf4deb255e4dcfdff64da656434d9dd3c94d974eeb4d5727714d4045134cdeec904cda6d1b4cc975b84cbfb1264cafc42b4c04f3214bf847314bf7bf074be2eb4c4b526d134b4d97c54afb74aa4af7ca634add0e754aa191504a80849f4a77870c4a50ca2949f64f5649e8f9bb49dd75b749d40fe9496638ed49657b2248eba98648d1af47485aadf048471d164819e61148071ae547bfe51347839bf64776b23b46fa7c9546f2ac1646eb99b446b775e8467018b6466de16746343317462bb237
  | 7, 7 => 0x5b222ae95aed484b5ad2b60c5ac05dc05ab5f5015aa9b1995a9eb6445a9addfb5a5319465a3f1ea55a25d2055a18f8a05a022caa59ddbbe259dc7d0d59a76ea1594ce29958b8397f58b6388d58a89c8e58a4eb68586d1426580c7d5757bbc010577cac465738a9f557105f8756f8a74456c95de35684c03e5675fb8a564e7ebe55e266ec55a240695596417f55801ac55561a41a55601229552079f254ff0d6654f0ea985476faa35463fdb55462dc1653d021ab53b93c0053b74a9a53a4f4655392541d53877f18536a91e253580fea535350b25342b96e5340ee3e530a146a52d7e4e852a8546b5268731e52411d3d51b27c0b5197cd39517d032a512b010a
  | 7, 8 => 0x6747949567429e4466ff2e8266c92d046667d3646641906a65f834e6653c3b3f6522b22b64e7d4c563f7f80763e67dd5638adff963740730636865346349f90963420ca263321bf26309a56b62f2ad8e629e2581627dd0fd627501436252acaa624f41de620cfb8261434150611354e8610723526105ed1760927ba86077c58e606b45c56062c174606293f3603d677f600d8e46600c5bfc5fbbea705fa1511e5ec6fa7f5e3963ff5e2af37d5e0501665df8053d5d8657255d77da3b5d6411ef5d2a089a5d2467545d2251fb5ca815a85c7a160f5c6f06355c5f392f5c5e381e5c2afb815c03a08b5bf9ce315bf0fa2a5be1c1aa5bca7e095bc1c96e5b5bdba7
  | 7, 9 => 0x6ed9ebf36e93a4626e6c0d696e6463096e5dfe7e6e295eb96dff6f096db19ede6d99b8cc6d71b1516d6ce8176d480b306cf2dada6cf2a1fd6cf2899a6cb8e6616cae71b66c80a4fe6c64bf5c6c30ddd46c0254856bd85afb6bd7c96d6bb3172d6bb242846b9d1d1b6b7f01cc6b71051d6b68de716b5c883c6b40a50a6b2975c86b12ba756af45aa56af397156adc34cb6ad7cd486ac05b686a7ae5b86a7750716a5d6d8d6a31dc946a09992e69fd81c769fb154c69d17f0b69944ca7699281f06991849b6989a0f669745b96694cec216931d89668fdd11e68f996fa68e44eaa68825b346810395f67e462e867c2474e67b495fe6770f19467626fc1675cdf69
  | 7, 10 => 0x7ab75ba97a7bde1f7a618aea7a36134c79f6d08479f31e18799459167929fe9e7904585c78f21c17788f0fd9787c13a1783dceec77919002779100c6776d562d775bb929775303c2774daf8576f25705769aab27768628ac7635c7567603029975fe789e75fda0f175e9fdec75b65fd3753cd87c7516bf6674ffc07c74dd188574d11cd37498330c74679e54744c28c07429c6ea7415c86473b3646573803e2a736600f4734c64ea7332ee9472998b137284583b72562a0c72395a88722a6edb7228215c721be5d971bb686171b92228713c407e70fde924708c04e0706e7105705eacfd7043eebd6fea429c6fd435046f8996a36f70c6886f25e08c6ee49ddb
  | 7, 11 => 0x860a47fc860989d785fcbcd385cbc2f485caad4c85325e86851d46a484e422e88496e31e84948c63848f91948484c322847892e4845e76be84518e928447fd4b8447b525840eb8c683b3d10983af9dc3834e727a83374c6b8327345182cf094782afd57982a73afb829bc4ac8250c27481f99a1681a401858168d1ec8159c9f080e6c36080d89b0680b06233809a223980980f6f804fcc11803e2e717fbbfeb07f6653577f22958b7f16c98d7ef8e5e47eeebb767eeb25197ec36c387e05f6477db546ff7d475ee27d0305217cff4c067c58bdbc7c44d3ab7c23b9497c09507f7b92d5907b63ff1f7b4e4f277b4e07a07b2ffd067b2cdee67b205a2c7b0f8c15
  | 7, 12 => 0x8ff1716e8f9cdb348f5c2b7f8f4736618f1371988f0e14ce8ef542b48ef38f198ee76eb08ee289038ec9f3768eb62a0d8e8f31768e4e612b8df2c8258dc931fe8dc0fb368da15e9c8d817df48d4c72af8d38fc838d32f1478d31ab898d1b7e4b8cc4c84d8c8f94688c5bedf68c4661908c3351a28befe1b18be79df08bd8affb8bcb13fc8bbf66068b8f72e68b71a4718b1613538ac96ee18aabbf458aaa19238aa9e6148aa2b39f8aa159518a9de6938a891d648a7e0f9d8a7a5d728a30ebad89f3052f89c1a697896d434e894eb3d1893d7c9f88db1f0e88ca132688ba3724883da61f876cedde875cc5a78750769e86e9adc286721e108645f2558639a29f
  | 7, 13 => 0x9bc412cd9b7673659b0d9c679afabf3e9ad50d409a9a9c9d9a8db0ae9a552cae9a53094c9a4e8b9a9a3c82d09a383f6a99ffa31e99ed0e1c99eba47299b366eb998ff080995fba2c98d1428798d1323598b6c509989825539886f9ef985e99ff9841accc98018b6697b87b5b979656a297258909971b8fdd96ec295d96e4dc7b9678a54e966ae86f9661c83b965daa89965d80e295ffada995d7360a95d1348a958aec58954ffe0795100f30950e478c9506cb2f94f202d494b456909402932593ff3e4593cff1c193a5851b9329b4689327b4eb92ec477e928210369248a43491e919b991b3dd8a911aad1d9113a2ba9110daea90fe0fbe90f27a009066cae3
  | 7, 14 => 0xa8b243dda89574a1a872fa8ea8093000a7be0285a7a2c918a792c213a71f4004a6f44557a6f165d1a6eefa16a6d67604a6c3aad8a6a8f0bfa66ecf14a6292400a626a7f1a5b70c88a543d05ca53e5d47a5151a39a4d3afe8a4baddcea49346cba48b99c5a46037bda3ba5e21a3b43106a3a292e9a3120dc9a30fcab5a2d4b0bba2c6791ca28f9fb3a1d88848a1d039e3a1805d3ea15a08cda147638ea0d8e4b1a0d0ad3ba0c97d86a06a69f0a02cd5ed9f9ed0dc9f774de49f73db939f3cf3c79f0120089ef5815a9e871c839e176ecb9e0341399dede79d9dbc557a9d833d0d9d8054429d2c109c9d16fe069ce38a169cb6c4159c5450049c2a058a9c19e401
  | 7, 15 => 0xb3e0c6e7b3dd09e5b3c0e55fb3ac6aadb3a34628b357b0b5b2e1e5f0b2de4f3db2cbb00fb2b0923cb2ab3aa7b21132e4b20a6775b2050e1db203ce36b1a7239cb17be717b0d7be6db0c7f7c4b0b93c27b096b845b0545d2caffe681aaff6235bafdf39f1afde529aaf9c5338af95b2a8af7b352aaecd5a69ae999dc1ae96cd4fae725cb0ae42d19aadf88a58adcaebecadc0bf04ad4c0364ad0468fbac9d4b7eac942925ac82173dac65e7a8ac5bd2c7ac5b9d1fac52b293ac16f3faac124d99abb50135ab951a5aab74cbc3ab40e85faaf7b587aa9420a4aa5056b2aa1d5a1ca9f31830a93371dea92d2baba92d13a9a920f00ca8f88e46a8dc3fafa8b2df49
  | 7, 16 => 0xbeb18fb5bea32e35be4758f3be42daebbe1f067cbdab94d2bda6d551bcdf0d27bcb49530bcb12837bc9c0c5fbc8f5deebc346a2ebc003497bbe8989fbbd88bbfbbc864ccbb907fecbb4021c0bb34bab4bb144307bb0557aabae5d9d9baa2c51eba97ccefba1c2499ba1b2a7db9b41c2ab9b416a7b94cd0e8b908a40ab8e2c6edb8d73c9cb8d1f8d6b89a4bd5b87796e4b85cbcd7b7b1508bb7ae08a2b736e016b7006928b6c11026b67b7475b678c9cab64e9fcbb6225a98b5f12616b5e996d6b5d0ae22b5c738d6b5c72fceb5a4d64fb5a174f8b59fa9bab56e394bb55bb435b530286ab4ec0e2bb4dfba77b4d2b738b4c678f3b40f1e9bb4098ec8b3f28450
  | 7, 17 => 0xcb37e1d1cb26e944cb214f4fcad6874bcac3a190ca9d48a3c94813a0c909674cc8c2d0b5c8b49109c898fa74c871f6cbc861f688c84b8a25c83192fdc806fbc0c7fe3389c7a59af4c7778c84c745f76dc7185bc7c6f6a9c2c6db6c58c6ac3bd8c67ed741c66834e2c61e73d1c5fd924fc5bbbe75c56d8e55c537b917c4ffd09cc4a6e923c498f55ec47e3942c47709d4c45af3f8c41bf71ac41a22a1c4198dc8c3931b8dc33cedbcc31dbbbfc2cd0c77c22e55eac2222bbac1dcdf04c1ae50e5c18604b2c1746df2c15ab574c148890ac138de42c120a13bc0ad224fc07bc497c047c27ec035b65dc00bd42ebfe2099ebfaf6f4bbf7ad17dbf6b2baebf666e46
  | 7, 18 => 0xd7c0e84fd79fc674d74b9fccd739dc77d7091873d66adc9dd65a9214d63f6ad4d63069a2d62ee011d5d34a53d5c22955d5a64993d528abd2d4a2d4acd4a27a0dd46da0e1d44b26c6d40d082cd3e17c61d3d17ad0d39f0defd399a2cbd3984e2ad2bf91f9d2ba8ec5d276c351d275bea4d2239776d202a09cd1f036bad1d9204fd1b12bfdd1561b06d1534cfad140e82ed10db601d0e5cc5ed0e5aa67d0dc7e4fd0c7655fd0563805cffcd5c1cffa1899cfdc693acfd213a5cfb91ec9cf7262f4cf426a46cf007eb0cebd5b67ce4da72fce48aed4ce143b7dcdd1fc9ccd274301cd054cf1ccf1fc32cccb1e18ccbd058bcbc5e90bcbbc089fcbaf31f0cb8678e9
  | 7, 19 => 0xe2aa5bc4e29b2344e2446f84e2443485e2279065e20e9720e1a61f3ee16874dae11b01c6e0f8803fe0d23776e08e32fbe06c77bfe062fcdbe03b31cce02ea024e0277a65dfdd4bbcdfda46e1dfa6d682df9af509df6f9a27df565032df42c9ffdecb2c63debbf3e3deb12d3dde8292f4de635fcdde1a2cf5dda7b50cdd8c6fafdd455094dd29083cdd1950dedd191330dcc38cc9dcc2863adc71d6f2dc2f9540dc198727dc16dd87dbef145fdbbbd8b2dbb46fdbdb9571fcdb57c61adb2d59dedae8fa02da89dfb6da78f9f4da706628da208f12da17b84ad9ec8cf9d9a59e3ad98405e5d8faaf55d8c49050d8977a01d88265d2d860e58bd832cc93d7c20fdf
  | 7, 20 => 0xed0e748aed0991efecfa02cbecf1a046eca9b022ec0c0acfebbaf719eba62559eb935a2deb7e8b1eeb7388ebeb50b2f4eb4ed34ceb1ba777eab87239eab159a1ea86bbddea7e72b0ea5ac554ea151f54e9d2a346e9cf2f0be9a35f3de98a8d23e969a5c0e95de944e9035520e8f0a037e8e2a852e8ba2248e89db55be812abcfe7e545a2e7e1bd1ee7d97a98e7962871e776c717e772088ce74bdd42e6d22a40e6b84fb7e668c321e651a75de635674fe62ddff3e5fdd998e5d3c32de5d309aae501f3ace500e72fe4f43369e4b166d7e485ba91e4802607e47c4251e468c864e44b8c35e44924d3e43dce63e3d9d697e3a64fdee36d6b55e36cade1e2ecde1b
  | 7, 21 => 0xf8b10098f88ae061f874c9fbf86ff6def86e9ce7f85763bff77e567bf72cb833f6be1b59f68a2321f642f83df5ef83e5f5aa601df59009adf55246cef5353541f5240c81f5176018f4fabaa7f4f61812f4bd442bf4ba130ef4959a9af494a606f48dc47df4737d4cf4668ef8f41f13f2f41be305f3667ca4f2f1d780f2f00546f29d48ebf2801299f25253aef24af6c2f22a66b7f1d41850f1c5a5a3f13830b7f12a388cf11a2739f116c312f0c425b5f0b3f493f0af8180f0a226bdf072fefdf04bb18defeb3a30efc2f81ceecdd997eeb3e26fee5ea42fee587d50ee4b3756ee23b6ebedfdd0efedbcf730edb1d2a7edaa811fed853575ed828e9eed36b700
  | 7, 22 => 0xff797c13ff487173ff3a73d5ff32eff5fe8e9fb3fe50734cfe4ead68fe4df67ffe445f51fe2f1eb1fde618fefd9c6aa0fd3d3e3efd3b8b21fce2295cfcd81474fcb7da38fc6ebbb2fc6db308fc67ec09fc659af6fc5b1017fc5978d2fc29c4fafc26e643fc098cb2fbcc198dfbc6e395fb9fd784fb86f4e9fb694212fb5e3d05fb449628fb0291e7fafe024efaa06856fa7701f1fa6d2ca9fa4bd933f9fde3def9deadd5f9ceb346f9b12052f9573119f9477ba4f93f3d9ef926833ff8f912c3f8e60afef8d8aad7f8d54773f8c43025
  | 8, 0 => 0x1133706110fb98ac10cf47f7100673930fe2df3e0fd78a7a0fc3b1df0f597a970f3fa5900f0eb80d0ebc67fb0dcb36fc0dadfa5a0dac57240d3268a60d1f0d050ca67d530c96cc030c773f860c0d30c80bfe0a830b0609310ab35a530a944c7d0a7c280e0a6e173a0a39349c0a332f510a1fa6d609b19a3509362f25091c8009090539cd08f35af2089092cb0833f08107c4f17b078c2302074f616d072f7f9a0703f3cf069910f8068a022605133d140455b2390428183103c5ab72039fa6b5030b9f2e02c61e3b02aad2c5029f3d030286ed4702364b0c022591170207384501dbcf0801701e9d0163536b01203cb5011ae94c00cfb35b006724390028e6e6
  | 8, 1 => 0x28d33cda27dc96a027b71d742795f4ba277001772629e4ba2603f20d25cf8ed2256d6e30254a64ef252c39f925050bbd23d66c0123d4433c23c8f7f12337f35b22643afd224ab5592192b39b21462e59211ed87820e76f1520d44a15209f6777207588742073dbac201c7a391f6c42e51f598dcd1f54e0291f233dd11d2594431cf51ab41cca14431cad04911c4f9d401c21cf931bfa5e071b7a5e6c1afe2ed51ac0a6871a80a4a919dac72519adf713191da05119056fde18d249fc182316f11783eafc168f19c11566e6f21526407d1519c4521472a59a13e03d4013d5d67113b9b29913b0aa6913741cbf12afea60127e084312034bf411f56dd811aa665d
  | 8, 2 => 0x39b9f00639b58883399a377a3969f3d63958a0f3394fb8b4386f3fd637db8c59378e462f37839df336b8da2f36650291360eea8235c8138a3532c137351f4ba5351f28e73517af4534a6bbf333fa8a6f33c660013380ffa732d3b4783281b02f3271372f32624d2e326090e2321af59831f62cad31e4c1ee31b1172131a90883316461b0315b8c383157935130f8a76830ef0df92f407caf2ed6cecf2ecb0af82e8161812e4d59812dc2dfc42d8fa4172d85324f2d5db3a82d137bb42d0125432c6412602c54b4db2c07c3d52b7606152b57d14a2b1fd4852adb030f2a709c152a4383fa2a23fcd82a134ad929cf964b29c14690299e18fb2993b03c28e43b1e
  | 8, 3 => 0x4d654bd94d4d1ae64d2c78994d1f0d0a4c5ed48b4b7de2204ad6c4c94a80849f493fdda948c49ed0488128734875c71448729a8747e2139747aa8650479eb2bf4763d5124747e7a84732c7a147311ff74729fcca46f7d7e6467d24f346710d20466ebc01465f838145f21165453a480944cc331244a1f91243a7e3b5431145a44273a13c426ce242423154884210a9cf41f8ce1441a5e6104162137641579f7d4129e34b4127055141082a16404bf1993fa2db913f565a033f3c68383f236fb03edd560d3ea9d6383e70b6583dc259163d79f0be3d6725923d4653de3c72e43a3c5a87423c47a3c83bef7fd43b772aa23b6409d33b5e58883ac240543a3de66b
  | 8, 4 => 0x61437d3a611f4c95610435b360de9ed76067bfc35fdbcaf95f9c88fb5ed814615ec4e5225e46c38d5e10b92b5d2be6265d2251fb5d220a4f5d17cb925cf92bd15cd9d4965ccd19515c99a7b05c84385a5c6d87de5c5f392f5aa50f235a7855765a718fc25a659f515a3189ca5a07587a595bcad858d9d41758afec955843cc1457fe302e5709eed657071c3856d70d6f56cab3625628883b55ca6f1f55802c59555817c9551bf51d54faa4b654e7127f547a381d5464510053af9a6d53a138d5536d36bc53580fea52d9dbb352d7e4e8528778155259d3f651e8ca4851b693ab5193eedc5146eedb50af687a4fb656414f3dc68f4ef8d9b44ee79c974dc8e054
  | 8, 5 => 0x73f2d57473d65445739aba4d736600f4731551ac72f0848b716e180b7168e670712eded37124643070c409cc709f29e0709007b36ff842d26fe72bac6efb5b9c6e9f6f316e6463096def1a866ddf391b6d7021b16ccba2d86c7230226c3fb0cc6c3d4dd16c2af9786c21c35c6be756ea69dfb63469a020e96990f250696c7d4d691a3e0b6905f1de68cac95767f995c067e462e867c38335670c27f966d67f9366a83bea66a00faf669636966633c4bb661c891c65c297b665ac0cb865a9e55465a3f96a658d4dec657e3cb1653f837663edca6b639ff5ea632cf898630cd1b062fdb38362e4a8246252acaa623d59bb61c4ca0961ba2ea661705634615fcb71
  | 8, 6 => 0x84554d618429fe2383f51b858379858d8315e72a82af41db82912c5381c436db81a96b4a81825f168166b812815e91d781544ac580f8674380bf2f2980761e008065600a805cdfa18059a252800163fe7fd0a08c7fc58d287f4e6f717f3218677f07cb617eb1fcf27e29b6107e1a41d17cc8d37b7c5b23ec7c5139427bf5a68f7be224367be06ce07b71e4607b6994847b34b1e67b0689127a7d51517a72d5957a4a86af79eed83c79eac4a479e4cdcf799058d578bbf1df789c2ad678684b4e7761408c775fe21d7718055976f5200b769239d876808453767fbeac75a33844756a51b375460ab47506df3b75001a6b74b531aa749a9120744b2fc673f5bfea
  | 8, 7 => 0x971b78fa971a6f7596bfd52d95f6170295beaa3695b644f095a5e4029575775e9510fdda94ba15be93ef512a93ed392e93b4f316936e5d7d92e0a5cc92b76c1d92586433924c0e4492251e76916cbbed913ca0a8911a7cab90f3b9b090bdf7529016997d8fd5b8278f9c8d7d8f7e85b78f1371988f0439188ed83cbc8ebfc4d98dbb17a38d8d8c8c8d7d2b808d6196138d3fc2168d217f1f8cf9d90f8cf5db518c39ef2c8bfe1f158bf9ac1f8bd8affb8b44b64e8b313f378af104c38addefd28a59084f897f98c888e39233887fc3178836d17687d44ae6878f7c00878bfb77873a7812869920c386870b918679d8ee8635074885618e7784a4eb09847427a6
  | 8, 8 => 0xadbaaf93ad3efc7bac857047ac6a2aeaac040c56ac03c689abd6dc81abb18747aba938e9aba72f48ab623f55ab5143c1aaab0016aa2928b5a920f00ca9167427a90c755aa854886da8249728a7d86a90a7d6ccb2a7b45779a7325707a6cdad9ba69ea38aa637c91aa6132c8fa5b90342a5979a20a54897d8a53e5d47a51d260fa4dddfcfa4b1058ea3bc95ada2ac0e11a2801d8da22ad984a1b7ccb9a1893cd7a18075eca0cdf1f5a01ea3699f7083209e937c8b9e80c2f39e3da5289e2ebeaa9d99e6009d88b8ae9d74f3089cc887c49c8471599c702a6a9c5450049a6fb1559a6434249a1ae87b99f3538199eba47299e605dd98a02c339856c76d97a08bf0
  | 8, 9 => 0xc4c3a943c401c7bcc397ce49c35c2706c2935bcdc25b793ec23db30dc217ba22c1c961a3c1c7c6d9c1a17268c1666d39c0b1d38bc007f3c7bf344d4bbea0b357be3cff8dbe388ac1bdadf2e6bdab94d2bd930d4dbd919daabca76cc7bc61b383bc2f8825bc1bf5eebbec2fc5bb73ec4ebb57e24fba5dd02cb9a9397fb917cd8fb91526ddb8acea46b8a6039ab89cf869b87c35b6b77b7096b6d8d75bb6c6f64cb54ee1f2b5416367b523ad4db4c678f3b4b78cccb3a73663b36f1e86b359fd8cb3294770b2de2e72b2840b19b2716118b270e6dfb21132e4b1c7f7b8b1835a13b074c118afb0ccd5af7b352aaedf1bd4aed3962eae97cbcaae42d19aae320383
  | 8, 10 => 0xd66298f4d64c5e49d6416443d6324223d58cc4afd56e1b5dd5489e97d4faffb6d4a2d4acd4289873d4029aa7d3803890d3261dd9d2ef6187d2cc32a8d2239776d220727dd136118ed134612bd0c5d5bfd00e7b05cfeaf2a6cfe6bf07cf7e006acf2bfc21cee4c0d7ce88a557cdfdc547cdf784aecd9824e8cd75390ecd2c68a3cd221a8ccd1d64afccc2315bccb1442ecbf8a2e1cbba9cc1cb9ed109cb64243acb4cccc0cb0bf4d2cb078035ca6f605dca61dc07ca247a61c9723d2ac8f9ad78c8b37184c8200e9bc8056c20c7d6cdfec7b2b977c7a1eb60c74fc98cc749d4ecc6ff1725c665ab70c65c11b6c5b466f5c57e8c6bc567de5cc520b378c4fea445
  | 8, 11 => 0xee5c5056ee573222edaebc5ded529dd5ed4cb68ced407379ec49cb77ec02065ceb937f53eb6e52dfea5ac554e9b0e5b2e98d012ee90c618ae8b74285e87f2d23e86d6cd7e8083267e7b46f4be7ab016fe7484ecae6c9add1e6b6c017e682d354e5e6e061e5d309aae591dc4ae5439b84e4f1973be4ee52bee3db6be9e2b31bb3e2699555e1b418c1e17f6a1ee11b01c6e0ad28e6e052c65fe02ff8c6dffc3c88dff6d8e6dfed4645df7e4a35df752a01df632782df3041e7deea97d0de635fcdde2301cdde1a2cf5dd32efe1dd2676c2db9571fcdb22e5a3db1f1e4fdb1011a3da117184d96314cbd8bf007fd866e599d7dd553cd7a8729ed7575791d70629eb
  | 8, 12 => 0xffdc5800ff8a339aff42f187fea82cddfe1aa226fe02d276fde618fefdae81a5fcfd74c7fc959272fbd7cab9fb692170fb443382faea3f8cfa8ae9a3fa3b72c5fa15893bf9cf5244f9305a69f886cad6f8213c27f7e6fda7f7705476f6ba45b7f6b1a46cf65f652af65a6128f60d202bf5d284e5f52ca743f50052a3f4e5aef1f4c26ffbf4a87c20f42ebc7ef42190f3f3f7ad9df2d2750bf29d48ebf284aa95f2806609f2721ab8f2355aabf1c5a5a3f16dda4df1585dc2f1551f9cf11ca230f0c94cbff09436ceefd70c9eefa22a00ef83ac5cef602a22ee7ae469
  | 9, 0 => 0xf98822def7e6f7f4f4ea3e47ebbf6fd7dec9a6b6ddcd7784d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb2f317faaa83b7faaa179779a31aba40a11191f4904481bd867a87587be7163e7b9511f56e80cff66aa615615e7a48b8586cdc5d4328eb013f2081f13dd5d1c13d421e4436c21e23343d60ba31caa44b30be63352efa42272a92cbe41acd78dd19d9378515d5932113753dcd12859ef0120d0f3e0a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffffffff00000000f0f0f0f000000000ccccccccccccccccccccccccccccccccaaaa0000aaaa0000a0a00000a0a00000ffffffff00000000ffffffff00000000ffffffffffffffffffff000000000000fffffffffffffffff0f0f0f0f0f0f0f0cc00cc00cc00cc00cc00cc00cc00cc00aa000000aa000000aa000000aa000000
  | 0, 1 => 0xffff0000ffff0000f0f00000f0f00000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffff000000000000ffff000000000000ffffffffaa00aa00f0f0f0f0a000a000ffff0000ffff0000ffff0000ffff0000ffffffffaa000000f0f0f0f0a0000000ffffffffffffffff0000000000000000ff00ff00ff00ff00ff00ff00ff00ff00
  | 0, 2 => 0xaaaa0000aaaa0000aaaa0000aaaa0000ffffffffaa000000ffffffffaa000000ffff0000aa880000ffff0000aa8800000000ffff55ffffff0000ffff55ffffffffffffffffffffffffff0000aaaa0000ffff0000aaaa0000f0f00000a0a00000ffff0000aa000000ffff0000aa000000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
  | 0, 3 => 0xffffffff00000000ffffffff33ff33ff33ff33ff33ff33ff33ff33ffaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffaaaa0000f0f0f0f0a0a00000aa00aa00aa00aa00aa00aa00aa00aa00ffff0000aaaa0000ffff0000a0a00000ff000000ff000000ff000000ff0000000000000000000000ffffffffffffffff
  | 0, 4 => 0xffffffffaaaaaaaaff00ff00aa00aa00ff00ff00ff00ff000000000000000000eecceeccaa00aa00eecceeccaa00aa00ff00ff00aa00aa00ff00ff00aa00aa00cc88cc88cc88cc88cc88cc88cc88cc88cc00cc00cc00cc00cc00cc00000000000000ffff0000ffff0000ffff0000ffffffffffff00000000ffff000000000000
  | 0, 5 => 0xffffffffaaaa0000ffffffffaaaa0000cc33cc33cc33cc33cc33cc33cc33cc33ffff0000ffcc0000ffff0000ffcc0000ffccffccffccffccffccffccffccffccffffffffffffffffffffffff00000000ffffffff000000000000000000000000ffff0000aaaa0000ffff0000aaaa0000ff00cc00ff00cc00ff00cc00ff00cc00
  | 0, 6 => 0xcccccccc00000000cccccccc00000000ee00ee00ee00ee00ee00ee00ee00ee00888888888888888888888888888888880000ffff5555ffff0000ffff5555ffffffffffffaaaaaaaaf0f0f0f0a0a0a0a0ffffffffff000000ffffffffff00000055ff55ff55ff55ff55ff55ff55ff55ffaa008800aa008800aa008800aa008800
  | 0, 7 => 0xaa88aa88aa00aa00aa88aa88aa00aa00ffffffffffffffffffff0000ffff0000ffff0000ffff00000000000000000000ffffcc00ffffcc00ffffcc00ffffcc00cc000000cc000000cc000000cc000000aa88aa88aa88aa88aa88aa88aa88aa8833333333cccccccc33333333ccccccccffffffffccccccccffffffffcccccccc
  | 0, 8 => 0xcccc000088880000cccc000088880000ffff0000eeee0000ffff0000aaaa0000aa888888aa888888aa888888aa888888ff00ff00ff00ff00ff00f000ff00f00000ff00ff00ff00ff00ff00ff00ff00ff33333333333333333333333333333333aa00aaaaaa00aaaaaa00aaaaaa00aaaaffffffffaaaa0000ffff0000aaaa0000
  | 0, 9 => 0xffffffffff00ff00ffffffffff00ff00ff00ff0000000000ff00ff0000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00ff00ff0000ff00ffff00ff0000ff00ffff00ff00ee00ee00ff00ff00ee00ee00ffff0000ff000000ffff0000ff00000033773377337733773377337733773377ffffcccceeeeccccffffcccceeeecccc
  | 0, 10 => 0xffffffffff00ff00f0f0f0f0f000f000ffffffffffaaffaa0000000000000000ccccccccccccccccccccc0c0ccccc0c0ffffff00ffffff00f0f0f000f0f0f000ffffffff00000000ffffaaaa00000000ffffffffffff0000ffff0000ffff0000ff000000aa000000ff000000aa00000033003300330033003300330033003300
  | 0, 11 => 0x3333cccc3333cccc3333cccc3333cccc00000000555555550f0f0f0f5f5f5f5fffffcccceeeeccccccccccccccccccccffffffffaa00aa00ffffffffaa00aa00cccccccccc00cc00cc00cc00cc00cc00aaaaaaaaaa00aa00aa00aa00aa00aa0000000000000000000f0f0f0f0f0f0f0fffffffffff00ff000000000000000000
  | 0, 12 => 0xaaaaaa00aa00aa00aaaaaa00aa00aa00fcf0fcf0fcf0fcf0f0f0f0f0f0f0f0f0ff00ff00aa00aa00aa00aa00aa00aa00ee00ee00ee00ee00ee00ee00aa00aa00fffffffff0f0f0f0f0f0f0f0f0f0f0f0aa55aa55aa55aa55aa55aa55aa55aa55aa88aa00aa88aa00aa88aa00aa88aa00cc00cc00cc00cc00cc000000cc000000
  | 0, 13 => 0xffffffffaa00aa00aa00aa00aa00aa00cccccccccccccccccccccccc0000000000ff00ff55ff55ff00ff00ff55ff55ffaa00aa00aa000000aa00aa00aa000000cccccccc88888888cccccccc88888888fff0fff0fff0fff0f0f0f0f0f0f0f0f0ffff0000ffff00000000ffff0000ffffaaaa0000aaaa0000ffff0000aaaa0000
  | 0, 14 => 0xff00ff00aa000000ff00ff00aa000000aa00ff00aa00ff00aa00ff00aa00ff00aa00ffffaa00ffffaa00ffffaa00ffffcccccccccc88cc88cccccccccc88cc88fffff0f0fafaf0f0f0f0f0f0f0f0f0f0fffff0f0aaaaa0a0f0f0f0f0a0a0a0a05555ffff5555ffff5555ffff5555ffffffff0000aaff0000ffff0000aaff0000
  | 0, 15 => 0xf0f0fffff0f0fffff0f0fffff0f0ffffff00ff00ff00ff00ff000000ff000000ffffccccffffccccf0f0c0c0f0f0c0c0cccc0000cccc0000cccc0000cccc0000ffffaaaaaaaaaaaaf0f0a0a0a0a0a0a0aaaaaaaaaa88aa88aaaaaaaaaa88aa880000ffff00ffffff0000ffff00ffffffcccccccccccccccccccc0000cccc0000
  | 1, 0 => 0xff00ff00ff00ff00ff00ff00aa00aa00ffffccccaaaa8888ffff0000aaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000ffff0000aaaa00000000000000000000aaaaaaaa55555555aaaaaaaa55555555ffffffffffff0000ffffffffffff0000ffff0000ffff0000fff00000fff00000ff00ff00ff00ff00f000f000f000f000
  | 1, 1 => 0xfffff0f0fffff0f0f0f0f0f0f0f0f0f0cccccc00cc88cc00cccccc00cc88cc00cccccccccccccccc88888888888888880000ffffffff00000000ffffffff0000ffffcccceeeeccccffff0000aaaa0000ff00ff00ff00ff00ff000000aa000000cccccccccccccccccc00cc00cc00cc005555555555ff55ff5555555555ff55ff
  | 1, 2 => 0xcccccccccccccccccccc000088880000ffffff00ffaaff00ffffff00ffaaff00aa00aa00aa00aa00aa000000aa000000aa00aa00aa00aa00a000a000a000a000000000005555ffff000000005555ffffffffcc00ffffcc00ffff0000ffff0000cccc3333cccc3333cccc3333cccc3333ccffccffccffccffccffccffccffccff
  | 1, 3 => 0xffff00000000ffffffff00000000ffffaaaaaaaaaaaaaaaa5555555555555555aa880000aa880000aa880000aa880000ff00ff00ff00ff00ff00ff00f000f000ffffffffaaaa0000aaaa0000aaaa000011ff11ff11ff11ff11ff11ff11ff11ffcccccccccc00cc00cccccccccc00cc00f0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5
  | 1, 4 => 0xffffffffffffffffcc00cc00cc00cc00cc00cc00cc00cc000000000000000000ffffffffffff0000f0f0f0f0f0f00000ffffffffccccccccccccccccccccccccee00ee00ee00ee00aa00aa00aa00aa0055775577557755775577557755775577ffffccccffffccccffff0000ffff0000ffffffffff00ff00ff00ff00ff00ff00
  | 1, 5 => 0xfafafafafafafafaf0f0f0f0f0f0f0f0ee00ee00aa00aa00ee00ee00aa00aa0000000000aa00aa0000000000aa00aa00ffffffff00000000aaaaaaaa00000000f0f0fffff5f5fffff0f0fffff5f5fffffcfcfcfcfcfcfcfcf0f0f0f0f0f0f0f0aaaa0000aa000000aaaa0000aa00000055ff000055ff000055ff000055ff0000
  | 1, 6 => 0xffffffffffffffffcccccccccccccccccccccccccccccccc0000000000000000ffffffffaa88aa88ffffffffaa88aa88ff00ff00ff00ff0000ff00ff00ff00ffcccccccccccccccc3333333333333333ff00aa00aa00aa00ff00aa00aa00aa00ffffffffaaaaaaaaffffffffaaaaaaaa0000ffffffffffff0000ffffffffffff
  | 1, 7 => 0xffffffffcc00cc00ffffffffcc00cc00cc00cc0000000000cc00cc000000000000ffff0000ffff0000ffff0000ffff00ffff0000aaaa0000ffff0000aa000000cccccccc33333333cccccccc33333333eecceecceecceeccaa00aa00aa00aa0099999999999999999999999999999999ffccffccaa88aa88ffccffccaa88aa88
  | 1, 8 => 0xff00cc00ee00cc00ff00cc00ee00cc00ffffffffcc00cc00cc00cc00cc00cc00fff0fff0aaa0aaa0f0f0f0f0a0a0a0a033cc33cc33cc33cc33cc33cc33cc33ccaaaaaaaaaa000000aaaaaaaaaa00000055555555555555555555555555555555ffff0000ffff0000fcfc0000fcfc0000ccccccccccccccccc0c0c0c0c0c0c0c0
  | 1, 9 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000cccccccccccccccccccccccc88888888ffffffff0000000000000000fffffffffcf0fcf0f0f0f0f0fcf0fcf0f0f0f0f000000000ffffffff0000ffffffffffffffffaa00aa00aa00ffffaa00aa00aa00ff00ff00cc00cc00cc00cc00cc00cc00ffffffffaaaaaaaaffffffffa0a0a0a0
  | 1, 10 => 0xffffffffcc00cc00ffffffff00000000cccccc00cccccc00cccccc00cccccc00ffffffffffffffffff00ff00ff00ff0000ff00ffff00ff0000ff00ffff00ff00ff0000ffff0000ffff0000ffff0000ff0000000055ff55ff0000000055ff55ffffff0000ffff0000ffff0000f0f00000aa88aa88aa88aa88aa00aa00aa00aa00
  | 1, 11 => 0xeeaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaaaaa5555aaaa5555aaaa5555aaaa5555ffffffffaaaaaaaa0000000000000000ffffffff00000000fffff0f000000000fffffffffafafafaf0f0f0f0f0f0f0f0ffffffff00000000fff0fff000000000ff00ff00ee00ee00ff00ff00aa00aa00ffffffffeeeeeeee0000000000000000
  | 1, 12 => 0xcc88cc00cc88cc00cc88cc00cc88cc00cccccccccccccccccccccc00cccccc000000ffff000000000000ffff00000000ffff00ffffff00ffffff00ffffff00ff00ff000000ff000000ff000000ff0000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaffffaaaaffffaaaaffffaaaaffffeeeeeeeeaaaaaaaaeeeeeeeeaaaaaaaa
  | 1, 13 => 0xffffffffeeeeeeeeffffffffaaaaaaaa333333333333333333ff33ff33ff33ffaaaa8800aaaa8800aaaa8800aaaa8800ffaaffaaaaaaaaaaffaaffaaaaaaaaaa00000000550055000000000055005500ffff0000ffff5555ffff0000ffff5555aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeeecccccccccccccccccccc000000000000
  | 1, 14 => 0xaaaaaaaa00000000aaaaaaaa00000000eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaaaaa0000aaaa000055550000555500005555000055550000ffffffffffaaffaaffffffffffaaffaaaaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8ffffffff00000000ffffffff0000ffffffffffffaaffaaffffffffffaaffaaff
  | 1, 15 => 0xf0f0f5f5f0f0f5f5f0f0f5f5f0f0f5f5ffffffffffffffffcccccccc00000000ccccccccccccccccccccccccffffffffcccccccccccccccccc000000cc000000ffffffffaaaaaaaaffffffffaaaa0000eeaaeeaaaaaaaaaaeeaaeeaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffffffccccffffccccffffccccffffcccc
  | 2, 0 => 0xaaaaa0a0aaaaa0a0a0a0a0a0a0a0a0a00000000055555555000000005555555500000000aaaaaaaa00000000aaaaaaaaff00cc00ff00cc00ff000000ff000000ff00ff00cc00cc00ff00ff00cc00cc00ee00cc00ee00cc00ee00cc00ee00cc00f0f0fff0f0f0fff0f0f0fff0f0f0fff0ffffaaaa00000000ffffaaaa00000000
  | 2, 1 => 0xaaaaffaaaaaaffaaaaaaffaaaaaaffaaffffffffffffffffffffffffaaaaaaaabbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb22222222222222222222222222222222cc00cc00ff00ff00cc00cc00ff00ff00ff00ff00ff000000ff00ff00ff000000fffffffffffffffffffff0f0fffff0f0333333333333333333333333ffffffff
  | 2, 2 => 0xffffff00ffffff00ffffff00ffffffaaaaaaaaaaaaaaaaafafafafafafafafaaeeaaeeaaeeaaeeaaeeaaeeaaeeaaeecccccccccccccccccccc8888cccc8888ccccffffccccffffccccffffccccffff0000cccc0000cccc0000cccc0000ccccffff0000ffff0000ffff00000000000000ff00ff00ff00ff00ffffff00ffffff
  | 2, 3 => 0xffffffff00000000ffffff0000000000ffffffff55555555ffffffff5555555533333333333333333333ffff3333ffffffff0000ffff00ffffff0000ffff00ffaaffaaffaaffaaffaaaaaaaaaaaaaaaaffcc0000ffcc0000ffcc0000ffcc0000ffffffffaaaaaaaaffaaffaaaaaaaaaaffffff00ffffff00ffffff00ffffff00
  | 2, 4 => 0xffffaaaaffffaaaaffffaaaaffffaaaa0000ffff0000ff000000ffff0000ff0055554444555544445555444455554444aaaa8888aaaa8888aaaa8888aaaa8888aaaaaaaaaaaaaaaaffffffffaaaaaaaaffff00ffffff00ffffff0000ffff000088008800880088008800880088008800ff00ff00ff00ff00ff00cc00ff00cc00
  | 2, 5 => 0x5500550055005500550055005500550011111111111111111111111111111111ff33ff33ff33ff33ff33ff33ff33ff33ffffaa00ffffaa00ffffaa00ffffaa00f0fff0fff0fff0fff0f0f0f0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa000000ffff0000ffff0f0fffff0f0fffff00000000ff00ff0000000000ff00ff00
  | 2, 6 => 0xaaffaaaaaaffaaaaaaffaaaaaaffaaaaeecceecceecceecceecceecceecceecc00aa00aa00aa00aa00aa00aa00aa00aacccccccccccccccccc00cc0000000000000000000000000000ff00ff00ff00ffeeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaaaaaaaaaaa00aa00aa00aa00
  | 2, 7 => 0xccccccccccccccccccc0ccc0ccc0ccc055555555555555555500550055005500aaffaaffaaaaaaaaaaffaaffaaaaaaaa55555555550055005555555555005500ffffff00ffffff00ffff0000ffff000000003333000033330000ffff0000ffffffffffff33333333333333333333333300005555000055550000555500005555
  | 2, 8 => 0xffffffff00000000ffff0000ffffffffffffffffaaaa0000aaaa00003333333333ff33ff3333333333ff33fffffffffffffffffff0f0fffff0f0ffff55000000550000005500000055000000eeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaaccccccccccccccccccccccccc0c0c0c0ccccccccccccccccccccffffccccffff
  | 2, 9 => 0xffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000eeeeaaaaaaaaaaaaeeeeaaaaaaaaaaaaf0f0fcfcf0f0fcfcf0f0fcfcf0f0fcfcaaaaaaaaaaaaaaaaaaffaaffaaffaaff000000000f0f0f0f0f0f0f0f0f0f0f0fff000000ff00ff00ff000000ff00ff00ffff0000ffaa0000ffff0000ffaa0000
  | 2, 10 => 0xffff0000ffff0000ffffffffffff0000ffffffffffff0000ffffccccccccccffccffccccccccccffccff00000000000000005555555555555555aaaaaaaaaaaaaaaa0000000000000000ffff0000ffff0000ffff0000aaaa0000ffffffff55005500ffffffff55005500ffffffaaaaaaaaaaffffffaaaaaaaaaa
  | 2, 11 => 0xff00ff00ff00ff00ff00ffffff0000aaaa0000aaaa0000aaaa0000ffaaffaa00000000ffaaffaa0000000000003333000033330000333300003333ffaaff00aaaa0000ffaaff00aaaa0000ffccffccff00ff00ffccffccff00ff00ccffccffccffccffcccccccccccccccc00000000555555555555555555555555
  | 2, 12 => 0xaaffffffaaffffffaaffffffaafffffffffffffffffffffffafafafafafafafaaaaa00aaaaaa00aaaaaa00aaaaaa00aaccccffffccccccccccccffffcccccccccccccccccccccccccc88cc88cc88cc88f0f0fafaf0f0fafaf0f0fafaf0f0fafaeeeecccceeeeccccaaaa0000aaaa0000fff00000fff00000f0f00000f0f00000
  | 2, 13 => 0xffffffffaaaaaaaafafafafaaaaaaaaaffffffffffffffffaaaaaaaaaaaaaaaaeeee0000eeee0000aaaa0000aaaa0000ccffccffccccccccccffccffccccccccaaff00ffaaff00ffaaff00ffaaff00ff00ff00ffffffffff00ff00ffffffffff33333300333333003333330033333300ffffff00aaaaaa00ffffff00aaaaaa00
  | 2, 14 => 0xffeeffeeaaaaaaaaffeeffeeaaaaaaaacc88cc88cc00cc00cc88cc88cc00cc00ffccccccffccccccffccccccffccccccff00ff00ff00ff00ee00ee00ee00ee0000000000000000003333333333333333ff00ffffff00ffffff00ffffff00ffff000f000f000f000f0f0f0f0f0f0f0f0fffffffffaaaaaaaaffffaaaaaaaaaaaa
  | 2, 15 => 0xffff0000eeee0000ffff0000eeee0000cccccccccccccc00cccccccccccccc00eeeeeeee00000000eeeeeeee00000000ffff3333ffff3333ffff3333ffff333333330000333300003333000033330000ffffffffaaaaaaaaaaaaaaaaaaaaaaaaffffffff0000ffff0000ffff0000ffffcc00cccccc00cccccc00cccccc00cccc
  | 3, 0 => 0xf3f3f3f3f3f3f3f3f0f0f0f0f0f0f0f0ff33ff33ff00ff00ff33ff33ff00ff00ccccccccccccccccccffccffccffccffff00ff00ff00ff00aa00aa00aa00aa000000ff000000ff000000ff000000ff00cc00cc00cccccccccc00cc00cccccccccccc0000cccccccccccc0000ccccccccff11ff11ff11ff11ff11ff11ff11ff11
  | 3, 1 => 0xccccccffccccccffccccccffccccccffaaaaaaaaaaaaaaaaaaaaa0a0aaaaa0a0ff00ff00ff00ff00ff00aa00ff00aa00000000000000000000000000ffffffffffffffffaaaaaa00ffffffffaaaaaa00bbbbbbbbaaaaaaaabbbbbbbbaaaaaaaa55555555555555555f5f5f5f5f5f5f5fffff0000ffff0000ffff0000ff000000
  | 3, 2 => 0x55555555555500005555555555550000f0f0f0f0fffffffff0f0f0f0f0f0f0f0ffffffffffccffccffffffffffccffccffffffffffffffffcccc0000cccc0000aaaaaaffaaaaaaffaaaaaaffaaaaaaff111111111111111155555555555555550000000000000000ffff0000ffff0000aaaaaaaaaaaaaaaaaaaaffffaaaaffff
  | 3, 3 => 0xaaaa2222aaaa2222aaaa2222aaaa2222ffffffff33333333ffffffff333333333333333300000000333333330000000033333333333333333300330033003300f0f0f0f0f0fff0fff0f0f0f0f0fff0ff11111111555555551111111155555555ffffffffffffffff0000000000ff00ff33333333333333333333000033330000
  | 3, 4 => 0xffff0000aaaa0000ffff0000aaaaffffffffaaaaffffffffffffaaaaffffffffffff00ff00ff00ff00ff00ff00ff03030303030303030f0f0f0f0f0f0f0fccccffffccccffff0000ffff0000ffffcccccccccccccccccccccccccc00cc00ffffffffff00ff00fff0fff0ff00ff00ff00ee00ff00ee00ff00ee00ff00ee00
  | 3, 5 => 0xfcfc0000fcfc0000f0f00000f0f00000f0f0f0fff0f0f0fff0f0f0fff0f0f0ffaaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a033223322332233223322332233223322ff00ff00ff00ff00fc00fc00fc00fc0000cc00cc00cc00cc00cc00cc00cc00ccffffffffaaaa8888ffffffffaaaa8888cccccc00cc00cc00cccccc00cc00cc00
  | 3, 6 => 0xffffffffaaaaaaaaeeeeeeeeaaaaaaaacccccc00cccccc00cccc0000cccc0000ffffffff00000000ff00ff0000000000ff00ffffff00ff00ff00ffffff00ff00aa22aa22aa22aa22aa22aa22aa22aa223333ffff3333ffff3333ffff3333ffffccffccccccffccccccffccccccffcccc5500ff005500ff005500ff005500ff00
  | 3, 7 => 0xaaaaaaaaffffffffaaaaaaaaffffffff33333333330033003333333333003300aaaa8888aaaa8888aaaa0000aaaa000000000f0f00000f0f0f0f0f0f0f0f0f0fff88ff88ff88ff88ff88ff88ff88ff88ffffffffccccccccfcfcfcfcccccccccff00ff0055005500ff00ff0055005500f0f0f0f0f0f0fffff0f0f0f0f0f0ffff
  | 3, 8 => 0xff00ff00ff00ff00ff00ff0000000000ffffccccaaaa8888ffffccccaaaa8888cccccc88cccccc88cccccc88cccccc8800330033003300330033003300330033ffffffffeeeeeeeeffffffffeeeeeeeeaaff0000aaff0000aaff0000aaff0000ffff5555ffff5555ffff0000ffff0000aaaaffffaaaaffffaaaaaaaaaaaaaaaa
  | 3, 9 => 0x555500000000000055550000000000ff000000ff000000ff000000ffffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000aaaaffffaaaaaaaaaaaaffffaaaaaaaaf0f0fffff0f0f0f0f0f0fffff0f0f0f0aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0ffffeeeeaaaaaaaaffffeeeeaaaaaaaa
  | 3, 10 => 0xffff0000ffffffccffccffccffccff00ff00ff00ff00ffffffffffffffff00ff00ff00ff00ff00ff00ff00ff00ff0000000000000000ff00aa00ff00aa00ff00aa00ff00aa00cccccc00cccccc00cc00cc00cc00cc00ffffffff55550000ffffffff5555000055445544554455445544554455445544
  | 3, 11 => 0xf0f00000f0f0000ffffffffffffffff0000ffff0000ffffffffffff00000000ffffcccc0000000055555555555555555050505050505050ff00ff00ff00ff00ff00ffffff00ffffffaa0000aaaa0000ffaa0000aaaa0000eeeeccccaaaa0000eeeeccccaaaa00000000aaaa0000aaaa0000aaaa0000aaaa
  | 3, 12 => 0xcccccccc00000000ccccccccaaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ff00ff33ff00ff33ff00ff33ff00ff330000000000ff00ff0000000000ff00ff88888888aaaaaaaa88888888aaaaaaaaf0f0fffff0f0fffff0f0f0f0f0f0f0f0ffff0000f0f00000f0f00000f0f00000
  | 3, 13 => 0x550055555555550055005555555555ffffffffaaaaaaaaffff0000aaaa0000aaaaaaaaaaaaaaaaaaaaaaaaa0a0a0a0cc88cc88cc88cc88cc00cc00cc00cc00ffffffff00ff00ffffffffff00ff00ffaaaa0000aaaaaaaaaaaa0000aaaaaaaacceecceecceecceecceecceecceecceeccccccccffffffffccccccccffffffff
  | 3, 14 => 0xffaaaaaaaaaaaaaaffaaaaaaaaaaaaaa00ff00ff00ff00ff00ff000000ff0000ffccff00ffccff00ffccff00ffccff00aabbaabbaabbaabbaabbaabbaabbaabbffffffffffffffffffffaaaaffffaaaaffffffff00000000fcfcfcfc0000000000000000aaaa000000000000aaaa0000f5f5f5f5f5f5f5f5f0f0f0f0f0f0f0f0
  | 3, 15 => 0x33333333333333333333333300000000ff00ff00ff00ff00ff00ff00ff000000ff00ff00ff00ff00cc00cc00cc00cc00ffffffffffffffffff000000ff000000ffffffffffffffffaa00aa00aa00aa00ffffffffaaaaaaaaffffffffaa00aa00ccddccddccddccddccddccddccddccddffffaaaaffffaaaaf0f0a0a0f0f0a0a0
  | 4, 0 => 0xffffff00ff00ff00ffffff00ff00ff00ffaaffaaff00ff00ffaaffaaff00ff0000ee00ee00ee00ee00ee00ee00ee00ee00ff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333ff00ff00ff00cc00ff00ff00ff00cc00f0f0f0f0f0f0f0f0f0f0fffff0f0ffffcccccccccc00cc00cccccccc00000000
  | 4, 1 => 0xaa00aa00aaaaaaaaaa00aa00aaaaaaaaffffffffffffaaaaffffffffffffaaaa0000000000000000ffffffffff00ff00cccccccccccccccccccccccccccc000000000000333333333333333333333333333333ff333333ff333333ff333333fffffffffffffffffffffffffff0f0f0f0ffffffffccccccccffffffff00000000
  | 4, 2 => 0xffffffffffffffff33333333333333333333333333333333000000000000000033333333ffffffff33333333ffffffffffff000055550000ffff00005555000000550055005500550055005500550055aaaaaaaaaaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff0000000000ff33ff00ff33ff00ff33ff00ff33ff
  | 4, 3 => 0xffff000000000000ffffffff0000cccc0000ffff0000cccc000055555555555555555555000055550000fffffffffffffffffff0fff0fff0fff055555500555555005555550055555500ffffffff00000000cccccccc00000000aaaaaaaaaaffaaffaaaaaaaaaaffaaffff00ff00ffffffffff00ff00ffffffff
  | 4, 4 => 0xffaaaaaaffaaaaaaffaaaaaaffaaaaaacccc000000000000cccc000000000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f30000ffff0000ffff0000000000000000fffffffffffffffffcfcfcfcfcfcfcfceeaaeeaaeeaaeeaaaaaaaaaaaaaaaaaaeeee0000aaaa0000eeee0000aaaa0000aaaabbbbaaaabbbbaaaabbbbaaaabbbb
  | 4, 5 => 0xffffccccffffcccccccccccccccccccc0000000000000000ffffffff000000000000000000000000ff00ff00ff00ff0055555555555555550000000000000000ffffffccffffffccffffffccffffffcc0000000000000000cccccccccccccccceeeecccceeeecccceeeecccceeeeccccffff0000ffff0000cccc0000cccc0000
  | 4, 6 => 0xffeeffeeffeeffeeffeeffeeffeeffeeffaa0000ffaa0000ffaa0000ffaa0000eeeeaaaaeeeeaaaaeeeeaaaaeeeeaaaa44444444444444444444444444444444ffffffaaffffffaaffffffaaffffffaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccccccccccffffcccccccccccc
  | 4, 7 => 0xffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffffffff00ff0000000000ffffffffffffffffffffffffff00ff00ff00000000000000ff00000000000000eeee0000eeee0000eeee0000eeee0000ffff0000ffff0000ff000000ff000000ffffff00ffff0000ffffff00ffff0000
  | 4, 8 => 0xffffcccc00000000ffffcccc00000000ffffffff88888888ffffffff88888888ffccffcc00000000ffccffcc00000000ffffffffffffffffffaaffaaffaaffaacccc8888cccc8888cccc8888cccc8888ffffffffaaaaaaaaffffffff00000000ffffffffff00ff00ffffffff00000000ffaaff00ffaaff00ffaaff00ffaaff00
  | 4, 9 => 0xffaaffaaffaaffaaff00ff00ff00ff00ffffaaaaffffaaaaffff0000ffff0000ffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff00cccccccccccc0000cccccccccccc0000ffccffccffccffccccccccccccccccccffffaaaaffff0000ffffaaaaffff0000ffffffffffffffffffffccccffffcccc
  | 4, 10 => 0x55555555000000005555555500000000ffff0000ffff0000aaaa0000aaaa0000eeeeeeeecccccccceeeeeeeeccccccccffff8888ffff8888ffff8888ffff8888ffffffffffffffff8888888888888888ffffccccffff0000ffffccccffff00000000000000000000aaaaaaaaaaaaaaaaffffffffffffffffaaaaaaaa00000000
  | 4, 11 => 0xffffffffffffffffffffff00ffffff00eeeeeeeeeeeeeeeeccccccccccccccccffccffccccccccccffccffccccccccccffffffffcccc0000ffffffffcccc0000ffaaffaaffaaffaaaaaaaaaaaaaaaaaaffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 4, 12 => 0xffffaaaaffffaaaaaaaaaaaaaaaaaaaaffffffffffffffffffffffffcccccccc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x402c0a00409500c0801c0601540400c02004005
  | 5, 0, 0 => 0x1a0200701809501003064020040e6000180101104001500c080080701817601003020020180060001603410004095010030400100009600004054100040950100302002018056000040400105009500004044020040950000404c08048065000040441000409500c0801c0f0180e60340801c060140960000402c0c004095
  | 5, 0, 1 => 0x20040010000950100302002004176000110400107c0950100d00801000096000040441007809502c03020070181d60000d0201c0180950100b00c020041b60580402c020040960100b0200a018096
  | 6, 0, 0 => 0x402c080700602580001010004310840960000402c10004300258000bc0d0200201809602c0d020070181d025c000100b0402e038096000180100b0080106d8000102d04001038096000040a42c040010258000ac0b0400106c2a6000040a428040060258000100b09c100182660000402c10094010258000100b0901008c0960000402c100881b0258000101000400084096
  | 6, 0, 1 => 0x4040011042102580010020020100180960000402c100043f0258000103e0400106c3d6000180100b0402306d8000101a02002018096000100041b0841f0258000103c0403b06c0960000402c100001e0258000100b008010e80960000b02010038390258000e029020100dc09600004040360d421025800020100183407c096000180100b020330198000c80d04001038096
  | 6, 0, 2 => 0x40f8100040002580002c200400106c0960000001011040010254000104a0400105c0960000402c1006c4902580000c080400605c2a60000b0401b0781f025800010480201011c0960000411808040060258000100b04001114096000041100f0180e0258000a4100184307c0960001801029020100058000100b040310780960000405408040060258000a4080404207c096
  | 6, 0, 3 => 0x402c101341e02580001029020100185860000b040010001f0258000100b15c01038096010030201001800025c000100b09010018566000040200f1540e0258000101915006038096000530201001817025800010520400106c096000040a4510400102580001029020101400960004f0a44e04006025800010100044d0840960000b130100180e0258000102912c10018096
  | 6, 0, 4 => 0x400c080080605d8000100b0406006c096000040a40803c06025800010110400600409600004020100385f0258000100b02006178096000040a4080405d0258000605c0100b0400160100d0200200417025c0006029020100181f60000402c1016c5a02580002c100d83507c0960000402c080480602580002c100043107c096000040a408018590258000580d02010018096
  | 6, 0, 5 => 0x402c4b0406b0258000100b1a80106c09600004044100184302580002c100044d07c09600004020100180e1a580001068020100180960000402c100046702580402c03020020181d70000402c660041b0258000100b0400119409600004044080404202580001029090100040960000402c101900602580001029020630180960000402c10018620258000100b04001184096
  | 6, 0, 6 => 0x200200f0180e0258000104a0400e078096000040a4080407402580001029020730180960000402c081c80602580008008040061c40960100b00c0800801039c0001029020101080960000b138570180e02580400c1904001038097000041c010018430258000100b040011bc096000040a4080406e0258000100b040011b40960000402c100046c02580001008040060d0096
  | 6, 0, 7 => 0x40402306c21025800010100040e1e409600020020101e0170258000bc0d0400610c0960001801011020100198000100b1dc1000409600004020330182102580001029020021080960000402c10004760258000bc0d02010108096000040080106c210258000100b040011d40960000402c1006c1e025800080080400105c096000040200201834025800010290400610c096
  | 6, 0, 8 => 0x180102902010019800128100040e07c096000040a4081fc060258000807e0400605c096000040207d1f00e0258000100b040010c40960100b0200701805025c000600402c240400160000402c081ec0602580400c08064020180e70000402c080cc0102580d0200703c060380970000402c10004000258000100b040011e80960000402c0206c1e025800010290080610c096
  | 6, 0, 9 => 0x40a48704006025800060040a40800806600004218080400602580008008040062140960000402c020d8350258000ac29020100182a6000180bc0d020100198000100b008010c409600004128100044d0258000100b04001104096000040a4080401e02580001013020100188460000b02010018830258000100b0080100009600082034100041b0258000108120006038096
  | 6, 0, 10 => 0x402c100d88d025800020100180e2300960000422c08040060258000102922810018096000040a4080408902580402c030400106c0970000b0402306c1f02580017004040010840960000b020330181f02580001029020120180960000402c100044d02580001029040360180960000402c10004880258000100b09010018586000180100b040010e980002c020041b07c096
  | 6, 0, 11 => 0x40200f1e00e0258000100b040641b80960000425851040060258000100b040602540960000402c0200494025800034080400624c09600004248100041b02580001008040910380960002908008040060258160100b020020180970005c0100b0401e0258000a4080400107c0960000402c020044d02580001029020102400960000402c8f0041b0258000102902010238096
  | 6, 0, 12 => 0x402010108340258000100b090101d0096000201f8100180e0f58000107e03c0603809600004128100041b0258000100b0400127409600004100080400602580400c080080f0180e70100b00c080080606dc0002c9c01c060380960100d0200201805025c00034080400626c0960000402c100d49a0258000102902010264096000040a40826006025800010290201025c096
  | 6, 0, 13 => 0x402c1029c1b2998000104a008010380960000d020a50180e025800010290404210c096000040a408040a40258000100b0400128c0960000402c10004a2025800080080400605c09600004284100041b0258000102928010018096000040400610c340258000104a040010380960000402c100d86b0258001700b0400107c0960009f020100180e0258000100b020100189e6
  | 6, 0, 14 => 0x1801008040060d18000100b040012a409600018010680201001980400c080400105c097000160100b040010258000100b02033018096000040640f0040e0258000100b2a80106c096000040901000421025800010290206a0180960000404408040010258000104a040012a40960000402c100044d1618001700b138100040960002002002018170258000100b040012a0096
  | 6, 0, 15 => 0x2f02010018b0025800060040a410018436000040a4082bc06025800010100043a0840960000402c0208c1b0258000100b040ae00409600018010290201010980d0200201c0605c097000040a40804001025804034080080600009700018010100041b08580002c100041f2b40960000402c240401e0258000107f0041b0840960002902010018ac02580001029020ab018096
  | 6, 1, 0 => 0x180100b0400100180002c240400107c096000040a408040b72d9800010291f810018096000b50100b04001025800010290201008c0960000402c100180e2d18000100b0403a078096000040a408008010258000100b02010038b36000040a40804078025800044080400607c0960002f03408040010258000100b2c810004096000180100b0401b0798002c40412810004096
  | 6, 1, 1 => 0x42f008040060258000100b090102640960001802c100041b07d80008008040060000960000b020102ec0e0258000600402c100d83560000402c0106c590258000600402c1000431602c030200201c06039c001700402c100040960000402c10004ba0258000100b020102e40960000402cb8040010258000100b0400106c58600029020100181f0258000104a04001038586
  | 6, 1, 2 => 0x402c08314060258000100b03c0106c09600004044100040e0258000100b0400e3100960000402c10004c302580002c100043a07c0960005c0100b008010258000104a040013080960100d064020040e025c0001008304c0038096000bf02c102f81b025800010100180e2f409600029020020181f0258000100b0405b06c09600004044100041b025800010290409010c096
  | 6, 1, 3 => 0x402c0803006025800020100181732c096000043280b0400102580001029020100185660000402c103241b0258003200b02007018096000040a40823c06025800010290400106c0960000402c51040010258000600402c100044d6000040a41904001025800010130a4080080660000402c630041b0258000102931c100180960000402c103181b0258000100d04001000096
  | 6, 1, 4 => 0x434c100180e0258000100b040013480960000404408040060258003440801c06038096000040a4080cc06025800080100181710c0960000402c10004d0025800080080400633c0960004a138100180e16180001029020103380960000b020100180e33580008008040171080960000402ccc0041b0258000100b040012540960000400c0803c060398000100b040012b4096
  | 6, 1, 5 => 0x402c330184302580001008040010d009600004020100181402580001011020020180960000402c24040010258000100b020331080960000402c100045a025800010082ac060d0096000040a4080400636180035c0b0400106c096000040a408040d602580001070020100180960002f080080400602580001029354100182660000b04006038d40258000801904001038096
  | 6, 1, 6 => 0x40a410004430258000bc0d020100180960000402c240080102580402c0d0080106c09700004040011d82102580006020020100181760000402c110400102580017004044100040960000402c7f0041b02580006004128100040e6000040a40836c0602580002cda200060380960004f01029040010258000100b3641001809600004040011d4210258000101006c1e084096
  | 6, 1, 7 => 0x1029020aa0180960000402010018de0258000100b21c10018dd6000dc0200f0180e0258000102902002018096
  | 7, 0, 0 => 0x3802c080403705c097000b10103e020100183d70000402010018173940970000402c101b80e10c0970000402c1006c4210c09700004390100180e38c0970000402c08040a406c09700004388080400605c097000b1020100182107c097000040207f018170840970000402010004e1084097000040f8080400633c0970000402c19040010000970000402cd50400106c0970000402010380060840970000402c1037c0606c097
  | 7, 0, 1 => 0x402cec020101080970000402c08040063ac09702c0d0200201c06038098000b1010ea020100180970000402c08040063a40970000402c081fc06384097000b10100b02010224097000040f019040060380970000402c08040e803809700018010080400605c2170000402c0804006194097000040f8100181710c097000040a408090100180970000402c08040e70380970000402c08040e60380970000402c100180e268097
  | 7, 0, 2 => 0x40f0080407c0380970000402c08008063c8097000040f81904001038097000f102c08040060380970000b020100184d07c0970000b040900384307c0970000402010004c20840970000402c08008060140970000402c2404006024267000f00100b02010018097000180100b02010018e17000ef0100b020100180970000402c080400e3b8097000040200f0187c0380970000424808040010380970000402c08040013b4097
  | 7, 0, 3 => 0x402c08040df0d4097000043e00b0400106c097000040a408040063dc0970000b020103d83507c097000040f808040063d43d70002f0103e020100180970000402c081fc0630809700004354100180e0842670000402c08008063d0097000b10100b020102400970000402cec0400610c0970000b0201005c4207c0970000402c081a80606c0970000402c2404006004097000180100b02010018717000f30102902010018097
  | 7, 0, 4 => 0x180100b0201000417700004020103580e0840970000402c08040fd038097000180100b0200f0180e70000402c08040fc0380970004f0100b09010018097000fb0100b0201001809700082034080400633c0970000402c08040fa0040970000402c100041b0243d70000402c08040061b40970000b02010018cf07c097000b102c080400107c0970000402c10018f906c0970008201029020100180970000402c08040e0004097
  | 7, 0, 5 => 0x180100b020100190570000428504040060380970000402c08040c20780970000402d030400606c0970000402c104080605c0970000402c081f40603809701003020190400603809800018010e202c0804006700004021010180e08409700004400080400605c0970000402c08090101080970000402c083fc06038097000b102c20020100180970000402c08040fe038b670000402c08040061bc0970000b0400605c4307c097
  | 7, 0, 6 => 0x4f02c4e0400605c0970000b0400642c0e07c0970000402d0a04001038097000044240803c060380970001801029020100180e7000180100b040060041b70002f02c080400607c0970000402c080400e4200970000402c020384210c0970000402cd5040010382670000402c0823c0641c0970000402c240400610c097000b101052020100180970000b064100040e07c0970000402010018214180970000402d0404006038097
  | 7, 0, 7 => 0x4f010100040e0840970000402c08040061d40970000402c100180e44009700004020100190f0840970010e0102902010018097000b10100b02010264097000b101008040060d0097000180100b02002018c27000b10100b020980180970000b0208f0180e07c0970000b08008040063d40970000b040010381b07c0970000402c08040171400970000402c080410d4300970002b02c08040063082a7000041280804001038097
  | 7, 0, 8 => 0x4f02c4e040990380970000402c08040061d80970000402c08040014180970000402c0801916164097000180103e020100181770000402c100d8063080970000402c10018010e8097000180100b020101b80e7000180100b0201006c42700008040063842107c0970000402c100041b07809700004020020181b0840970000402c08040064540970000402c0804114038097000040201044c0e44809700004444080400605c097
  | 7, 0, 9 => 0x40400103843084097000044700804006038097000b10a408040063dc09700008040063082107c0970000402c100191b10c0970000402c080400605c5870000402c081dc100180970000402c1904099038097000b10102902010108097000180100b0400606c4370000402c081fc0e1080970000402d1a040010380970000403408040061c40970000428408040010380970000402d190201001809700004460100180e45c097
  | 7, 0, 10 => 0x4f0100b0400e0780970000402c7f0180e10c0970000402c080181716409700004034080400105c09700004020100180e1e40970000402c080407806c0970000402c0804089308097000180102902010018097000180100b3b0080400670000402c08040060d0097000040340803c060380970011e0100b020101080970000402010018172c00970000402c080403a108097000040f808040063083d70000402c080400e474097
  | 7, 0, 11 => 0x402c100040e1340970001802c080400605c1f7000040a0100180e0840970011e0100b0400610c0970000402c08040df48409700008040060841f4140970000402c100183a10c0970002b02c080406e0382a70000402c100041b0840970000402d20040060380970000402c080080106c0970011f02c08040060380970000b020103800607c09700004020aa0180e084097000820800804006038097000b1010290400610c097
  | 7, 0, 12 => 0x402c100381e10c0970000402c100dc0106c0970000b02010004c207c0970000402c08040a7038a670000402c0804124108097001230100b0201001809700004488100180e10c0970000402c2902010108097000b10100b280100180970000402c08040780380970000402c100041b07c0970000428408040780380970000402c0804090308097000040b0100040e0840970000402c0804099038587000043e0080407c06c097
  | 7, 0, 13 => 0x402c08040b706cb670000402c082a8010380970000402c290400610c0970000402c7e0400606c0970000402c100040e4a00970000449c080400105c0970000402c080402306c097000180100b020020384270000b080080400630809700004460190400103809700004020100180e4980970000b354100180e07c267000180100b02024040067000b102c08040f71080970000402c08040064940970002b02c080400e1082a7
  | 7, 0, 14 => 0x82034080400606c097000041480804006308097000180100b008060384370000402c100d80e108097000b102c10018f710c0970000402c28040010380970000b020100041f4140970000b020103580e07c0970002b02c100180e10c2a7000b10100b0404210c097000b10100b020102900970000402c0803c0605c0970004a020100180e07c0970000402c080180e4a409700038020100dc0e0840970000402c100192410c097
  | 7, 0, 15 => 0x402c08008780380970004f0100b040890380970000402010019300840970000402c080412f1080970000402c08040354b80970000446019040060000970000402c08040f91080970000402c7e040060380970000402d2d0400606c0970000402c08040230380970000402c0818c0605c097000044b00b0400106c0970000402d2b0180e10c09700004020100192a0840970000402c08008060000970000402c2c0400e078097
  | 7, 1, 0 => 0x402c100192f10c0970000402c10018f910c097000040a4080400605c0970000402c4e0400106c0970000402c08041340380970000402c100180e4cc267000a1020100180e07c097000040207f0040e0840970000402c1024001038097000b10100b0206a0180970000402c08041320180970000402c0804099308097000040f8080400e1083d70000b020100181f4180970000402d310401b108097000080400e1082107c097
  | 7, 1, 1 => 0xd020100181707c0970004f02c100040e07c097000180100b0207f0180e70000402c102240e10c0970000425829020100180970000402010018174e00970000402c102401b10c0970000402c08040064dc0970000402c104d80106c097000040f8100180e10c3d7000100180e10c2107c097000043e0080087c0380970001801008040010382170000402c08008060c40970000412808040061340970000402c100040e4d4097
  | 7, 1, 2 => 0x402c08040014c00970000402c08040064f8097000180100b020100183a70000402c08040064f40970000402c08040064f0097000044ec080400605c097000040f80b0400106c0970000402c080406e05c09700004020100180e4e80970000b020020181b07c0970003e080080400605c0970000420408008060380970000b020100180e32c097000182c4040a4080400670000402c08040014a80970000402c080400e4e4097
  | 7, 1, 3 => 0xb080080400e108097000040201003850084097000b102c08040062b00970002f034080400605c0970000402c102400e10c0970004f138100180e0840970000402c0803c060140970000402c104d8010380970002b01029020100180970000402c7e00806038097000040a408040061f00970000402c080093f0380970000402c0800823038097000184780402c08040067000043e0280407c038097000040f82804006038097
  | 7, 1, 4 => 0x4f0100b040011340970100b00c080400606c09800127020100181707c09700118064100180e07c097000bf02c08040370380970005c01008040060840970000402010019420840970000402c08009410380970000402c10004be06c0970000402c02018f910c0970008203408008060380970000402010018f5084097000180100b020100381e70000b040010384307c0970000001008040060d00960000402c0804140038097
  | 7, 1, 5 => 0xb0a0100180e07c0970000402c08008060394670000402c080400e5140970000402c0851006038097000182c40402c08040427000b101008008060840970000402d31090100180970000402ca0040063080970000402c080400650c097000180100b020100192470000b020aa0180e07c0970000402c190400106c09700004148080400e108097000180100b0a4080400670000b080100180e10c09700000010100041b084096
  | 7, 1, 6 => 0x182c40402c100184370000402c080400652c097000b10100b020af0180970000402c080181d1640970000402c080180e5280970004f02c4e040010380970000b524100180e07c0970000402c0823c0606c09700004148100180e10c09700004020100180e0845870000001029020101080960000b0b0100040e07c097000040a408040060d40970000452008040060380970000b020100180e51c097000182c40b02010018f77
  | 7, 1, 7 => 0x402c08008171080970005c0100b020100040970000402c08040015080970000402c100041b0242a700000010290400610c0960014f020100180e5380970000402006038590840970002f0100b02010018097000180100b040360180e70000402c080414d0180970000402c08530060380970000402c103084210c0970000402c08008061340970000402c08040013d40970000402c08040a43080970000402c022400e10c097
  | 7, 1, 8 => 0x180100b4c4100181b700004548080400603809700018020100180e0841f70000402c080080633c097000b10100b02002004097000180100b020100192f7001510100b02010018097000180100b02010018f970000402c08008f60d4097000000100b0401b078096000045400b0201001809700020020100180e05c097000b10100b020101e0097000081fc060382107c0970000402c102640e10c0970000402c100190b038097
  | 7, 1, 9 => 0x402c105640e10c0970000402c080400656009700004020100180e55c0970000b020100192a07c0970000402c081a8063080970000402c08040010385870000402010018e1084097000180100b020102240e7000b1010f8020101f00970000402c020181710c097000c80100b0200201809700156020100180e3940970000402c08008062500970000402c08041550380970000402c08008330180970000402c0804006551537
  | 7, 1, 10 => 0xf30100b090100180970000402c08040065840970000402c08580060380970000402c08040f41080970000402c100180e57c0970000402c08040783d40970000402c08040065780970000b020100193007c0970000402c0803c06074097000b102d5d0201001809700004020100187108409700004020101f00e5700970000402d5b02010018097000040a408040f60180970000414808040062140970000402d5a04001038097
  | 7, 1, 11 => 0x402c100196510c0970000402ca00400e1080970000402c08041640380970001802c08040010381f7000040a40d02010018097000040201000417084097000b10100b020102dcb67000b10100b1f8100180970002f0100b02002018097000040200f0180e084097000b10100b0201008c0970000402c0804163038097000180100b020102400e700004021620180e0840970000402c19008010380970000402c080040e164097
  | 7, 1, 12 => 0x822c40d020100180970000402c080405b038097000043880804006084097000b102c080400607c0970003801029020100180970000402c081fc0605c0970000402c080400138409700004020630180e0840970000402c08040e0018097000041202902010018097000000100b04001000096000320100b040010380970000402c08040ce0380970000402c020040e06c0970000402c10018f410c0970000402c0859806074097
  | 7, 1, 13 => 0x402c080cc060380970000402c08040065b40970000402c080416c0380970000402c08040011c40970000402c08040065ac0970000402c08040f62340970000402002018e10840970000402cd50400606c267000bf02c08040be0380970004f02c100180e5a80970000402010018214140970000402c080400e5a4097000045a00b020100180970000402c080400659c0970001802c20020100180e70000402c08040fa018097
  | 7, 1, 14 => 0xf00100b0400610c097000000100b040010c40960000b020100385007c0970014f020100181707c0970000434408008060380970000402c0803c010380970000402c085bc020180970000402c08040d606c0970000402c080416e10953700004040060041b0840970000402c7e040063d409700004128080400606c0970000d02010018170242a700004080080400605c09700004020c100806038097000044600b0400106c097
  | 7, 1, 15 => 0x60040a408040066000040a408040061080970000402c08040c6038097000045c8100040e0840970000402c102dc0106c0970000402d2d0400e1400970000402ca0040061680970000402c102900e10c0970000402c080180e5c40970000b02010018f507c097000180100b020103084270017002c20020100180970000402c08040170780970000402002018c2084097000000100b040360d40960000449c2902010018097
  | 7, 2, 0 => 0x402d75040010380970000402c08040014140970000402c08040d60380970000402c105d0060380970000002c100041b07c09600004020101b80e084097000041280804006038097000040201006c42084097000043880b02010004097000b10100b0409010c097000180100b020102640e70005c02c080400607c0970000b020100194207c0970000402c0818c010380970000402c080400e5ccb670000402c100196e10d537
  | 7, 2, 1 => 0x402c08404060380970004f0104a040010380970000402c100181b078097000040400606c43084097000040a408040010380970000402c08040903e4097000180100b020020181770000402d77020100180970000402c080417603809700004284080400606c0970002b02c080400605c2a7000180100b04006308437000b102c080080607c0970000402c100041b0242670000402c08008e00180970000402c081a80e108097
  | 7, 2, 2 => 0x40a408040060d0097000040a4d502010018097000b10114802010018097000043b008040060840970000402c08008013080970004f0100b0400106c09700004020100180e5e40970000402c0804006418097000040f808040061c409700004020105e00e0840970000402c6a0180e10c0970000402c08040c90380970000402c08040783080970004f02c4e040061340970000b020100180e07c587000040a408040065b8097
  | 7, 2, 3 => 0x402c100197a10c097000180100b02010018f47000041280800806038097000080400605c2107c097000040f8080400105c097000b10100b064100040970003e08008040060383d7000040f80803c06038097000b102c080417d018097000043e0080407c3080970000b020060385907c097000045f0080400e5ec0970000402c080400628c0970000402c100d80605c0970000402c080417a1080970000402c100043b06c097
  | 7, 2, 4 => 0xb10100b0400106c0970000402c08040061345870003802c08040e00dc0970005c02c08138100180970000b02010018e107c0970000402c100041b10c0970000402c080408905c0970000402d80040060380970000402c08040062a0097000045fc08040060380970004f0100b040010380970000402c08008d60380970000402c08330010380970000402c080417e0380970000402c080400643c097000040f8080400605c3d7
  | 7, 2, 5 => 0x402c0804185038097000b101152020100180970000402c08040b7308b670000402c100041b024b67000000100b040011340960000402c7e040063080970000402c100040e6100970000402c100191510c097000045c8100180e60c0970000402c08040233080970000b020106080e07c097000b10100b0208f0180970000412808040062a40970000446019040d60380970000b020106040e07c0970000402c080081d108097
  | 7, 2, 6 => 0x40a408040060243d70018b0100b020100180970000402002038420840970000402c08040066280970000402c082a80606c0970000402c10018010000970000402024040060840970000402cec02010004097000043e029020100180970000402c08008066240970000462008040060380970000b020100187107c0970000402c0861c0e1080970000402d8604006038097000b10100b0201001856700004460190400606c097
  | 7, 2, 7 => 0xb00c08040060382a70000402c08040066400970000402c080418f0380970000402c100040e10c0970000b0200f0180e07c0970008203408040063080970000402c280400606c0970000402c080409005c097000160100b020100180970000402c020181d10c0970000402c0800806638097000040201903c060380970000402d8d040060380970000402c08008064180970000b020100180e6302a70000402c0801c06074097
  | 7, 2, 8 => 0x402c10018010c4097000e202c080400607c0970000b020630180e07c0970000402c0804194038b670000402c080400664c0970000402c0804000108097000180100b0400e1084370000402c08040066480970000402c4a040010380970000400806038430840970000402c08040f61ac0970000402c082bc0e1080970000b020100041707c097000040f8080407805c09700004644080400605c0970000402c2c0400106c097
  | 7, 2, 9 => 0x5208008040060380970000402c0809010004097000040a408040061ac097000b10100b02010338097000040207f0181b0840970000402c7e040062540970000402caf0180e10c0970000b021960180e07c0970000402c28040060380970000402c100d8060d4097001950100b0400103809700004034080080605c0970004f0100b00801038097000823880d020100180970000b080080400605c0970005c0100b0400106c097
  | 7, 2, 10 => 0x402c08040d64a8097000d702c08040010380970000402c08040311080970000402c080400e6600970000402c10240c210c0970000402cd5040064c026700004148080400605c09700018010080400606c21700029020100180e07c0970000b020100181f2b40970000b040060041b07c0970005302c08040060380970000402d49040060380970003802c080403706c0970000402c080400665c0970000402c100180010c097
  | 7, 2, 11 => 0x402c08040ae0180970000402c080409905c0970000402c080419f1080970000402c08041321b80970019e02c080400e6740970000402c080400e6700970000402c0866c06038097000040f87e0400605c0970000402c020040e10c0970100b03408008060740980000b02002018c207c097000b10100b020330180970000402c08040066680970000402c08040060399970005c0100b040010380970000402c101e00e10c097
  | 7, 2, 12 => 0xb020020181f4140970000402c7e0400e1080970000402d2d0401b108097000b10100b354100182670003e020100181707c0970000402da1008060380970011e01008040060840970000402c0809c100180970000402da0040060380970000449c080080605c09700004020100183a084097000043e0101f00e10c0970000446019008060380970000402c100183110c0970000b020101b80e07c0970000b0201006c4207c097
  | 7, 2, 13 => 0x1a601008040060840970000402c190400130809700082034080400e1080970000402c100180e6940970000402c1008c0e10c09700004020100381e0840970000402c080180e690097000b10100b020103580970000402c082c81001809700004020100180e68c0970000402c08041a2038097000b10104a020100180970000b0400606c4307c0970000402c2c00801038097000180100b020100041b70000402c2800806038097
  | 7, 2, 14 => 0x402c10018011340970000402c08040010e80970000402c102400e6a80970004f1284e04006038097001a90100b02010018097000180100b020020181d7000040201001924084097000040a40804006084097000b10100b02010018d87000b101029020100040970000402c08041a80380970000402c081fc0103809700004020100180e69c0970000b3b0080400607c0970000402c103e44210c0970000402c102dc0e10cb67
  | 7, 2, 15 => 0x402c081a8066b40970001801008008060382170000402c19040d6038097000040a4080400607c0970004f02c4e0400606c097000b102010018f70840970003802c08008370380970011e0100b020100040970000402c080400e6b00970000402c0823c0630809700082034100180e10c0970100b03408008010380980002b020100180e0842a7000b101008040420840970000402c7e040600380970000402dab00806038097
  | 7, 3, 0 => 0x402c100193d10c09700004040360180e0840970000402c080404d1080970000402ca00400605c0970000404c29020100180970000402c4b040060380970000402c086bc060380970000402c08008064a8097000b10101001843084097000040a408040060dc0970000402c086b8060380970000402c10408060380970000402c100193710c0970000402c080401b140097000520340804006038097000b1010a102010018097
  | 7, 3, 1 => 0x453c080400605c0970000402c08041b10380970000402c2902010004097000b10100b020db0180970000b020020384207c0970000446019040064a80970000402c08040e705c0970000402c03020020180e7000b10117f02010018097000180100b020100180070000402c08008064c00970000402c08040066c00970000b020240400607c0970004f2c40402c100040970002f0102902010018097000b50100b02010018097
  | 7, 3, 2 => 0x402c100381e140097000044c4100181b084097000000104a040010380960000402c100184d10c0970002b02c08040010382a7000180100b020101e00e70000402c08040cf1080970000402c100d80106c0970000402c08041b310809700004020100192f084097000043e0080400e6c80970000402010018f90840970000412808040060385870000402c08040220380970000402c08040014900970000402c080400e140097
  | 7, 3, 3 => 0x402c103d83510c0970000402c08041b603809700000080080400605c09600004020102240e0840970005c0100b020100180970000402c1005c4210c0970000b008060384307c0970004f02db5040060380970000402c08040062e80970000402c08040a405c097000180100b020020040e70000402cb802010018097000046d0100180e0840970000402c080400606c587000b102c08040013dc0970001848c0402c08040067
  | 7, 3, 4 => 0x4020102400e0840970000402c086e8020380970000402c086e410018097000b10111806410018097000040a408138100180970000402c100d8065b80970000402c100d8010380970000402c086e0060380970000402c08041b70180970000402c080181b164097000040a40804006024dd700018010f8020101f00e70000402c10018cf10c097000b10100b0400110c097000180100b0201001831700004284080407c038097
  | 7, 3, 5 => 0x402c080080e140097000040f808040010383d70000402d310400106c097000180100b0201008c0e700004044080400606c097000b10100b0a01001809700008040010382107c0970004f02c4e008060380970000402c081a80605c0970000402c08040014bc0970000402dbb04001038097000040f0080403b0380970000402c08040013e40970002f0100b020101080970001802c080400606c1f7000b10100b020aa018097
  | 7, 3, 6 => 0x412808040063080970100d0201900806038098000043e0080407c4900970002f0100b0400610c097000040f80804006490097000b10a4080400607c09700020020100180e084097000040f829020100180970000b0207f0180e07c0970000402c08008063d40970004f0100b040010385870000402cd5040063082670000402c080180e6f00970000402c0823c0e108097000180100b1f8100180e7000b10100b0b010004097
  | 7, 3, 7 => 0x404408040060380970000402010019c0084097000180100b040063e44370000402c8f0180e10c0970011e02c080400607c0970000b02010019bf4140970000402c080400e6f8097000182080d020100180e70000402c08040d63080970000428408040066f4097000000100b0080106c0960000402010384420840970000b020100183a07c0970000402c100040e38c0970000402010018170840970005c0100b02002018097
  | 7, 3, 8 => 0xb020100381e07c097000040201030842084097000000100b02033018096000040400638443084097000182c404020100182170000402c100040e710097001c301029020100180970000402c08040067080970000403408040060000970000402c0804182038097000382c40b020100dc0970000470408040063080970000402c08041810380970000402c0804006384097000b1010081fc060840970000402c0803c0606c097
  | 7, 3, 9 => 0x180100b040900384370000402c08040e01080970000b020100192407c097000000100b0402306c0960000b0a4080400607c097000040a408040060255370000b08008040010380970000402c08041c503809700004284080400630809700004020102640e084097000040a408064100180970000402c280407c0380970000402c080400e1240970000402c0818c0606c097000040f808040780383d70100b0200703c06038098
  | 7, 3, 10 => 0x402dc70400606c097000180100b020103d8357000041480804001038097000043880b020100180970004f0100b04001308097000180100b0201005c4270001802c08008060381f7000b1010080400669c0970000402002018170840970000402c08040a7038b67000040a4080400606c097000047180b020100180970000402c0814410018097000180100b020100184d7000b102c080404207c097000040400630843084097
  | 7, 3, 11 => 0x1029020100040960000402d310402306c0970000b040360180e07c0970000402c0800806724097000040a408040060242a7000820100b0400106c097000040a40804006418097000047200b020100180970000402c0800806384097000041281001801038097000b102c100184307c097000180100b02010018cf7000182c40402c08040017000043280b020100180970000402c103800610c0970000402c2404001038097
  | 7, 3, 12 => 0x402c080407805c0970000402c10004c210c097000b10100b12c100180970000b020100192f07c0970000b02010018f907c0970000402010019cb0840970000b08008040780380970000402cd50400e10826700004021ca0180e0840970000402c08008061c40970000402c105b00e10c097000040f87e040060383d7000040a408040060380970000402c100196b10c0970000402c080406e06c097000180100b0400605c437
  | 7, 3, 13 => 0xb10100b020101400970000402c080406e0380970000b020102240e07c0970004f2c40b138100180970000446019040063080970000402c080080105c097000180100b064100040e700004064100180e7380970000402d72040010380970010e0100b02010018dd70000b020100180e735cc70003e020100180e07c3d7000dc02c08008060380970000b4c4100181b07c09700004128080400e1080970000402010018f4084097
  | 7, 3, 14 => 0x402c2c040013080970000402c08008064140970000402c08330060380970000402c103580e10c0970000402c2804006308097000180100b040010381b7001d10100b0201001809700004128100180e10c0970000402c0804006740097000043880b0200201809700004280100180e084097000043e0080407c05c097000040f8080400605c0970000402c080400673c0970000402c082a806308097000180bc0402c08040067
  | 7, 3, 15 => 0x402c0804178038097000180100804006384217000040a408008060380970000402c020180106c0970000402c10240f910c09700004284080400e108097000040a408040060248470000b02010018f74180970000402dd3040010380970000b020102400e07c0970000402c08041d20380970000402c100181b10c0970000402c08040424180970000402010018e9084097000040207f018e10840970002f0340804006038097
  | 7, 4, 0 => 0x4020100181775c0970000402c08040740380970000402dd6040010380970000402c100180e755d470000402c08040b705cb670000402c100040e0e80970000402c7e0400605c097000040400e1084308409700004020102900e0840970000402c08040063480970000402c080402305c0970000402c08040013d00970000402cec020100180970000402c103d8360d40970000b0807e04006038097000bf0100b0400106c097
  | 7, 4, 1 => 0x82034080400605c0970000402c080081b1080970001801008040063082170000446029020100180970000402ca0040010380970000403408040171080970003802c080403730809700004284100180e10c0970000402c1037c0106c097000040207f018c20840970000402c08041d90180970000402010018e1760097000b10100b0201001858700020020190400603809700004020100196e0855370000402c1001843418097
  | 7, 4, 2 => 0x1dd02c080400603809700004034100181710c0970000402c100182306c09700052020100180e07c0970000402d860400e1080970004f02c4e04006038587000043e008040780380970000402c0804060038097000040f019040010380970000402c0800806770097000040f8080080605c097000b10100b0200616409700004034080400633c0970000402ddb040060380970000402dda020100180970000402c080086e038097
  | 7, 4, 3 => 0x402c08040015b9537000000a4080400607c0960000402c08780060380970000402c080180e77c0970000402010018177780970000402c08090100180970000b020103084207c097000040a408040b7018097000182c40b020100181f70000402c020181b10c0970011e02c08040064180970000402c1904006038587000180100b02010380067000180100b0400106c0970000402c080418a108097000040206a0180e084097
  | 7, 4, 4 => 0xb040063084307c0970002f0100d02010018097000180100b02010004c270000402c102401710c0970000402c100040e78c0970000402c082a80e1080970000b02010019e207c0970000449c080401710809700004460190400e108097000001700402c100040960000402c0819801038097000040341904001038097000040a408040060242670000b020102640e07c09700004021e10180e0840970000402cec02002018097
  | 7, 4, 5 => 0x4f01029020100180970000402c081a8010380970000402c0804006794097000b14000b020100180970000449c100181710c097000040201001875084097000b10100b0200f0180970000402de40400603809700004020100041b0840970000b020020181707c0970000402c280400e1080970000b020101081f4140970000402c4400806038097000040a4080400600409700004020100197a084097001c30100b020101ac097
  | 7, 4, 6 => 0x402c0800806518177000040201001876084097000b10100b020630180970000402c1102010018097001eb0100b040010380970005c01011020100180970000b02010019ea07c0970000b0400610c1f414097000180100b020103580e70000402c107a40e10c0970000b020107a00e79c0970000402c081fc0606c097000180104a020100180e70000402c080400624c0970000402c08040067980970000402caa0180e10c097
  | 7, 4, 7 => 0x402dee02010018097000040a4080400610c09700018010080400e1082170000402c08008067b40970000b02010018f407c0970000402c08040015e8097000040207f038420840970000402c08040c2140097000b10100b090100040970000402c08041ec0380970100d0200203c060380980000402c08040991340970004f02c4e040063080970000402c08090020180970100b034080080606c09800004020020181d084097
  | 7, 4, 8 => 0x402c0823c0605c09700018010100180e10c2170000b020100181f7c40970000b280100180e07c09700004020af0180e0840970003802c100dc0e10c0970000402c080412a108097000041fc0603843084097000040a40804006024b670000402c080400626c0970000402c087c0063080970000402c080401b0780970000402c08040067bc0970000402c0800855038097000180100b020100190670000402c190400105c097
  | 7, 4, 9 => 0x402c100192a10c097000180100d020100181770000402c1029c0106c0970001813c0402c100040e7000040a42c020100180970002b02c080400606c2a70000402c0804006308587000b10100b020101b80970000402c08008010740970000402c08040067d00970000402c08040250180970000b3680800806038097000047cc080400605c0970000b021f2008060380970000402c0804130108097000040201001800084097
  | 7, 4, 10 => 0x402c08041f90380970000402c08018c21640970000b0400e1084307c0970000b020102900e07c0970000402c087e006038097000045c00b0201001809700004020020040e0840970000402c100193010c0970000402df702010018097001a60100b02010018097000180100b020020181b70000402c100180e7d80970000402c080400e07809700004020101e00e0840970000402df504001038097000040b40804006038097
  | 7, 4, 11 => 0x180100b040010384370000402cd5040890382670001802c08040063081f7000044ec19040060380970000402c082bc010380970000402c100040e140097000b101029020020180970002b0100b0400106c0970003203408040060380970000402c100d80606c0970000402c101f00106c0970000402010018310840970000402c0815006038097001fa0100b020100180970000402c29020100180970000b020100196e07d537
  | 7, 4, 12 => 0x4f02c4e0400e1080970000b0206a0180e07c0970000402c10019fd06c0970000402dfc04006038267000180112702010018177000040f8080400606c3d70001801118064100180e70005c0100b04006004097000080400606c2107c0970000402c10005fb06c0970000402c87040060380970011e0100b02002018097000180119102010018177000b10100b020101d00970000402c08040010000970000402c08008060e8097
  | 7, 4, 13 => 0x402c08804060380970002f02c0d020100180970000402c08040f51080970000402010018410840970000402c080080e078097000180100b0a0100180e70001802c080400607d0570000402c08042000380970000402c080400e7fc0970004f02cec1381001809700004020102dc0e084b67000041f8100180e0840970000402c080408906c0970000402c100d8060380970000402dfe04006038097000040201008c0e084097
  | 7, 4, 14 => 0x402e020400603809700004040063e443084097000043a808040064180970000402c08040360d40970000402c08008064900970000402c100385010c0970000402c106c40e10c0970000402c29020020180970005c0100b020101080970000402c08041421080970000402c0803c063080970000402c08040010c40970000402c08040064bc0970000402c08040063e4097000180100b0b0100040e70000402c2c040010e8097
  | 7, 4, 15 => 0x5c0100b0400610c0970000402c100194210c0970000b020100041b07c0970000402cd50400605c2670000402c100180e8100970000402c0818c06308097000b102c08008063dc097000043a808040060380970000402c08040890380970000402c10018f510c097000b10100b020021080970000b020100197a07c0970000402c080409006c0970000402db4040060380970000402c08294060380970000b020100dc0e80c097
  | 7, 5, 0 => 0x40f808040060000970000402c08040d605c0970000b080080400606c097000b10100b0080610c0970000b138100180e78c0970000402c28040064900970000402c7e040010380970000001011020100180960000481c0b040010380970000402c28040060c009700004128080400605c097000180e00b020100dc0e70000402e06040010380970000402c100180e8140970000402c080400e10858700018010081fc06038217
  | 7, 5, 1 => 0x82034080400103809700004020100184d0840970000402c080400e82c097000040409003843084097000180100b020100192a70000402c080400e8280970000402c100180e10c5870000402c08038421640970000b020020181d07c09700082020100180e2c0097000040a408040063080970000402c020d8060380970020902c0801c060380970020802c080403703809700004020100180e75c3d70000402c0804090038097
  | 7, 5, 2 => 0x4020103d8350840970000438829020100180970000b08008040060380970000402d310080606c0970001802c080400e1081f70000402c103d80106c097000040201005c4208409700008008060382107c097000040f00b0400106c097000180100b020100193070000402c08008064bc09700004148080400606c097000040a408144100180970000402c08008063e40970000402c10004f910c0970000400c080400605c097
  | 7, 5, 3 => 0x402c100040e45c0970000b0201001a0f07c0970000b020af0180e07c0970000402c0815c060380970020e01029020100180970000402c08040e11080970000402c08008890380970000402010018cf084097000b1010080400108409700004284080400605c0970000402c080406e3080970020d0100b020100180e70000402c100041b024a670000412808040990380970000402c080420c0380970000402c060385910c097
  | 7, 5, 4 => 0x402c08008064580970000402c10018e110c0970004f0100b0400105c097000000100b090100040960000402c0d0400106c0970000b020100181f848097001eb02c100180e8440970000402c08040711080970000b020100180007c097000b10100b0207f01809700004021440180e0840970001802c100180e10c1f70000402c100180e8400970000402c7e04078038097000040400605c430840970000402c080409906c097
  | 7, 5, 5 => 0x402c080409903809700004020100180e0d00970000402c08260060380970000b020020040e07c0970000402c100187110c09700004064100040e0840970000001029020100180960000402c0803c0e108097000380100b0400106c0970000402c10019c210c0970000402ca00405b0380970000402c08260064180970000b020101e00e07c0970000402c100181b84c0970000402c08040011340970000402c0800890038097
  | 7, 5, 6 => 0x4040010381b0840970000402c0f0180e10c0970000b0800800806038097000043880b02010108097000b10100b020100780970000b040010381f4a00970000402c0818c0e108097000f8020101f00e07c0970001813c0b138100180e70000b020100183107c0970000402c080400133c097000040a4080400611c0970100b0200201c0605c0980002f01008040060840970000402e1402010018097000040214c0180e084097
  | 7, 5, 7 => 0x402010018e105c097000040a531020100180970000402c630180e10c097000181700402c0804006700004460190400605c0970000b860100180e4a00970000449c0b0400106c0970000402c080400e85e167000180100b02010018f570000402c02200010380970000402c100041710c0970000402c08040424140970003802c080400e854097000040208f0180e0840970000402c10018f94d4097000180100b02010038507
  | 7, 5, 8 => 0x182c40402c080080670000b1f8100180e07c097000000bc0d020100180960100b00c08040010380980000b0201008c0e07c0970000402c10018434140970003802c080421a0380970000402c08040068640970000402c082a80605c0970000402c9c008060380970000481c1904006038097000000600402c100041b6000b10ac0b020100182a7000040a4080400e108097000043880b0400610c0970000402c100041b108097
  | 7, 5, 9 => 0x1029020020180960000402c100181b6a80970000d020100180e87c0970000402c2c0400105c0970002f0100b020100040970000402ca00400606c09700004878080400605c0970000402c08728060380970000402c08040068740970000402e1c200060380970000402c08008c2108097000b10100b21c100180970000402c280400605c0970000402c080400686c0970000402c190400e0780970000b020102dc0e07cb67
  | 7, 5, 10 => 0xb040063e44307c0970000402c0823c010380970000402c100056e06c0970000402c100381b078097000000100b040010e8096000b10100b040360180970000402c08040063d009700004020100180e77a2470000402c08008990380970000402c08040894c00970000402c0888cc00380970000402c0804001888097000040a4100180e10c0970000402c08042210180970000402c08040068800970000402c080400672c097
  | 7, 5, 11 => 0x402c08894060380970000402c02018c210c09700004020105900e084097000040f80804017108097
  | 8, 0, 0 => 0x100b89c08040060380980100b020100180e5700980100b02010038351080980e00402c08040063080980100b020020180e07c0980100b0201001a260380980100b020104d80606c0980100b020107a00603809801008040063840e0840980000402ca0040060380972c40402c08040060243d80100b020100180e73409802c08040060040e07c0980112c02c08040060380982c4043e00b020100180980100b0340804006308098
  | 8, 0, 1 => 0x100b021b5040060380980112702c08040063080980100b020100180e79c0980100b4b4080400e1080980000402c08040065b95370100b020104d8060380980100b020100190d0380980000402c100384210c0970000402c08040a40380970100804006038c20840980100b040060383510c0980103e02c080400606c098010e202c0d020100180980100b02002018370380982080402c080400605c09813c0b020100180e07c098
  | 8, 0, 2 => 0x4020100181b08409713c0402c08040061340980600402c08040060381780100b020100189903809802c08040060381f024b680100804006038213940982c40b020100180e07c098010f802c080407c0380980100b0201001a28038098000180100b02010018c270100b02010018c21080980100b020103800603809802c08040060384307c0980100b020105f4060380980100b020100180e8440982c40402c08040061ac098
  | 8, 0, 3 => 0x100b02010018be03809813c0b0204e040060380980100b020100180e75c09802c2c020100180e07c0980100b0204e0080603809870c0402c08040060380980100b020100196e3080980100b020100040e3080980100b0201001a2a0380980100804006038217600980100b020100180e6c80980100b020103d80e1080980100b02010018fe0380980000402c081a8060380970100b020108a4060380980100b020190400606c098
  | 8, 0, 4 => 0x2c40402c08040060840980100b034100180e10c0980000402c080400106c0970e00402c080400e1080980103e02c08008060380980100b020100181b0242a80602b0100b020100180e82080b03408040060380980100b020100180e5500980000402c08040065e80970600402c08040061f00e80100b034080400e1080980100b35408040063080980122b02c08040060380980100b0201003a171080980100b040f60180e10c098
  | 8, 0, 5 => 0x180100b020100384270100b02010018c20262c800004020020180e0840970600402c08040060383582c40402c08040060dc0980100b02010018c20243d80112702c080400e108098010f802c08040063080980100b56808040060380982c40402c080400607c0980000402c08008060740970100b020100180e4180980100b020100180e7780980e00402c100180e10c09801131020100180e0840980600402c080400605c098
  | 8, 0, 6 => 0x13c0402cd5040060380980100b020105b80e1080980100b4c408040010380980000402c08040060000970c80402c08040060380980100b020100180e674098000180100b040060384370100b040060384210c0980100b020020180e06c0980100b02010290060380980000402c082bc060380970100b02010019bf0380980112702c100180e10c0980100d020100180e05c0980100b0222d040060380980100b0201900806038098
  | 8, 0, 7 => 0x100b020108bc060380982c40402c0813810018098000043e0080407c0380970000402c08040060c40970600402c08040f60180e80100b040065b80e10c098060048b80b020100180e82c40402c0804006024dd80000402c080080103809702c0804006038c207c0980111802c080400606c0980100b354080400e1080980000402c08040780380970111802c08040d60380980100b020100180e7540980117c02c080400e108098
  | 8, 0, 8 => 0x100b020100181b0242680600402c0d020100180e80100b5d408040060380980123302c08040060380980000b020100181b07c0970100b020100180e80c098011f302c080400603809802c08040060381f4140980100b020108c8060380988c40402c080400603809820804020100180e0840980123002c08040060380980100804006038f708409801172020100180e0840980100b020102dc0606c0980100b354100180e10c098
  | 8, 0, 9 => 0x10f802c100180e10c09813c0402c080400606c0980100b021c7040060380980008203408040060380978200402c080400603809813c0412808040060380980100b020100180106c098060380100b020100180e80100b02010038420243d80100b02010018c28d00980000402c08040b7038b670000402c7e04006038097010f802c080400e1080980100b02010018e10840982c4040f80b020100180980000402c0804023038097
  | 8, 0, 10 => 0x600449c0b020100180e80100b02010018c207c098000b101008040060840970103e02c08040063d40980100b4c408040230380980600402d91020100180e82080402c08040010380980100b020100040e3dc09870cb10100b020100180980ac0402c080400605c0980100b04006038430243d80100b02010018c20840980100b020100187c05c0980100b8d808040060380980000402c10018f910c0970100b020108d406038098
  | 8, 0, 11 => 0x100b020100181b024b680000402c08040061340970100b020022dc060380980000402c102400e10c0970100b020100180e61009802c08040060381f5380982c40402c080400606c0980100b020100181b10c0980100b020100183b03809802d31020100180e07c0980100b02010018373080980600402c08040060384282c40402c08040060255380100b040f60d8060380980111802c08008060380982c40402c0806410018098
  | 8, 0, 12 => 0x100b02002018010380980600402cd5020100180e806004020100180e0840980100b0b0080400606c0980000402c080400633c097000b10100b020100040970100b02010018780380982c40402c08040060242a80000402c08040f60d40972c40402c08040064180980600402c08040065b80e80000402c08040171080970123802c08040060380980000b020020180e07c0970100b8dc08040060380980100b020100181f414098
  | 8, 0, 13 => 0x100b0204e040063080980100b020108e8060380980100b0201037c010380986540402c08040060380980100b020020180e1640980e00402c080403703809813c0402c08008060380980100b02239040060380980100b020100180e630098010f8020100187c0380981700402c080400606c0980100b02010038425ec098208040f808040060380980000402c100181710c0970100b12808040060380982fc0402c0804001038098
  | 8, 0, 14 => 0x402c0823c060380970100b020100180e87c0980100b020102dc06038b680600402c0804001038098060043e00b020100180e80000402c100040e06c097010a102c08040060380980100b02010018230380981700402c08040060380980100b02010019420380980100b020103d80605c0980002f0100b020100180970111802c08040064a80980100b02010038420840980000402c19040010380970100b00c0804006038098
  | 8, 0, 15 => 0x100b0223b040060380980e00402c080400605c0982c4044600b020100180980100b040060dc0e10c0980100b0200203c060380980100b040060384307c0980100b034080400605c0980000402010018e10840970100b020100dc0e1080982080b020100180e07c0980100b04006038430840982c40402c080080603809802c0804006038f707c0980100b020020180e10c0980103e02c08040063080980100b020100384207c098
  | 8, 1, 0 => 0x111802c1904006038098000b102c080400607c0970100b040900180e10c0980000402c08040e00180970100b354080408903809813c0402c4e0400603809801008041130180e0840980100b0223d040060380982c40402c08040b70180980100804006038170840980100b02166008060380980100b02019040063080980000402010018c20840978f00402c0804006038098010f802c08040064900980100b0b00800806038098
  | 8, 1, 1 => 0x402c08040013080970100b02010018c20242a80100b020104340e1080982c40402c08040060040980100b87808040060380980100b3b008138100180980100b020103d8060d40982080402c080400633c0980100b021fc04006038098000180100b020100181770100b0204e0400e1080980100b02010018171080980100b04006038434d40982c40402c08040060242680100b02010018e10380980112702c080400605c098
  | 8, 1, 2 => 0x100b020100180e3940980100b0400603843844098010e202c08040060380980100b0201029c010380980100b0207f0180e0840980000412808040060380970100b064100180e0242688240402c08008060380980100b020100196e05c0980000402cd5040060382670103e02c080400e1080980100b020100040e05c09813cb10100b020100180980100b138100180e10c0980ac04020100180e08409801008040061f00e084098
  | 8, 1, 3 => 0x600402c08040060381f80100804006038350840980100b020101f0010380988fc0402c08040060380980100b040060040e06c0982c40402c080400610c09813c0402c19040060380980100b8f808040060380988380402c08040060380980600402c08040060382180103e02c100180e10c0980100b354080400605c0980000402c08040d60380970600b020100180e07c0980100b06410018010380980100b020100180e5cc098
  | 8, 1, 4 => 0x404006038430840970100b020100381b108098010e402c08040060380980100b4c4080400606c0980100b6ec08040060380980000428408040060380970100b02010038420255380100b020020180e3080980100b900080400605c0980600402c08040060dc0e80000402c08040064180970100b020190400e1080980000402010038420840972c40402c0804006024b680ac0402c08040010380980100b020100d806038098
  | 8, 1, 5 => 0x402c080080606c0970110002c08040060380980100b020100180e38c09800004034080400605c0970004f0100b040010380970111802c08040063080980100b04006038430255380103e020100180e05c0980100b02010018170243d80100b020100180e73809813c0402c080400603858802c08040060381f025cc80100b064100180e10c0982c40402c2c02010018098010f802c080400605c0980100b02010019fd038098
  | 8, 1, 6 => 0x600402c08138100180e80000402c100040e10c0970000b02010018c207c0979040402c08040060380980100b04006038430242a80100b020100180e7100980100b020100180e53809801008040f60180e0840980100b0200201c060380980100b020102dc063080980100b3b008040060380980100b020101f00e024b680100b020100040e0d409801008040060382160c0980100b02010038420242a80100b040060381b10c098
  | 8, 1, 7 => 0x13c0402c0804006308098060040f80b020100180e80e004020100180e0840980000402c28040060380970000b020100181f4140970100b02010019940380980100b02010018013080980000402c082a8060380970100b44408040060380980100d020100180e0840980000449c080400605c0970100b020100384267409800004460190400603809702c08040060381707c0989080402c08040060380980100b02010018c2024268
  | 8, 1, 8 => 0xac0b020100180e07c0980100b04006039d510c0980e00402c08040b703809802c08040061f00e07c0980100b02010018d60380982080402c080400606c0980100b020100040e024a680100b91008040060380980100b020103d8065b80980100b4c408008060380980100b02024040060380980100b020103d8010380980100b020100180e8540980103c02c08040010380980000402c2c040010380970100b0201001a43038098
  | 8, 1, 9 => 0x600402c08064100180e80100b020100180e84c0980100b5c808040060380980001801008040060382170100804006038420840982c40402c08040063080980003802c08040370380970100b02010018c210c0980111802c080400e10809801127020100180e0840983cc0402c08040060380980100b0340804001038098000040207f0180e0840970100b0201001a1a0380980600402c08040068a80e80100b020100180e2c0098
  | 8, 1, 10 => 0x100b020100194605c0980124702c08040060380980100b0b008040063080980000402c08040064c009702c08040060383507c0980100b020100181707c09802e18020100180e07c0980600402c08040060381b89180402c08040060380980100b020102dc0e1080980111802c100180e10c0980000402c08040064a80970100b02010018170840980e00402c08040010380980100b02010018c2024b680100b9140804006038098
  | 8, 1, 11 => 0xb040060384307c097000180100b020100040e70100b020100040e108098010d5020100180e0840982c4040a408040060380980112702c08040010380980100b040b70180e10c0980100b020100040e4840980100b021d3040060380980100b02010038420242680100b020100183705c098838b10100b0201001809813c0402c100180103809801008040060382144809801008040065b80e0840980000b020100384207c097
  | 8, 1, 12 => 0x13c0402c100180e10c0980100b020100056e0380980100b02223008060380980600402c088b4100180e82fc0402c08040060380980100b040060040e10c0984380402c08040060380980100b020100180e6a80980100b28008040060380980124802c08040060380982080402c080080603809813c0402c080400e1080980100b020020180e3dc0980100b04006038430242680100b75808040060380980bc0402c080400605c098
  | 8, 1, 13 => 0x100b0b010018010380982c40402c080400e1080980124902c08040060380980000402c08040063d40972c40402d31020100180980100b0204e0400605c0980100b020100384210c0980100804006038210243d80100b35408040010380980100b0a40804006038098010f8020100180e0840980000402c080400e1400970100b0201037c060380980004f02c4e0400603809702c08040f60180e07c0980600402c080400606c098
  | 8, 1, 14 => 0x103e02c080400605c0980e00b020100180e07c0980100b0400603843025d482c40402c100180e10c0980113b02c0804006038098000b10100b020020180970f80b08008040060380980100b02010038424300980100b020100180e78c09802c0d020100180e07c098000000100b0400106c0960100b020100180e4e00980005c0100b020100180970000402c08040065080970100b0201003842024b680100d0201904006038098
  | 8, 1, 15 => 0x9300402c08040060380980000402c080180e1640970100b0b0100180e10c0987ac0402c08040060380980100b020100180e4bc0980100b020100040e0243d80100b0201001a4b0380980100b02010018f90380980100b020108a40605c098010f802c0804001038098060044600b020100180e80e00b02010018370380980000402c08040060385870100b02010928060380980100b0b0080400e1080980100b0400603843024b68
  | 8, 2, 0 => 0x600402c08040060040e86780402c08040060380980ac0402c08040060382a80124e02c08040060380983ccb10100b020100180980100804006038210262480000402c08040063840970100b02103040060380980100b020190400605c0980001802c08040060381f70100b934080400603809800004020100181708409702c08040060384207c09849c0b020100180e07c0980600402c08040b70180e82c40402c0809010018098
  | 8, 2, 1 => 0x402c0818c060380970100b020100187c06c0980100b0201044c060380980000402c080400105c0970100b020100040e07809802cd5020100180e07c0980100b02010018170242a8010f80f808040060380980000402c0803c060380970100b7d408040060380980604f0100b020100180e802c08040065b80e07c0980000402c08040061c4097208b10100b020100180980100b93c08040060380982c40402c08040063dc098
  | 8, 2, 2 => 0x402c100180106c0970600402c080400603a5180100b02010038c21080980100b02010019fb06c0980100b4c4080400630809801008040060dc0e084098060b10100b020100180e80100b02002018c00380980600402c08040060384380000402c080400641409701008040060382107c0980100b020100180e9400980100b02010018a70380980100b020100180e140098000043880b020100180970ac0402c080400606c098
  | 8, 2, 3 => 0x100b020020180e05c0980100b020100180e7ec0980600402c2c020100180e80100b0b008040060e80980125402c08040060380980100b04006038c210c0980100b020100040e0840980000402c08008063080970100b020100180e4cc09802c08040060381f0243d80100b020100180e94c0980125202c08040060380983e00b020100180e07c098438b10100b02010018098000040a4080400603809755804020100180e084098
  | 8, 2, 4 => 0x120702c0804006038098060b10100b020100180980100b81808040060380980111802c080400605c0980100b86008040060380980000402c100181b10c09702c0d020100180e0242a80100b08008040060380980100b020100dc010380980100b020100180e4b8098000040f8080400605c0970100b02010954060380980100b020100040e07c0982c40402c29020100180980000402c080406e0380970000402c080401b108097
  | 8, 2, 5 => 0x10e402c100180e10c0980100b020103d80606c0980103e020100180e0840980000b020100181707c0970100b4b408040060380980100b02010018f910c0980100b020102dc0605c0980100b020100180e95c0980100b020100180e9580980100b020100180e3d00980ac0402c08008060380980000402cec020100180970100b020020187c03809853c0b020100180e07c09801008138100180e0840980100b0207e04006038098
  | 8, 2, 6 => 0x100b4c4100180e10c0980000402c080080e1080970103c02c08040060380980000402c08090100180970100b020020180e0d40980100b034080400606c0980122e02c08040060380980100b040060384338c0980100b0204e040010380980100b020100180105c0980100b020100180e45c0980100b020100180e60c0980100b020100dc0e024b680100b4c4080400e1080980100b02010018170242682080402c0804006308098
  | 8, 2, 7 => 0x9640402c080400603809801008040060381b08409802c08040060381f4a00980125802c08040060380980110902c08008060380980103e02c08040060383d80100b020100180e85c0980000402c020180e10c0970600402c0804006038c2802c08040060382107c0980100804006038210255380103e02c080400103809801008064100180e0840980e00402c080400606c0980100b020102400e10c09813c0402c080400605c098
  | 8, 2, 8 => 0x100b020023d8060380980100b02010004be0380980100804006038210242a8000180100b020100181b70100b020100186e0380980100b020100181b1080980125a02c08040060380980100804006039de0840980100b0201001817024b6802c08040060dc0e07c0980112702c080400606c0982c40402c080400605c09813c0402c08040990380980100b02002200060380980100b020100181710c0980100b0201003842026168
  | 8, 2, 9 => 0x402c08040060e80972c42b0100b020100180980100b020100040e06c0982c40402c08040061f00980100b020100180e234098000b101029020100180972080402c080400e1080980000402c081fc060380970100b02010038f71080980100b020100197a0380980100b0b0080400605c0980103e02c08040780380980100b020100040e0255380100b64408040060380980100b020190400103809800004020100040e084097
  | 8, 2, 10 => 0x2c08138100180e07c0980100b020020180e0740980105202c08040060380980100b020100040e0242a80e00402c08008060380980100b02019040060000980100b354080400606c0982080402c100180e10c0980100b04006038f710c09802c08041e80180e07c0980100b020100180e5a809802c0804006039cd07c0980011e0100b020100180970100b03408008060380980600402c08040063080980100b020100196e06c098
  | 8, 2, 11 => 0x112702c08008060380980002b02c08040060382a70103e0201904006038098000b10100b020101080972c40402c08040060d409802c08040060381f79c0980100b87008008060380980000402c08040064900970000402c29020100180970103e02c7e040060380980600402d31020100180e80117c02c08040060380980100b0201001a5b0380980100b02010018c24bc0980100b020100180e4480980000402c080400e078097
  | 8, 2, 12 => 0x100b020100180e2b00980000402c08040063e40970100b020020196e03809801008040b70180e0840980000402c100d8060380970100b04006038436a80980100b90008040060380989700402c0804006038098000b10100b0400610c0970100b020100181b0243d801118020100180e084098010f802c080400606c098000180100b020020180e70100b020020180e1080980f80b020100180e07c098000b102c08040063dc097
  | 8, 2, 13 => 0x1008040060040e0840980100b0210a040060380980111802c08040010380980000402c08040890380972c40402c08040f601809802c08040060381f0255380100b35408040060382680600402c080400e1080980100804006038210242680100b3540800806038098000040f808040060383d70000402d310400606c09702c08064100180e07c0980100b974080400603809800008040060382107c0970000402c08040064bc097
  | 8, 2, 14 => 0x10f802c08008060380980e0b10100b020100180980ac0402c08040063080980000b020100040e07c0970100b020100187c3080980114f02c080400603809802c08040060381f0242a80100b020100186b0380980100b020102dc010380980000402c08040900380972c40402c0d02010018098060820100b020100180e80600402c0804006038f7813c04020100180e0840980600402c100180e10c09802c08040060381b07c098
  | 8, 2, 15 => 0x2c40449c0b0201001809800004148080400603809713c0402c0804001038098010f802c2804006038098010080400603821024b686780402c080400e10809802c08040066fc0e07c0982c404020100180e0840980100b020100180e0780980100804006038430840980000b08008040060380970100b46808040060380987ac0402c100180e10c0980100b040063e40e10c0980100b020100040e0242680100b02010380060dc098
  | 8, 3, 0 => 0x100b4c4080400605c0980100b020100181b07c0980100b02010018c23d00980e00402c080407c0380980000001029020100180960100b35408040064c00980100b57408040060380980102c020100180e0840980100b020100180e8d00980000402c08040c21080970100b020100180e5ec098000182c40402c080400672c40402c08040061080980100b020100181b0840980100b02010978060380980100b020100043b038098
  | 8, 3, 1 => 0x100b020100180e4a00980100b040060381710c0980000402c080080605c0970111802019040060380980100b020100040e024b680125f02c08040060380982c40402c08040065b80980100b02010038421400980ac0402c080406e0380982c40402c08040010380980000402c10018c210c0970100b020100040e10c0980100b020100183706c0980100b02010018c295c0980100b02010038171080980000402c0804099038097
  | 8, 3, 2 => 0x100b040061f00e10c0989800402c08040060380980bc0402c080400603809802c08040b70180e07c0980112c02c080400606c0980100b020103d8063080985580402c08040060380980100b02010018890380980ac0402c080400e1080980100b0b008040010380980100b020101f00e1080980100b02028040060380980100b020100180e5180982080403408040060380982c40402cd5020100180984600b020100180e07c098
  | 8, 3, 3 => 0x100b0204e0400606c0980100b020020180e0840980100b020102400603809802c08040060381f0242680ac0402c100180e10c0980100b0201001a610380980000402c08040063d0097
  | 9, 0, 0 => 0x2c40402c08040060380980100b020100180e10c09813c0402c08040060380980100b02010018010380980100b020100180e0242680000b020100180e07c0970100b020102dc060380980111802c08040060380980000402c08040010380970100b020100180e0242a80100b020100180e06c0980100b020100180e0255380100b020190400603809800004020100180e0840970103e02c08040060380980100b0204e04006038098
  | 9, 0, 1 => 0x402c080400e1080970100b020100180e0d40980ac0402c08040060380980100b020100187c0380980100b020100180e05c0980000402c08040063080970600402c0804006038098000b10100b020100180972080402c08040060380980100b020100180e3dc0980000402c08008060380970100b4c408040060380980000402c080400606c0970100b020100180e3080980100b0b008040060380980100b020100180e024b68
  | 9, 0, 2 => 0x100b02010018370380980100b020100180e07c0980100b020100180e0840980000402c080400605c0970100b020100180e0243d8010f802c08040060380980100b35408040060380980100b020100196e038098000180100b020100180e70100b020100180e1080980112702c08040060380980e00402c08040060380980100b03408040060380980100b020103d8060380980000402c100180e10c097
  | 10, 0, 0 => 0x402c0804006038097
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 84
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
  | 0, 0 => 0x3fc0ff000000003c78003cf00fc3c3cf0ce7ce3b033660000000000000000000d8000000000003ffffffffff000000ffffffffffffffc000000000000ffffffffffc0003fc0ff0f80ffc000000000000003c3c000e7c03b000000000038000000000073000
  | 0, 1 => 0xfffff0000000000000000f80fc003366e732cb8e33332cca073db600000000003fffc00000000000000000e700000003fc0ff0000034fffff000003fffc000000ffffc0000000000000003fc0ff0000000ffffffffffc0000000000000000fc000ffc003f003fff000fff03f
  | 0, 2 => 0x33660000038e30000000073d8000000000003ffffffffff07300003060000003fffc000000073c00ffffffffffc0003fffffff8cfffffffffffffffffc000000073d80033660000000000000000000d8000000000003fffc000000073000e3f80f83f000003fc0ff0f80ffc
  | 0, 3 => 0xffffffffffc0000000000ffffffffffffffffffffc3c3fff183fc403366e732c80003300cc0000db4033660000000003fc0ff0000d8000000e70003800333200007303603366000003fffc000000000d80fc000000003f000000000fff00000000000003ffffffffffffffff
  | 0, 4 => 0x3366e732cbf003fff000073036fc000ffc000000000000000000000000e700038fc3f3ef0c07303600000e70003f003fff000073036030600030c00e03c3cc08e7cc3b000000000000003c3c00000000000000fffffc0003ffffff00003f00000000003fffc000000000000
  | 0, 5 => 0x3366000003ffffffffff073d800038700030c003fc3c0f3e7c1fbffc78000003fffc000000fffe00ffc78fffcf3ffc3ffff0cfffe3ffffffffffffffffffffff00000000000000000000000000000000003366000003fffc000000073d80fc000000003f003c3c000fff03b
  | 0, 6 => 0xfc3c3cf0c00000000000e700038003f3e000e7f03f030600030c00e03030c08070c32fcc99fffffc0003fffffff8c27f03366e732c80003fc0ff0000db4fc000000003fffffffffffff000fffff18fffc7ffcccdffff8cfc9000000000038003030000073032
  | 0, 7 => 0xe700038e03332c08073036ffffffffffffffc000000ffffc0fffff0000000000000000000000fffff000003ffffc3c000fffffb000000000000000000000e7c00003060e730c38e03332c08073c3603c78003cf3f03c3c30f3e7ce3b03c78003cf3ffffffffffe7ce3b
  | 0, 8 => 0x30600000000fc0000000070c0003f7e000003fffc000000073d80030600030c38e03030c08073c32fc000ffc003f003fc0000fff03c03fff003ffc0ffc000fff000fc0fc387ffc30ff03c3c30f31831c400000e732cb8003332cca07303603366000003fffc000000073d80
  | 0, 9 => 0xfc000ffc003fffffffffffff03f00000000003f003fff00000000000000e700038e33332cca07303603fff003ffff003fff000000fc000000e70003f003fff000e7f03ffc000000003fffc000000fff000fcf9fffcf3ff1fc3c33f71833c403f7e003cf3ffffc3cf0ce7ffbb
  | 0, 10 => 0xfc000ffc0000003fc0ff0f8003cff366fff2c8000000000000000003c78003cf00fc3c00f00e7ce38fffffffc0000003fc0000f80ffc00000000003ffff332cca000000fffff000003fffc000000ffffc000000000003f000000000073000fc000ffc003f0003c3000183004
  | 0, 11 => 0xfc387003cf3f03fc3cf0c1831fbfcc9918cd37fffc03f00ffff24b03f7e003cf00fc3c3cf0ce7ce3b00000e70003ffffffffff073036000000000000003c3c000e7c03b00000e70003800333200007303600000000003fffc03f00f07f003fc000ffc0000000000000000000
  | 0, 12 => 0xe700038e33332000073036e3f80f83f000003fc0ff0f80ffc00000e70003800333200007303600000e700038003f3e000073036e3f80f83f000003fc0ff0f80ffc00c99e70d3781cf33233507327603060e700038e03332000073c36000000000000000000000e7c000
  | 0, 13 => 0xe70003800333200007303603c78003cf00fc3c3cf0c000000fffff18fffc0ffc000ffff8cfc9000000000038003332000073000030600030c00fc3c3cf0c070c32fff80ffff000003fc0ff0f80ffcfffff0000000003ffffff00003f03366000003fffc000000073d80
  | 0, 14 => 0x3f003fff00007300000000ffc0038003fff00007303f00000ffffff8003ffffff07303f030600030c00fc3c3cf0ce7cc3be3fe6f83f000003fc0ff0f80ffc03366e032000003fc0ff0000db4fcc99fffffc71cffffffff8c27f03fff000003fffc000000073fc0
  | 0, 15 => 0xe3f80fffffc0003fffffff80ffffc000ffc003f000000000fff000fffff003cf00003c00f00f80ff803c780000000fc0000000e7ce0003366e732c80003300cc0000db403060e730c38e33332cca073c3603ffffffffc0003ffffff000fff03c78003cf00fc0000000e7ce00
  | 1, 0 => 0xfc000ffc003f003fff000073036033660030c3fffc000000073d80033660000038e30000000073d80033660000000000000000000000fcc9918cd378e33332ccaf8c249fffff000003ffffffffffffffc0fffff000003f000000000ffffc0fc000ffc0000003fc0000f8003c
  | 1, 1 => 0xffffff83f000003fc0ff0f80ffc030600000000fc3c3c000e7cc3b03c78003cf00e03030c08070c32fffff0000000003ffffffffffc003f7e003cf3fffc000000073d80fc000ffc003f00000000007300003c78003cf00003c3c000e7c03bfffff18fffc71ccccd335f8cfc9
  | 1, 2 => 0x3c78003cf00fc0000000070c00ff366ffc003fffffff000fffdbf00000e70003800000000007300000000e700000003300000000034fcc99fffffc0000000000f8c27ffffff000003fffc000000ffffc003c78ffc30c0fc03c30f3e7ce0403fff003ffc0fffc3cfffe7cffb
  | 1, 3 => 0xfffffffffc00000000003f03366e732c871ccccd335f8c249030600000038e00000000073c00fc000ffc003f003fff000f8003c033660000038e30000000073d80fffff18fffc7ffc0c1fff180fc0000000000000fc3c3cf0ce7c03bfff99f8ff340003fc0ff0f8cffd
  | 1, 4 => 0xffffffffffc0003c3c000e7c03b000000000000000000000000000fffff0000000003fc0ff0f80fc003c78003cf00fc3c3cf0ce7ce3b00000e700038003332000073036fcf9f18cf3c71fcccd3f7f8c3c9fffff003cf3fffc000000ffffc0fc000ffc003f003fff000fff03f
  | 1, 5 => 0xe3fe6ff3fc80003fc0ff0f80ffc00000e700038003f3e00007303600000e700000000000000073036000000000038e33332cca000000fff99fffffc0003fffffff8cfffe3ff8f83ff00003fc0ff0f80ffc000000000038e30000000073000fffff0000007ffc000000f8cfc0
  | 1, 6 => 0xffffffffffc0fc3c3cf0ce7ce3b03c78003cf0000000000000000003060e730c3ffffffffff073c36fc000ffc0000ffc000fff000fc003c78003cf3f03c3c30f31831c400000e70003f00333200007303603366e732cbffffffffff073db6ffffffffffc0003ffffffffffff
  | 1, 7 => 0x3ffffffffffe7c03b000000000000003c3c00000000003fffffc0000ffffff000000fff03366000003fffc000000073000fc387ffc30c0fc3c3cf0c1831c403c78e73cf38003332000073036ff0e118f1c47e0f0f1c391f0c7203060e730c3ffc3ffff0c073c36
  | 1, 8 => 0x3f003c3c000e7f03b000000000000003c3c000e7c03b03300e732000003fc0ff0000db4ffc78fffcf3ffc03c3f0c183e04000000000038e33332cca073000fcc9918cd3471ccccd335f8c249fffff0000000fc0000000ffcfc003c78003cf00003c00f00e00e38
  | 1, 9 => 0x33660000038e33332cca073d8003c78003cf00fc3c3cf0c070c32000000000000000000000ffffffe3f80f83f000003ffcff0f80ffcffffffffffc0003ffffffffffff00000e70003ffff332000073036000000000000003c3c000e7c03b03366e732cbffffffffff000db4
  | 1, 10 => 0x3ffffffffff00000003c780000000fc3c3c000e7ce3bffffffffffff003fff000fff03ffc000ffc0000ffc000ffffff03ffc000003ffff000000ffffff000fffff18fffc0000000000f8cfc9fffff000003fffc000000f80fc003060e730c38003332000073036
  | 1, 11 => 0x3366e732cb8e33f3eccae7fdbf0336618cd378e30ccd335073d8903366e732c8000000000000000000000000003fffffc0ff0000000e3fe6ff3fc80003fc0ff0f80ffc00000000003f003fffff000000000000e70003f003fff00007303603f7ee73ef80000000000000000
  | 1, 12 => 0x30600000000e03c3c000e7cc3b03c78003cf00fc3c3c000e7ce3b000000000000003ffffff000000fffff003ffffffc000fffffffc003fff0000000ffc000000000fc003366e732cbffff332cca073db603366ffffff8e33ffffff073dbf03366e732cb8ff3f3efce073db6
  | 1, 13 => 0x3f7ee73efbffffffffff073db6fc387ffc30ffffc3c3fff183fc4033660000038e33030000073db203366e732cbfe33fffcca073db6fc00018c0000000000000f8c009fffff18cd37fffc000000ffffc903366e73efb8e33f3efce073dbf03c78003cf00fc0000000000000
  | 1, 14 => 0x38e33332cca00000003f7ee73efb8ff3f3efcee7ffbf03366e732cb8e30000000073d80fcc9900000071cc000000f8c240ff366fff2cbfffffffffffffdbf03366e732c80e03330cc8070db600000000003ffffffffff00003f03fffe73fffffffffffff073ff6
  | 1, 15 => 0xe3f80f8ff340003fcdff5f80ffdffffffffffc0fc3c3cf0c00000003c78003cf00fc3c3cf0cffffff03c78003cf00000000000e7c00003366e732cbffffffffff073d8003366e732cb8e33f3ecca073db603fffe73fff8fff332fff073ff6fffff003cf3ffffc3cf0cfffffb
  | 2, 0 => 0x3366e032000003300cc0000db4fcc9918cd340000000000f8c24903366e732c80000000000073db6fc000000003f000000000fff00000000000003f003fff000e7c03b000000000038003c3c000e7f03be3f80ffff000003fffff0f80fff00000000003ffff332cca000000
  | 2, 1 => 0x3366fff2cb8e33fffcca073dbffffffffffffffffffffff073db6ff3e7fff3cffe3f3f3cfb1f3df600306e7020b80303020c2003184fc000ffc0000003c3c000fff03ffc000000003f003fff000fff000ffffffffffffffffc0ff0fffffcfc387ffc30ff03c3c30f3ffffff
  | 2, 2 => 0x3ffffffffc0fffffffff000fff03366e732cbffff33fccf07fdb703f7ee73efb8ff3332fce073fb603c78003cf00fc3030c08e7ce3203c78fffffc0fc3ffffffe7ce3f00000003cf00003c3cf0c00003bfffff000003fffc00000000000003fff003ffc0fffffffff000fff
  | 2, 3 => 0x3fffffff000000000fcc9918cd37fffffffffff8c249fc387ffc30ff03fffffff1831fffffff003ffffffc000000ffffc003fffe73fff8e33332cca073db6ffc78000003ffc0000000fffe0003366e732cbfe33fffcca073db6fffffffc003fffffff000ffffff
  | 2, 4 => 0xfffffe732cbffff332ccafffff600000ffc0000003ffffff00003ffcc99000c3071ccc0c304f8c249033660030c38e33030c08073db203366e732cbffffffffff073db6fffff003ffffffc000000ffffc0000000000000003030000070032fc000ffc003f003c3c000fff03b
  | 2, 5 => 0xfc00018c0007000ccd000f8c009fc08118c104700c0c1031180040fc387ffc30ff03ffff0f3fff1fffffffe70003ffff332000fffff6e3ffff83ffc0003fc0ff0f80ffc03366e700038e33332000073db600000ffffffffffffffff07f03ffc000ffc0000000000000fff03f
  | 2, 6 => 0x3fffe732cb8fff332cca073ff603c78e73cf38fc3f3ef0ce7fe3f033660032c80e30000cca000d8003c78003cf00003c3c000000000000000000000ffc000fff000fc003f7ee73efb8ff3f3efce073db6ff366fff2cbfe33fffccafffdbf03366e732cb8003332000073036
  | 2, 7 => 0x3c78003cf00003c3cf00e7ce3bfcc9918cd347000ccd000f8c00903366e732cb8fff332fff073db6fc00018c00071ccccd335f8c009fffffffc003fffc000000ffffc000000ffc30c0003ffffff00003ffc387ffc30ff03c3c30f31831c40000018cd340000ccd335000009
  | 2, 8 => 0xffffffffffc0000000000ffffc0fffffffffff8e30000000073d80ffffffffffff03c3c30f3183fc4ffffffffffc0003fffffff80ffffc0000000007000000000f8c00003f7ee73efb8e33332cca073db603c78003cf00fc3c3cf0ce00e3803c78003cf00fc3ffffffe7ce3f
  | 2, 9 => 0xffffffffffffffc000000fffffffffff0000000000000000ffffc003366e732cb8ff3332cca073db6e3f80f83ff00003ffcffcf80fff03366e732cb8fff332fff073ff61c07f07c0fffffc03f00f07f003fc000ffc003f000000000fff03fff366000003fffc000000fffd80
  | 2, 10 => 0xfffffc0003ffffff00003f00000ffffffffffffffff00003f03fff003ffc0fc3c3cf0ce7cffb0000000000071ccccd335f8c24903366e732c80000000000000000fffff000003fffc000000073d80fc00018c003fffffffffff8c00903366e732cbfffffffcca073db6
  | 2, 11 => 0x3fff003ffc0ffc000fff000fc0033660000038e30000000073d8000000000003fe33fffcca00000000000ffc30c00003c30f300000403366000003fe33fff000073d80fc000ffc003ffc3ffff0cfff03f03fff003ffc0fc3c3cf0ce7ce3bfcc9918cd3471ccccd335f8c249
  | 2, 12 => 0x3fffffffff8fffffffff073ffffffffffffff8e33ff2ffaff3ffe033660032cb8e30000cca073d8003c78003cf00fc3ffffffe7ce3b03c78003cf00e03c3cc08e7cc3be3f80ff3fc80003ff2ffaf80ffe03f7e003cf38e30000000073d80fff800000000000000000f80fc0
  | 2, 13 => 0x3366e732cb8e33ff2ffa073db6fffffffffff8e33332cca073db603f7e0000038e30000000073d8003c78003cf00fffc3cfffe7ce3b03fff003fff8ffc000fff073fc0ffffffffffc0ffc000ffffffffffc387ffc003f03c3c30001831c403366e70003fffffff000073db6
  | 2, 14 => 0x3366e732cbfff3ffffce073db6000000000000e03c3cc08e7c03bffc78003cf3ffc3c3cf0cfffe3bfc000ffc0038003f3e000e7f03f00000000003f03c3c30f31831c4fc000fffffff003fffffffff03f0007f0000fffffc03f00f07f00303366e732cbffff332cca073db6
  | 2, 15 => 0x3f7e000003fffc000000e7ff8003c780000000fc3c3cf0ce7ce3b000000000038ff3f3efce000000fffffffc30ffffc3c30f3ffffc4fc387000003f03c0000001831c003366e732cb8e33332cca073db600000fffffc0003ffffff00003f00000003cf00003c3cf0ce7c03b
  | 3, 0 => 0xfff87ffff0c0003fc0ff0f80ffcfc000ffc003f03ffff0f3fff03f03c78003cf00fffc3cfffe7cffbfc000ffc003800333200007303600000ffc0000003fff00000003f03c78003cf00003c3c000e7ce3b03c78003cf00fc0000000e7ce3bfc081ffc107f00ffff031fff07f
  | 3, 1 => 0x3c78003ffc0fc3c3cfffe7ce3b03366e732cb8e33300cc0073db4fc000ffc003f003332000fff036000000000000000000000ffffff03366e70003ffffffffff073db603366e732cbfe3f3f3cfb073db6fcc9918cd37fffccff33ffff24bfffff000003fffc000000fff000
  | 3, 2 => 0xfcc9900000071ccccd335f8c240ffffffffffc0003fc0ff0f80ffcffc78fffcf3fffffffffffffe3fffffffffffc0fc0000000e7ce0003366e73fff8e33332fff073db6fc08118c10471ccccd335f8c24900000000003fffc000000ffffc003366e732cb8e33ffffff073dbf
  | 3, 3 => 0x3366e7020b8e303020c2073d84fc387ffc30fffffffffff1831c400000000003f03c3c30f3000000fc387ffc30ff0003c3000183004e3ffff83ffc0003fc0ff0f80ffcfcc9918cd34700c0c1031f8c249ffffffffffc0000000000000fc0fc387ffc30ff03c0000001831c0
  | 3, 4 => 0xe732c80003ffffff00003603366ffffffffffffffff073dbf03fff003ffc0ffc000fff000fc01c00707c00ffffc03f00f07f00303c78fffffc0003ffffff00003f03c78003cf00fc3c3cf0ce7c03bfc000ffc003f003fffff0fff03ffc000e70003f003f3e000fff03f
  | 3, 5 => 0xe3ff80000000000000000f80fc0e3f80f83ffc0003fc0ffff80ffc03300e732000003300cc0000db4fc306ffc20bf0303c30c2183184fc000ffc0000003ffc000ffc03f03c78003cf00fc0000f0c000e00033660030c3ffffffffff073db2000000000000fc3c3c000e7c03b
  | 3, 6 => 0x3366e732cb8ff3f3efce073db603c780000000fc0000000e7ce0000000000003f003fff000000000fc000ffc003f003fffffffff03f00306e7020b80333320c20731b6fc387fffffff03fffffff1831ff03fff003cf00fffc3cf0ce7cffbfc000ffc0007003fff000f8c03f
  | 3, 7 => 0xfffffffffff8e33332ccafffffffc000ffc003f03c3c30f3183004033660030c38e30000000073d800000007c0fffffc03f00f07f003ff060fff0c3fe03fffc08fffc3f03c78003cf00fc3ffcffce7ce3bfc00018c003f003fff000f8c009e3f80fffffc0003fc0ff0f80fff
  | 3, 8 => 0xfc000ffc003f003fff000000000033660030c3ffffc3cf0c073db203c780030c00fc3c3cc08e7ce3b0038700030c003c0000f30001c003f7ee73efbffffffffffe7ffbf03fff0000038ffc000000073fc0fffff18cd37fffc000000ffffc003366ffffff8e33332cca073db6
  | 3, 9 => 0xfcc990000000000000000f8c24000000003ffc0000000fff000000ffffffffffc0000000000ffffffffffffffffc000000000000000003366e732cb8e33ffffff073db6e3f80f83f000003fffffff80ffc03366e732cb8003332cc0073db603366e732cbfffff3efce073db6
  | 3, 10 => 0x3ffffff00003fffc78fffcf3f003fff000fff03fffffffffffc0ffc000fff000fc003fff003ffc0000000000000000fc000e70003f003332000fff03603c780000000003c3c000e7c03bfcc99000003fffffffffff8c240fcc1818cc3071c0ccd304f8c209
  | 3, 11 => 0x3fffc00000007f000ffffffffffc0003ffffff00003f00000000003ffffc3cf0c000000fcc9918cd340000cc0330f80248fc000ffc003f003fffffffff03f03366000003fe30000000073d80033660000038ff3c3cf0c073d8000000e732c80003332cca000036
  | 3, 12 => 0x3c78003cf00000000000e7ce3b03366ffffff8e33332cca073dbffcc9918cd340000ccd335f8c249fc000ffc30ff003fff0f3fff03f03fff003ffc0000000000000fc003366e732c80e03030c08073db6e3f80fffffc0003fc0ff0f80ffce3f800000000000000000f80fc0
  | 3, 13 => 0xfcc9918cd3401cc000335f8c24903366e732cbfffc000000073d8003366e732cb8e33332cca000db4030600030c00003c3c000e7c03b03fff003fffffffffffff000fc003366e732cb8e30000000073db603f7e003ef80ff3c3cfcee7cfbbffffffffffc0fc3c3cf0cffffff
  | 3, 14 => 0x3366e732cbfe33332cca073db603fff003ffc0ffc000000000fc0ffc78ffc003ffc3fff000fffe3f033e7e733cf8e3f332cfb073df6fffffffffffffff332ccafffff6000000000000fc3ffcffc000000033660000000000000000073d80fff99f8ff340003fc0ff0f80ffc
  | 3, 15 => 0xfc387ffc30ff03c3c30f3000000fc000ffc003f003fff000fff000fc000ffc0000003c3c000e7c03bffffffffffff000000000fff000fffffffffff800333200007303603366e732cbffffffffff07303603cf9003df40fcfc3cf3de7ce7bfffffe732c80003300cc0f80ff4
  | 4, 0 => 0xfc000ffc003fffffff000fff03ffc000ffc003fe33fffccafff03f03f7e003ef80ff0000fce000f8003fff003cf00ffc000f0c000fc0fc387ffc30c00000000001831c4fc000000003f003fff000fff03be3f80f83f000003fffffff80fff000000000000fc3c3cf0c000000
  | 4, 1 => 0x3366e732cb8003332000073db6fffffe732cbfffffffffffffff600000000003fffffffffffff03f03c78003cf00fc3c3cf0ce7ce00fc387ffc30ff03c3c30f31831c4fc387fffffff03c3c3fff1831c4ffffffffffffffffffffff80ffc03c78003cf3ffffffffff000000
  | 4, 2 => 0xffffffffffff03c3c30f31831c4fc387ffc30c0000000000000000ffffffffffff03c3c30f3fffffffcc99000003fffc000000f8c24000c99000d3401cc00033500024003366e732c80000000000073db6000000000000ffc000fff00000003ffffffffc0ffc3c3fff000fc4
  | 4, 3 => 0xfffffc000000000000003f03c78000003fffc000000e7ce00fcc9918cd3471cc000000f8c240ffffffffffff003fffff0fffffffcc9918c00071ccccd000f8c249000000000000fc3c3cf0c00000003fffe73fff8e33332cca073ff6ffffffffffff003fff000ffffff
  | 4, 4 => 0xff366e732cbfe33332ccafffdb6000000000000fc0000000000000e3f80ffff0c0003fc3ff3f80ffc00000fffffc0000000000000000ffffffffffc0fc3ffcffcffcfff03366e732cb8e33332cca073db6033660000038ff0000000073d8003366fff3cf8e333f3cfb073db6
  | 4, 5 => 0xfffff003cf00fc3c3cf0ce7ce3b00000000003ffffffffff00000000000000003f003fff000fff03ffcc9918cd340000000000000000ffffffffcf3ffffffff0cffffff000000000000fc3c3cf0ce7ce3b03f7e003cf38ff3c3cf0ce7ffbbfffff0000000fc0000000e7ce00
  | 4, 6 => 0xfff7efffefbfff3ffffceffffbfff366000003fe30000000fffd8003f7ee732cb8ff3332ccae7ffb600c18000c3001c0c0c304e0c209ffffffff2cbfffffffccafffffffffffffffff8ff3f3efcee7ffbffffff000003ffffffffff00000003c78003cf3ffffc3cf0ce7ce3b
  | 4, 7 => 0xfffff003cf3fffffffffffffffbfffffffc003f003fff000fff03fffffffffffff003fff000000000ffffffffffffffffffffffff03f00000000003f00000000000000003f7e0000038ff0000000e7ff80fffff000003f000000000fff000fffff000003fffffff000ffffc0
  | 4, 8 => 0x3ffffc3cf0c000000030600030c3ffffffffff070c3200000000003ffc3ffff0c000000ffffffffffffe33fffccafffdbf03c780030c00fc3030c08e7ce3203366e732cbffffffffff000000fc000ffc003ffffffffff000000ff366ffc003fe33fff000fffdbf
  | 4, 9 => 0xff366fff2cbf003fff000fff03ffffffe732cbfffc000000ffffc0fffffffffffffc3ffff0cfffe3ffffffffc003ffffffffffffffff03c780000000fc3c3cf0ce7ce00ffc78fffcf00fc3c3cf0ce7ce3bfffff000003ffff332ccaffffc0fffffffffffffffc3cf0cfffffb
  | 4, 10 => 0x71ccccd335000000fffff0000038e30000000073d8003c78003cf38ff3f3efcee7ce3bfffff0030c3ffff030c08fffff2ffffffffffc0e03030c08070c32fffff000003ffffc3cf0cffffc0000000000038e33332cca073db6fffffffffff8e33332cca000000
  | 4, 11 => 0xffffffffffffffffff000ffffff03f7ee73ef80fc3c3cf0ce7ce3b03c78003cf3ffc3ffff0ce7ce3b03c78000003ffffffffffe7ce00ff366fff2cb8e33332cca073db600000000003fffffff000000000fffffffffffffffffffffffffc0fffffe73efbfffff3efceffffff
  | 4, 12 => 0xfffffe732cb8e33332cca073db6fffffffffffffffffffffe7ce3b
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92ad594abaf6b7ffebfff500b404bc78297cf09fc3c3cf0ce7ce3b273664200030a311004402d3d9492ad594abafffffffffff524b40fffffffffffffffffffffd6eb6bfffffffffff6b7ffebffffdbfff494282954509483c3c000e7c43b2512242000384011100002f3494
  | 0, 1 => 0xfffff4200036b7d540550fdbfd427366e732cb8e33332cca2f3db692ad5000003fffd554550524b40b7bf7f7bbef6b7ffebfff7d3ff6fffff420003fffd554550ffffd4b7bf7d6abaf6b7ffebfff7d3fd4ffffffffffe492aaabaaf84a02bfd52affd453f483fff000fff4bf
  | 0, 2 => 0x273664200038e311104402f3d94b7bf7d6abafffffffffff7f7fd4b7bf7420003fffd5545507f7fd448408bdfffc0002aabaaf80802bfffffffffffffffffffffffffffb7bf74200036b7d5405507d3fd4b7bf7420003fffd5545507f7fd4e3f80f83f012257fc0ff0f91ffc
  | 0, 3 => 0x6d52a6b54500000000000adb4bfb6bd7d6abaf6b7c3c3fff183bc427366e732cb0a33322cca2d3db6b7bf7d6abaf6b7ffebfff7d3fd425122e7104384033320002f34b6b7bf7420003fffd5545507f7fd4fd52a420003f481554000fff49400000000001b6d55545507b5fd4
  | 0, 4 => 0xb7bf7f7bbeffdabfffaaf7f74b6fd52affd4524002aab00084a02b27972e738e39fc3f3ef0c6f7eb6b5122f79043f483fff0007f74b64b4682974d09e83c3cc08e7cc3b494282954509483c3c000c6c02b00000bdfffc0002aabaaf00002b92ad594abafffffffffff524b40
  | 0, 5 => 0xb7bf7d6abafffffffffff7f7fd4496ad29575c94bfc3c0f3e7c57bfffff420003fffd554550ffffd4ffd7afffcf3ffc3ffff0cfffebffffffffffffffffffffffd6eb6b92ad594abae492aaabaaf000000b7bf7420003fffd5545507f7fd4fd52a6b5453f483d7c000fff4bf
  | 0, 6 => 0x28500028a09fc3c3cf0c424a006d52aef54539483f3e000eff4bf030602130c08e03030c08270c3248408bdfffc0002aabaaf80802bb7bf7f7bbef6b7ffebfff7d3ff6fffffd6abafffffffffffffffd4daedd18efbc7bfcccdfffd0cb492512263104384031300002f34b6
  | 0, 7 => 0x27162e730c38e03332c082f3cb6ffffffffffffffffffffffffffffffff420002492800000084a000fffff6b5453ffffd7c550ffffff494280000009481414000e7c41027162e730c38e03332c082f3cb6d96adbdd75f603c3c30f3b5857bdbefdbdfffffffffffffff7cf7b
  | 0, 8 => 0x38700000009fc1414500674e10fffff420003fffd554550ffffd4271626330c38e03130c082f3cb6fd52affd453f483fff000fff4bf02ad5002bac0b7c000fff000b40b4387d6830f603c3c30f31831c425122e732cb840333288a2f34b6b7bf7d6abafffffffffff7f7fd4
  | 0, 9 => 0xfffffffffffffffffffffffffff90000948003f483fff00052400027366e732cb8e33332cca2f3db690000948003f483fff000524000fd52affd453f483fff000fff4bffffff420003fffd554550ffffd4b4b97d68b2f617c3c33f71833c4fffff6b7cf3ffffd7cf5cffffff
  | 0, 10 => 0xfffffffffff6b7ffebffffdbfffffffffffffe492aaabaaf84a02b4bc78297cf09fc3c3cf0ce7ce3bfffffffd4536b7ffeb550fdbfff92ad594abafffffffffff524b40fffffd6abafffffffffffffffd4b5122420003f4815540007f7494b4102d6800360003c3000183084
  | 0, 11 => 0xb43876b7cf3603e968a5c1831ef48408084410948001400082c009fffff6b7cf2dfebc3cf0ce7ee3bb7bf7f7bbefffffffffff7f7ff64bc78297cf09d83c3ca0ce7c43b27366e732cb8c2333288a2f34b6000000000009480014000024000ffffffffffe492aaabaaf84a02b
  | 0, 12 => 0x27366e710438e333324402f3db6ebfa8f97f512257fe8ff0fd9fffb5122f79043c403bbb0002f34b66d52aef54539483f3e000eff4bff3fd5fcbfaf6b7ffebffff91ffc259b3e71967854f3323352f36f627162e710438e033324002f3cb6494282954509483c3c000e7c43b
  | 0, 13 => 0xb7bf7f7bbefcd2bbbbaaf2f34b64bc78297cf09fc3c3cf0cc6ca2b4aedd086fbc0b7c000fff808b4925122c6000384033320002f3494038702138e09fc3c3cf0c674e32fffaaffff536257febff0fdbffffffff420002492800000084a00027366420003bef55545507f7fd4
  | 0, 14 => 0xb5122d68003f483fff0007f749425122ffd4538403bbb0002f34bf25122ffffff8403bbbaaf2f34bf4bc78297cf09fc3c3cf0ce7ce3bf7ff7fa3f036b7ffc0ff0fd3ffcb7bf7f23b036b7ffc0ff07d3ff4d8c99bdfffc71ceeefbbfd0c26bb7bf7420003fffd5545507f7fd4
  | 0, 15 => 0xe3f80fdfffd2257febffff91ffffd52affd453f483fff000fff4bffffff6b7cf36b7fd68f5cfdbfff4bc780000009fc1414500e7ce10b7bf7e732cb6b7f762dda7d3ff627366e732cb8e33332cca2f3db600000bdfffc0002aabaaf00002b4bc78297cf09fc3c3cf0ce7ce3b
  | 1, 0 => 0xfd52affd453f483fff000fff4bfb7bf76338e3ffffd7cf5c7f7ff627366c6228b8e33332cca2f3d94b7bf742000249280000000420004a64c8c669b8e33332cca828909fffffd6abafffffffffffffffd4fffff420003fffd554550ffffd4fd52affd4536003feb000fdb4bf
  | 1, 1 => 0xffffffa3f036b7ffc0ff0fdbffc4bc782954509fc3c3c500e7ce3b4bc78297cf08f03838e0ca78c3b6d52ad6abac0002aabaafadb494fffff6b7cf3ffffd7cf5cfffffffd52affd453f483fff000fff4bf4bc78297cf09d83c3ca0ce7c43bd8c9918cd3471ccccd335d0c249
  | 1, 2 => 0x4bc78297cf09fc3c3cf0ce7ce3bfffffffd453fffffff550ffffff25122e7104384033320002f34b625122e7104300033220002d34b648408295450000000000080802bfffff6b5453ffffd7c550ffffff4bc7894830c9fc16975a3e7ce104befd297ffc9fffc3cfffe7cf7b
  | 1, 3 => 0x92ad5295453fffd554550524b6b27366e732ca38e666699a546262271624200038e011104002f3c94fd52affd453f483fff000fff4bfb7bf7d6abafcf3bbbbeef2f3d9492ad510abac6b7c0c1fff100b404bc78297cf09fc3c3cf0ce7ce3bebf88f87f112257fc0ff0f99ffd
  | 1, 4 => 0xffffffffffeddabebfaafe7e43b49428295450000282800084802bfffffd6abaf6b7ffebffffdbfd4dbefdbdfffedfebebffafe7ce3b6d52aef54538403b3a000afb4bfd8e9d18cf3c71fcccd3f7d0c349fffff6b7cf3ffffd7cf5cffffffffffffffffffdabfffaaffff4bf
  | 1, 5 => 0xe7fe6ff3fcb2a77fe2ffafd3ffe25122e710439483f3e0006f74b62512263104000000000002d34b692ad594abafcf3bbbbeef020900ebf88fdfffd2257febffff99fffebff8f97ff12b57fe8ffcfd9fff273664200038e311104402f3d94daedd0000007bfc444550d0cb40
  | 1, 6 => 0xffffffffffedfebebffafe7ee3b4bc78297cf00902828a0c84802bb7bf7f7bbefffffffffff7f7ff6fd52affd4524256aab55084ab6b4bc78297cf12916968a5c9c91efb5122e71043f4837760007f74b6b7bf7f7bbefffffffffff7f7ff66d52afffffc0002aabaafadb4bf
  | 1, 7 => 0xdbefdbdfffffffffffffff7cf7b000000000009483c3c00042400002ad5bdd4500b7eaab550000b6bb7bf7420003fffd5545507f7fd4269524228a09fc3c3cf0c4a7a846fd7aef7cf38d03b3aa0cafb4bf930e131b1c4ee0f0f1c39370c72b7972f7b8e3ffc3ffff0c7f7eb6
  | 1, 8 => 0xfd52a6b5453f483d7c000fff4bfdbefdbdfffeddabebfaafe7c43bb7ba2f7bb436257febff07d3ff6b6952d6a8a36b403c3f0c183a8427366c6228b8e33332cca2f3d94d8c9918cd3471ccccd335d0c249fffff420003fffd554550ffffd44bc78297cf00b43c28f0ce58e3b
  | 1, 9 => 0x27366c6228b8e33332cca2f3d944bc78297cf09fc3c3cf0ce7ce3b92ad594abae492aaabaaf291494e3f80f83f01b6d7ffcff0fb5ffc6d52a6b54500000000000adb4bfb7bf7e71043ffff7765507f7ff6d9428bdd452d483ebf000e7c43bb7bf7f7bbefffffffffff7f7ff6
  | 1, 10 => 0xdbefdbdffffffffffffffd6cb6b4bc782954509fc3c3c500e7ce3bffffffffffffdabfffaaffff4bf6ffff6b7ffc0b7c000fffadbffffd52a422baff481554aaffff494484080844100000000000808009fffff420003fffd554550ffffd427162e730c38c033328082f34b6
  | 1, 11 => 0x6f76eef76db9eb3f3eccaeffdbf273665acd378e319996652f3d9db7bf7f7bbee492aaabaaf04202292ad594abafffffffffff524b40f7ff7ffbfef6b7ffebffffd3ffe92ad594abafffffffffff524b40fd52affd453f483fff000fff4bfffffffffffe492aaabaaf84a02b
  | 1, 12 => 0x4b4682954509e83c3c400e7cc3b4bc78297cf09fc3c3cf0ce7ce3b0000094abac0002aabaaf000000fffff422baffffd554fffffffd402ad50000000b7c000550000b40b7bf7e732cbffff776dda7f7ff627366ffffff8e33bbbeef2f3dbf27b76e73aeb9ff3f3efce6f7fb6
  | 1, 13 => 0xfffffffffffffffffffffffffffb4387d6830f627c3c35f3183bc4273666310438e331304402f3db6b7366f7b2cbfeb3fffcca7f7db6484080844100000000000808009fffff4a4413fffd554550ffffdd27366ef7efb8e33b3aece2f3dbf4bc78297cf09fc3c3cf0cc6ca2b
  | 1, 14 => 0x224484228b8e33332cca0209006ff7eef7efb9ff3f3efceefffbf27366e732cb8e33332cca2f3db6d8c9900000071cc444110d0c240fffffffffffffffffffffffffff27366e732cb8e33332cca2f3db692ad594abafffffffffff524b40b7bf7f7bbefffffffffff7f7ff6
  | 1, 15 => 0xe3f80f8ff352257fc9ff5f91ffdffffffffffedfebebffafc6ea2b4bc78297cf09fc3c3cf0cefdebf4bc78297cf09d83c3ca0ce7c43bb7bf7f7bbefffffffffff7f7ff627366e732cb9eb3f3ecca6f7db627bf7e73bef8f7f332fff2f3ff6fffff6b7cf3ffffd7cf5cffffff
  | 2, 0 => 0x27366e232030a33300cc02d3db44840808441000000000008080092512263104000000000002d34b6fd52a6b5453f483d7c000fff4bfd9428bdd453f483fff000f7c43b6d52a6b54539483d3c000eff4bfe3f80fdff512257febff0f91fff92ad584228bffff776dda524b40
  | 2, 1 => 0x27366fff6db8e33bbbcca2f3dbffffffffffffffffffffffffffffb73e7f7b3cfee3f3f3cfb3f3df624306c6020b00303020c20831846d52a6b54509483c3c000eff4bffd52ad68003f483fff000fff494fffffffffffffffffffffffffffb4387d6830f603c3c30f33935d4
  | 2, 2 => 0x2ad5bdfffc0b7eaabfff000b6b27366e732cb9eb3336cca2f7db627b76e73aeb8f73332fce2f3fb64bc78297cf09fc3c3cf0ce7ce3b4bc78bdfffc9fc3ebffafe7ce3b00000297cf00002828a0c00002bfffff420003fffd554550d6eb4002ad5002bac0b7c000fff000b40
  | 2, 3 => 0x92ad594abafffffffffff524b40daedd9cefbfffffffffffd2cb49b4387d6830f603c3c30f31831c4fffff420003fffd554550ffffd427bf7e73bef8f3b332eef2f3db6ffd7a420003ffc1554500fffe94b7bf7f7bbefffbbfffeef7f7db6fffffffd453fffffff550ffffff
  | 2, 4 => 0xfffffe732cbffff776ddafffff600000bdfffc0002aabaaf00002bd8c99084c3071ccc4c314d0c249273666330c38e33130c482f3db627366e732cbbef7776dda7f7ff6fffff422baffffd554fffffffd4010202110408403030000270432fd52affd453f483fff000fff4bf
  | 2, 5 => 0xd840818c4107080ccd000d0c00990081108104600c0c1031100040fd7afffd75ff4bffff0f3fff5fffffffe71043ffff776550fffff6e3fd5f83fad2b7ffc0ffff91ffc27366e710438e333324402f3db600000bdfffc9482abfaaf02402b6d52a6b54500000000000adb4bf
  | 2, 6 => 0x27bf7e732cb8f7f332dda2f3ff66fd7aef7cf39fc3f3ef0ceffebf022440022880a30000cca0009004bc78297cf09d83c3ca0cc6c02b000000000000254000550000b406ff7eef7efb9ff3f3efceefffbfff76efff6dbfeb3fffccafffdbf27366e732cb8c2333288a2f34b6
  | 2, 7 => 0x4bc78297cf09fc3c3cf0ce7ce3bd8c9918cd347188ccd225d0c00927bf7e73bef8f7f332fff2f3ff6d8c9918cd3471ccccd335d0c249fffffffd453fffffff550ffffff0000094830c00002830a3000000b6bd7d6abaf693ebebaff1831c40000018cd340000889225000009
  | 2, 8 => 0x6d52a6b54500000000000adb4bffffffffffffcf3bbbbeefafbdbfb4387d6830f603c3c30f31831c4fffffffffff6b7ffebffffdbfffd84080000007080444000d0c0006ff7eef7efb8f33b3aeceafbdbf4bc78297cf09fc3c3cf0ce7ce3b4bc78297cf09fc3c3cf0ce7ce3b
  | 2, 9 => 0xfffff6b5453fffd554550ffffff6d52a4200000000000000adb49427b76e732cb9ff3736dca6f7fb6e3f80f97ff12257fe8ffcf91fff27366e732cb8e77332dda2f3ff60c02a034050948001400006e003fd52a6b5453f481554000fff4bffffff420003fffd554550ffffd4
  | 2, 10 => 0x295450000000000000002b92ad5bdffffffffffffff524b6b4bc78297cf09fc3c3cf0ce7ce3b0000000000030c444411050424027366e732ca082222288a042022fffff420003fffd554550ffffd4daedd9cefbfffffffffffd2cb49b7bf7f7b2cbfffffffdda7f7ff6
  | 2, 11 => 0x254000550000b40b7bf7420003cf391104402f3d949224494a28bfeb3fffcca5249000000094830c00002830a3000000b7366d68003feb3fff4407f7d94ffd7afffcf3ffc3ffff0cfffebf4befd297ffc9febc3cfafe7ce3b4840808441030c4444110d0c249
  | 2, 12 => 0x27bf7ffffff8f7fbbbfff2f3ffffffffffffffef7fffbfffffbfff2736642228b8e31110cca2f3d944bc78bdfffc9fc3ebffafe7ce3b4bc78297cf09f83c3ce0ce7cc3be3f80fd3fc92257fe2ffaf91ffe6ff7e6b7cf38f33938e4cafbdbffffaa4200036255540550fdbfd4
  | 2, 13 => 0xb7bf7f7bbefef7fffbfff7f3ff6fffffffffffcf3bbbbeefafbdbf6ff7e4200038f31110440afbd944befd297ffc9fffc3cfffe7cf7b27bf7422baf8f7d110fff2f3fd46ffff6b7ffc0b7c000fffadbfffb4387d68003603c3c30501831c4b7bf7f79043fffffff5507f7ff6
  | 2, 14 => 0xb7b76f7baebfff3ffffce7f7fb64b4682974d09e83c3cc08e7cc3bffd7a6b7cf3ffc3d7cf0cfffebffd52affd453d483fbf000eff4bf0000000000120141400501811c4fd52afffffff483fffaaffff4bf000550000ac9da801400f024000b7bf7f7bbefffffffffff7f7ff6
  | 2, 15 => 0xfffff420003fffd554550ffffd44bc78297cf09fc3c3cf0ce7ce3b02a54842aab9ff3f3efce424b00fffffd6830ffffd7d75f3ffffd4b4387420003603c1400501831c4b7bf7f7bbefcf3bbbbeef2f3db692ad5bdfffe492aaabaaf00002b49428297cf09483c3ca0ce7c43b
  | 3, 0 => 0xf7f87febf0f627ffc3ff3f93ffcfd7afffd75ff4bffff0f3fff5ff4bc78297cf09fd7c3cf5ce7cf7bfd52affd453c403bbb000afb4bf00000bdd4500002aab00000002b494282954509483c3c000e7c43b4bc782954509fc1414500e7ce3bfd5abffd557f48ffff031fff4ff
  | 3, 1 => 0x4bc78297ffc9fc3c3cfafe7ce3b27366e732cb8e33332cca2f3db6fd52affd453f483fff000fff4bf000000000000000000000291494b7bf7f7bbefffffffffff7f7ff6b73e7f7b3cfee3f3f3cfb3f3df6d8c9918cd34f5cccdd335d2c249fffff420003fffd554550ffffd4
  | 3, 2 => 0xd8c9910892471ccccd335d0c240effaafb7f512257fc0ff0fdbffffffffffffffffffffffffffffffffffffffffedfebebffafe7ee3b27366e73bef8e33332eef2f3db69008110810470cc4c513150424000000000001b6d55545507b5fd427366e732cb8e33332cca2f3db6
  | 3, 3 => 0x27366c6020b8e313124c22f3d94b6bd7d6abafffffffffff5a7bc49028594830f603c3c30f3100140b4387d6830f60283c30a3183084e3f80f83f012257fc0ff0f91ffcd848918c514600c0c1031908049ffffffffffe492aaabaaf84a02bb4387d6830f603c3c30f31831c4
  | 3, 4 => 0xb5bbec0002aabaaf000022b7bf7ffffffffffffffff7f7fff92ad594abae4b7eaabfff000b401400706800ed4a80170030260004bc78bdfffc0902aabaaf84802b4bc78297cf09fc3c3cf0ce7ce3bffffffffffffffffffffffffffffd52aef5453f483f7e000fff4bf
  | 3, 5 => 0xebff84000012b55540550fd9fd4e3f80f83fad2257fc0ffff91ffc27322e732430213322cc02d3db6b4306d6820b60303c30c2183184fd52affd453f483fff000fff4bf028500028a00b40000f0c000a00b7bf7f7bbefffffffffff7f7ff64bc782954509fc3c3c500e7ce3b
  | 3, 6 => 0xb7bf7f7bbefdffbfbffef6f7fb64bc782954509fc3c3c500e7ce3b92ad594abaffdabfffaaf524000fd52afffffff483fffaaffff4bf25326e7124b84333320c22f35b6b4387ffffff603ebebaff1831ef4befd297cf09fffc3cf5ce7cf7bd8408bdd4507082eef000d0c02b
  | 3, 7 => 0x6f76eef76db8e33332ccaafbdbfb4387d6830f603c3c30f31831c4273666330c38e33130c482f3db60000005c0fc948003f00f024003ff56afff4d3fe83fffc08fffcbfdbefdbdfffffffffffffff7cf7bd84089cc413f483fff000d2c009e3f80f97f512257fc0ff0f91fff
  | 3, 8 => 0xfd52affd453f483fff000d6e02bb7bf76338e3ffffd7cf5c7f7ff64bc782974d09fc3c3cd08e7ce3b0028500030c003c0000f3000140fffffffffffffffffffffffffff27bf74200038f7d1105502f3fd4fffff5acd37fffdddd775ffffdd27366ffffff8e33bbbeef2f3dbf
  | 3, 9 => 0x48408000000000000000080800000000002bac0000000aaf000000ffffffffffe492aaabaafadb4bf6d52a6b5450000000000084a02b27366f7bbef8e33bbbeef2f3db6e3f80fcbfad2257febffff91ffc27366e732cb8e33332cca2f3db6b7bf7e73aebfffff7efde7f7ff6
  | 3, 10 => 0xffd7afffcf3fd83fffa0cfff4bfffffffffffe4b7eaabfff84ab6b02ad5002bac0928000aaf000000fd52ae71043f483776000fff4b64bc782954509d83c3c000e7c43bdaedd94abafffffffffffd2cb40d8c1818cc3071c0ccd304d0c209
  | 3, 11 => 0x9480014000024000ffffffffffe492aaabaaf84a02b92ad594abafffffffffff524b40d8c9918cd34614ccc9335d08249fd52affd453f483fff000fff4bfb7366420003feb15544407f7d9427b764228a39ff3d3cf4c6f7f9400000a532c8000222288a000022
  | 3, 12 => 0x494282954500000000000a5843b27366ef76db8e33332cca2f3dbf4840818cd340000889225808009fd52affd75ff483fff0a3fff4bf000000000000000000000000000271626330c08e03030c082f3cb6e3f80fdfffd2257febffff91ffff3fd54000036b7d540550f91fd4
  | 3, 13 => 0x48c99084d34014c000335808249b7bf7f7bbefffffffffff7f7ff627366e732cb8e33332cca2f3db64b4682974d09c83c3c808e7c43b92ad594abafffffffffff524b40273666310438e311104402f3db64be7c297ef89ff3c3cfcee7cf3b6fd7a6b7cf09fc3c3cf0ceffebf
  | 3, 14 => 0xb7366e732cbfeb3776cca7f7db602ad5002bac0b7c000fff000b40ffd7affd453ffc3fff500fffebf273e7e733cf8e3f332cfb2f3df6fffffffffffffffffffffffffff92ad594abafffffffffff524b402512242000000000000002d3494fbf99f8ff35635ffc9ff5f99ffd
  | 3, 15 => 0xb4387d6830f603c3c30f3102140fd52affd453f483fff000fff4bffd52affd452d483ebf000e7e43bffffffffffffdabfffaaffff4bffffffffffffcd2bbbbaafafb4bfb7bf7f7bbefffffffffff7f7ff64bcf9297df49fcfc3cf3de7ce7bfffffe732cb6b7f762ddafdbff6
  | 4, 0 => 0xfffffffd453fffffff550ffffffff76efff6dbfeb3fffccafffdbf02a54002aa80b70000fce000b0002ad50028a00b7c000f5c000b40241024200000000000000083084fd52affd453f483fff000fff4bfe3f80f83f012257fc0ff0f91ffc4bc78297cf09fc3c3cf0cc6ca2b
  | 4, 1 => 0x25122e7104384033320002f34b6ffffff7bbeffffffffffffffff600000000001b6d55545507b5fd44bc78297cf09fc3c3cf0ce7ce3b2410242000120141400501831c4b4387d6abaf603c3c3aff1831c4fffffffffffffffffffffffffffdbefdbdffffffffffffffd6cb6b
  | 4, 2 => 0xfffffffffff693ebebaff9cb1efb4387d6830e40282830a3002000fd7afffd75f603c3c30f3bdb5ffdaedd000003fffd554550d2cb4000891000924014c00033500024027366e732ca082222288a2d34b602ad5002bac0b7c000fff000b4002ad594abac0b7c283fff000b40
  | 4, 3 => 0x295450000000000000002bdbefd000003fffd554550f7cf50d8c9918cd3471ccccd335d0c249fffffffffffffffffffffffffffd8c9918c41071ccccd110d0c24992ad594abaedfebebffaf424a0027366e732cb8e33332cca2f3db6fd52affd453f483fff000fff4bf
  | 4, 4 => 0xff76ee732cbfeb3776ccafffdb6028500000009fc1414500424a00e3f80fcbf0d2257fc3ff3f91ffc00000bdfffc0002aabaaf00002bfffffffffffffffffffffffffff6f76eef76db8e33b3accaafbdbf27b764200039ff15145406f7f9427366f7b3cf8e333b3ceb2f3db6
  | 4, 5 => 0xfffff6b7cf2dfebc3cf0ce7ee3b00000000001b6d5554550524b4000000000001b4815540007b5494d8c9918cd344108889225808009ffffffffcf3ffffffff5cffffff0000000000096c1414500634e106ff7e6b7cf39ff3d3cf4cefffbffffff420002dfe9414500e7ee10
  | 4, 6 => 0xfff7efffefbfff3ffffceffffbfff76e420003feb1554440fffd946ff7ee732cb9ff3736dcaefffb648c18084c3011c0c0c304c0c209ffffffff6dbfffffffddafffffffffffffffffdffbfbffefefffbffffffd6abafffffffffffd6eb40dbefd297cf3ffffd7cf5cf7cf7b
  | 4, 7 => 0xffffffffffffffffffffffffffffffffffd453fdabfff000fff4bfffffffffffffdabfffaafd6e02bfffffffffffffffffffffffffff90000000003f4815540005240006ff7e4200039ff1514540efff94fffff420003fda9554000fff494fffffd68003fffffff550ffffd4
  | 4, 8 => 0x92ad50028a3ffffd7cf5c524b4093af5b5bbefffffffffff774f729285094a8a3ffc3ffff0c524a00fffffffffffffbbfffeeffffdbf4bc782130c09fc3434d08e7ce32b7bf7f7bbefffffffffff566b62fffffffffffffffffffffd6eb6bff76effd453feb3fff440fffdbf
  | 4, 9 => 0xff76efff6dbfca3fff88afff4bffffffe732cbffff776ddafffff6fffffffffffffebffffaffffebffffffffffffffffffffffffffff4bc780028a09fc3c3cf0ce7ce10ffd7afffcf2dfc3ebff0ce7ee3bfffffc6228bffff776ddaffffd4fffffffffffffffffffffffffff
  | 4, 10 => 0x9089110892471ccccd335504240fffff420003cf39110440afbd944be7cad7efb9ff3f3efcee7cf3bfffff6330c3ffff574d58fffff6ffffffffffecf2babbeafa7ac3bfffff4228a3ffffd7cf5cffffd40000000000186111104402b1d94fffffffffffcf3bbbbeef86a92b
  | 4, 11 => 0xfffffffffffffffffffffffffff6ff7eef7efa9fe3e3ef8ee7ee3bdbc78bdfcf3ffc3ffff0cf7ce3bdbefd94abaffffffffffff7cf50ff76efff6dbce33bbbccaafbdbf92ad5948003fffffff550524b40ffffffffffffffffffffffffffffffffef7efbfffff7efdeffffff
  | 4, 12 => 0xfffffe732cbcf3b332ccaafbdb6ffffffffffffffffffffff7ef7b
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 108 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 108 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 610 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 610 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 610 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 610 then wireAt i else 0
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
  | 5 => 7
  | 6 => 154
  | 7 => 700
  | 8 => 477
  | 9 => 16
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xbdfc236fa0398fa345e99feb33e521311041bcad0b89a720007e525d
  | 6, 0 => 0x6971531b68a6cca36714447b654cc01e63b6a3d7628a4b7c601e514f5fd774765dcae3885d89965d5c22d6205b9d58335aba9d4d59dc7d0d597edc3858b2aae8582bea7957042adb56f498c256500f7655a3f94151235a234c0251464bd82d134b22251e4a4150294634fd6244f502334115d2d23d83a5a93c8a1c6a3abd3a943a9f7a4a3a68245237eba0b137cd41c5367ae74d35f2943a32f7e86f2c46adea2ae3a6f128c89768288b59892493e8a923d299f723b187e51c9e735918a5ed3b175326cb1348e38e10c158f0104e9c82101fb9ab0d27ed9f0c7a1ccd097411e707035de8061ee6bc059781af04eb2c550393412f02c2dc6c024d935301294fc5
  | 6, 1 => 0xdbd89dc3dba9baecda67625bd9ef2bd8d450a112d3960f1fd1184709d0ced049d0687b4dcf5c0d98ca9768fcc70c57e5c6209721c1886fbfc179a1d2c02a4debbe3ba099bc558005ba55029fb74d6607b6345054b04d615ab0165148ae25845cadb63f87ad6eb792abdb91fca85350bfa84ab641a6b57597a2bcef79a1fcf778a1e5f1caa1d039e3a1be7569a16a2909a0178ca19aef8e7b9a36bbe997bcf9fc973eefdd915c244d911bc24f8f9c8d7d8f34ffe18d0cbf178cd9deaa896030c88931e15087e3e4d6859b2774836b2d9e7ad42a1779be36c9797c3ef178369115779c3eb177124d8775a14cd671c0fdb470c287266f174ade6cf515336aebe5e5
  | 6, 2 => 0xfe445f51fb607e37fad98964f9c0893ff80c42edf4858909f3ae76cdf3853c73f37ae11bf1c5a5a3f0eb1e4aefcf476cef63c25cee664bfbedcda615e9ee76b4e976af2ee8814dfae731e634e639d85ee451d096e395de76e2755f68df1f77e8de8fca65dcfd423d
  | 7, 0 => 0x13cca60e13b0aa691399e5af130cb9c81302902812d7f45f12ba18901264e6ce12344f221232c1a112244500120d0f3e11a581a211a3e9221137c77610f75cf3106aac061055792e101fb9ab101383e80f2360c70f160fd70e6fa2b50e3a65150e3120a60e150fb00d16d6460cd582ae0cb1462a0c52c6710c110c300c1013f00b67d7a50ac3c2f00aacf1fd0a8dbed60a4866b60a35e04f0a27a3d709c3bd870975d7d208b4d95c0703f3cf0650a42c060a6a3f060515770593684104f27c6e04efe59204ef222904e85f4804d04f7504bc7839045d2b9c04311bd2042d1db2032b7c5c02d6b59701dfd2d501701e9d00ddacaa0076f4bb006f4674002bd691
  | 7, 1 => 0x2b6264c42b18875c2b00915b2aa9d01f2a71b0ff2a52b62929689b0728e7344628c82b4228727a442795f4ba276c2f1927531fb92709a5b4268b5817267858ab261f0583259602d1258993a2255e07d7252dcab123f4142323daaaca23981680233bb58922ee6797228d49a221c1a0cc21811b9d21462e5920e55250202c095d2007b2701fca32a51f6332001f5c86281e509fbc1e15127d1dab52191d9eec041d6f7c091cbc460c1c98c68b1c8d0fad1c71e4881c402d061bd7173a1ba8c3501b8667f21b56186d1ae00c811acd78dd1ab5e84e1a65eb41193520121931313f19011df9185335d21776e90c1749637516d5794f166030cc1447746a13ce85ae
  | 7, 2 => 0x447f081143f8f180428bfec1425cbab842308009421dfd1941c9edef413e9ec74055f5ed3fa042613f30f0a73f2e5e1d3db5a0413daeaf7e3d79f0be3d53b7463d0d0d823cff97f63c58ab683c26095c3b6da7023b4f2ebc3b4aeb913a7aec1c3a75253539b5888339566fbc390150a33862d517380da3c3378487de37754f5e36fff84635d2ac5934cc6e563449c641343f2e5733c0fafa33a2557d335a973e333c9fe2327e91ab327dfa0532593d73320abe71316806b731443710311bb38730be63353096061d306723463056d5992f4f3ae72efc0c8a2eecde952db8c1c32d81fb0b2d63ce3e2cf1b2a32cc663a72ca043cc2c9b14692bb7946e2b80bea8
  | 7, 3 => 0x5a42c99259df749a59d13eaa59b50b98592b844c5908c12d58e63e395814b275580f9c8b57ec4b7057c407de57b3b768578360915772d70a56b3e7e056a319c9562a450e54fa100f548979ee5478e2af543f07e9536812ca533f520a5300cffb52f0824e52bede43527c346051920652517d8ba051057281508cb812500b2b294fee32ef4fd24aa64f9dc3754f52bb704f475a144f09e4544edfaee24ea8df604e350ad14dcababa4daf738d4cb95b1f4c1cf3cc4c0a60d84c0247bc4be9b81f4b730a184b5b394b4b1d245749b1e55248a6f855489bf204470492d146aed44446a5bd27466083eb464014534611317c45f90d0d45f008c244c5664a449cab7f
  | 7, 4 => 0x7658443675eb62dc759330d2742bb30773dba2437376092573196ec2731551ac71f0a60171b223f2719899b9717cb6c0716ac3be7131f8f070dab2b370c3ad05709c30a4706079157047e4446f4873c36e80cff66e3feb3d6d97da976d7311ac6d61a6ed6bdbbe3f6acca3e36a9dabb869a0eef068da98a76884795d679e9220661cab186551ebee650594a464b2fce363e0daa3639ff5ea63945c1162aa45776201f7bd6200f11861eb1f0e617e618d610e0eaf6101f15c60c2b5c86039df88601628c45ed797795e7a48b85e12bb1c5db06e0b5d4d318a5d378f395cbea7345bffbba95bd404c65bc1399a5bb265c85b4b4ee95ab49b4a5a82492a5a6ac51a
  | 7, 5 => 0x89a815928995473f898c180c8978ff7f883a1e28880affe887ef607b87e64047875bae168706894b86d4761386b263aa8698f62586916997868b433b867a87588653a9c8863e76f0861c2e0f85d32e1385120b8f84288f378406884283fe0d7282f4bbaa828287ca82649a20823aeeab81fa09f280acc0b2801ede11800721cb800163fe7f98942f7f7740317f570ff07f24c8b47ef40c837ed72b9e7ebd748f7eabcc7b7ea358697e36f1407e1a41d17de9c7417dd0fff87d6d98b07d6c15fc7d13eaf27d0d2faf7d033f977cd4847c7c27f26a7b7c66037b3c6fc47ab94d377a94adbc7a0c83bf799058d5796f777579473eb678bfb3597708dc6a76689af4
  | 7, 6 => 0x9f4636889ed032089ec525f09e937c8b9e5b78069e54e8699e5494c79dba3eba9db7aeba9d1992669cbc98229ca404429c8253ef9c7ff3d09c7455d99b196dfa9b0e5f319a8f70539a3a2cdd9a36bbe999c3a88c99a7df6a99a42e6b993a630598d765599894b091984822e496c848689621f42295ccbce595c5ea9c954e69d194fe525c949cb6d393b4f31692cbdb9a92a543ce91eef7d391c014fc91a252bb919c8153916f65b490662afa905fae46901c17b58fcb74758f8a8fbc8f212ce38f1e1dd48f0439188eea1bbb8eac1c1c8e756af48e441ff08df3f5888deb1aab8de4625f8d6196138cbe77118c492e8e8b7973b78b333b408a6c67b38a3541e5
  | 7, 7 => 0xb9375b9fb9042b79b874fc83b866699ab845b87ab777c4cfb75f0935b7599c14b7103733b6149251b5582c3eb5179399b44eccd3b398956eb33107d2b2df2d80b20f071eb1c24a7fb1a56d88b13acbfab0c05a58b05e22f7b03607c1affadb47afa095e0af750a15af12edf9adf6a185ad6d85a0ad5e4d20ad5428b2acabc3d2abbbaa1baa66fef0aa32c403a9e134e3a98b533fa93de178a920185fa8b96270a890d603a7fb0f6da750c4cfa728727da71f7285a711bd3ba6572f44a637c91aa5d11986a5037e37a4acc873a2d128c4a2af6169a284122ba1996e1ba18075eca13f0550a11d15f3a11191f4a0fb21b0a0aa0458a0178ca19fd7c7a49fac8b84
  | 7, 8 => 0xd43ee6d4d43b4710d40fa247d3e8f60cd3c8e790d3a96ad8d39c51fed3208cfbd2fd7436d28a48fcd2218c4dd06b46ecd02833bad0070b00cf1008b0cefcf6b9ced66d1acdf784aecdd54932cdb88d33cd886acdcd3d5fe9cd221a8cccfc7b30ccd5d24dcc9ce5a2cc8c178bcc478247cc057ca9cbc0b069cbba9cc1cb767168cb64243acb530f25ca3e3972c9b7449fc945605bc8f6e72fc7acca24c77b0414c7668962c56630fac491dd22c412c2bac4009111c398714fc30144a4c2589c56c1816788c1062219c0a6a639bf9a88d3bf4c849dbe31eb63bdde9a4abdd7fd38bd57b953bd440736bd0f724abced9093bc93dd40bc21c0afbace1b3bbaae640c
  | 7, 9 => 0xeb57e23bea58daf6ea34180eea1e3f88ea14b0c9ea0b8d84e963a711e7c77049e753c180e734feb3e630e206e5eb0704e5d83bd8e58477b0e4cb9d88e4951a20e3e840e8e35cd5d9e2e25028e2a182a8e270f368e243d4c0e2269ec9e1db0a1ce13de105e13c4d92e0ec539ce0c3e70de01c9ac7dfcc4edcdf9f142bdebad3e1deaecad4de4dcd44ddeb0a02dd17d239dc05a8dadb7056dcdb57d808db4e918ddb126aabdac56bb6da9c6c3ada222d67d9a9e3e8d969bdaed944bbf7d8bcdf0bd84c0d0fd6f70c71d6dac6d3d69e9c4fd633f60ad600bbaed600ba5dd5e11923d5cab487d5723b89d54286e8d4fca1f7d4faffb6d4f9c91cd4c3fe82d4a25d6a
  | 7, 10 => 0xff7515cefef5b678fdd85e3dfdcf3e09fd9364acfd8d0b63fd44abd8fd0dbf9cfcbd73d5fc868856fc792c06fc7440fdfbc92630fb7b65c8fb48fb2ef9ff19d6f9fde3c6f9ef8604f9c1622cf94dc031f8f72775f8aa079bf86b858cf860be5ef7aedcd5f7a652a3f78595cbf77781f7f76914c4f6f0d14df6934b7bf5603df3f51d45bdf4cad83af4a67251f4a23e7bf4920bdcf48c562bf4119e02f3cf99bdf383f695f371a3e4f35513bef2fce8b4f2f19ae5f23e7812f15e1807f07dab7eef6f7f02ef68ee2cee573222edab5e4fed7f06a7ecb0f16cec5198b6ec1a5c24ec18f9fbebc656c8ebbf6fd7eb7c2e94
  | 8, 0 => 0x292cd5a028d3e307281f54352651630824ebbc0224bbdf5924792cd824582c842406283b239cfdf322a83ace20d53b2f207f55311e4a28f41e1533201d6cc1251d12c60c1c429a3b1b23c1681aea0a4d1a8a871e1a69146e1a017ca419cec221194af0fa17e236e617beeb92179e9253165c071916410bfc15ecdf7b15c9f8f415837862144d75e4143b447a137f559c1344524f133beb4813172ba711a74fbc1134d98b0e0eabe20dd52f760dc84fe20c8c6ab90c61d3620c5d09e50c3965cf0a7b81a90a1983df09d68ccf0958a75707db97c806eb5efe05dedabf053879fc04782a1603b7b6530373a7290335e21d00e490f200e34df100ddf2a300274461
  | 8, 1 => 0x4824f9f147b97a1f462e36a1460f7327455186bb454ab35b451c491b45189047451304ac44fac76444bce07c4464ac9d43007ac441f729fd416b83fa41063c8740c7e70740bb7374404f1c0b3ff68f7c3ef803273edf9d383e95daab3e8e344a3d6e44253d5b38783d421e443cd658e83c6a999e3ad1ad2e3ab903833a5d6d8d392c4c5d39278ce538e1339038b5980338334b8d375cae6736a4a3bc3674907336703f89360b263135d682b235758c3a34fa3e95348ca959346eef69342fa7293415ef49340a2dc33242a89b31cf51d53158e5f730dfb2f8306723462fa0f73f2eeb9d9e2ee480802de250752dbc729b2c70379f2b6edaf12b61d08529488055
  | 8, 2 => 0x6589e6d0650d018564fe0ced642c250c63e0daa3637cf86f63794d0762c0d36d6256236e61ea5a3f61acaf4061aab76f6182ff0960e2837260800df65ffebdc45fe8db155faa0f485f09e6af5f0070025e76f40d5dfdfb1f5d9313835d7a95f95c2fe5c95c09abb45b9c324c5b642e405b104e755ad63cb15abc8ed058d3deb9586cdc5d56e8bb2356bc14ea55eec6f4551c322b53064a7252f4ce4052c74340529774c25288adbf5148bef550a5f51e5024b8534fd860234f47666b4f23b3f54f18773d4e0283ef4d54562f4ca88dbe4c976bcf4c197ce34beff0934b8bd0864b68370a49c077444999d4f84982a83a490f85aa48ecdfec485d335648262bfc
  | 8, 3 => 0x89002969873abcfc86ca8c49863e8dca8612f9bc8552cf1785096e75848e733984833e2e847d64f584515c62838f11738335bccb8269d1828245fc6c808328c37ee8f9c37e66cd0b7e439ce07df89e587dbe67387cd45cc07cd1c3137b560a617b4f81ea7b0410d47a915ed17a73dcc579925e63796de2c7781bbe887703944876c6f0657656ba3b762e800a7610422375ae762f75835276757993917546e97a748f851c7433b9e7723112c270253891701cc08b6ffad12e6fe334a96fdeeb236fc605806ddf9bf86dd68e346db13d6a6ce1db266bdfc9916bc50eb06ba28d866b6945db6aad1ab56a43e06669f7689d687be4eb67fd978d6684927765a07173
  | 8, 4 => 0xaec60e88ae9e95c5ae13f666adeac070adb40031ad8c860fad2b887fac0707d9aa8f5ebaaa57ed2ba9dcb0daa8a06769a8836763a87d0737a7451c10a729c84aa6c36e48a5131d6fa4d49b60a44f8f04a390573ea2dc573ea2856c09a1f93924a1227608a0580e3a9fdffdca9f665d639e6b37349db428559d7dd3be9d5b548d9d4346a79b53d3019b2729919af4a6149ae477109a412a4699ef25fd99d191d899a889eb999d40fd9980045f99563c299953801d980b9786973ed5bb971576b396d0746a969dce7695cf9faa95ccbce59430861d92e93b1e904481bd8e6174548cbc55858c564a1f8c2c63ac8bd5dd3d8abc432d8a5c00318a31c075891d8b73
  | 8, 5 => 0xd12c9509d0cad57cd0a58c92d0a04b2ccfb0dd63cfa4cb5dcf539ec1cf3c511ccf2a06eace077de0cd087d4bccf7257bccaea0ebcb644391cad798a1cacc134fcaada87dcaa8a944c9a9074bc8df9adec8ddcc02c88e04d1c871ab81c7bf2e41c5abd77cc5abd254c57106b6c33e8f23c31a71ffc28895cfc2838668c24ca125c24a4dcbc2054b3fc174ce48c05ae385c01f313fbf932072bf6ba5fcbf203be4bf043721be9151c1be46a967bd29a123bcfc50b1bceb6dddbc493651bbe65413baf6b536ba7e2584b94a71c2b8d96746b8c5c946b7f3667ab7687b7fb6e81122b68da774b4bc9425b2eae545b29d1a79b1c03c6db1b9b89cb0ba412eafe6373a
  | 8, 6 => 0xef56e089ef463ff4ee43f5cfee40ed3becdca221ec4d3744eb9a0147eb9773f1eb629153ea6b2033ea1cb7a9e9c11186e9699c09e955a311e7ab06f8e7a23e5ee7919837e646e807e60659a2e5b9d19ce5b3348ae59bb07ae42de242e3e7eb29e3c899bae1daa23be152439de04b7191dfdc66f4df995cf2df333469def13f23ded08536ddcd5c28dd4e61d9dcdb46dbdcae7700dc6d9039db9cc1d4db9620ccda67937eda3bba91d9ce1a0cd98aad38d980a4dad965f631d92f797bd8a178c2d8a058a1d85ec19bd76b586dd744e4e4d6d9413cd5d1d8d7d5a17579d56a2110d46d5c29d33ae6d7d303e22ad2ef3c3dd2e7ae7fd2093797d1f2a976d14d2c02
  | 8, 7 => 0xff4ee851ff27f417fe4a5a22fdcbb131fd23babefc566e63fc481500fc278b8cfbb7c077fb8c9ad2fb7f6cb6fb7dff07f7e6f7f4f649ea54f589f083f4ea3e47f4d53b27f4062968f3b5d1abf3a764faf3481209f2d80fa1f1714c2bf110d2ecf0ed0e96f0cb414af0ca0198f08bbb4af023cf4b
  | 9, 0 => 0xfbb07c3ff1b3c92fac905a359222e77085e9baae823aeeab6992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe82eaf1240227957f711f2fca40ebf39420c51f0e9
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x1cc4040a300001cc4040630000084600c83000001e63101300000d932084300000dc605043000011c354c0300000c806884300000c96310130000000404142000010921080300001cc4248430000084068c83000010126041300000846008530000119430c03000001621080300000c563101300001d9430c0300001c840484300000c8210c03000008460109300000000008010100084200123000001663101300001cc464803000009c104403000008406880300821cc40484400001d46310130087101320844008311921080400
  | 1 => 0xc521080300001c963101300001d461501300000c9320843000010132084300000d5210803000010121080300001096310130000195631013000018d631013000010865109300000c8210803000008436080300001c863101300000dd210803000011921080300001cc404123000008006884300000d5320843000008465109300001d5631013000010d63101300000842000e300001c163101300000c861109300000dc21484300000c163101300001cc40484300000c821012300001c836454300001c420480300001c563101300
  | 2 => 0x2101220000000610c92000000030402200000003208420000000631012000000063109200000001640a2000000042484200000002549420000000000000020000000016100000002100220000000000000010010d210803000018963101300000c865109300000dc60508300000d563101300000c1210803000001632084300001d8404c8300001c8314c43000011d63101300001c8354c0300001c861501300000c921080300000d921080300001c4354c0300000c8610c9300000c8210023000018563101300001cc61501300
  | 3 => 0x3600220000000620c52000000006012200000003040a2000000032012200000004048420000000304c020000000324c82000000030406200000002100a2000000000812200000003540e200000000080a2000000003812200000004040e200000006110920000000430c02000000000806200000006050c20000000058c92000000005901200000000280e20000000434022000000036514200000003645420000000600c8200000000690120000000314c0200000000180e200000000000000000000460d52000000040441200
  | 4 => 0x4041220000000620d5200000006510920000000464c020000000324c020000000028122000000005884200000002000e200000003640a200000000181220000000058022000000060095200000000588020000000600c92000000042508200000000541420000000610d5200000000180a20000000165142000000036085200000000580e200000004340a2000000041504200000004050920000000265142000000043406200000006550120000000058c02000000021080200000002148420000000635012000000035484200
  | 5 => 0x1545420000000615012000000065101200000006108120000000210c02000000020012200000003208020000000068c020000000314c420000000360552000000006880200000000640e2000000005812200000003000e2000000036080200000000580a200000004240220000000058062000000031484200000000590d2000000046480200000000645420000000600d52000000026006200000000000000300000354122000000036406200000000651420000000354c820000000058c1200000003140e200000000000e100
  | 6 => 0x2100e200000006050420000000404c8200000000080e20000000310c0200000003608120000000059092000000062101200000003001220000000354802000000040480200000003000a20000000605082000000032484200000006010d2000000010440200000002000a2000000030006200000006010920000000354c020000000434c0200000006111520000000200062000000063016200000003240e200000004240a2000000026041200000000640a200000004350c200000003141220000000404162000000042406200
  | 7 => 0x3248020000000364802000000032006200000004341220000000424c820000000320942000000030412200000006250120000000320022000000036412200000006109520000000404d520000000354d4200000002048020000000424c020000000260022000000043484200000004040a20000000405002000000045514200000003048420000000404062000000036041200000004340e20000000600c52000000031480200000003609520000000068842000000046402200000003040e20000000600852000000032412200
  | 8 => 0xa1000000042480200000003240a20000000068c8200000002600e20000000324062000000036484200000004050d20000000058c520000000404c020000000404c12000000032402200000003140a20000000320c0200000003140620000000058d520000000424122000000000014100000004348020000000404c920000000304802000000031402200000003540a20000000058c82000000035406200000004240e200000006311520000000404c52000000035402200000003200a20000000000d41000000040402200
  | 9 => 0x951000000000105100000000010c10000000000c510000000000941000000000115100000000005510000000000c9100000000001510000000000061000000000109100000000011410000000000c4100000000004110000000000c810000000000c1100000000010d10000000001081000000000040100000000010410000000001011000000000012100000000010010000000000811000000000054100000000008510000000000d510000000000c0100000000008010000000000841000000000002100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 52 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x602000040000
  | 6, 0 => 0xd82434190c0502e160a85026090901c221007828120e068301207058281208038180a04
  | 6, 1 => 0x188c05e2e0f8b4581e158a85228038243822078904e2612890460911084401f0f0243a1c
  | 6, 2 => 0x4824760f068241a09060e832081c8e00c37050d86035040d00e05048101209198c85e09
  | 6, 3 => 0x251280c49240248e462281888240a03c8621179080e4118100123f0c8f8283d12044203c
  | 6, 4 => 0x125219944a04f0f9389a2f240785c0c0f878384c220a4861c0812c602f
  | 7, 0 => 0x3319412533218ca60931184ac602997cbc532e970b65a29824ac592c15ca65629954a853
  | 7, 1 => 0x3a158c453399bca65629988c47238958127037960b609371b4d856359a8a66934158ce56
  | 7, 2 => 0x2da1cb8862b215085341a0902802b1fcfc623e9f0f65f299e8f2623c158ee563b1d4c45b
  | 7, 3 => 0x2b18930534b94cc4964aa50a68329a4d24914823d1c8d46189165345224a6882994ca653
  | 7, 4 => 0x29aa4b6a838a0d22625394d4ca55228caca239285409f4f274a6532b271369a41a64a656
  | 7, 5 => 0x29a2d66b24794ca6622dac412b03120ca653299e95e9d2b2b8ac832d94d5aac2b20d56aa
  | 7, 6 => 0x29958f2c361305807d4194cda995f9897c9e5eaf176ba2b2e57062049896eb75b2d56853
  | 7, 7 => 0x299899c5304988acbe66b30b2566596d94c929958a6ab29b218e714fb198a5b4194cacc4
  | 7, 8 => 0x6c20cac533115938b32e158ca536b988acd62b18974d56a14da66269344f41653b419e83
  | 7, 9 => 0x2a389c25b2b211067d7027cc4536fb78f0536e959265531159b8db6d188ac534aad1b262
  | 7, 10 => 0x2996dda562e14ca6ec75ba8c45374ba0a6e72d959cce557178a65a7216d40564195cace3
  | 7, 11 => 0x2996dea567a20de6f2393c5e0532b3bd886537960ac53558258a6a2dbb8ac6233994c6b0
  | 7, 12 => 0x2d3e4ac61411f8fc092d9f526532f988cea93c958f0537c164c4623814cec7529bdca6f6
  | 7, 13 => 0x7f258a6534a158bcfd299cd865b7e18924fb3814ca65b45958ac6e44970d6687d154a683
  | 7, 14 => 0x5494d508748b44a65b2994c12535020cfe7d29c10c5034d266050104824ea978016cb6ff
  | 7, 15 => 0x8494d666b5926a1053771620e9842259d4954e9e106cc2b16d205347234a68355aaa0d05
  | 7, 16 => 0x5016e1ab15814e185b41ab8fa53299b4ad0b29aecb70a4914d068331360a6b82da90acb4
  | 7, 17 => 0x2b16ca69c5d14cacd34a95a22cf5bad4c5100494d98622b2cca65635b29928f8794cb70e
  | 7, 18 => 0x4824c4716c16ca6532995916c47730d405341b5cc4ed5fc4d3d12752f0b6cd2994ca679
  | 7, 19 => 0x8b454b6562d98960d46f9a126d13d2b9a08367264c46229c519a597994cac532b14ca653
  | 7, 20 => 0x8e46c12ed31469d9194bba8a6537394dce5b5a460b6e435a0cac9c66159c6612e45daee1
  | 7, 21 => 0x7a94de6f229a10e4537820cacc44f989bc6229b163cb32b475dc566e168ac5b
  | 8, 0 => 0x29caa5328504864f262b14ca7239148e4b245048cc52231488c45390988a6563114e411f
  | 8, 1 => 0x94c90a72a29958ad2e944b4c45590ca8ac56914b0c4532b4a646a08fcad4056314a4aa56
  | 8, 2 => 0x96c8640559994ca66294956645398caa47225015a430e954c1412f95480ad2031158ad22
  | 8, 3 => 0x9149a61363147e665395188a6563148a6a5329cd1406229958c4569518a3f212b14cac62
  | 8, 4 => 0x90488ac539a14e732990cca54539d4e63f2094cc27056504c641239a958a72090cdcac56
  | 8, 5 => 0x8f954c52231484c4538f958a7359294ca6568fc8269299a958a726954d63f2c2a9594055
  | 8, 6 => 0x90158a71f2a94e6a5629cbe6b2a2994cc46290cf678568fc826ea09e4ecad2a2998a6262
  | 8, 7 => 0x93c04a73b9514cc5209194ca7232b18a3f22954d670539f488ad212acd8ac6291ca4ab2a
  | 8, 8 => 0x9a94cad1f2b4ba5123314aa40562b154ad3529c8ca65591988aa539114e545590438ab2f
  | 8, 9 => 0x29954c53a9694ca7352b48d41219515a53229018a54569acdcad2b8fca540623114e52a0
  | 8, 10 => 0x9995a470e5015a4053314a6451f2b280c50e982826a6229c90ac5591caa492129958ab1f
  | 8, 11 => 0x3148940622998a4123954f66a5331488a6562b4f8ad219cca6646290954a72190188a656
  | 8, 12 => 0x9494caca090cc6525694ce8a6538fc8652538f98a713d9047e6b239594e6e552b4d26b2c
  | 8, 13 => 0x94954ad3091c8a4a559a94e5f202b49e5d01934aa791f8fc8646569ecd678532b15a6853
  | 8, 14 => 0x56314866b019dcd676a09495645299128140532994e7d359748ca7363115a4053
  | 9, 0 => 0x31188c46231188c46231188c46231188c462
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_123 roots_123 9 s ws hint
  | 1 => checkCutEntry dom_126 roots_126 7 s ws hint
  | 2 => checkCutEntry dom_63 roots_63 7 s ws hint
  | 3 => checkCutEntry dom_122 roots_122 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_122 _ hc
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
private theorem z5_16 : ∀ i, 16 ≤ i → i < 26 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 26 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_368 : ∀ i, 368 ≤ i → i < 373 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 368 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 373 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368)))))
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
private theorem z7_1456 : ∀ i, 1456 ≤ i → i < 1460 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 1456 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 1460 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 (range_split z7_192 z7_208)) (range_split z7_224 (range_split z7_240 z7_256))) (range_split (range_split z7_272 (range_split z7_288 z7_304)) (range_split z7_320 (range_split z7_336 z7_352))))) (range_split (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432))) (range_split (range_split z7_448 (range_split z7_464 z7_480)) (range_split z7_496 (range_split z7_512 z7_528)))) (range_split (range_split (range_split z7_544 (range_split z7_560 z7_576)) (range_split z7_592 (range_split z7_608 z7_624))) (range_split (range_split z7_640 (range_split z7_656 z7_672)) (range_split z7_688 (range_split z7_704 z7_720)))))) (range_split (range_split (range_split (range_split (range_split z7_736 z7_752) (range_split z7_768 (range_split z7_784 z7_800))) (range_split (range_split z7_816 (range_split z7_832 z7_848)) (range_split z7_864 (range_split z7_880 z7_896)))) (range_split (range_split (range_split z7_912 (range_split z7_928 z7_944)) (range_split z7_960 (range_split z7_976 z7_992))) (range_split (range_split z7_1008 (range_split z7_1024 z7_1040)) (range_split z7_1056 (range_split z7_1072 z7_1088))))) (range_split (range_split (range_split (range_split z7_1104 z7_1120) (range_split z7_1136 (range_split z7_1152 z7_1168))) (range_split (range_split z7_1184 (range_split z7_1200 z7_1216)) (range_split z7_1232 (range_split z7_1248 z7_1264)))) (range_split (range_split (range_split z7_1280 (range_split z7_1296 z7_1312)) (range_split z7_1328 (range_split z7_1344 z7_1360))) (range_split (range_split z7_1376 (range_split z7_1392 z7_1408)) (range_split z7_1424 (range_split z7_1440 z7_1456)))))))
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
private theorem z8_816 : ∀ i, 816 ≤ i → i < 823 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 7 816 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 823 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split z8_48 (range_split z8_64 z8_80))) (range_split (range_split z8_96 (range_split z8_112 z8_128)) (range_split (range_split z8_144 z8_160) (range_split z8_176 z8_192)))) (range_split (range_split (range_split z8_208 (range_split z8_224 z8_240)) (range_split z8_256 (range_split z8_272 z8_288))) (range_split (range_split z8_304 (range_split z8_320 z8_336)) (range_split (range_split z8_352 z8_368) (range_split z8_384 z8_400))))) (range_split (range_split (range_split (range_split z8_416 (range_split z8_432 z8_448)) (range_split z8_464 (range_split z8_480 z8_496))) (range_split (range_split z8_512 (range_split z8_528 z8_544)) (range_split (range_split z8_560 z8_576) (range_split z8_592 z8_608)))) (range_split (range_split (range_split z8_624 (range_split z8_640 z8_656)) (range_split z8_672 (range_split z8_688 z8_704))) (range_split (range_split z8_720 (range_split z8_736 z8_752)) (range_split (range_split z8_768 z8_784) (range_split z8_800 z8_816))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 47 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 15 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 47 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366915368696667578969296998498304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [9, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105439__k11_aux

theorem PEqualNP.Outside.V_meta_105439__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915368696667578969296998498304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366915368696667578969296998498304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105439__k11_aux.upper, PEqualNP.Outside.V_meta_105439__k11_aux.lower⟩
