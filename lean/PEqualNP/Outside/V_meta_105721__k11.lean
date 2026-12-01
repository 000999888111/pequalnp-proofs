import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_105721__k11_aux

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

def dom_120 : Nat := 0x1010101010101010101010101010101
def goal_120 : Nat := 0xffffffffff000000ff00000000000000ffffffffff000000ff00000000000000
def roots_120 : List Nat := [xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_110 : Nat := 0x5555000055550000555500005555
def goal_110 : Nat := 0xffffffffc0c0c0c0c000c00000000000ffffffffc0c0c0c0c000c00000000000
def roots_110 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_117 : Nat := 0x330033003300330033003300330033
def goal_117 : Nat := 0xffffffffa0a00000a0a0000000000000ffffffffa0a00000a0a0000000000000
def roots_117 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xffa0c00000000000ffa0c00000000000ffa0c00000000000ffa0c00000000000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_119 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff
def goal_119 : Nat := 0xffffffffe0e0c0c0a0a0000000000000ffffffffe0e0c0c0a0a0000000000000
def roots_119 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xffffffffffa00000ffa0000000000000ffffffffffa00000ffa0000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xffffffffffc0c0c0ff00c00000000000ffffffffffc0c0c0ff00c00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xffffffffffe0c0c0ffa0c00000000000ffffffffffe0c0c0ffa0c00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_120
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (32, 96), (40, 56), (40, 104), (48, 56), (48, 112), (64, 96), (72, 88), (72, 104), (80, 88), (80, 112)]
def r1sG : List Nat := [24, 24, 32, 40, 40, 48, 48, 64, 72, 72, 80, 80]
def r2sG : List Nat := [56, 88, 96, 56, 104, 56, 112, 96, 88, 104, 88, 112]
def mpG : Nat := 0xfff
def pool6G : List Nat := [79337044326496]
def xsM : List Nat := roots_120.map (· &&& dom_120)
def goalM : Nat := goal_120 &&& dom_120
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x6f7a5f78
  | 4, 0 => 0x3ba6780b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x10100000101000001010000010100008000800080008000800080008000804040404000000000404040400000002000000020000000200000002000001010101010101010000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 121 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc6331b07c003f80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6b73bafd52bfd6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_120 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_120 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_120 == dom_120) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_120 goalM u ys) : RunD dom_120 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_120 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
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
  scr dom_120 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_120 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_120 roots_120 goal_120 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_120 goal_120 := by
    have h0 : isConstB dom_120 goal_120 = false := by decide +kernel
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

end S_120

theorem low_120 : Lower dom_120 roots_120 goal_120 5 := S_120.noCircuit

namespace S_110
def pairsG : List (Nat × Nat) := [(6, 70), (14, 46), (14, 78), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 104), (42, 46), (42, 106), (44, 46), (44, 108), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 104), (74, 78), (74, 106), (76, 78), (76, 108)]
def r1sG : List Nat := [6, 14, 14, 32, 34, 36, 38, 38, 40, 42, 42, 44, 44, 64, 66, 66, 68, 68, 72, 74, 74, 76, 76]
def r2sG : List Nat := [70, 46, 78, 96, 98, 100, 46, 102, 104, 46, 106, 46, 108, 96, 70, 98, 70, 100, 104, 78, 106, 78, 108]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [81544486995552, 81424697679942]
def xsM : List Nat := roots_110.map (· &&& dom_110)
def goalM : Nat := goal_110 &&& dom_110
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa67ecfbd
  | 5, 0 => 0xf4e039d6
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x28280000282800002828000028284444000044440000444400004444aaaa000000000000aaaa0000000154000001540000015400000154020200000202000002020000020205555000055550000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x35605
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 111 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_110 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_110 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_110 == dom_110) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_110 goalM u ys) : RunD dom_110 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_110 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_110 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_110 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_110 roots_110 goal_110 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_110 goal_110 := by
    have h0 : isConstB dom_110 goal_110 = false := by decide +kernel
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

end S_110

theorem low_110 : Lower dom_110 roots_110 goal_110 6 := S_110.noCircuit

namespace S_117
def pairsG : List (Nat × Nat) := [(21, 53), (21, 85), (32, 96), (33, 97), (36, 100), (37, 53), (37, 101), (48, 112), (49, 53), (49, 113), (52, 53), (52, 116), (64, 96), (65, 97), (68, 100), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (84, 85), (84, 116)]
def r1sG : List Nat := [21, 21, 32, 33, 36, 37, 37, 48, 49, 49, 52, 52, 64, 65, 68, 69, 69, 80, 81, 81, 84, 84]
def r2sG : List Nat := [53, 85, 96, 97, 100, 53, 101, 112, 53, 113, 53, 116, 96, 97, 100, 85, 101, 112, 85, 113, 85, 116]
def mpG : Nat := 0x3fffff
def pool6G : List Nat := [76025574012256]
def xsM : List Nat := roots_117.map (· &&& dom_117)
def goalM : Nat := goal_117 &&& dom_117
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x51ded0a4
  | 4, 0 => 0x5cff578e
  | 5, 0 => 0xb71c3dee
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x33000000330000003300000033000088008800880088008800880088008b000300030003000300030003000308800000088000000880000008800033003300000000003300330000000080000000800000008000000080000330033003300330000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x5184
  | 5, 0, 0 => 0x2d285
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 118 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3e0f83368daf1cc73300c0c00ffc00000fff000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e8fa3769daf5cd73721c8eb7ffd52148fffade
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_117 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_117 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_117 == dom_117) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_117 goalM u ys) : RunD dom_117 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_117 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_117 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_117 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_117 roots_117 goal_117 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_117 goal_117 := by
    have h0 : isConstB dom_117 goal_117 = false := by decide +kernel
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

end S_117

theorem low_117 : Lower dom_117 roots_117 goal_117 6 := S_117.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(14, 46), (15, 47), (21, 53), (23, 55), (24, 56), (25, 57), (26, 58), (27, 59), (28, 60), (29, 61), (30, 62), (31, 63), (37, 53), (38, 46), (39, 47), (39, 55), (40, 56), (41, 57), (42, 46), (42, 58), (43, 47), (43, 59), (44, 46), (44, 60), (45, 47), (45, 61), (48, 56), (49, 53), (49, 57), (50, 58), (51, 55), (51, 59), (52, 53), (52, 60), (54, 55), (54, 62)]
def r1sG : List Nat := [14, 15, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 37, 38, 39, 39, 40, 41, 42, 42, 43, 43, 44, 44, 45, 45, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54]
def r2sG : List Nat := [46, 47, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 53, 46, 47, 55, 56, 57, 46, 58, 47, 59, 46, 60, 47, 61, 56, 53, 57, 58, 55, 59, 53, 60, 55, 62]
def mpG : Nat := 0xfffffffff
def pool6G : List Nat := [56260434406968, 47447362844718, 56243321190453]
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
  | 0, 0 => 0xffffff000ffc000ffc003ff0ff3f03c0ff0fce03ceccb0db32daae
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfffffffffffeab9ffcab7ff6ff3f4bd4ff0fce17ceccb5db32daae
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

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]]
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

namespace S_119
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (21, 53), (21, 85), (22, 86), (23, 55), (23, 87), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 102), (39, 55), (39, 103), (48, 112), (49, 53), (49, 113), (50, 114), (51, 55), (51, 115), (52, 53), (52, 116), (54, 55), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (80, 112), (81, 85), (81, 113), (82, 86), (82, 114), (83, 87), (83, 115), (84, 85), (84, 86), (84, 116)]
def r1sG : List Nat := [6, 7, 21, 21, 22, 23, 23, 32, 33, 34, 35, 36, 37, 37, 38, 39, 39, 48, 49, 49, 50, 51, 51, 52, 52, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 80, 81, 81, 82, 82, 83, 83, 84, 84, 84]
def r2sG : List Nat := [70, 71, 53, 85, 86, 55, 87, 96, 97, 98, 99, 100, 53, 101, 102, 55, 103, 112, 53, 113, 114, 55, 115, 53, 116, 55, 118, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 112, 85, 113, 86, 114, 87, 115, 85, 86, 116]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [91478897804896, 42980900954165, 91427827966022, 75965744367189, 56175274385461, 76025605604960, 90392272254304]
def xsM : List Nat := roots_119.map (· &&& dom_119)
def goalM : Nat := goal_119 &&& dom_119
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 8
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa2f4fcb4
  | 5, 0 => 0xf42d18c4e77c97ade2ed2208ddae31f0c927bc4f9d00e5190030c96a
  | 6, 0 => 0xfee325e5eda32f29e8643f11d3ddc97064980b2960f6a6645c0cb7b046782875
  | 7, 0 => 0x66c2c4d1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc00cc00cc00cc00cc5500ff005500ff005500ff005500fff000f000f000f000f000f000f000f0ee00cc00ee00cc00ee00cc00ee00ccff00ff0000000000ff00ff00000000e000c000e000c000e000c000e000c0aa000000aa000000aa000000aa0000ff00ff00ff00ff0000000000000000
  | 0, 1 => 0xff000000ff000000ff000000ffff000000ff000000ff000000ff0000a000a000a000a000a000a000a000a00f000f000f000f000f000f000f000fa0000000a0000000a0000000a0000000000000ff00ff0000000000ff00ffff00ff00cc00cc00ff00ff00cc00cc0000000000000000ff00ff00ff00ff
  | 0, 2 => 0xaa00aa00aa00aa00aa00aa00aa00aa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0xce16014653ac0a538540548ca102a0653854653980a3290205
  | 6, 0, 0 => 0x1b8f06019c53c140648dc5801903714f06194f078186e29c20600ca708146e29da06
  | 7, 0, 0 => 0x6e29e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 120 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x1e01e671c673e67fff93ff93e03e0781f87f1f81e67dc67f000007ffff8000000601c07f1980006c006cfffff8000000
  | 0, 1 => 0x3ff801ff83ffc007fe007c00380001b06e1fc1f87e078000000000006cfffff800007f1e01e7fffff3000007ffffff
  | 0, 2 => 0x19b9906db56e
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x5e0be671c673c66ffd136f93eabea7a5f87f7f9be6fdd67f95655fffffa46a9aa6a5d07f399002ec906cfffffd5b6fdb
  | 0, 1 => 0x2ff8016f83ffd007fe907c28b882a5b06e1541585a0780289002a4906c6a9aa000005bdf6ffffffff7000002a49024
  | 0, 2 => 0x39b992edb56e
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 17 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 17 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 17 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 17 then wireAt i else 0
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
  | 4 => 1
  | 5 => 4
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc1ce7a99
  | 5, 0 => 0xac2cd09257872e6e414c5f1120ca0b61
  | 6, 0 => 0xb6e2ddb366c2c4d1623d3b8f4c026c32
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x80100001004025040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0xa9
  | 6, 0 => 0xff
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_119 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_119 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_119 == dom_119) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_119 goalM u ys) : RunD dom_119 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_119 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 7 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 0 = true)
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
  scr dom_119 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_119 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_119 roots_119 goal_119 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_119 goal_119 := by
    have h0 : isConstB dom_119 goal_119 = false := by decide +kernel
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

end S_119

theorem low_119 : Lower dom_119 roots_119 goal_119 8 := S_119.noCircuit

theorem low_125 : Lower dom_125 roots_125 goal_125 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x22222222222222222222222222222222, 52, 53), (0x30303030303030303030303030303030, 49, 53)] (by decide +kernel) (by decide +kernel) low_120

namespace S_126
def pairsG : List (Nat × Nat) := [(6, 70), (14, 46), (14, 78), (22, 86), (24, 56), (24, 88), (26, 58), (26, 90), (28, 60), (28, 92), (30, 62), (30, 94), (32, 96), (34, 98), (36, 100), (38, 46), (38, 102), (40, 56), (40, 104), (42, 46), (42, 58), (42, 106), (44, 46), (44, 60), (44, 108), (48, 56), (48, 112), (50, 58), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (64, 96), (66, 70), (66, 98), (68, 70), (68, 100), (72, 88), (72, 104), (74, 78), (74, 90), (74, 106), (76, 78), (76, 92), (76, 108), (80, 88), (80, 112), (82, 86), (82, 90), (82, 114), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 14, 14, 22, 24, 24, 26, 26, 28, 28, 30, 30, 32, 34, 36, 38, 38, 40, 40, 42, 42, 42, 44, 44, 44, 48, 48, 50, 50, 52, 52, 54, 54, 64, 66, 66, 68, 68, 72, 72, 74, 74, 74, 76, 76, 76, 80, 80, 82, 82, 82, 84, 84, 84]
def r2sG : List Nat := [70, 46, 78, 86, 56, 88, 58, 90, 60, 92, 62, 94, 96, 98, 100, 46, 102, 56, 104, 46, 58, 106, 46, 60, 108, 56, 112, 58, 114, 60, 116, 62, 118, 96, 70, 98, 70, 100, 88, 104, 78, 90, 106, 78, 92, 108, 88, 112, 86, 90, 114, 86, 92, 116]
def mpG : Nat := 0x3fffffffffffff
def pool6G : List Nat := [90392390809696, 81596496371782, 46309584691256, 90289713068120, 83752368621152]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 5 => 3
  | 6 => 4
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xff280f89d06164698262d16c
  | 6, 0 => 0xfb022fce9c410ec277c76deb4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaaaaaa00000000aaaaaaaa00000000000000015555555555555556a802a802a802a802a802a802a802a8055555555000000005555555500000000aaaa0000aaaa0000aaaa0000aaaa00010101010101010101010101010101010002a802a802a802a802a802a802a802ad5555555555555550000000000000000
  | 0, 1 => 0x2828282828282828282828282828282844444444444444444444444444444444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x352705643525432105
  | 6, 0, 0 => 0x4398106043520535987066435986
  | 7, 0, 0 => 0x4359806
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
  | 0, 0 => 0xfffff800003ffc00001ffffffff00ff0007f83fd800001fffff000ff0007f8003fe00000180018c0fff00fff807c027ffffe00000000
  | 0, 1 => 0xe0e0c787073c3c7070d9839accf
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x6d6d5000002ab400000aada855249ff02affa3fda4a4abfffff552ff4907fa483fe09091580498c0fb600fd5005c027fffff55257aad
  | 0, 1 => 0xe4e4d787273c3cf0f1d9879accf
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 54 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 54 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 10 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 10 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 10 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 10 then wireAt i else 0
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
  | 5 => 4
  | 6 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xdcdb7def767e31127275d90451dfb31f
  | 6, 0 => 0xef1d8f74c9dcc0d1557adc51297cd64f14e06d24
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x2008000001
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 19 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x50
  | 6, 0 => 0x222
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 1 => checkCutEntry dom_120 roots_120 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_126 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]]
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
def pairsG : List (Nat × Nat) := [(6, 70), (7, 71), (14, 46), (14, 78), (15, 47), (15, 79), (21, 53), (21, 85), (22, 86), (23, 55), (23, 87), (24, 56), (24, 88), (25, 57), (25, 89), (26, 58), (26, 90), (27, 59), (27, 91), (28, 60), (28, 92), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 53), (37, 101), (38, 46), (38, 102), (39, 47), (39, 55), (39, 103), (40, 56), (40, 104), (41, 57), (41, 105), (42, 46), (42, 58), (42, 106), (43, 47), (43, 59), (43, 107), (44, 46), (44, 60), (44, 108), (45, 47), (45, 61), (45, 109), (48, 56), (48, 112), (49, 53), (49, 57), (49, 113), (50, 58), (50, 114), (51, 55), (51, 59), (51, 115), (52, 53), (52, 60), (52, 116), (54, 55), (54, 62), (54, 118), (64, 96), (65, 97), (66, 70), (66, 98), (67, 71), (67, 99), (68, 70), (68, 100), (69, 71), (69, 85), (69, 101), (72, 88), (72, 104), (73, 89), (73, 105), (74, 78), (74, 90), (74, 106), (75, 79), (75, 91), (75, 107), (76, 78), (76, 92), (76, 108), (77, 79), (77, 93), (77, 109), (80, 88), (80, 112), (81, 85), (81, 89), (81, 113), (82, 86), (82, 90), (82, 114), (83, 87), (83, 91), (83, 115), (84, 85), (84, 86), (84, 92), (84, 116)]
def r1sG : List Nat := [6, 7, 14, 14, 15, 15, 21, 21, 22, 23, 23, 24, 24, 25, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 31, 31, 32, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 39, 40, 40, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 44, 45, 45, 45, 48, 48, 49, 49, 49, 50, 50, 51, 51, 51, 52, 52, 52, 54, 54, 54, 64, 65, 66, 66, 67, 67, 68, 68, 69, 69, 69, 72, 72, 73, 73, 74, 74, 74, 75, 75, 75, 76, 76, 76, 77, 77, 77, 80, 80, 81, 81, 81, 82, 82, 82, 83, 83, 83, 84, 84, 84, 84]
def r2sG : List Nat := [70, 71, 46, 78, 47, 79, 53, 85, 86, 55, 87, 56, 88, 57, 89, 58, 90, 59, 91, 60, 92, 61, 93, 62, 94, 63, 95, 96, 97, 98, 99, 100, 53, 101, 46, 102, 47, 55, 103, 56, 104, 57, 105, 46, 58, 106, 47, 59, 107, 46, 60, 108, 47, 61, 109, 56, 112, 53, 57, 113, 58, 114, 55, 59, 115, 53, 60, 116, 55, 62, 118, 96, 97, 70, 98, 71, 99, 70, 100, 71, 85, 101, 88, 104, 89, 105, 78, 90, 106, 79, 91, 107, 78, 92, 108, 79, 93, 109, 88, 112, 85, 89, 113, 86, 90, 114, 87, 91, 115, 85, 86, 92, 116]
def mpG : Nat := 0x1ffffffffffffffffffffffffffff
def pool6G : List Nat := [91479034312800, 84830657077318, 56260434406968, 81544773842272, 91393519663192, 49612463693870, 84796197127765, 47447362844718, 56269090994229, 46412074005816, 54070001217080, 84856161187936, 81596313449824, 80440965613152, 83752385464160, 56243321190453]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 5 => 10
  | 6 => 117
  | 7 => 647
  | 8 => 558
  | 9 => 48
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xe2324e9ebfdd3797b5256ffdb2b2dd8687b9293d7eb14b522ea34347180e693e1633e0d200f6e2e6
  | 6, 0 => 0x9412d78693f671c68fd5198d8cf978fa8cdb9e1986eb30648344ba6b81002d487f6887817e3244537b31555679a7a543789afcba75dc5cec64f4dabc63d56a2862c6401d6211d9375c93bafc5b57304d5678317452a2205b5132b7c950c0888d501b92fe4f26c2714a219f0049565840485985ad435f44f93f68f7dc3acf61a839792a8f384387693701c3713661a601353b8c7633f2aaa732825e7531f16e932f7f58c82b5471202a2cece529ef2d9e28de678722d592731f34ac341d7f29fc1d2df3651b5bd4e31554c60c1534a23a11cc76e70f2f157b0da32cfd0cfae7540a2d13900a197b9a0a17cc22047c4d100410fe2b03da5f8100954cb3005466dc
  | 6, 1 => 0xfe7c9f6efcab5a2dfbed3cd7f9a273b2f490ecd5f3626676ef22fb52ef211d0fed6d057ce994c18ce4f6f84fe359c2a1e2e98acde2c7e704e20e3f73dfa48bdfdf4548b4dd28a88fd95d6038d8a94da8d4086e52d222df38d12d4ba0d0f0f56dd071a75bd0044644cde65654c86f7c62c55d643bc405e489c3972532c2f54f1abe7d1881be775498baac0c41b9acf019b6893e44b6353f5bb5932f58b4418bd9b2e61a07b2a7c5bdb1c02771b0f1d223b02528b5a979e408a1951a42a08ffadf9d63915c9af9055c99e2a94d9849bd4d965fde67
  | 7, 0 => 0x1cf51ab41cd13cf91c1b4f211bf5e1041be51b771bd7173a1bc4a2331ab409c31a7698891a3cd7d1187aa23a1874ded0184b5e3117f3691517c4581e179f56e0175e0d3116f4d725166030cc160c023b15e1007b14e9bf2214a27132143cdd42137d159a12373fbc1217d2181198e55d1101aadf10ffcc9c10c2f50510911804104b1ffd0f00e8f20e150fb00cb169890c7fd7a60c33e2950bda75390b37ca880a5779500a35e04f0a15f3e709e815d9090b87f8089a90f10854b33407ce088007b3f6a507538b61065e686705b0d54a04c274a2045ad5920453a71603747a5c034829b803037fac02b5072002af43b601520e140108cdc200bd337000957acb
  | 7, 1 => 0x36c2c6103675ac153652973f35e429ae3582d56733d6b9ca336bcf103315346132d58a5b328181fc318250eb3164e7e8315b24cc30ea050630e893b330be63353096061d2fa77c282f3605002ee83a8a2ea2529b2e5488252de1a7bd2dcef4e22d46e0c92d4504682cc663a72cbc75032bb265cd2b87e9732a5563c92a23f4e029e3487529018c1128e7344628c747de28a985ec289969d02891e9e227e4ecb6267a268c2604df58260419142603011525b64e9e257f37082523cb9b2457c97323daaaca233d998e2304fb0d22fa8dcb2273fc40224572c021f97daf2192358f20eef90520ae5540208cfc25200418631f83d1e61df8bd821dcbec641d2110ea
  | 7, 2 => 0x4f9b58fd4f475a144e6ece624e55f4f74da4a55e4d9dd3c94d974eeb4d3320ad4cef0acb4cc975b84cafc42b4c83a5fa4c0b9c724bf834c04bf7bf074bcddd2b4ba9c4c84b9d19a84b4d97c54b1ddb444afb74aa4af7ca634ac5b9a74abd17144a77870c48471d164841fa0347670017472c79c246e2998046bbdc0645553f8844c5664a44b37bcb44976d78446036eb4434ab2042e4dc3642d04324428bfec1428aa71b425cbab84234e40241ee1c4e40438986401d5ec23f66c3a93f61959f3f0ca2f23ea0d5ee3e5784fc3e453cd83e43a00d3e0eeced3dc122773d306db33d2edc593cabcc2d3bb55a9d399419c339529d4538dddf433733759936fcb228
  | 7, 3 => 0x67f8662167f50e07678286006747949567429e44673f4c286715221566fb0f7b66c92d046566451d653df4866489d10e63f6989a63c74c196368653462d1bbfe62c5b00061c4ca096181971b610e0eaf5fc99ec35fb94ce95f81e1d65f57bf115f4173ee5e2af37d5e0501665dde03f45d4a518f5cc5affb5c6f06355c00def55bf3cfaa5be1c1aa5bc1c96e5b2f385c5ae63bb05a9addfb5a9269665a3f1ea55a25d20559b96e775970d25d58fc3f3e578f333a566de424563011c755e5f96d55d15a34556ef3b354c5c3a154ac18085431929653fe5022530a146a522f72ed517d032a5127d96850ffbcde50da0ef250506ad350163bdf50145d9c500498bf
  | 7, 4 => 0x83134f6281e18a558156f9b580b06233808509f280761e00806297bd7fcfd85c7f9adebb7ebd748f7e1641fe7e0913087deab6337d58310d7c45d2bd7bf5e21c7b6994847b2929c17b22aca07b205a2c7b2002ac79f31e1879bc33b47911f3f07897571878804a33786ac26e7856e101785591a877f2e24b76f5b2c97635c75675ae762f74ffc07c7480cfe8737b8eb17318b35073116756730835df72b1571271bb686171a13f9a713c407e710571fe70abd6ca708c04e06f4ed3d16ee14a5c6e93a4626e8dae2d6e1286a16cfe579d6cf638bd6cf2899a6cb6ebe16c5f0b096b4f0bcc6b34f9f16b12ba756a38353a6a09992e69f72db06931d89668a1c6d2
  | 7, 5 => 0xa2939eb3a2238da5a1d88848a1c4a359a1bba7cca16f16eaa010f3e09f365de99f3403d49ef5815a9ebf4db09e4081b29e176ecb9dbd1c549d5e24d09d1992669b8654d09b7673659b0709fd9a552cae9a383f6a9a1ae87b99d39a8b999572f6991a769d97bb0c7996f7e19696c8486893dbdd1893cbe0d29210642891eef7d391d10b019162ab099113a2ba9110daea90faa97290e847ba9079741d906cc8fd901abae78fd9e90b8f9568fc8f4736618f0e14ce8ef38f198ee289038d20592c8cd964bb8bca30fa894eb3d188de689b88cdd0f988bc8d9a884a06e7880948ff87ef607b875bae1685c6760c85c497c984b01284848f9194847892e4840254fe
  | 7, 6 => 0xbbc864ccbb83c426bb34bab4bae7df74ba7e2584b9b52887b90213d8b8d0c4b4b89a4bd5b864182bb846c6edb83e8df4b6a0808bb5d52153b55bb435b558a759b530286ab422a4b6b3e83fc9b3dd09e5b2df2d80b2966412b2050e1db1ea7882b12eba5eb096b845b0898949b067c973afb28417afabdab9afa095e0af9c5338af7c2f46af750a15af586127af2ac814af1e1cf4ae46bcf3adf88a58adb6327dacc4bd5cacbe40f2ac65e7a8ac5bd2c7ac523555ac2d1129ab739c09ab5dbfffaa9420a4a9e134e3a9be5ca7a999d69aa978411ba96ea61da8c8c70fa8b2df49a7d8b92da6d67604a6572f44a5ecd2b1a4d3afe8a488fc3ea3f43a8ba2d4b0bb
  | 7, 7 => 0xd37baedcd2f4a8c9d2d081b0d2b1965ad1f00881d1d3c1d7d1a91410d17678aed0ef2915d0a2f2eccfe00e55cf007eb0ce849c83ce4da72fcd9d804ecd7830fccd679067cd674ca4cd2dcdf1cd0520bbccf1fc32ccc04787cc88d239cc34ea2ccb761153cb4a570dcb214f4fcb03894ccad384d9cac3a190ca8794b4ca413250ca14d887c945605bc8e03e5ec8c84686c6db6c58c61e73d1c56630fac55a2346c5464492c537b917c5186684c465a25dc4198dc8c40fef96c33a5035c283dc0cc1dcdf04c18604b2c1609695c0c99b53bf96f89dbf83f7c1bf57f4fcbdb613c2bda6d551bd339cbebd2f0dafbcf52ed7bcf1d5a9bcd7b4e9bc98177ebc21c0af
  | 7, 8 => 0xe7c77049e7911db5e776c717e7675aa1e7640347e73c13c8e69d1a69e6422b07e603d098e5d3c32de5ca3d2be5abbc3ae54c9494e4802607e40dfedee403b329e3e5fccbe3d9d697e3c85480e2279065e20e9720e1e899f6e0f8803fe08e32fbe05bc80ee0560425e02ea024dfd6b952dfc005fcdeea97d0de50faa1de4f25d3de4894d4de096a95ddbba01fdd749ccbdd3d3700dcc2863adcae06e2dc9f5b07dc8abbcedc198727dc185a64dbef145fdb8b9fa6daa84752da9ae5d0da1b9afdd9c529f5d969bdaed92f797bd8b3a6c1d8ab8c6dd8726130d74b9fccd72631afd6cf9d79d600bbaed5fe0f03d5b7f70fd486754ad42cda16d40d082cd3e17c61
  | 7, 9 => 0xfc6db308fc67ec09fc5978d2fb9fd784fb4b1ffcfb449628fb3c0fc5fb0291e7faa06856fa0eb0fff9c94e43f9b12052f939f38bf8e93144f8b68fc1f874c9fbf7aedcd5f7ae3510f778a92bf75ce064f75b0221f6be1b59f55cc17ef53d71f8f4959a9af494a606f4694b06f447d024f40e2feef3e65ab9f2f19ae5f2cfa4faf264f621f25056e8f1ee5b8bf1e2f5d1f1deea0af19ff405f0a15c78f05a6807efeb3a30ef80ee1cee293e05edc161b4edb1d2a7ed8889f2ed828e9eecdf4bdaec953893ec8f77e9ec4ed445ec1a55b1ec0c0acfebc656c8eb477ce2eab89a10ea4cc358e9d2a346e9a35f3de984d8d0e8bdf12de8773174e83af8b5e7d97a98
  | 7, 10 => 0xff8bcad1ff797c13ff07581cfe880d49fe628cd4fe0093cffd8d0b63
  | 8, 0 => 0x1e9031351d29cf891cf51ab41ca7503e1b7a5e6c1b2c93f61afe2ed51a69146e19adf71319056fde18d249fc182316f117beeb92168f19c115ecdf7b1526407d14e4c63814d87607143b447a13e03d4013b9b29913b0aa691398ef5013741cbf13172ba712afea60127e084312621fea120d0f3e12034bf411aa665d10cf47f710bf0189105fae6e100673930fd78a7a0ebf39420ea43b7c0e6e27760dadfa5a0d7d6c860c5d09e50c51f0e90bfe0a830b0609310ab35a530a7b81a90a79ceff0a6e173a090539cd07a8ecb8072f7f9a072b44210703f3cf03c5ab72039fa6b5030285c302c61e3b029f3d030207384501701e9d01203cb5009aa86a00274461
  | 8, 1 => 0x3758d8c136703f8936650291360b263135d77e8e351f28e73517af4534f241283415ef4933fa8a6f3380ffa732624d2e326090e23229cf8a31aa84b7316461b030f8a76830ef0df930be63352efa42272ee480802ecb0af82e8161812e5e87332e33970b2dc2dfc42d9c2f0a2d85324f2d3767d92c54b4db2b7606152b1fd4852adb030f2a7f57d22a4383fa2a23fcd82a134ad929cf964b292cd5a028e371b928d33cda27b71d74278bc274277001772629e4ba2617efd52603f20d25eb3ab625050bbd24582c8423c3d3e6237cdf7522643afd224ab55921fceae3216a7a5e20e76f1520d44a152073dbac20413c611f714bb31f6c42e51f598dcd1f1de2f3
  | 8, 2 => 0x551bf51d54b439e853ad0ab152f4ce4052c743405287781550f2b44d4fd860234f3dc68f4f23b3f54f0792e54ef8d9b44ee79c974d8b8bdc4d4d1ae64c976bcf4c3413564beff0934b9d19a84b7de2204a80849f4a225d604982a83a48c49ed04881287347aa8650479eb2bf4750e8494747e7a84729fcca467d24f3460f7327454ab35b451c491b44cc331244a1f91244542e9c4424224d43ce3f71431145a44210a9cf41a5e610416b83fa4157e9544129e34b411db98440c24e1740bb7374404bf1993fa2db913f6bf1183f565a033ea9d6383e70b6583ceb48163c5548163bef7fd43b772aa23ac24054394fb8b438bf936638b59803379bce5137839df3
  | 8, 3 => 0x71e3484c709f29e0701382ee6ffb47d66ecdba586def1a866def14606ddf9bf86dc9ac696d7021b16c3fb0cc6c2af9786b6945db6aad1ab56a1f299669f47773699823836990f250698745fb694327da689a8b9367c3833566a00faf6633c4bb65ac0cb865a3f96a650d0185648b31c7640b0b2162e4a8246256236e61c4ca0961aab76f619d587e6176ff9361437d3a60de9ed75fe8db155ed814615ec4e5225e76f40d5e46c38d5e2929975e10b92b5d2be6265d2960755d220a4f5cf92bd15cd9d4965c2d31435c09abb45bbbe13e5b5f44915b104e755abc8ed05a3189ca59e3bf54592756c658afec955709eed65627727b55cccda355b5695755802c59
  | 8, 4 => 0x88d9bf0888d988be878f7c00873abcfc873a7812869920c38679d8ee863e8dca85a5fba684554d618379858d8338b34d82bdd06b82912c538269d18281609163814eb24380f8674380bf2f2980761e00805cdfa18059a2528028538a7fc58d287f4e6f717f1aac2e7eb1fcf27e64327c7e439ce07e29734e7dbe67387be7163e7be06ce07b6994847b4f81ea7b34b1e67b0410d47adff66a7a8977857a7d51517a4a86af79eac4a479925e63796de2c778bbf1df789c2ad6781bbe887761408c771805597703944876f5200b7646b1b37610422375ae762f75a33844756a51b37433b9e773f2d57473effae773d6544573c806ee739aba4d7349f80672f0848b
  | 8, 5 => 0xa477a994a3a5a005a2dc573ea22ad984a1b7ccb9a1798e48a1227608a0580e3aa01ea3699fdffdca9f9d36f59f7083209e71833a9e57715f9d7dd3be9d74f3089d5b548d9d4346a79cf57c319c702a6a9c5450049af4a6149ac5a49b9a24df759a1ae87b99f3538199eba47299e605dd99d191d898a02c339856c76d9838f14497ac487c971b78fa96c7ac3d969dce7694a40e899430861d93ef512a925f47ca92586433924c0e44916cbbed90bff9e9906cc8fd9052b6639016997d8fd5b8278f0439188e51afca8d8d8c8c8d3fc2168d1ef3018ca08ee28bf9ac1f8bf8ef468bd5dd3d8af104c38abc432d8ab1aaa88a2c30a9891d8b73890870db88f3d1a2
  | 8, 6 => 0xc56e85b2c50d2899c4fea445c4c3a943c4852277c4724e40c35c2706c24a4dcbc1c7c6d9c01f313fbea0b357be91cc00be9151c1bd29a123bceb6dddbca76cc7bc358b80ba7e2584ba6412eaba5dd02cba193071ba0fad65b917cd8fb8fca74cb8e8ed7ab8a6039ab89cf869b7f3667ab7304f88b6e81122b6d8d75bb6ad522db521d7e2b3a73663b398956eb3294770b2eae545b2716118b270e6dfb1835a13b12b8a76b0ba412eafe6373aaf1e1cf4ae42d19aada8e087ad59fbe6ac857047abb93d63aba938e9aba72f48ab5143c1aaab0016aa83b7faa9dcb0daa8f285a3a7b45779a7a52599a7a34756a7451c10a7325707a6132c8fa5e1048ba4dddfcf
  | 8, 7 => 0xe905cf20e7b46f4be7a23e5ee6c9add1e6b6c017e646e807e60659a2e5439b84e4fa4eb6e4ee52bee3db6be9e24d3f82e2409462e1693461e11b01c6dffc3c88dfae7212df7e4a35df333469deea97d0ded08536de2301cdddcd7784dd2676c2db9cc1d4db1011a3da67937ed980a4dad92f797bd8bf007fd76b586dd7575791d744e4e4d64c5e49d56e1b5dd56a2110d553ab03d513ef94d4f48d21d4029aa7d303e22ad258d557d18f0176d134612bcf7e006acee4c0d7cdfdc547cd75390ecd3d5fe9cbeb459bcb9ed109cb510693cb4a5d35cb0bf4d2cb078035caa8a944c95ae30ec954b4f9c88e04d1c8056c20c78ef939c74fc98cc665ab70c5abd254
  | 8, 8 => 0xfe9888c1fe2600bafe1aa226fde618fefcfd74c7fc566e63fc53be82fbfa4a8afbd7cab9fbb7c077fba678c4fa46cffdfa3b72c5f9eda84ff8213c27f7e6f7f4f7705476f65cc7a3f5fca222f5d284e5f589f083f52ca743f4e5aef1f4a87c20f43ab31cf2d80fa1f2cdd8a2f2301733f1b3c92ff1585dc2f1551f9cf0fa02bdf0c94cbff0144d17ef8f5aa1ef56e089ef463ff4ee9ef714ee573222ed529dd5ed4cb68cec49cb77ec02065ceb9a0147eb693e5be955a311
  | 9, 0 => 0xfbb07c3ff98822def7e6f7f4f4ea3e47f1b3c92febbf6fd7e2409462dec9a6b6ddcd7784dac79d07d54d50f2d292fa8ecd3d5fe9cd087d4bcbc2a3a1c56e85b2c2f82f95be137c31b777c4cfb398956eb34acaf8ac905a35aa83b7faaa179779a11191f4904481bd85e9baae7be7163e6aa615616992b6f763e0daa35c4f4d0e4d8b8bdc475dbbe84328eb013f2081f13dd5d1c136c21e2330be63352efa42272a92cbe4227957f719d93785120d0f3e11f2fca40ebf39420c51f0e90a79ceff
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0e0c0c0f0e0c0c0f0e0c0c0f0e0c0c000000000ffffffff00000000ffffffffffffffff00000000ffffffff00000000ffa00000ffa00000ffa00000ffa00000ffffffffffffffffff00ff00ff00ff00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ffffffffffffffff0000000000000000
  | 0, 1 => 0xccccccccccccccccccccccccccccccccfff00000fff00000fff00000fff00000ffa0ff00ffa0ff00ffa0ff00ffa0ff000000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0cccccccccccccccccc00cc00cc00cc000f1f3f3f0f1f3f3f0f1f3f3f0f1f3f3fffaa0000ffaa0000ffaa0000ffaa0000
  | 0, 2 => 0x333333333333333333333333333333330055ffff0055ffff0055ffff0055ffffffff0000ffff0000ffff0000ffff0000ff00ff00ff00ff00ff00ff0000000000a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0ffeeccccffeeccccffeeccccffeeccccffaaff00ffaaff00ffaaff00ffaaff00f0f0f0f0f0f0f0f0f000f000f000f000
  | 0, 3 => 0xa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a80000ffff0000ffff0000ffff0000ffffaaa00000aaa00000aaa00000aaa00000ffffffffffffffffffffffff00000000ffff0000ffff0000ffff000000000000cccccccccccccccccccccccc00000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff000000000000000000000000
  | 0, 4 => 0xaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0ffffffffc0c0c0c0c0c0c0c0c0c0c0c0c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8f0f0f0f0f0f0f0f0f0f0f0f000000000ffff0000ffaa0000ffaa0000ffaa0000ffffffffff00ff00ff00ff00ff00ff00aaaa0000aaaa0000aaaa0000aaaa00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
  | 0, 5 => 0xffaaffaaffaa0000ffaa0000ffaa0000ffff0000ffff00000000ffff0000ffff3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3fccccccccc0c0c0c0ccccccccc0c0c0c0f0f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0fff0fff0fff0fff0fff0fff0fff0fff0ff00f000ff00f000ff00f000ff00f000ccccc0c0ccccc0c0ccccc0c0ccccc0c0
  | 0, 6 => 0xffa0ffa0ffa0ffa0ffa0ffa0ffa0ffa0ffaaffaaffaaffaaffaaffaaffaaffaaf0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f00f0f0f0ff0f0f0f00f0f0f0fffffffffa0a0a0a0a0a0a0a0a0a0a0a0ffffffffffff0000ffff0000ffff0000ffffffffccccccccccccccccccccccccccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 0, 7 => 0xf0f00f0ff0f00f0ff0f00f0ff0f00f0fffff00000000ffffffff00000000ffffcccccccccccccccccc88cc88cc88cc88a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0cccc3333cccc3333cccc3333cccc333300ff00ff00ff00ff00ff00ff00ff00ffcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfffffff00ffffff00ffffff00ffffff00
  | 0, 8 => 0xcccccccccccccccc3333333333333333ff00ff00ff000000ff00ff00ff000000ccc8c0c0ccc8c0c0ccc8c0c0ccc8c0c0fffffffff0f0f0f0fffffffff0f0f0f0f0f0f0f000000000f0f0f0f000000000e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0fff0ff00fff0ff00fff0ff00fff0ff00
  | 0, 9 => 0xf0f0f0f0f0f0f0f00f0f0f0f0f0f0f0f005f005f005f005f005f005f005f005f30303030303030303030303030303030cccccccc33333333cccccccc33333333000fffff000fffff000fffff000fffff55555555555555555555555555555555ccccccccccccccccc0c0c0c0c0c0c0c0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c0
  | 0, 10 => 0xffffffff00000000ffaaffaa00000000fff0fff0fff0fff0ff00ff00ff00ff00fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000000000000000ffeac0c0ffeac0c0ffeac0c0ffeac0c0ffffffff0000000000000000fffffffffffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffffffffaa0000ffaa0000ffaa0000
  | 0, 11 => 0xaaaaffffaaaaffffaaaaffffaaaaffffafafafafafafafafafafafafafafafafafaf0000afaf0000afaf0000afaf0000cfcfcfcfcccccccccfcfcfcfccccccccaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffccccccccffffffffccccccccffffcccc00000000ffffcccc0000000000113333001133330011333300113333
  | 0, 12 => 0xfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcffffccccffffccccffffccccffffccccffffc0c0c0c0c0c0ffffc0c0c0c0c0c055505550555055505550555055505550ccccccccccccccccccccccccffffffffaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaafafafafaaaaaaaaafafafafffffffffffffffffaaaaaaaaaaaaaaaa
  | 0, 13 => 0xfffafffafffafffafffafffafffafffaff00cc00ff00cc00ff00cc00ff00cc00ffffffffaaaaaaaaffaaffaaaaaaaaaaff00ff0fff00ff0fff00ff0fff00ff0fff00ffffff00ffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f00000000aaaaaaaaaaaaaaaaaaaaaaaa0000000000550055005500550055005500550055
  | 0, 14 => 0xaaaa8888aaaa8888aaaa8888aaaa8888ffffffffffaa0000ffffffffffaa000055554444555544445555444455554444ffaaffaa00000000ffaaffaa00000000afafaaaaafafaaaaafafaaaaafafaaaaffffffff00000000ffffff0000000000ffffffffffff0000ffffffffffff0000ffffffff00000000ffff000000000000
  | 0, 15 => 0xffffffffffaaffaaffaaffaaffaaffaa33333333333333333030303030303030ffffffffffffffffffff0000ffff0000ffff0000ffff000000000000000000005555555550505050555555555050505033333030333330303333303033333030ffff000000000000ffff000000000000cccccccc00000000cccccccc00000000
  | 1, 0 => 0xeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa0f0f0c0c0f0f0c0c0f0f0c0c0f0f0c0c00ff00f000ff00f000ff00f000ff00f0ffffffffaaaaaaaaffffffffaaaaaaaaffffffff00000000aaaaaaaa000000000000ffaa0000ffaa0000ffaa0000ffaa50505050505050505050505050505050ccccccccccccccccffffccccffffcccc
  | 1, 1 => 0xaaaaaa00aaaaaa00aaaaaa00aaaaaa00ffccffccffccffccffccffccffccffcccccccfcfcccccfcfcccccfcfcccccfcfffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000ffffffffc0c0c0c0ffffffffc0c0c0c0000000000f0f0f0f0f0f0f0f0f0f0f0fff00ff00ff00ffffff00ff00ff00ffff
  | 1, 2 => 0xffaaffaaffaaffaa0000000000000000555500005555000055550000555500000000000000ff00ff00ff00ff00ff00ffcccc0000cccc0000cccc0000cccc000000003333000033330000333300003333aaaaaaaaaaaa0000aaaa0000aaaa000000000000555555555555555555555555000000000000ffff0000ffff0000ffff
  | 1, 3 => 0xaaaaaaaaaaaaaaaaaaaa0000aaaa0000cfcfcccccfcfcccccfcfcccccfcfccccafafafafafafafafaaaaaaaaaaaaaaaafffff0f0fffff0f0fffff0f0fffff0f0aaaaafafaaaaafafaaaaafafaaaaafafa0a0a0a0aaaaaaaaa0a0a0a0aaaaaaaaf0f00000f0f00000f0f00000f0f00000ffffffffffffffffffaa0000ffaa0000
  | 1, 4 => 0xaaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ffffffffffffffffccccccccccccccccffffccccccccccccffffccccccccccccffffffaaffffffaaffffffaaffffffaaffff0055ffff0055ffff0055ffff005500000000000000003333333333333333cccccccccccccccc0000000000000000aaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0
  | 1, 5 => 0xaaaaaaaaeeeeeeeeaaaaaaaaeeeeeeee000000000000000000000000ffffffffccccccccccccccccccffccffccffccffcc00cc00cccccccccc00cc00ccccccccffaaffaaffaa0000ffaaffaaffaa0000ccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc0afafafafaaaaaaaaafafafafaaaaaaaaffffffffaaaaaaaaaaaaaaaaaaaaaaaa
  | 1, 6 => 0x33333333333300003333333333335555555555550000555555555555000000000f0f00000f0f00000f0f00000f0faaaaaaffaaaaaaffaaaaaaffaaaaaaffaaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a0aaaaaaaaaaaaaaaaaaaaffffaaaaffffffeeffeeffeeffeeffeeffeeffeeffeeff50ff50ff50ff50ff50ff50ff50ff50
  | 1, 7 => 0xffffffffff00ff00ffffffffff00ff00ffffffffffaaffaaffffffffffaaffaaaaafaaafaaafaaafaaafaaafaaafaaafffffffff00000000f0f0f0f000000000005500ff005500ff005500ff005500ffffffffffffffffffc0c0c0c0c0c0c0c0333333333333333333003300330033000000fff00000fff00000fff00000fff0
  | 1, 8 => 0xffffffff00000000fffff0f000000000ffee0000ffee0000ffee0000ffee0000aaaaffffaaaaffffaaaaaaaaaaaaaaaaffff0000ffff0000ffff0000ffffffff000000000f0f0f0f000000000f0f0f0ffafafafafafafafafafafafafafafafaffff0000ffaa0000ffff0000ffaa0000ffffffff00000000ff00ff0000000000
  | 1, 9 => 0xaaaaffffaaaaaaaaaaaaffffaaaaaaaaffff000fffff000fffff000fffff000f0f0f00000f0f00000f0f00000f0f0000ffffffffffffffffffaaffaaffaaffaaffaaf0a0ffaaf0a0ffaaf0a0ffaaf0a0ccccccccc0c0c0c0c0c0c0c0c0c0c0c0cccccccccfcfcfcfcccccccccfcfcfcfaaaafafaaaaafafaaaaafafaaaaafafa
  | 1, 10 => 0xffffffff00000000ffffcccc00000000cccccccccccccccccfcfcfcfcfcfcfcffffaf0f0fffaf0f0fffaf0f0fffaf0f0aaaaeeeeaaaaeeeeaaaaeeeeaaaaeeee55555555555555555050505050505050ffffffffffffffff00000000ffffffff00000000ffffffff0000000000000000ffaaffaaffaaffaaf0a0f0a0f0a0f0a0
  | 1, 11 => 0xccccccccffffffffccccccccffffffff00000000cccccccc00000000ccccccccffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffffffaaffaaffaaffaaffaaffaa00000000ff00ff33ff00ff33ff00ff33ff00ff33ff00ff00ff00ff00ff00ff00ffffffffffffffffccccccccffffcccccccccccc
  | 1, 12 => 0xff00ff00ff000000ff00ff00ff000000000000000000000f0f0f0f0f0f0f0fcfcfcfcfcfcfcfcfccccccccccccccccf0f0f0f0f0f0f0f0f0f0f0f0ffffffffffffffffaaaa0000aaaa0000aaaa000055555555555555555555555500000000ff55ff00ff55ff00ff55ff00ff55ff00aaaa0000aaaaaaaaaaaa0000aaaaaaaa
  | 1, 13 => 0xff00cc00ff00cc00ff00cc00ff00cc00000000333333330000000033333333f0f0f0f0fffffffff0f0f0f0ffffffff00000000f0f0f0f000000000f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaaffffffff55555050555550505555505055555050ffff0000ffff0000ffaa0000ffaa000033333333333333333333333300000000
  | 1, 14 => 0xff00ff00ff00ff00ff00ff0000000000000000333333333333333333333333ffaaffaaffaaffaaffaa0000ffaa0000ffffc0c0ffffc0c0ffffc0c0ffffc0c0fffa0000fffa0000fffa0000fffa0000ffaacc88ffaacc88ffaacc88ffaacc8800000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafaf
  | 1, 15 => 0xffffffff00000000cccccccc0000000033333333303030303333333330303030c0c0c0c0ccccccccc0c0c0c0ccccccccffaaffaaf0a0f0a0ffaaffaaf0a0f0a0eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeecccfcccfcccfcccfcccfcccfcccfcccf333033303330333033303330333033300000ffff0000ffff0000ffff00000000
  | 2, 0 => 0xfffcfffcfffcfffcfffcfffcfffcfffc0000ffff000000000000ffff00000000f0f0f3f3f0f0f3f3f0f0f3f3f0f0f3f3aaaabbbbaaaabbbbaaaabbbbaaaabbbb000000000000ffff000000000000ffff55555555555555555555000055550000000f000f000f000f000f000f000f000f55555500555555005555550055555500
  | 2, 1 => 0xaaaaaaaaffffffffaaaaaaaaffffffff0f0f0f0f000000000f0f0f0f00000000ffffaaaaffffaaaaffffaaaaffffaaaa0000000055555555000000005555555500000000000000005555555555555555ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeeeffffffffffffffffcccccccc00000000
  | 2, 2 => 0xffff0000ffff0000ffffffffccccccccffffffff00000000ffffffffffffffffffffaaaaffffaaaaffffffffffffffffeeeeeeeeeeeeeeeeffffffffffff0000ffffffff00000000ffffccccffffcccccccccccccccccccc0000000000000000ffffffff0000000033333333000000003333333300000000
  | 2, 3 => 0xf0f00000f0f00000f0f00000f0f0ffffccccffffccccffff0000ffff0000fffffffffffffffffafafafafafafafaffffffffffffffffffff000000000000ffffffffffccffccffffffffffccffccfffffffffff0fff0fffffffffff0fff0333300003333000033330000333300000000000000000000f0f0f0f0f0f0f0f0
  | 2, 4 => 0xf0f0f0f0f0f0f0f0000000000000000000000ff000000ff000000ff000000fffffff0f0ffff0000fffff0f0ffff0000ffffffffffffccccffffffffffffccccffffff00ffffff00ff00ff00ff00ff00ffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00
  | 2, 5 => 0xff00ff00ffffffffff00ff00fffffffffffffffffffffffffcfcfcfcfcfcfcfcfffffffffffffffff0f00000f0f000000000000000000000ccccccccccccccccfffffffffafafafafffffffffafafafaffffffffffffffffcccc0000cccc0000fff0fff000000000fff0fff000000000fffffcfcfffffcfcfffffcfcfffffcfc
  | 2, 6 => 0xffffffffffffffffffccffccffccffccffffffffffffff00ffffffffffffff000000000000ff00ff0000000000ff00fffffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaaffffffffffffffffffffccccffffcccc0000cccc0000cccc0000cccc0000cccc
  | 2, 7 => 0xfffffffffffffffffffff0f0fffff0f0fff0fff0ff00ff00fff0fff0ff00ff00ffffff00ff00ff00ffffff00ff00ff00000000000000000000ff00ff00ff00ffffffccccffff0000ffffccccffff0000fffffff0fffffff0fffffff0fffffff00000ffff0000ffff0000000000000000fffffffff0f00000fffffffff0f00000
  | 2, 8 => 0xffffffffcccc0000ffffffffcccc0000fffffffffcfcfcfcfffffffffcfcfcfcfffffffffffffffffff0fff0fff0fff0fffffffffffffffff0f0f0f000000000ffffff0000000000ffffff000000000033333333333333330000000000000000ffffffffffffffffffffffffffff0000ffffeeeeffffeeeeffffeeeeffffeeee
  | 2, 9 => 0xffffffffffffffffffffffffccccccccfffff0f0fffff0f0ffff0000ffff0000ffffffffffffffffffffff00ffffff00fffffffff0f0f0f0ffffffff00000000fffffffffffff0f0fffffffffffff0f0fffff0f0fffff0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x6070081400a0407044020050200c200f0028300808038194080e0680400a0c0200c0e0150200c160a002810100704801410070301400a040180802005
  | 6, 0, 0 => 0xa81c02270280180815038982600600010060700801408080382c4a0060a850480f0c861808231102c1e006020380e011080181007078800a0060201c021f0f0018080e038043a0060e0200e0b078618360705868321860181c160f02801808070585c2c0060205428010980181804090200e0b6
  | 6, 0, 1 => 0x20200e0b180018082f0382c1e0060201c160f0c8b9818040a81c262d602020440b0780180e01098780a0060201c16010b001808080382c58006020200e2b07801838150380426186020545411008018081514804260060a81c021f02801808030102c1e006020200e0b14001818040382c1e166
  | 6, 0, 2 => 0x20200e0607801808120401c0c0060201c1e200b00180808038e4400060205444010980181c07008640a006020e02a3700801818040401c16176020d8100703001818040a81c6a0160a81c680f0c801800040401c0c005020540e011980180832038042600602048100710001808080382c62006
  | 6, 0, 3 => 0x20380e0113801808071a8043c006020200e1710001808071f83c320061f01c160f0c801808030382c2e006020200e0b1e80180e0b078580a0060601010070580580807008f03c0060201c262d0f001818040a8dc0e0160201c163b0c801818040a804263a6020546c0703001824080382c0a006
  | 6, 0, 4 => 0x20200e4807801808030382c020060401c161702801808080382c720060a81c6a0102801808150382c32476020548c0109801808080382c8a00606010100707881888080390c1e0060601006070583d80808039081e006020dc06070080182a07098b40a006020200e410780180815200d802006
  | 6, 0, 5 => 0x20200e2407801808150383c324f6020200e35008018180403804261e6020540e0127001818080382c1e056020200e0b26801818040a81c021f60a81c164c0c801808070086496006020380e0125001808080380440006020dc0e010f00180801098e83c006060102a070089d808080382c92006
  | 6, 0, 6 => 0x2b8200e0b07801818150380426056060101c0700865808082b02c1e006020200e0b0300180808039541e5460206c0e010980181007058040a0060214c100705801808080382c340060200c0e0f1000182a070583c325260a8dc0e010280182a01098e80a006020200e5107801808500382c1e006
  | 6, 0, 7 => 0x8070089c3c006020380e0109801808151b80802006020200e0b2c001836071203c32186
  | 7, 0, 0 => 0x60102a071203c32e040382c02130f001c08080382c1e6000383008150382c1e5f702054aa0f0c8e8a8e040a9181e1910001c08070583cbc1e0038102a070797440007060100e0b078843ce040a81cb81910001c2a0b0086474050038102a0b0796c740072d1642a070586400e000601010070583d8381b0382c1e190c38102a36039541e547
  | 7, 0, 1 => 0x102a370380400c151b15c0e0b07801c080f0c880741e00381036070580432007000102a01098e800c150583c423a02801c08150382c1e640038102a070598c320070a81c160f3101400e04038642e200f001c08460583c321e0038106c07078803c007020546c560583c00e040a81c160f30801c2a07058842e0500383008360401c160f7
  | 7, 0, 2 => 0x382c1e5f0f01400e043582c1e190f001c2a0707928400500380008080382c02006020540e0f0c9a800e0c02054280b07865c08150a02c1e690038102a070585cd00070e0540e0b0792830e040399c02190f001c08151482c1e4a003810cc080382c1e007060540e0b0784c0ae0c020380e0b07865c3815038901e190c3810ca150382c32007
  | 7, 0, 3 => 0x60102a07058642ee041b0200e0b00801c0e0b079283c050039100e43078643c0070401c160f0c81400e040a9b81e1910001c0815039441e130038102a0705804be0072d0102a070084c00e040a9b40e0b07801c18150382c021902b83008150382c1e5b70201c16011087800e040a9b0160f0c801c08072103c321e00383008150382c34197
  | 7, 0, 4 => 0x60100e0f0c8803ce040a81ca2010c801c2a070583cbc050038102a080383c4000702054280b0784c00e00060102a070084d818150382c1e2102b810dc0b078643c007020540e420798000e1c0a81c161a0c861c08150583cd23a0039c82a070583c32007389c00e0b0786400e1c0a850160f0c861c08151b808160f003810de080382c1e007
  | 7, 0, 5 => 0xe054160f0c8e830e713c918160f0c801c2a070c85c40050038548c0b078640a0072d01c16780c87800e151b01c1e2002801c08150583cee3a0039d808080382c1e007020540e0b079d400e150382c021302801c38150382c32170c38101c0705804320070e0546c070583c30e44020200e0b07801c08740401c160f0038102a07079cc40007
  | 7, 0, 6 => 0x201c900f0c87800e040a81c16193f001c087d0382c32173e3810fa360382c1e7c70382c32170f01400e360382c1e1e02801c18040a81c160f3438102a070583cf60070201c16390c87800e040a8a80e0125001c2a0f0c88074050038102a072883c42007020200e0b0781400e041901c160f25001c08150101c02130038102a0705864f4007
  | 7, 0, 7 => 0x206c0e0f0c88000e15039081e1902801c18040a81c160f34b8102a0b07a0474007020548c0b0798800e04150380e010c801c08150a02c1e21003810fa0b07864747c7021982a070084c00e0b07864741e02801c1804400540e0b0cb8100e0f098803c00702054fe220583c00e040382c92190f001c2a073380432050038540e0b078640a007
  | 7, 0, 8 => 0xa81c160f1381400e040a888160f25001c18040a81c160f3bb810fa080382c1e007060102a290583c32e041901c16190b801c08321b01c160f0038100e0b07a1c3c007020540e0f0ca1800e040a82c1e1942801c18040a81c1e0109ba102a070583d060070201c160f0ca0800e040380432200f001c00040181c160f0030540e0b008840a007
  | 7, 0, 9 => 0x20540e0f2f88000e040a81c16260c801d14040a81c02130038102a0b2505c74007020540e0b1892800e040a81c160134001c0807058649a1e0038302a070786440057020200e550583c00e040383c42200f001c08150383c3289003810640b07864740070a9b8160f0c81400e00020200e0f10001808154402c1e190038702a070583cd2187
  | 7, 0, 10 => 0x60102a070583d02e0c020540e0b00865c08150382c1e910038102a36038ac1e0070201c160f0ca4000e150382c1e8f02801c18040a81c16250cb8540e0b0787c0a007060102a070582832e0c0382c1e190f015c08154701c901900385410070583c0a007020540e0b4686400e041b0200e0f10001c88040a81c0213003a300e0b0786516007
  | 7, 0, 11 => 0xa81c16490c81400e15039201e1902801c08980401c160f00381010070583c00977020200e0b0780030e040a81c16960b801c08150583c32950038702a070583c26187020540e010981400e840a9d00e0b07801c080705a5032930038100e24078643c0070205454110583c00e150382c721902801c08320382c1e920038102a290583c26007
  | 7, 0, 12 => 0x382c1e130f01400e040a81c160f4d801c18040a81c16280cb8702a0705804321870205532010c8e800e040a8501e1910001c08072883c321e0038102a0f2f0807400702054160f4b0e800e040a88816190b801c2a070583d34050038102a361102c1e007000102a070089c00c150383c262002801c080e0383c32200038102a3603a6402007
  | 7, 0, 13 => 0x228c0e0b0786400e150382c1e8702801c08150382c32a250b86c0e0b078640a00702054160f500e800e040a82c62191d001c08150382cb8190038540e0b07a7c0a007060102a07059282ee040a02c1e190f001c18040a8a80e010cb8102a074f064400070a81c02191001400e040a8d80e0b18801c08150383d3a20003a700e99078640a007
  | 7, 0, 14 => 0x20200e0b5303c00e040382c32170f001c2a07058649a050038540e0f108800a007022942a360382c00e0c020540e0b0c8b5c087d0a81c02130038100e55078643c5470229010070583c00e1c0a81c160f10861c18040a82c1e4a1d3810fa0705804327c70382c02190f01400e040a8a4160f10801c080705868321e0038000815038043e006
  | 7, 0, 15 => 0x205556070583c00e0c020540e0f2f081c18040a81c162c0cb8102a0b07aa074007060102a070583d2ce040701c16aa0c801c000403804261e0030102a2a03804260070382c1e210f01400e040a81c1ea910001c08320382c1e1300380010070583c0a006022942a0b0c8e800e040a81caa0109801c08150382d50170038102a0b07a9c74007
  | 7, 1, 0 => 0x20540e0b07ac800e04588200e0b07801c08155801c160f0038540e0b07abc0a007020540e0f101a000e150382c1e1957061c08320382c021900383008151b01c161771b0200e0b0781400e15038901e1902801c08150382d5a190038102a070583c660070a81c16ac0c81400e0c020540e9900865c2a070583cbe050038102a0e0380432007
  | 7, 1, 1 => 0x60102a070786440e040a81c160f5b001c1c070583c32050038102a110382c2e0070201d320f0cad400e041c0546e0b07801c081505804943a0038100e0b079a03c0070a81ca20f0c81400e84020200e0b07801c08150382c1eb400383008150382c6a0f7060102a070583d40e0c0205416190b8e9c0815039441eb30038102a070084c00187
  | 7, 1, 2 => 0x60100e0b078643ce040401c164307801c08151c864403a0038540e0b0d0640a007020540eba0084c00e040a81c16195c801c1804528540e0b0cb8100e0b0786570007060102a070583d4ee040a81c16195b801c2a140583c32050038102a220583c2600702054520b07a8000e040a8a80e0110801c08151b01c722000381064070583c42007
  | 7, 1, 3 => 0x20a4160f0c87800e040a8dc0e0b0b801c089c0401c160f0039c4f207058642e0070201c1e010987800e150382c321702801ce2791b01c160f0038102a220580432007020e02a070084c00e1c0a81c1e1910061c08150584c2e3a0038540e55078640a547020540e0b1884c00e040a8a41e1910001c08150382c02960038540e0b0796c0a007
  | 7, 1, 4 => 0x60102a0705aa832ebf020540e0109801c08151102c1e21003af82a740382c1e007060102a070580494e041b01c160f41001c08150382c1ebd0039102a075e03c32007021f40e0f0c880f8e0707864401e02801c0015038042605003000080e0380432006020540e0b07aec00e713c82c1e191d001c38070583c321e0c38102a075300426007
  | 7, 1, 5 => 0x23100e0b0786400e150382c1e6802801c18043301c16940cb8102a0b07988740070a81c860f0cb0c00e0c020540e390c881c08070583d021e0038100e0b008643c007020200ec20583c00e04608d80e0b07801c080705894321e0038100e0b050643c0070205416210b8e800ebf0ab00160f0c801c08150382c622100383008150881c160f7
  | 7, 1, 6 => 0x60102a370382c1ee040382c1ec50f001c18040a8d80e0b00b830e2790382c1e1970201c165f0b87800e0c0a81c160f0c815c2a070583cd2050038100e0b140643c007020548c0b0792800e0c02054160f098e9c0004090200e0b00301064070786440007060102a070584c2ee040a9fc0e0b07801c08150382c02a80038102a6e2403c32007
  | 7, 1, 7 => 0x22702a070084c00e040a8440e0b00801c2a070583cee05003854520b078640a007638540e0b0786400e04630d80e0b07801c08070583c781e0038540e0f0084c0a007060102a0b0086474e040382c94170f001c08080382c32170038105407008643c0070202c1e5f1d07800e04090d8100705801c08080382c1e002a38102a0f2508074007
  | 7, 1, 8 => 0x201c160f6787800e040a8881e1910001c08150583cbc3a0038119c070583c32007020540e010cb3400e04660200e0b07801c08156581c160f00383008150583c423a7020540e516506400e0c020540e0b07989c08150383d2c200038102a0705b2432007060102a07058842ee040382c322d0f001c08070583d901e003810160f250e83c007
  | 7, 1, 9 => 0x20540e0b07b4c00e040a81c621910001ce2790382c02190038540e0b07a040a0070a81c16010c81400e150382c4a1902801c2a07058283205003af808080382c1e0070201c1e5e1007800e040a82c02131d001c2a070583c32d268b9f40e0b078640a7c70201c162c0c87800e040a81c16d007801c08151b01c2e2000381146360382c1e007
  | 7, 1, 10 => 0x201c16310c87800e000201c160f0b001808151b01c820f00383008070583cbe1e7060102a070792840e040a8486c0705801c08070583da81e0038102acc0382c1e977020d80e0b0b87800e040a9b8160f25001c08151b81c160100381024080382c1e0073881010070583c00e040401c160f34001c08150c85c403a003810440b078643c007
  | 7, 1, 11 => 0x6b8540e0b0786400e5a02054dc0b0c801c64070583c32050038106c070583c2c0070201c1e191007800e040401cce0b07801c08151b01c840f0038114a150386440007060100e0b079283ce0c020200e0b07865c2a07058a032050038102a401b02c1e007020540e0b6b06400e040382c6a0f0f001c080b0c85c741e003811aa080382c1e007
  | 7, 1, 12 => 0x201c160f5407800e150583c943a02801c88152183c323a0038102ad90583c320070a95c0e0b0786400e0c020540e0b07979c08d80a81c16190038102a0b00884740070a81c164a0b81400e440a8d80e4307801c08152103c323a0038102a070583d520070a8a80e010c81400e041b80c0e0b07801c08a30382c1e680038102a0707aa040007
  | 7, 1, 13 => 0x21982a072106400e0c020541e19100e9c080705804be1e00381036071203c320070a81c160f7001400e150382dbe196f001c18040a81c3217103855ba070583c32007060102a460583c32e040a81c160f6e001c18040a8d80e0f1038102adb0382c1e00702055b40b0786400e0c020200e0b07801c2a07058645a0500383008150382c02137
  | 7, 1, 14 => 0x60102a073380432e040401c16010c801c081503b901e1900380008150384c5a006020540e0b07b8c00e040a9000e010c801c08150382c1ee20038102a110383c400070a81c1e5e1001400e040ab840e0b07801c18040382c32170f38540e0b160640a007060106c070583c3ce150382c1e9602801cb4040a81c90190038102a080382c2e007
  | 7, 1, 15 => 0x60102a070580442e0c020540e4207865c08152302c1e130038102a0b1c86474007020440e0b0787800e040a8d80e4807801c080705aa8321e0038102a0b0787c74007388102a070084c00e040a81dca1910001c2a360382c2e05003830080b07864741e7020546c07058e400e151102c1e1902801c080705804941e0038540e99008640a007
  | 7, 2, 0 => 0x20540e0f0cb98a8e713c81c1e1910001c2a07078644005003810360705868320070201c16130b87800e044e0d80e9907801c18150382c1e4a02b83088150390c1e197020541e13100e800e040a9201e191d001c081b0a02c1e190038100e390c8803c0070a81c16350781400e150382c1ea002801c2a0b0c85c74050038540e0b188640a007
  | 7, 2, 1 => 0x20540219100e800e040d81c16190b801c081b1b01c160f0038102a070583dd4007528540e0b0c81400e0c02054dc0b07865c08367481c160f003811389907864740070202c1e131d07800e040a81c161974001c2a070583d4e050038100e0b530643ca17060102a070583c4ee040a82c1e1973801c08151b81c1e200038102a360380440007
  | 7, 2, 2 => 0x60102a080382c1ee0c2d0540e0b3c065c08152302c1e210038102a0b07865de007020540e510792800e040d82c1e191d001c08150583d3e3a0038540e0b07aa00a007020200e0b0788000e041b81c160f0f001c2a07059e032ee0038106c07058043c0070a81dda0f0cbb000e070583c321e02801c08150382c1eeb00387008080382c1e007
  | 7, 2, 3 => 0x20541e21100e800e040abd40e0b07801c18040a81c160f47b811e81503804260070001010070585c00c0c020540e0b0787dc08f31b01c160f0038102af20382c1e0070205428240786400e040382c1e19789f1c00040a81c6a010030102a070583de0007060102a070084c00e040a9b8160f3b801c08151b01c164d00381016010c8e83c007
  | 7, 2, 4 => 0x60102a070784c40e040a8d80e3500801c2a0705804940500383008150382c92197020540e0b2f85c00e0c020540e4807865c08070583c32f80038102a0b07865ee00702054dc0b0784c00e0c0a81c16190b815c0807058842e1e0038302a360382c1e05702054280b0792800e0c020540e0b1c865c0815058649a3a0038102a0705865ec007
  | 7, 2, 5 => 0x601138074c83c32e0c0201c160f09879c08151203c323a0038102a070583c9c007020200e0b7d83c00e040a81c16fa0c801c2a110382c1e050038540e0b550640a00702054160f2f8e800e04330540e0b43801c08360401c16170038102a36038901e00706054160f0c8e80ae040a81c16197c801c080b07884741e0038102a6f038d41e007
  | 7, 2, 6 => 0x201c1e4a1007800e0c0206c0e0b07865c08080383c32200038540e0b0985c0a007020380e0b0c85c00e0c020540e0b07a7dc2a0705bf432050039100815038d41e007020540e510c85c00e660382d281902801c2a071c86440050038102a36039441e007060102a070086440e040abf00e0b07801c08070797c401e0038101007058d41e007
  | 7, 2, 7 => 0x20540e0b07c1000e040a81c160f67801cf2070583c33030038102a070583e04007020540e010cc0400e040a9b8160f10801c2a0b0784c74050038102a070583e000070a81c16a60c81542e044e0a5320f0c801c18040382c02190f39682a0705bfc320072d01010070583c00e040a8200e0b00801c08150382c32fe0038102a510786474007
  | 7, 2, 8 => 0x1c020540e0109801c081503c141e190038546e070583c0a0070a8d80e0b0081400e040a8a80e0113801c18040a81c161926b83008150383c42207
  | 8, 0, 0 => 0x3008150382c1e4a7020540ec00583c32008000102a07058d41e007000102a0b0c85c74007060102a070583c26008000102a07058c432007388102a070583c420085f8540e0b078640a008000102a360382c2e007020540e0b07865260082d0102a070583c94008020540e0b6f83c32008000102a220583c32007020540e0b07865a4008000102a074c8043200702054160f0c88074008
  | 8, 0, 1 => 0x23d02a070580432008000114a150382c320070aa380e0b078640a008848102a070583c32008020540e550583c32008060102a070580432008020546c07058d41e008020540e0b07c2032008020546c0705bec1e008020560e070583c32008000102a0707864400070a81c160f0c81400a180201c160f0c87a0c008420540e0b078640a0080201d840b078643c008021f42a070583c32008
  | 8, 0, 2 => 0x20540e0b07865860082d0102a360382c1e0080a81c1643078640a0080607008150382c1e198020540e0b0786616008000102a070583d500070e0102a070583cd2008060102a070583d28198020546c07078644000802054f207058642e0080205404070583c9400802054f2360382c1e008000100e0b078643c007024282a070583c320080205416fb0786474008020540e0b07865e2008
  | 8, 0, 3 => 0x21982a0705bec32008020540e0b07866020080003008150382c321770003008151b01c160f7024342a07058642e008024342a360382c1e008021982a070583c940084e0540e0b078640a008020540e0b07866180082d0102a0b0786474008020d80e0b078643c008060102a070583c420080201c160f0c8780054802054f20b0786474008060102a070583c322082d0102a07058642e008
  | 8, 0, 4 => 0x20540407058642e008388102a070786440008000102a110382c1e007000102a0705aa8320075f8102a020583c32008020540e0b300642e008020546c070583cc00080e0102a070583c26008020540e0b07866200080003008150583c323a7020540e0b1883c320080205454070583c4e008000102a070580494007020540e0b07c3c32008024342a0b0786474008020540e0b078661c008
  | 8, 0, 5 => 0x24542a070583c32008000102a070584c2e007020540e0b8a03c32008898102a070583c32008388100e0b078643c008022942a070583c320080a81d840b078640a0080e0102a070580432008020540e0b8903c3200800010cc0705a5032007000102a071c86440007060102a0705bec1e19802054160f3006474008020540e0b07ae8320080601222150382c1e1982d010cc150382c32008
  | 8, 0, 6 => 0x1c4f2070583c320078b0102a070583c32008000540e0b078640a007020540e0b5303c32008220102a070583c940080616808150382c1e198020540e0b0c85c007c8000102a0b0784c74007020546c070583c007c8000102a0705a9832a17020540e550592432008021982a07058642e008021982a360382c1e008060102a790382c1e198022902a070583c32008020540e0b07865dc008
  | 8, 0, 7 => 0x20540e0b07865cc0080a81c160f0c81400548060102a070583c32178060102a0705c601e198000102a0b0086474007060121a150382c1e198020540e0b079280a008220102a072183c320080201cce0b078643c008021f42a070583d3e008060102b170382c1e1980e0102a070583c4200802054160f0c8e8007c8000102a370382c1e007000102a360382c02007021982a0b0786474008
  | 8, 0, 8 => 0x20540e0b0c85e3200838810fa070583c3200802054ac070583c32008000102a0b0788474007060102a020382c1e198060100e0b078643c008220102a070583cb60082d0102a070583c26008060102a070583cc0198000102a07058842e0070205562070583c320080a81c160f0c8151600802054de360382c1e008060102a070786440008020540e0b078656a0080a8d80e0b078640a008
  | 8, 0, 9 => 0x220102a0b0786474008020540e510583c32008020e02a070583d1e008020540e0b0c85c3c008020546c070583c3c0080003008150382c1e1372d0102a0705804320080205638070583c320088d8102a070583c320082d0102a07059e032008220102a07058642e00802054f2070580432008020540e0b078655c008220102a360382c1e008020546c740382c1e0088d0102a070583c32008
  | 8, 0, 10 => 0x205404070583c26008020540e550583c940080003008150382c0219702054160f0c8e80a008000100e0b0797c3c007024342a070580432008000102a070792840007388540e0b078640a00802054160f0c8e83c008021f42a070583c94008020540e0b0c85c0a008020546c070583c0a008020540e0b078660600806010cc150382c1e198024782a070583c32008020540f1d0583c32008
  | 8, 0, 11 => 0x3008150382c1e217021982a070583c2600802054040705804320080e0102a0707864400080a81cce0b078640a0080205404070582832008020540e0b0098032008908102a070583c32008000100e0b079283c0070205454070583c940080001010070583c32007900102a070583c32008021982a070583cee008022702a070583c320082d0102a070583c420080201c160f0c87a3e008
  | 8, 0, 12 => 0x20540e0b078660c008021982a070580432008000102a070c85c40007000102a360383c40007022702a2a0383c320080611008150382c1e1980201c160f0c8803c008021f42a07058642e008021f42a360382c1e008000102a0705804260070e0100e0b078643c008020540e0b0792800188000102a070583cbc007020d810070583c32008020a81c070583c32008388102a070583cc4008
  | 8, 0, 13 => 0x20545407058642e008020540e0b5e03c32008000106c070583c3c007060102a070583c32058920102a070583c32008000102a0f0c880740070205646070583c32008910102a070583c32008020540e55058642e008060102a070583c321e8020546c072a82c1e008021f42a0b07864740080205404070583c42008020540e0b00864007c8060540e0b078640a008020540e0b0786544008
  | 8, 0, 14 => 0x102a072103c32007020540e0b0c85c00188020540e0f0c88001278020546c070583c00188220102a070583c26008020e02a070583c94008020540e0b078664c0080a81c160f0c81400d18021982a070583c4200800010160f0c8e83c007060102a070583c02198024942a070583c32008000102a073380432007060102a070583cf019802054aa0b0786474008000100e0b0c85c3c007
  | 8, 0, 15 => 0x20546c0705a641e008020540e0b0c85e20008220102a0705804320080205652070583c32008020540e0b0784c0a008000540e0b079280a007450102a0705804320082d0102a070786440008001102a072183c3200702054160f0c8e8001880201c16fb078643c008020540e0b5303c9400802054f2070786440008024a02a070583c32008000102a070580442007020546c070583c00978
  | 8, 1, 0 => 0x2d0102a0705a9832008958102a070583c320080a81c160f4a0640a008020540e0b008640a00802054169907864740080003008150383c322070205598070583c32008020540e0b7d83cc0008024342a0707864400085f8102a070583c94008388102a460583c3200806010fa150382c1e198020540e0f0c8819a0082d0100e0b078643c008020540e0b008643c008020540e0b07ca832008
  | 8, 1, 1 => 0x20540e0b07864d00080003008070583c321e7060102a2a0382c1e1980201c160f0c85c3c008020540e0f3006440008022902a360382c1e008000102a080382c1e007001682a07059e032007020e02a07058642e0085f0102a070583c32008220102a070583c420080a81c160f0c8800a008020540e0b07bfc32008060102a070583e58198060102a072a82c1e1980e0540e0b078640a008
  | 8, 1, 2 => 0x20546c080382c1e0080201c160f0c87a600080201c160f300643c008000540e0b0c85c0a007021642a070583c32008020551c070583c94008000546c070583c0a007020540e0b078840a0080acbc0e0b078640a008000102a07058e432007020540e0b530642e008020546c0705a981e008020540f2e0583c32008020540e0b9683c320080205404070786440008388102a070583c32008
  | 8, 1, 3 => 0x205454070583c26008021f42a070580432008990102a070583c32008020540e0f0c880007c80205444070583c32008024c42a070583c320085f8102a07058642e008021982a070786440008020540e550583c2600800054160f0c8e80a007020080e0b078643c008000102a070784c40007000102a0705924320070205416a60786474008000102a072403c32007021f42a070583c26008
  | 8, 1, 4 => 0x102a070583d0e0070001036070583c32007420102a07058642e008420102a360382c1e008020540e550580432008024d02a070583c32008021980e0b078643c008220102a07058b032008060102a0705a641e1980a81c16fb078640a008022702a070583c94008000102a0700864400070205562360382c1e008024cc2a070583c320080001138074c83c32007000100e0b0784c3c007
  | 8, 1, 5 => 0x8080382c1e0069b0102a070583c32008020546c070590c1e008020540e550583c42008000102a07058649a007000102a0707884400070601070150382c1e198023d02a070583c32008021f42a070583c420082d0540e0b078640a008420102a0b0786474008020540e0b0784c00188000100e0b008643c0070205454070580432008020540e0b078666a0080a9e40e0b078640a008
  | 8, 1, 6 => 0x20540e0f0c8803c008022702a07058642e008022702a360382c1e0080201c160f0c87801398000102a070583cbe00702054164307864740089c0102a070583c32008220102a070786440008000302a070583c32057020566e070583c32008000100e0b078843c0070a81c160f0c85c0a0080205454070583c42008868540e0b078640a008060102a0705a981e198020540e0b0086400188
  | 8, 1, 7 => 0x20540e0b5d00432008021982a8e0382c32008024e82a070583c320080a8080e0b078640a008020540e0b0788400188020e02a070583c26008022702a0b0786474008020540e0f0c8800a008062fc08150382c1e198220100e0b078643c008021982a070586400a180a81c160f300640a008000106c080382c1e007000102a071203c320070a81c160f0c815d80080e0102a070583c32188
  | 8, 1, 8 => 0x20546c076102c1e008020540e0b07866780080a81c160f0c814007c8024ec2a070583c32008330540e0b078640a0080e0102a070583c320080201c160f008643c008020e02a0705804320080201c160f3c0643c008000540e0b0784c0a007000101c070583c320070a81dda0b078640a0080621008150382c1e1980201c160f0c8780a008020540e0b5303c26008000102a072883c32007
  | 8, 1, 9 => 0x5f8102a070580432008460540e0b078640a008000102a07058642e007024f42a070583c32008021f42a070786440008020e02a070583c42008020565e070583c3200802054e0070583c32008000102a072a83c32547060102a070590c1e19802055840b0786474008000540e0b008640a007000102a0705868320075f8102a070583c26008020540e0b5300432008060102a8e0382c1e198
  | 8, 1, 10 => 0x420102a070580432008000100e0f0c8803c0070205454070786440008020546c07058642e008020540e550583d4e008020551c070583c26008388102a070583c94008020546c070583c005480000008150380426006021f40e0b078643c008000540e0b078840a007024fc2a070583c32008020540e5507864400080601138150382c1e198020540e0b5303c42008020567c070583c32008
  | 8, 1, 11 => 0x2d0102a070583c320080205598360382c1e008020540e0b0c85c01428a08102a070583c32008000102a070583cd0007022702a070583c26008025002a070583c32008020540e0f0c880001880a81c160f0c8780a008020a80e0b078643c0085f8102a070583c42008022702a290583c32008220540e0b078640a00802054160f0c8e8005480201caa0b078643c008024442a070583c32008
  | 8, 1, 12 => 0x3008150382c1e197022702a070580432008388102a07058642e008388102a360382c1e008020546c070583cd0008020540e0b07aa032008020551c070583c42008020568a070583c32008020540e0ba203c320085f0102a360382c1e0080a81c160f008640a0080201c160f0c87800188020540e0f0c8821c0080250c2a070583c320080a81c160f3c0640a008060102a076102c1e198
  | 8, 1, 13 => 0xa30102a070583c32008000702a070583c321870a81c160f0c815bc008022702a070583c42008020546c073382c1e008022702a07058a0320080e01036070583c32008060102a360382c1e198020e02a070786440008000102a07078042600702054540705aa832008020c82a070583c32008388102a0b07864740080a81c16df078640a0080a81c160f0cb480a008060102a070583c94008
  | 8, 1, 14 => 0x60102a360382c1e00800010fa070583c327c75f8102a0707864400080001c160f0c8780a0070a8a80e0b078640a008020540e0b0786506008021982a070583c320080201c16a6078643c0080a81caa0b078640a008a38102a070583c32008020540eed0583c3200802054ce0b0786474008000540e0f0c8800a007020e00e0b078643c008020540ea607864400083e8540e0b078640a008
  | 8, 1, 15 => 0x20546c0705804320080e0102a070583c94008020540f490583c32008022302a070583c320080a81c160f0c81400188420102a070786440008025202a070583c32008061c408150382c1e1980e0102a071203c320085f8100e0b078643c008060102a0b0786474008000102a070583d02007000102a070580432007000102a070589432007000102a070582832007060102a07058642e008
  | 8, 2, 0 => 0x22380e0b078643c008022702a070583d40008000102a07059282e007000102a2a0380432007450102a070583c320080a81c1699078640a008060102a073382c1e1980205480070583c320080001064070583c32007021982a6e0583c320080201c160f0c87800a180a81c160f878640a008420100e0b078643c008020551c070786440008000102a07058a03200702054de070583c32008
  | 8, 2, 1 => 0x38810f2070583c32008020540e0b078640a0081c0540e0b078640a008000102a07058645a007022702a070786440008025302a070583c320080201c1643078643c008420102a070583cc00080e0102a070586832008000102a0b0792874007a58102a070583c32008a50102a070583c32008388102a070583c260080e0102a140583c32008220102a070583c3200802054e8070583c32008
  | 8, 2, 2 => 0x102a070797840007000102a07058b0320070e0102a0b0786474008000102a070583d2c007a70102a070583c32008021982a072403c32008220102a072a83c32008020546c070583c400080a81c16a6078640a008022700e0b078643c008025342a070583c32008388102a0705804320080e0102a07058642e0080e0102a360382c1e008
  | 9, 0, 0 => 0x22702a070583c32008020540e0b2183c32008020551c070583c32008020540e0b0786400a18420102a070583c320085f8102a070583c32008000540e0b078640a007020540e0b5303c32008020e02a070583c32008020540e0b4c83c32008020540e0b0786400188000100e0b078643c0070205454070583c32008020540e550583c32008000102a070786440007021f42a070583c32008
  | 9, 0, 1 => 0x2054f2070583c32008020540e0b7d83c32008000102a0b0786474007000102a07058642e007000102a360382c1e007020540e0b07864400080e0102a070583c32008020540e0b07a5032008000102a070583c94007060102a070583c32008020540e670583c32008388102a070583c32008020546c070583c32008020540e0b0786400548000102a070583c32007020540ec20583c32008
  | 9, 0, 2 => 0x20540e0b0780432008020540e0b079e032008020540e0b078640a008020540e0b078643c008220102a070583c32008000102a070583c42007000102a070580432007020540e0b07864007c8021982a070583c32008000102a070583c260070205404070583c32008020540e0b07980320080003008150382c1e197020540e0b078642e008024342a070583c320082d0102a070583c32008
  | 10, 0, 0 => 0x102a070583c32007
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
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
  | 0, 0 => 0x1fffe0000003fffc003fffc1e00000000001c0000001f01fe01fffffffffffff00000000000ffffffe00000000007ffffffffff80000000000000000000000000003ffff607fffffffffe0001fffe001fffe0f00000000000e0000000f80f000e7fffffffffff800000000000000000
  | 0, 1 => 0xfc007e00f38f800fc3e33c3c39ff8000000001f8000000001fffff000007fff8000000ffff000ffffdf800000000007ffffffffffffffffff001f801f03f003f003fc3fc03ff87e003f0078000007e0001e1e00f3ffffffffff1fffffff07f00ff0001c7000000001ce00000007fffec0
  | 0, 2 => 0xf03ff81ff0c707ff03c1cc3c3c6078e3ffffffff8c7ffffffe00004fffff8000000ffff0000000fffff800003fffc0000007fff80000000000001c001c000003800398330037907fc03f0079c7f807e1f19ffffffc38e7fff800039cffff000ffffdf9e003f003e000007e000007f8003c
  | 0, 3 => 0xe01c701cc00e038e039a33303790000ffffffe0001ffffffe00000fc000000000000000000000ccccd81fffffffffffffffffffff8000000fffe0000003fffc000000000000007e003f0079c7c007e1f18000000038e71c6732039ce38ce6accccde40000000000000000000000000000
  | 0, 4 => 0x1c719c0000038e3398333337900000000001c0000001f01e001cfc38001c0030e3800380f88f0c0e7fe003f003e07e007e007f800000000e3800000000e700000003ffff600000ffff0000001fffe001fffe0f038e0000000039c0000000ccccd801ffc0ffc1f81ff81ff807807f800
  | 0, 5 => 0xe3800000000e700000003ffff607fff00000000001ffffffe00000ffffffffffff1fffffff07f0fff180000000000071f001f87c6780073ff001f801f000003f003983fc037f7800fffff81f801fffffe1ffffffc0007e000000000fc00000ffff0781f8000000071f000007c0787873f
  | 0, 6 => 0x1ffffc000003ffff983ffff7f071cffffe640739ffffcd5ffffbf80007e007000000fc00e60ff00dfc1ffc0ffc1ffe007e007f8007f8000001c001c00000380039833003797fff0000001fffe0000001fffff003f001f803ce3e003f0f8cf0f0e7e1c000fc01871c001f87c4787873f
  | 0, 7 => 0xf00007fe0fff0000ffc03ffc03e00000ffffffffffe000000000000fc3f001f803c038003f0e08f0f0c7c0003f003e000007e007f866006ff0fc1f81ff0f8f83f03c1cfc3c3807fff0000ffffffe0001ffe0001f0c3ff81ff83fe3ff03fff8ff0ffe7ffffffffc007fffffff8007fffffc
  | 0, 8 => 0xfc007e00f0707ff03c1cc3c3c60000000000000001fffe001fffe0003800000000e3800000f80f0f0e7fe003f003e07ffffffffffff807ff00000000003f003f003fc00000000000e000e01c001c001fc1f801ffc0007e00700e000fc00fe0ff00fffe003fffc007e007fff8007fffffc
  | 0, 9 => 0xf001f801f000ffc0ffc03c03fc007fff00001fffffe000033e0000407c007e007c01c00fc000700f00181e07ff03fe1f1f001f87c607878c00fffffffffc0fffffffffc00001ff8e31c7319bf8c638e632a66664343f001f803ce0000000f80f000e7fe0000000007e0000007c07f807ff
  | 0, 10 => 0xe73ffff9a80000007800fffff800001fffe001fffe0f3fffffffffffc00fc00ff0ff00fffe003f003e00000000000000000000e3800000038e700003e03ffffff8000000000000000000001fffffffc007e007c0fc00fc00ff0ff00ffe1c7000000001ce00000007fffec0
  | 0, 11 => 0xe39ffffffc0e73fffffff33337f87ffe3ffe7e07ffc7ffcdf99ffbc83ff800000003ff0000000ccffd801f800fc01e71ff81fffc7f87873f0001c001c000e738e339ab30037907e003f0079fffffffffffe1e1cfc0000000000ffff03f0f8c0000001e00ff03fe18e01fe078398000000
  | 0, 12 => 0xffc1ffe1ff3ff83ffc3ff3ffc3ffffff03f0079fffe07e1f19ffffffc0000000000ffff0000f80f000e7fe00071cc607e000e398c8199990d0fc007e00f38f800fc3e33ffffff871c00000000739c719cd59999b003fff1fff3f039ce38ce6accffde5ffffffffff81ce71c673566666f2
  | 0, 13 => 0xfe39fffffcbfe73fffffebffffff800003f0000000007e0001fffe0f038e71c6732039cffffe6accccde40003fffc1f80007fff807ffff83c0001ffffffc0003fffc003fffc1e07ff03ff07e07fe07fe01e000000038e71c6732039ce38ce6a0000001e38c000066fe3180000ca8000101
  | 0, 14 => 0xe3807000c00e700e03823333379071c0000001fffffffffffffffb03c71803800cfc630070184333321a000000000001ce7ffff3500000000fffc719cc80fff8e339ab33ff7900000000001fffffffe0000000003fff8000000ffffffffffffffff8000000000007fff80000000000000
  | 0, 15 => 0xe39ffffcc80e73ffff9abffff7f781ffc0ff863801f8000e01e00303ffffffffffffff0000000fffff81fffc000000000000000000000000f0003800303f18c71cc654cc0086f81ffc00f80383ff8000e01e1e3000000000000ffff00000000000000000000000071f001f87c60000000
  | 1, 0 => 0xff9c7f9cf80e738e339ab33337907ff03f007807fe07e001801fe003fff80007c0ffff0000ff00000f861c738e33997ffffffffffe6666f2000000000000e738e339a80000000000ffffe640001ffffcd400000fbc000e000c0fc001c00190330021a1f800fc01e7fff81f87c67ffffff
  | 1, 1 => 0xe39c7180000e738e3000333337807e0ffff079c7c1fffff19ffffcfc3f001ff83fe3e003fff8ff0f0e7fffffffffffffff80000007fffffffffe000000000000000003ffffe000000000001fffffffffffe001cfc3ff81ff83f03ff03ff00f00ff0000003ffffff80007fff8007fff83f
  | 1, 2 => 0xe39ffffcc80000000000000000078e30000001f8c600000006666403fff80007ffffff0000fff0000f861f8000000071f0000000078787000001f81ff0c0003f03c1cc000000071c0000000073800000019999b03c718e398cdfc631c73195333321a0003ffffff80007ffffff800003f
  | 1, 3 => 0xe39c719cc80e70000000333336007ff03f0079c7fe07e1f19e1ffcfc3fff1fff3f039ce38ce6accccde5fffff003e07ffffe007f87ffffff0e39c7ffcfc0e738fff9bf333379071ce38ce640001c001cc19999bcbc000000000fc000000000ff00f81ffffffffff81ce00000007fffec0
  | 1, 4 => 0xe39c719cc8000380039833003797ffffffffffc7c007e1f19e1e1cfc3f001f803cffff03f0f8cf0f0e7fffffffff997ffffffff357fffffefffe0000337fffc0000657ffffe080000000000383ff81e0e61e1e3003f001f803c0000000000000000001c7380038001ce700073066666f2
  | 1, 5 => 0xff9c7f9cf80e738e339abf3f3ff8000000000000000000001ffffffc3f001f803cffff03f0ffff0f0ffe1f800fc01e000001f8000787873f0e3800000000e73ffff9abffff60000003f0001c00007e1f01e1e1cfc38e71c673203ffe3ffe6fccccde41c738e339901ce71c673566666f2
  | 1, 6 => 0xf03ff81ff0c0003f03c1cc3c3c6078e30000001f8c638e632a666640000001ff83f000003ff00f00000001c738e33ff81ce71c67ffe6666f30001c001c0000038003983300379071ce38ce640739fffffff9999bfc3fe7ffff3ee3fcfffffeefffffffe003fffc607e007fff8c87fff93d
  | 1, 7 => 0x1fffe003ffffffffffffffc1e071cffffe65fffffffffffffffbf83fff1c673f03ffe38ce6fccccde400000000007e007e007f80000000f1c60001ffff18c0003ffc000081fffffffffffc0000001f01e001cffc0ffe07fc30000fc0f0000f0f0000003ffffe000007fffff8000003f
  | 1, 8 => 0x3fffff003fc000000007fc0000001c7f80000001fffff0038e7ffffff039ce38ce6accccde5fffc0000007fff80000007ffffff0ffe07fe0fc0000000000003fc007f1cff8cfe5ff39ff19ff5ff99ffc38e0000000ffff0000000ffffd80000000000000007fff8000000000
  | 1, 9 => 0xe39c719cc80e73fffffff3333797fff000007ffffe000001ffffff003ff800000003ff000000000ff001ffffffffff81ce7ffff357fffefe0e39f801c000e73f003983ffff7f00000000001c0000001f01e001cfc3ff81ff83fe3e003f0f8cf0ffe7e1c73fe33f901ce7fc67fd66666ff
  | 1, 10 => 0x3fffc0fc3e3000000007e003f0079c7fe07fff1fe1ffcfff8e7e007c0ff9cfc00ff0ffffffe1c738ff39f01ce71fe7f766666fff1c638e6337f0007000640cc0086ffffffffffe00000000001fffffffffffffffff0000000000000000001c73ffff9900007e007307f806fe
  | 1, 11 => 0xfffffffffff8f800fc3e33ffffff87e003f007800000000001e1e1cfc0000000000fc00ffffff000000001c73ffffff81ce71c673566666ff0e39ffffcc80e73ffff9a80000000000fffff860001fffe0e7fffe0f00007fff8000000ffff000ffffffe1f800fc01e7fff81f87c6787873f
  | 1, 12 => 0xfffe0000003fffc0003ffc0003e00000000000007fe07fe01e01fe0003ff81ff83fe3e003f0f8cf0f0e7fe003f003e07e007e007f87ffffff0e3800000000e70000000333336078e31c7319bf8c638e632a0000003c71ffff800fc63ffff000ffff2781c738e339901ce000000066666f2
  | 1, 13 => 0xfffe00000f3fffc0003e300003e1f81ffc0ff86000000000001e1e303fffffffffffc00fc00ff0fffffffe003f003e0000000000007f807ff0e39c719cc80e738e339abfffffff8e31c00181f8c638003206666437fff8000000039c0000000ffffd81e07ff03fe18e0ffe078398000000
  | 1, 14 => 0xfffe0001ffffffc0003ffc000000781ffc0ff86383ff81e0e61e1e30038e7ffff32039c0000000ffffd81fffc0000007fff80007c07fffffffe380000003fe700000003ffffe0071c03f0060073807e1c11ffffbf800000000000000fffffff000007e1c738e339901fff1fff37e67fef2
  | 1, 15 => 0x38f800fc3e300000007800fc00f80383ff81e0e61e003003f001f803ce0000000f80f0f0e7e0003f0038001ce7ffff357f806fe0ff9c7f9cfb8ff38ff3fbbf3f3ff87ff03f007fc7fe07e1f1fe1e1cffc007e07fc01c00fc0f0700f0f1800003ffffff80007ffffff8000000
  | 2, 0 => 0xffc1ffffff3ff83ffffff3ffffff800000000000001ffffffe0000003c007e07fc3fc00fc0fff3ff00ffe1c73fe3ff981ce7fc7f3de6666f20001ffffffc0000000000000001ff8e31c7319bf8c6000000066664003ff800003f03ff000000f0000001e38c71cc007e318e39800199990c
  | 2, 1 => 0xffffffffffc0e738e339abffffff8000000000007fe07fe01e0000003ffff1c6732ffffe38ce6afffffe5e38c71cc6680000000000199990d00000000003f18c71cc654cccc86ffffffff079fffffffff19ffffffc3fe71fe73effffffffffffcfcffffffffffffff1f001f87c60000000
  | 2, 2 => 0x3fffc0000003ffffe007e003f0079ffffffffffe0000003ffffffffffffffe38ce6afffffe5fffffffffff1fe71fe7f77e7e7fffffe0000003ffffffffffc0000007fff03f0079c7c007e1f19e1e1cfc0000000000fffffffffff000000000000000000e0ffe078398000000
  | 2, 3 => 0x1f801f000003f003fc000001fffff03f0079fffe0000001fffff03ffffffffffff9cff8cffaffccfffffffffffffffff800000000000000fc1fffe0f3fffffffffffffff9ff800fffff81ffffffffffffffffffc0f80000001c1f00000000f0f18000000000007e007e007f87f807ff
  | 2, 4 => 0xffe07fe0fc0000000000000000000000000ffe00000001ffe000000ffff8000000fffffc00ff0fffff81fffc0fc01e7ffffffffffffffffffffffffe0000003fffc003fffc1e7fffe38ce65ffffffffffffffffcbfffffffffffffffffffffff00ffffffffffffffffffffffffffff83c
  | 2, 5 => 0xffffffffffc0003fffc003fffffffffffffffffffc1ffe1ff9ffe1ffffffffffffffc000000000ff00f80000000000071f001f87c6787873ffe39ff19fcbfffffffffffff33fffffffffffffc7c00000001e1e1c000000000000fc00ffffff00000001ffffffc3fe7ffffff87fe7ffffff
  | 2, 6 => 0xfffffffffff8f83ffffe33ffff9fffffffff001fffffffffffffffff3fff80007ff000000000000000f8600000000007ffffe007f80000000ffffff19fcbfffffe33febffffffffffffffffffffffffffff9999bcbffffffffffffff03f0f8cffffffe00000fc01e000001f87c6000003f
  | 2, 7 => 0xffffffffffffffff003fc3ffffff8000ffff001f801fffffe1fffe0f00007fff800ffffffff000ffff07800000000007fff80007ff80007c3fffe0000003fffc0fc3e33ffffe07ffffffff81fffffffffe1ffffffc0007ffffff000000000000000001e0000000007ffffffffffff807c0
  | 2, 8 => 0xfc00000003fffffffffffc3c3807fe0fff0ff9fffffffffffffe1ffffffffffffffc00ffffff0ffffffffffffffffffe007e007f8000000000000000003fffffffc000000000781ffc0ff86000000000000000003ffffffffffffffffffffffffff81ffff8ff39f7ffff1fe7f77ffffff
  | 2, 9 => 0x7fffffffffffffffffffffe1e1cffffffe007c0ffff0000000fffff81ffffffffffffffffff8007fffffcf001f801f03ffffffffffc0000007ffffc00f81ffffffffffffffffffffffe007c0fc00fc00ff0ff00fffe003f003e07ffffe007f87f807ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x4493fffe00124a7fffca03fffc1e39246c906a9d908d921f41fe01ffddb6b6dab5400000000000aaaab57124a492a55fffffffffffaaaaa54569a924a801b6b52495083ffff607ffffffffffb6f7ffff7bfffff6fc8901248154e0802490f80f000e7fffffffffffc92949254afd5555ab
  | 0, 1 => 0x2fc04fe05f38f809fc3e33c3c39ffb6d4925401fb5a924a841fffff015a6ffffa006dadffff6a0ffffdf8000000000036d6b6dab502aaaa54f249f921f53f213f243fc3fc03ff97e027f02f986c04fe1719e1e14fe36dc9b7cab137b936f05f00ff000bd7524950037dea492a107fffec0
  | 0, 2 => 0xd03fb01fa0c707f603c1cc3c3c6050a2b6dabff20856db57be00004fffffa492a00ffff4925420fffff808927fffc002494ffff9407fff83c1209c101c40921382039833003793ffd6ff56f9dffadfebf59ffffffd7aeffffa006fbdffff6a0ffffdf9e493f243ea6c007e485e87f805bf
  | 0, 3 => 0x1e09c701cc09e138e039a33303790000b6dabfe00016db57be00000fc5862082200258c4104420ccccd81fffffffffffffffffffffffffffffffe924a803fffd2495083ffffe017e027f02f9c7c04fe1f19e1e1cfc78e71c6732279ce38ce6accccde5124a492a55c92949254af8000000
  | 0, 4 => 0x1619c719c4096338e3398333337955b2b6dabffe5a56db5fbfe001cfcb9013c8174e3802790f88f0c0e7fe493f243ea7e427e487f87f807ffdfbe924a803fffd2495083ffff6066dbffff957b6f7ffff7bffffe0f078e2082200279c4104420ccccd801b6c0dbc1581bd81b7807807f800
  | 0, 5 => 0x5ebbb6df889bef76dbf1abffff607fff492540124a44920501555565376fedb7eab1f7fdb6f07f0fff18056809b40be71f013f87c6782873ff249f921f53f213f243fc3fc03fffb6dfffffa9fb5bfffffe1ffffffd124feda8004929fdb5280ffff0785f8096c0aa71f012d87c0787873f
  | 0, 6 => 0x569bffffc41b6b7ffffb83ffff7f2f5dffffe64df7bffffdd5ffffbf94827e487106c84fc90ee0ff00dfd09264496407e427e487f82ad52549b2de595eeedb5bcb2bdff3003797fffdb6fd57ffffb6dfafffffff02bf95bfd5fff3f2b7fafdff0f0e7e5d809fc0ba71d013f87c4787873f
  | 0, 7 => 0xf24894948aff21129290bffc03e0449224902a9fffe924a840aaaa9acbf013f817ce3e027f0f8cf0f0e7e2413d243ea12427a487f866006ff2fc1225520f8f8244a914fc3c3805db60000fff6dac0001afe0001f0cbfd93ff97fe3fb27fff8ff0ffe7ffffffffd007fffffffb507fffffc
  | 0, 8 => 0x2fc04fe05f2393529164b29696b5a249db6f0009253fffe501fffe050bb012d8154e3a025b0f80f0f0e7ff6dbfb6bfffffffffffffffaafff80012001203f213f243fc154012a1924e490ea9c909c921fc1f801ffdc927e48754ec84fc90fe0ff00fffedb7fffd007ed6ffffb507fffffc
  | 0, 9 => 0xf249f921f5244a64496542a956d5d4b200001df24a4000023e00004074026c006801c04d8000700f00180b23529151471f013f87c62d2d29409256db57fc094adb6af7c00001ff0e31c7319bb0c638e632a6666434bf013f817ce2c026d0f8cf0a0e7fe491b241aa7e4236487d07f807ff
  | 0, 10 => 0x892524952afffffffffffd55552a7b6dfffffa9b253ffff7a1ffff6fffffffffffffed6fedafffffaafffe493f243ea480048004a855005ab7efadb6ad53bef5b6d7e83ffffffc492924a95724a524952be0000003edb7f6d7fffed6fedafffff00fffbf7f6dbf55ffffedb7ebfffffec0
  | 0, 11 => 0x1e39efbdffc9e73df7bfff33337f8fdfe3efe764fffc7dfcdf99ffbc87efa092a0027ff4125420ccffd805fc89fe8bff1fd93fffc7f87af3f1a29c511cc89e738e339ab31137957f2b7fabfffffffffffffebebdfe2490120028ffff6ff5fac55554a9000a402a41880148050298000000
  | 0, 12 => 0xffc9ffe1ff3ff93ffc3ff3ffc3ffffff6ff56f9fffedfebf59ffffffead91248154ffff6db5fa0f555effc18471cc626c108e398c8199990d2fc04fe05f38f809fc3e33c3c39f8f1cc30cc444f39c719cd59999b407aef1d6f32279ce38ce6acceede5ffffffffffdbef79e77bff7777fb
  | 0, 13 => 0xfefbfffffdbfef7fffffebffffffa2496ff50009252dfea501fffe0f27cf79e77bbfffffffffffdddddec8927fffc15a494ffff947ffff83c4493ffff7fd24a7fffef7ffffc1f86db036f05606f606de01e01fe00078e71c6732279ce38ce6accccde54288000066c821000008a8000101
  | 0, 14 => 0x1e38c708cc09e718e138a33333796fdfdb6fd57fffffffffffffffb53871863884cd8630c71184333321a1042492a1137defffff752aaaa541fbfc75bcc89fff8eb79ab33ff794492924a957ffffffffffeaaaa953fffedb7eabffffffffffffffffa9124a492a55ffffedb7ebfaaaaa40
  | 0, 15 => 0xdfbfffffeeffffffffffffffff7f681fd80fd06382db0140e61e14303ffffffffffffffdb6fd7ffffffd7fffd249500492900000005555580e14438a4337618c71cc654cc4486e81fd805d00383fb00a0e01e1e3022490000000ffff49254205555480120009001471f013f87c62828214
  | 1, 0 => 0x3ff9cff9dfa9f738f33dbbb3b3fd86db036505006f606ca01801fe002edb00007d4b6d60000d700000f873e7bcf3bddfffffffffffeeeeef6892524952aedf7bcf3bdfd1111280000b6daa6400016db559400000fb8100e080c4d8001c10190330021a5f809fc0be77f6b7fafd67afaf7f
  | 1, 1 => 0x1e39c7188009e738e3188333337837e9ffff2f9d7d3fffff19ffffcfcbf013fd17fe3e027faf8ff0f0e7ffffdb6d5aa7fffa492a107ffffeb76da924a80000000000002aaaac055b2b6dabfffffffffffffeaabdfc12480928000129012500000ff0008927fffcaa2494ffff9407fff83f
  | 1, 2 => 0x5ebbffffcc80842492a12aaaaa5570e30821001b0c610420006666400c920000354248400004200000f865f8004800071f0009020078787000001201520c0002402814c0000000f1cc30cc444f3986198d59999b01830861884448210c31080333321a00009240aa00001248140000003f
  | 1, 3 => 0x1e39c719cc89e730c331ab33337117fb27f52f9c7f64febf19e1ffcfc7eff1f7f3b27dee3cee6fcceede5fffff6d7ea7ffffedaff87ffffff1e39c79dcec9e738f3b9bf3333790b0ce184e204909c101cc19911bcbc922400200fc844800420ff00f81ffffffffffffffedb7ebffffffeb
  | 1, 4 => 0x1e39c719cc89a538a239ab3223797ffffffffffe7e56ff5fbff5f5efebf913f817cffff6ff5facf5f5effffffffff997ffffffff757fffffefffe924ab37fffd24954d7ffffe080000000000181a900a0400a0a100bf013f817c8240024090ca0a0a563c7386138813ce70c273066666f2
  | 1, 5 => 0x3ef9cf79dd89e738e339abb3b3fd80000000000000000000000000000bf013f817ce7e427f0facf0f0efe4d809fc0aa209013f8140787853f5ebbb6df889bef7ffffbabffff6a136027f02a9c3404fe1f01e1e1cfc7cf71e773b27ffe3efe6fccddde53e7bcf3bdddbef79e77bfe6666f2
  | 1, 6 => 0x501bb01fa0c0002402814c28284070e31863113b0c638e632a6666410000012502b0000024a00f00000003c738e33ff93ce71c67bfe6666f31a29c511cc89a538a239ab3003790f1ce38ce644f39cf39dd59999bd9ffefffff7eeffdfffffeefffffffc9a7fffc626c94ffff9c87fff93d
  | 1, 7 => 0xcdb7ffff2afffffffffffffffd3e6fdffffff77fffffffffffffffbf87cf71c673b27dee38ce6fccccde5124a492a55ff6b7f6d7ffaa80254a14400017fe4108000257c000081fffffffffffe5a56db5fbff555eff40fec07e83181bd80f0530f0f1000002db6aea00005b6d5e8000003f
  | 1, 8 => 0x892524952afffffffffffd55552a3ffd4925401dffa924a841fffff0078e7bef7ff279cf3cef7fccccdf7fffd2495007fffa492a107ffffc00492024a0000000000000002a8007f3cff9cfedff39ff39ff5ff99fff7efa492a00ffff4925420ffffd81124a492a55edbdffffdefaaaa814
  | 1, 9 => 0x1e39e79deec9e73df7bfff33337b7fff4925457fffe924a85ffffff0036d8092800037b012500000ff001ffffffffffffffffffffffffffff5ebbfb6bc41bef7f6d7b83ffff7f15a026d02f9c5804da1f19e001cfcbf493fa97ce3e027f0f8cf0fae7e3c73de73fb13ce7bce7fd66666ff
  | 1, 10 => 0x892524952afffffffffffd55552a17e027f02f9c7d24febf19e1ebcfffbefedafd4ffbdfdb5ff0ffffffe3c739f73bf13ce73ee7f766666ffe1c638e633761087148654cc8886fffffffffff24a524952bf55556addb6b6dab5400000000000aaaab56bd77ffff99374a7f6d7757fd56fe
  | 1, 11 => 0x7fdadfeadf38f809fc3e33ebebdf936025b02a80000000000141414ae24949254abfffffffffff55554a83c739e73bb13ce71c673566666fb5ebbffffcc9bef7ffffbabffff7f2249ffff9069253fffe5a7fffe0f1124ffff8004929ffff280ffff0795fcadfeaffffffffffffffafaf7f
  | 1, 12 => 0xbb6c0001aaedb5800035fc0003e0000000000000252024a00000aa000bfd93ff97fe3f227faf8ff0fae7fe493f243ea7e427e487f87f807ff9f3da69daaedf7b4d3b5ff33336070e31c7319bb0c638e632a6666437975ffff800d96bffff280ffff2783c7186118813ce208221066666e2
  | 1, 13 => 0xbb6c0000df2db5800034b00003e1a80d4805400000000000001414203db6fedafd4fc84fc90ff0ffaaffee491b241aa0000000000055005ab1e39c719cc89e738e339ab33337970e31c31189b0c638623206666437fffa492a00ffff4925420fffff81a07f603f418e0fec0783987878c0
  | 1, 14 => 0xbb6c0001ffedb5800035fc0003e1a80d4805400181a900a0401e1e3017aefffff326fbddb6fc6affffdd5fffdb6d5aa7fffb6dafd07fffffffefa924a803fef52495083ffffe02f5d6ff5660df7adfebd51ffffbf800000000000000249028000000283c738e339913def1d6f35666eef2
  | 1, 15 => 0x892524952afcfcadfebf7d41410a6816d80ad06383fb01e0e61e0a3009b012d8154e0802490f80f0a0e7eb453fb6b9937defffff757faaefe3ff9cff9dfb9ff39ff3fbbf3f3ff97f227f02ffc7e44fe1f1fe1e1cff406ec07e801c0dd80f0700f0f1800002db6aff80005b6d5ef800003f
  | 2, 0 => 0xffdbffffff3ffb7ffffff3ffffff8000924a95600016db57be0000053c927e4d7d7fc84fc9aff3ff00ffe3c73ce3bd993ce79c773de6666f20000492055000000000000000015f0e31c7319bb0c630c622a6666424249000002b0252000000f0000001c38c71cc006c318e39840199990c
  | 2, 1 => 0x7efbdf7bdd89e738e339abbbbbfd8492024a05606f606de01e00aa003ffff5d6f32ffffebade6afffffe4c18430c42200000000000111110900000000001208430c42004444027fffffff6f9fffffffff59ffffffefff7bff7ffffffffffffffdfdffffffffffffff9f95bfd7effd7d7bf
  | 2, 2 => 0x1b6b5249508155552057f2b7fabfffffffffffffebebdfffffffffffffffffbeff7fffffff7fffffffffffbff7bff7ffff7f7ffffffb6dfaaffffffffffffffffea7fff6ff56f9e7e44fe1f19f5f5efc00000000006dad6db56a055554a9004a402a418e0fec078398282840
  | 2, 3 => 0x169217500002d242f4000001fffff6ff56f9fffe96cba59fffffafffffffffffffdeffdefffffeefffffffffffffffffedb7ebffffffebeff7ffff7fffffffffffffffffbffffffffffffffffffffffffffffff40fa402a001c1f48050200f0f1800000000000364236483502a80254
  | 2, 4 => 0xdb606de0ac0948092803c02a80000000000bfe000000012be000000ffffec92e80fffffdb5ff0fffffa9fffffffffffffffffffffffffffffffffffe8036deffffca03fffede7ffffbeff77ffffffffffffffffdbffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  | 2, 5 => 0x76dbfffed5124a7fffca03fffedffffffffffffffedfff5ffffff5ffffffffffffffed6da4ad7fffaafd6000000000030d012d83402828214ff7dffbdffffffffffffffff77fffffffffffffe7e526d5abff5f5eae0004925480fdadffffff055554a9ffffffd7fe7ffffffaffe7ffffff
  | 2, 6 => 0xfffffffffffefeffffff7fffffdfffffffffd57fffffffffffffffff0c920000354000000000000000b07124a4002407ffffedaff82aaaa54ffffff7bfdbfffffef7febffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00009b40be000013685c6000003f
  | 2, 7 => 0xffffffffffffffffffffffffffffe249ffff901fb5bfffffe1fffe9f336dffff800ffffffff6a0ffff4f80000000000124200002100000240fffe96ca8a3fffdbfd7eb3ffffea7ffffffffa9fffffffffe1ffffffc0005b6d5ff0000924a95f0000057f6db692b55fffffffffffffaafd4
  | 2, 8 => 0xafe526d52affffffffffffd7d7aa7ff6fffaffffffffffffffffebfffffffffffffffffffffffffffffffffffffffffff6b7f6d7ffffd57ff89252494003fffffffda8155552a681fd80fd06202520140a61414203ffffffffffffffffffffffffffffffffbff7bf7ffff7feff77ffffff
  | 2, 9 => 0x7ffffffffffffffffffffffffffffffffedafd4ffffd925d70fffffd7fffffffffffffffffffffffffffffb6dfdb5fffffffffffffffd57fffffffffffffffffffffffffffffffffffedafd4fed6fc90ff0ffaaffff6dbf243ea7ffffedaff87faafff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 113 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 113 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 335 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 335 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 335 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 335 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 11 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 1
  | 5 => 17
  | 6 => 154
  | 7 => 883
  | 8 => 672
  | 9 => 13
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xc27c1513
  | 5, 0 => 0xec8966f2e482f93acea4a1e9bd726f04b2a74c959ced426c7ac15beb68ebb03865ccb47a5cfc44e15a58a43458db7e91563c5dd84956584043f6bc8a30ec7bdf2970f94d
  | 6, 0 => 0x69a2ec6767152215663dc21465d56c176489d10e646c9e1463e20a2963744852618e4d9d5f360e485af5a1cb5979031558a19b8956f6aaae554efe25549fb7ee52cb2b6c51487106513bb3da4fbc4f624e303c224446f249442b1c47412ee708401d5ec23d840d193b7618c03afaed7339f0479239612757369e984734f42e6234865d0c346616432ec4ade92be2d5d02a28357c29999d382467533e23dfbaf02307f39f224572c0216e12bf209c0ae71748216e160c023b1578c4b112bd835612b40106123225fb12071d9c104b1ffd0f60dfd50c731f180c04c1040becc5ab0a09c6570937657f08b288a00842e8fa07b98ee201afa9830108cdc200e4b97b
  | 6, 1 => 0xd31d94fbd2993c44d1cab274d0060fb8cac875f1caad4e53c8c896d5c86e13cbc6570ee7c5981a8ac14260b9c0b9e7f5bd2b406cb98c3985b978ca80b8e8ed7ab820bb3ab4bcb726b422a4b6b3ef4f17b36e3dd0b01bc9eeaf97c921af6db228ae48bf2aa8243d02a7316ecda688c30ba67d07e7a40fa5bca3fe7817a3e754ff9fe046389ca00b7899e0cb0a97ec637e97d678fa97ac487c96f7e196960b632f94c72634941d481a93b448ee910e3eb790c327f18fb52d258eeb04a58aca5fc58600ba3f85c6760c85c497c985380cea84ef160b81c5a23b7edaf46e7e0761b57c3753c17b5d23ba7942684b78d80f3d781b0d6576434fab719fd181701d1236
  | 6, 2 => 0xf9e6706cf831f515f520983df0835176efaf7a15ebda95f6eb587260ea8ecbc2e9d53342e820c974e7640347e739711ce62eef3fe5ca3d2be1bbe724e039520edf79532bdf5afd23df58a7b5ded1a7a1dbd89dc3da064462d9d3191dd95b81f5d7655115d52e881e
  | 7, 0 => 0xf3ad1d20eea8c280eda3acc0e3a65150de17a1d0d69f8b30d63f2d70d3721ed0c7697f70c51f0e90bddc30e0bc14fd20b8ad0ed0a9c659f0a91bd830a6e173a0a4866b609f56c9e09c352630990f8f609380fd40918becb08ff05a50891d3ec08574190080ed280080d9ecc07f001d107abb53c07a8ecb8077c0398076ca8b507682a9a074f5184073ebfe6072f7f9a0703f3cf06f9416206ea8bbd067b72fa06702c4b05adbcb60538722e0508f76c04bc783904b3b9c504308058035deb4a030285c302f837d302d6b5970285c8da025be6850218019b01d9bbc601986d0c01701e9d014f16710139acb000e3454100ddacaa00d3eb2400c98b41009aa86a
  | 7, 1 => 0x20cab6782086e9f0205b4efb2014f6c61f714bb31e99ebb21e8a09ba1e706c7e1e4bb9171cf3364a1cbc460c1cb72b1e1caf01861cadccc41ca7503e1c82a3bd1c71e4881bcad3701b7ea7731aa030a61a8af6b41a10a4a219d25a4c199b8946193520121931313f19011df918fa9369185335d2181c0ca31815c0da1800426c1790a8a6175808f017496375170a4a6016ff47ca165ad6cc163044fe15bdb967157ca56d153e33c315323cde14b6dbab1403919013b0aa69135c295e133bc21e132cda2a130fd46b1297dbf81295148f12903fdc12344f22120d0f3e11ed677b118e29a21105c6a510e7060f10d0e7411090d493105fae6e0fee7d350fd0eae9
  | 7, 2 => 0x30c187483084f21b30166e862f8b44352f81dc8a2f7bea182f3b37e52f2ce4cc2e51cea52e17c79a2dc2dfc42dc2b55f2d9f33e42d7813492d66d4722d5390b72d3c4e342c76e7bc2c46766c2c0bc31d2c027c432bf82b272be875e42b2ee6b12aff62512ae907422a9d14172a7f57d229ecf39b29cd4a9829bb07da29689b0728b5ac202899f5ac287f38ec28124cda27b71d74279b0d65278bc274274327e326bde4b6268b5817265d7657263606932634a7e025efbf83252993fe24e08d7224b2ba81249ed59224510b1c24122c4323f4142323c3d3e62372d72e23622185231c17d7231151c222ee6797227764612210902221fc0c0b20e38a6120d44a15
  | 7, 3 => 0x4062af31405830e33f7e3d6c3f0028873ea6761b3e9706b43e8d2cca3e06d4c33dcb5fbb3da1925e3d79f0be3d6d90453d2c3dc53d21c0753d1dc2bc3d1524cf3c1464d73c0ba7ee3bdd40a63bc6ce883b8dcaae3b772aa23b56b80b3ad32eb03a0ea200399a680e395d73d2393e29753926d0fb390e57c4390a1faa37754f5e3760adf53757743e373c43c536ff408436e9b4de36d70d07364dbd60362166ce35e6beda35d77e8e35d2ac593535c06535182b3f35001e8d34fe19b334b1ebf2349c32e333e5cd2933d1b98d33a2557d338d7ef4328d461d32607e9c3229cf8a321b92e73204fa4d31cb1f3231aa84b7313f2de730fdb59830f8a76830d324b6
  | 7, 4 => 0x5565e3aa55601229551bf51d5517ad0b5490727553f4d428535ab9755346d4865205269551bceae651b27c0b508cb8124f794c924f3dc68f4e9035b54e532bff4e50438c4e04f6154e04851c4deb8f024dd2f6ac4dc1855d4d9065bf4d8ff10f4d4045134cbfb1264c9e3ebe4c87408b4c3be6884bb054c54b55cbb84b4b224f4b49022a4ad4bf8d4a80849f4a5c904b49f3b1cf49f2511e49dd75b749c3ddf949a100fa4982a83a495d7fa148eba98648d1af47487e9e8f485aadf0483e998a4740aba6470492d146510cc946401453461ee80045c6b7f845be6a7d459003fa449cab7f443990f34424224d43c02be143ab3743431f5d604128b858406ff8b6
  | 7, 5 => 0x6608295f65a3f96a65961224655ad61764e7d4c564e4a61b64d4c25764bc79c5647e4f7463e67dd563e0daa362ccf2c4627a801962750143625000bf6200f1186176ff9361109d0b60c2b5c860ad96c660acf941607552795ff81b615fe8db155fd8f5d75fc444005ef28c9d5ede9fa65e5e39bd5e4d2a625e168d085dd4e3c05d448e255d2738d75c8581a55c6f7e7f5c09abb45be9bf4c5bcef71f5bbbe13e5b5bdba75b3fd6e45b0364165a4afcc2592756c658e63e39584ff6c55801c42a57b3b76857896fd0577cac465760a78357070c4f56d2ddef56b5173b56b3e7e0569c25a256996fef56650c995644c5d05627727b5613d8ca55eca3c955a24069
  | 7, 6 => 0x7b2246947a8977857a804b167a7d51517a3c7af979f6d08479d5109f796f777578273e6277816ace775abe12772dadb277210dc97713c9a176f458da76abe47e765476527567283f755bd4ce7550630f750cc31e73dba243736600f47347d38f72ebefca72e6cfca719afeef710d8c1d706e71057060791570509656704437e3703e3a6a6f6cd7e26e295eb96def1a866dc9ac696d9e99316d438a076d1c5fc06cd6c8606bc734426b7f01cc6b7def1f6b71051d6b6e4a926af397156acca3e36a8d8bfc6a7398016a1f299669fc764669cebe9e69c10fb56947c99568f996fa6889e0736808ce93679e9220678db1c7675cdf6967506bad66dbb40166cbbb60
  | 7, 7 => 0x8bc412f78b7ca34a8ac96ee18abe55c88ab1aaa88a6c67b389e1cbbf89da4aa789a81592898c180c89457391890870db88f3d1a288793d9e882df26787e64047874670d286d2b722868e90528624ab3a861c2e0f8608a677860495ee85c0b9b685af0b43857d0f5785416ee385325e8684648dad84606b24846045eb84554d618422344c83b7251783b5fb248395fa128327345182bdd06b8269d18282649a2082268c018159c9f08114bdd5809a22398031dae58028538a7f7740317f570ff07f1aac2e7f16c98d7ed72b9e7e3b5cd77e36f1407e09bf007d6c15fc7d3698b97d2cd0197d0d2faf7cf842807cd451587cbbfc2c7b92d5907b57b2a27b4e07a0
  | 7, 8 => 0xa32921f5a29e7d11a22fb625a20951b7a13bc272a11191f4a08300a5a0517a1a9f4625199f3a78fd9f347fa69ee8402f9ee33ce79ecddde99e9ddfd89e7284d89e71833a9e57715f9dbfc3e49d693aad9d2c109c9d2587949c65cebf9c5450049c542b6c9abc16a09a9a9c9d9a8f70539a63a1d999a96ef6993a630598d14287983e43a29830fdd897acbdb197ac487c979656a29752cf4797332a1496ffd3bf94cd206b94a40e899430861d942894c893da54a1937bc7e492dde498928f3749924a311b8ff1716e8f0439188ed7b53c8eb24bdd8e51afca8e112fb38df3f5888deb1aab8da15e9c8d9a8b918d6196138d44168d8d31ab898c5bedf68c384a36
  | 7, 9 => 0xb89f86c5b89cf869b8118d79b7ae08a2b7abe818b7a1f54db78e6097b777c4cfb6c1a914b5f18713b5f12616b5c067b4b5a174f8b57b861fb50de9bfb4c678f3b398956eb374fb76b34acaf8b2de4f3db2a1d77eb17be717b12b8a76b03607c1b01a02feafc067caaf95b2a8af6a57a8af607fceaf52cb6aaf30a67baf18598aaf12edf9aec6dd05aec2a81dae42d19aadc0bf04ac9d4b7eac93430fac52b293ac124d99ac013418aba17a17ab8d39dcab5b74a9ab53afa1aafa63baaa1d5a1ca84c7657a7df69cca7a52599a7a34756a6c8dad4a6971700a616e4bfa5efcd55a5df2d46a5b70c88a56db6dba533fad4a4dddfcfa4a9a228a49e2640a454e127
  | 7, 10 => 0xd2218c4dd1d4c5dad14c61b5d02833bad008803ecfd87c68cf380029cf1008b0ce2061b1ce143b7dcddc2cc9cdd53e1bcdd1fc9ccdb5eb8acd3d5fe9ccf611f9cc623daecbedf5bbcb82671bcafdf294ca9be243c9f1106cc9f06b21c9e741a6c952a32ec8677298c861f688c7e261f9c639282cc5ee5549c506b13dc4e6fdfac45af3f8c3db220fc32c8b33c31dbbbfc2cff149c1ef4465c1e6d52bc1816788c16ce0f6c11c134cc07bc497c047c27ec03691f8c00c683dbfee87bcbfae2838bf9a88d3be9ac9cebe8be309be1ecd1cbd816734bd67066dbd48b0adbcaeb2babc4b637fbbd9aa7dbb8b5491ba061fc4b94fde4eb9012b50b8e8ed7ab8d73c9c
  | 7, 11 => 0xe3e840e8e3c57f71e2d72b5fe2bad37ce29b2344e24d3f82e2443485e2409462e1d906c6e13cfe9de123dac1e07ee5e7e0277a65e01c9ac7df7e4a35df5e8ecfdf358e02dedfcd84debbf3e3de83f0e0dde30552dda7b50cdd777b33dd6aa711dd1950dedca64ce1dc48edbadb8828b0db6ae912db57c61adb126aabdafe5c63dae8fa02dac79d07da49790bda208f12d9ec8cf9d9a0bd29d8c55910d8c49050d8c02ba6d7eff94dd7c9d0fdd7b78622d79fc674d6e62819d654ba97d64c5e49d633f60ad5cdfea4d53a5323d4faffb6d4e71ac7d4a27a0dd4872c3ad46a395dd3e96be5d3bf3db6d39c51fed349a2bdd2f06e18d2ca58bcd28a48fcd227c0c0
  | 7, 12 => 0xf3c280c9f383f695f22a66b7f2086d66f1e4bf45f1cc1a80f1c5bab3f176b8b7f16413b5f10f8f43f0efa983f0c94cbff0af8180f08ed41ff0144d17ef8b692aef23c38beefdf988eeefc172ee9f484bee5c41c7ee573222ee4b3756ee42a838ee232b98ee0f2c2aecd6a87fecb0f16ceca7257eec296628ebe9a055ebbf6fd7eba62559eb7388ebeb693e5beb5b6847eb4332a8eb31f22aeab87239eaa74662ea86bbddea7e5a58e9f30323e9b23a08e8b96856e835be74e7f7dd42e7f14df5e7df2e94e776ca17e6be85d3e6750898e668c321e65905a8e5fdd998e5eb0704e575d4bfe4fd9b43e4d3fea7e4b06ecde485ba91e43dce63e42b15fce4002b32
  | 7, 13 => 0xffef333fffd52eb8ffa51c9eff8e117aff3a2508ff1faa50fed01455fe9888c1fe2600bafde618fefdacc1effd9c6aa0fd5a7d4ffd588862fcef2995fc79fb90fc792c06fc29c4fafbb3eaeffb965278fb7b65c8fb48ea22fb44f4a7fb3a3182fb3647f0faf72a31fa7ade33fa72eb9af9fde3c6f9a492cff979884bf95093e6f93cf710f905cab7f8b10098f86e9ce7f860be5ef85763bff7f01294f78595cbf766e720f72cb833f70d37abf6c39d6ef65cc7a3f6016e92f5ef30d3f5aa601df5a8419df48dc47df3e928d1
  | 8, 0 => 0x165c071915d5932115c9f8f413d5d67113753dcd12859ef01203cd3d11f56dd811f2fca411a74fbc1148f4dd1134d98b1133706110fb98ac1082a12f0fccaf800fc3b1df0f3fa5900f3ad1d20f0eb80d0ebc67fb0e0815b50dd52f760dcb36fc0dc84fe20d82bce40c773f860c61d3620c0d30c80a944c7d0a7c280e0a39349c0a332f510a1fa6d609d68ccf09cffd8209b19a35098434f408f35af2089092cb0833f08107db97c807c4f17b074f616d074f518406e1b524069910f8068a022605dedabf0542e9eb053879fc04d9263804c063540449746d03b7b6530335e21d02aad2c5025d084f02364b0c01dbcf08012c9525011ae94c00ddf2a30028e6e6
  | 8, 1 => 0x34fa3e95346eef69343d60ba340a2dc332f7a626321af59831f62cad31e4c1ee31cd2cc231caa44b31a90883315793513152d1b92eaf12402e5ad0f42e4d59812de250752dbc729b2d5db3a82b6edaf12b61d0852af013f42a92cbe42a709c1529c1469029bd37e2299e18fb298a64c92946da2728e43b1e28c93b4a28775138281f5435254a64ef24ebbc0224b741472406283b23771c992337f35b22a83ace227957f7217a73ff20fe59dd20d53b2f209f67771f3737ef1f233dd11e6c691a1dedaf2f1d6cc1251cca14431c726da01c4f9d401bfa5e071b5837d81b23c1681ac0a6871a8a871e1a0a904719d9378519cec221191da051179e92531795e897
  | 8, 2 => 0x4a3e12424979bcf2493fdda948f2133348729a87485d335648262bfc475dbbe84732c7a14719203d46710d20465f838145f21165455186bb4518904744fac76444bce07c4464ac9d43ef3faf4328eb0143007ac442a966054273a13c426ce24241bedf3841579f7d4127055141063c8740fbaa5140e84f8e404f1c0b3ff68f7c3f3c68383f2081f13ef803273e95daab3dd5d1c13d79f0be3d5b38783d4653de3d421e443cecc7523c82caf53c7335f03c5a87423c1a0eb13b7a38d33ab903833a93fdb63a5d6d8d39def1f93958a0f338e13390378e462f375cae673739210536c21e2336b8da2f36a4a3bc3674907335d682b235758c3a353ad8eb351a71ab
  | 8, 3 => 0x62fdb38362df2e22623d59bb61ef8f4561ea5a3f61acaf40615fcb71615cecf9611f4c9560e2837260800df6606bdc575ffebdc45faa0f485f42f66a5f0aed525f0070025efc72495df314645d9313835ccd19515c99a7b05c4f4d0e5be9bf4c5b642e405b03cc9f5ad63cb15ab1743c5a718fc25a659f51586cdc5d5843cc14582c6ced57071c3856f6dacc56cab36256be7b5a56bc14ea55ca6f1f55b0691a54faa4b654e7127f54acda40547a381d53af9a6d53a138d5536d36bc52d9dbb35288adbf5259d3f651e8ca485169f3c25146eedb4fb656414f8c4ec84f47666b4ea4dd984d654bd94d1f0d0a4c197ce34b8bd0864b68370a4b1a6c944ad6c4c9
  | 8, 4 => 0x7a72d59579fcbc3979eed83c78684b4e77e7dc9d77cb5356775fe21d769239d87656ba3b757c98e9757993917546e97a7506df3b74b531aa744b2fc67432ac4a73f5bfea736600f472973ea3723112c2722f1a60716e180b712eded37124643070c409cc709007b3706ee542704437e36ff842d26fe334a96fdeeb236f7703606efb5b9c6ecbe70b6e9f6f316db13d6a6ce1db266ccba2d86c7230226c6fb5386c3b3fd86be59fe46bdfc9916bd100ab6ba28d866aa615616a43e06669a020e96992b6f76905f1de687be4eb686b79bd67fd978d670c27f966a83bea668492776673a3f365a9e554658d4dec6589e6d0653f837664fe0ced63e0daa3632cf898
  | 8, 5 => 0x904481bd8f7e85b78ed83cbc8e8a72468e6174548e2c693f8dbb17a38d7050208d6196138d4cfa1f8d217f1f8cf9d90f8cf5db518cac0e998c564a1f8bfe1f158b313f378a80765f8a59084f8a31c07589b41fc0896c6154887fc31786ca8c49862c0e7885e9baae84a4eb09848e7339847d64f5847427a684515c6283f51b8583a7510f83a2a3aa838f11738335bccb81a96b4a81825f168166b812813494a08065600a7fd0a08c7f3218677e66cd0b7e29b6107e1a41d17e1902957df89e587ddf8e827d7af2fe7cd1c3137cc8d37b7c5b23ec7c5139427c29ac4f7bf5a68f7be224367ba151157ba115fd7b9511f57b71e4607b0689127a915ed17a73dcc5
  | 8, 6 => 0xa87d0737a854886da8249728a81cf1a1a7d6ccb2a787170ba6c36e48a69ea38aa641cd3da595d4a4a54897d8a44f8f04a4219285a3bc95ada390573ea31aba40a2856c09a1f93924a11191f4a0d911b6a0cdf1f5a02f27be9fe86e8d9f665d639ed6f20d9ea809f79e937c8b9e7fde839e6b37349e2ebeaa9ddc40279d99e6009d88b8ae9d1eedb49c2db8489b2729919a6fb1559a6434249980045f99601a5b99563c299953801d988a940b980b9786973ed5bb971576b396d0746a96bfd52d95dafd7595cf9faa95a5e4029510fdda94354ce093ed392e92e93b1e92e0a5cc92b76c1d9292db5692271bc392251e769222e77091d4f78c90e558af90bdf752
  | 8, 7 => 0xbf203be4bf043721beaa9bedbe46a967be447e4cbe3cff8dbe137c31bd803bb0bcfc50b1bc61b383bc493651bc1bf5eebbe65413bba1d803bb73ec4ebb57e24fbaf6b536bac7e909b9a9397fb94a71c2b91526ddb8d96746b89f86c5b87c35b6b873dd03b787051bb777c4cfb7687b7fb6b87180b68da774b6074455b5f3d32ab54ee1f2b4bc9425b428e0a8b36f1e86b359fd8cb34acaf8b2f317fab29d1a79b1c03c6db1b9b89cb02a5e0aafb0ccd5af18598aaec60e88ae13f666adb40031ada2c284ad5b52d7ad2b887fad0ecbffacd12ef0ac905a35ac0707d9ac03c689ab8d39dcab8343f3ab24231eaa8f5ebaaa57ed2baa179779a9167427a8b166af
  | 8, 8 => 0xd6cc961cd5a17579d54d50f2d4faffb6d4e71ac7d4950c5cd46d5c29d3803890d3360f72d2ef6187d2ef3c3dd2e7ae7fd2cc32a8d292fa8ed220727dd170931fd12c9509d0a58c92d0a04b2ccf3c511ccf2bfc21cd087d4bccf7257bccf611f9ccaea0ebcbf8a2e1cbc2a3a1cb56f0a8cb4cccc0caff024acaea6e3dcacc134fcaada87dca247a61c9a9074bc93813c2c89dcc01c7ca2bc0c7b2b977c749d4ecc6ff1725c6961c3bc5d12534c5bd75a7c5b466f5c520b378c401c7bcc3cac511c3c94e1ec397ce49c31a71ffc2f82f95c28895cfc2838668c25b793ec23db30dc2054b3fc1c961a3c1a17268c188a4c0c1162fb5c0b1d38bbffa6377bf932072
  | 8, 9 => 0xf2d2750bf284aa95f2721ab8f1714c2bf110d2ecf0fd7c3cf0cb414af0ca0198f09436ceefced22eee43f5cfee40ed3bed407379ecdca221ebbf6fd7eb6e52dfea52f08fe9c11186e9b0e5b2e98d012ee90c618ae7f270b6e7919837e7484ecae6c5ad87e682d354e5b9d19ce5b3348ae548998ee4f1973be48b24f7e42de242e3e7eb29e39c45fae2b31bb3e2699555e1daa23be1b418c1e18cd7c5e079795be052c65fe02ff8c6dff6d8e6dfdc66f4df752a01df632782dec9a6b6ddcd5c28dd4e61d9dcdb46dbdcae7700dbe4cf51db22e5a3dac79d07daaf06cdda3e4308da3bba91d9d7a6ccd9ce1a0cd8a058a1d85ec19bd7202886d70629ebd6d9413c
  | 8, 10 => 0xff4ee851ff1600c5fea82cddfe27bbcafe02d276fdcbb131fdae81a5fcd07d12fc481500fbb07c3ffb8c9ad2fb7f6cb6fb443382faea3f8cfad91c3efa8ae9a3fa15893bf9f4cbb4f9cf5244f98822def98187cef9305a69f6ba45b7f6b1a46cf65a6128f60d202bf50052a3f4ea3e47f4d53b27f3f7ad9df3b5d1abf3481209
  | 9, 0 => 0xb2f317faa31aba409222e7707b9511f5586cdc5d3d421e44343d60ba31caa44b2eaf124015d5932113753dcd12859ef00542e9eb
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8005101800c0018804002001c40600020842010018009100800d910080c0042100402003008420100202601008001610080c0042180402003544020300180051008010d10080c004010840200104c0201001904210080000210400002002440600624c020100000400800001a300804000b180402000000000400190201018000010040000000082040000040102e430a60180800c910080db0421006020025040200
  | 1 => 0x908180000300404000001c2020000002103000000b0818000001840c000002c2020000006101000000000080000028404000000000a00000801010000000000000000000180000080206000000a103000006408180115300804004288040600000401040030a60100801193008040060880406000000410000000000018011510080c006c100402000684020300102601008000010041400000000040010440203
  | 2 => 0x2a08080000414404006001c40200310402030000064080800000484040000004202000000810100080031018000003840c00002882020000084101
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 41 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x0
  | 5, 0 => 0x4021c304061008508041840608080
  | 6, 0 => 0x81001916203182e58b060854a0f104c911202078e1a2060b1420488
  | 6, 1 => 0x3074ea73618c881698f841a84c894a90b0846890a02620f9e3a70d9a
  | 6, 2 => 0x488472c166d59d44209883ea94a508347a11a950a14a1928842a10a2
  | 6, 3 => 0x12805881e284065a654ad1020f0d363508442203191619596561d091
  | 6, 4 => 0x14042cbc4063aac3153c101194264c9f5c84722423cd0f
  | 7, 0 => 0x109cf38642043970d50b54e219b570ddb3510d198864c58084e2c404
  | 7, 1 => 0x4ef993232c9ac26a2188810210bb11042407ef90bd78213bb5ad1d08
  | 7, 2 => 0x442193c76850a78821a880cc903166f9ba1109d0b510210b210861a7
  | 7, 3 => 0x62dd0b962c509d10c5b084221c8864de00864844047421b086515084
  | 7, 4 => 0x4221a886ac44467821908441843510cdbba109c427108443d44ec4b9
  | 7, 5 => 0x7305a88422dabc4e21aa7682110b6a850a16285f886e8583c6708308
  | 7, 6 => 0x109d9b14ef98882b0043380cdac18e9c2361021aa7102044042d50b3
  | 7, 7 => 0x76220336ef98b508fd3c662358881021ba142f0433109deb74ef8408
  | 7, 8 => 0x6ec108466110845ee843b76fd0a15ee9f0808cdf364e21db58122321
  | 7, 9 => 0x62d5db3429c43342cdab56b09121108443742d10b34309f3310dc43d
  | 7, 10 => 0x429c43310de136611109962d58886421e08109d08862e10a110e98a1
  | 7, 11 => 0x42f5f3742f510810d53a77c844327ae990811249b6109c4317ccdf31
  | 7, 12 => 0x72c50bf10d44084e210a17ec44327cd58c66ef98884ef841942cdac2
  | 7, 13 => 0x42f9fb516d50b26a11f346701f08802040810c9b88170043e10c8431
  | 7, 14 => 0x4e65ac642d443242cd3b76b19d3210d5388102042766c843068dd0b3
  | 7, 15 => 0x62c5f08109da884e20ca184113ba4265831642043410fe04236913c6
  | 7, 16 => 0x42193be8ac10a16e21d22108588832c1a881685b8811084274221aaf
  | 7, 17 => 0x7cf9aa1109c5b50cc472766210887c21ba76a204217685fa710c8421
  | 7, 18 => 0x4e11e358af5abf42d59b710dc4386a85fc76221bb710ed3b16421a88
  | 7, 19 => 0x4efd88810cdbb780861081085eb76acd3bf611593a10210885ed82a7
  | 7, 20 => 0x607c4336ed842710d5e384e8443110210b510858a1102043110218a1
  | 7, 21 => 0x1021a0810d58087ccc43710d59271e210b15ec513310ee28842bda31
  | 7, 22 => 0x709d9bb725a03710d53b582bd9b21085aa76efc4216f199081085933
  | 7, 23 => 0x1084437669df3510221316ec99354221a8816e50b11021a8810dd388
  | 7, 24 => 0x4221aa77cd1aa184cd0c7109d8b162d17a24285a8842ed0888c85d08
  | 7, 25 => 0x4e2183e10219b110853bc602203e622203710c9e376a21c328e20427
  | 7, 26 => 0x10213b38e9dbc76e9c40810cc4427cca3046485ac742d44336a21cc5
  | 7, 27 => 0x85fa742a110810d53b342f18a710c9f08
  | 8, 0 => 0x111842710cd3b56a213b54ede13010dd3b51020432789daa11119d21
  | 8, 1 => 0x429d9214edc4356e218b26edd8b54ed53c26a213881021da76a85088
  | 8, 2 => 0x4efd3b77421a8842c50b2669dba710dd3b3768440866c84324285935
  | 8, 3 => 0x4e21bb24e850a14edd0b762dc427649d0b76421bbf84210a710dd0b5
  | 8, 4 => 0x42d53884e9d9b56ed5b884edd0b274210b710dd3c06e213a7109d3a7
  | 8, 5 => 0x669dab37ec99086a21a884e213884ec84376e9e2a14285aa710d6137
  | 8, 6 => 0x4ed5ba16ac93a17021bb0429dbb710dd0888515ab310dd98874d59a1
  | 8, 7 => 0x4e9dc376a9dbb7849d3a764844277e9c4276e853b774859374edd3a1
  | 8, 8 => 0x8a21cb26ecd08842862a1429dabd648538842c10884edde374e9d3bc
  | 8, 9 => 0x8add0a16a9dbb564204326ed5bb26adc4084f150a14edc4317e213a1
  | 8, 10 => 0x6f004326ee04374efddb86e9dba74ed5da19421a3372853a7429d937
  | 8, 11 => 0x6485ab34ed5b884e9df3842dd3a16e85bb262d1ca76e219884e9d3b8
  | 8, 12 => 0x6addab96ef93a164c843964213b7669daa762d53b366dd9374ec603c
  | 8, 13 => 0x64ede084e2043910d1bb21085aa7642138866dc40810d53b2109c439
  | 8, 14 => 0x429da3d6edd3c04eca0084e9c4364e9d3c010204306edda3242d50b4
  | 8, 15 => 0x4e213ba10dd3b564dd93e7501bb56cddf086edd3b510f9bb26ef8408
  | 8, 16 => 0x64859326621aa1109d9084efa10811184216a9d0b564ee13364f4437
  | 8, 17 => 0x6221ba76ec84354e9d9326a9e3216a8440860d53a710d53a1789c427
  | 8, 18 => 0x64ddfbd78dd3887eddeb74f199276af5b276e9c43a6c213b76ad93a7
  | 8, 19 => 0x789d3884e8593242219476a9d3bd4e219b76e204214ed583664edb27
  | 8, 20 => 0x6a22337422198810d633b4e85ab56ec5ab566ddbb06f2dc214e9d3b5
  | 9, 0 => 0x274e9d3a76eddbb74e9dbb7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_117 roots_117 6 s ws hint
  | 1 => checkCutEntry dom_119 roots_119 8 s ws hint
  | 2 => checkCutEntry dom_110 roots_110 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_120 roots_120 5 s ws hint
  | 5 => checkCutEntry dom_125 roots_125 7 s ws hint
  | 6 => checkCutEntry dom_63 roots_63 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 7 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_117 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_119 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_110 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_120 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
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
private theorem z5 : ∀ i, 0 ≤ i → i < 10 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 0 = true)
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
private theorem z6_112 : ∀ i, 112 ≤ i → i < 117 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 112 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 117 → Z 6 i = true := (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112)))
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
private theorem z7_640 : ∀ i, 640 ≤ i → i < 647 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 640 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 647 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 z7_96) (range_split z7_112 (range_split z7_128 z7_144)))) (range_split (range_split (range_split z7_160 z7_176) (range_split z7_192 (range_split z7_208 z7_224))) (range_split (range_split z7_240 z7_256) (range_split z7_272 (range_split z7_288 z7_304))))) (range_split (range_split (range_split (range_split z7_320 z7_336) (range_split z7_352 (range_split z7_368 z7_384))) (range_split (range_split z7_400 z7_416) (range_split z7_432 (range_split z7_448 z7_464)))) (range_split (range_split (range_split z7_480 z7_496) (range_split z7_512 (range_split z7_528 z7_544))) (range_split (range_split z7_560 (range_split z7_576 z7_592)) (range_split z7_608 (range_split z7_624 z7_640))))))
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
private theorem z8_544 : ∀ i, 544 ≤ i → i < 558 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 14 544 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 558 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 z8_48)) (range_split (range_split z8_64 z8_80) (range_split z8_96 z8_112))) (range_split (range_split (range_split z8_128 z8_144) (range_split z8_160 z8_176)) (range_split (range_split z8_192 z8_208) (range_split z8_224 (range_split z8_240 z8_256))))) (range_split (range_split (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320)) (range_split (range_split z8_336 z8_352) (range_split z8_368 (range_split z8_384 z8_400)))) (range_split (range_split (range_split z8_416 z8_432) (range_split z8_448 z8_464)) (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 48 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 48 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282366920900688091706446004470415360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [13, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_105721__k11_aux

theorem PEqualNP.Outside.V_meta_105721__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688091706446004470415360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920900688091706446004470415360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105721__k11_aux.upper, PEqualNP.Outside.V_meta_105721__k11_aux.lower⟩
