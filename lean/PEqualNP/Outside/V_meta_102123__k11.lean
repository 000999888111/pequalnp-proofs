import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_102123__k11_aux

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

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffaaaaaaff000000ff00000000000000ffaaaaaaff000000ff00000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_124 : Nat := 0x11111111111111111111111111111111
def goal_124 : Nat := 0xfff0f000fff00000ff00000000000000fff0f000fff00000ff00000000000000
def roots_124 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffafaaafff00000ff00000000000000fffafaaafff00000ff00000000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffcfcccfff00000ff00000000000000fffcfcccfff00000ff00000000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffefeeefff00000ff00000000000000fffefeeefff00000ff00000000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_121
def pairsG : List (Nat × Nat) := [(24, 56), (24, 88), (25, 57), (25, 89), (33, 97), (40, 56), (41, 57), (41, 105), (48, 56), (49, 57), (49, 113), (65, 97), (72, 88), (73, 89), (73, 105), (80, 88), (81, 89), (81, 113), (96, 97), (104, 105), (104, 120), (112, 113), (112, 120)]
def r1sG : List Nat := [24, 24, 25, 25, 33, 40, 41, 41, 48, 49, 49, 65, 72, 73, 73, 80, 81, 81, 96, 104, 104, 112, 112]
def r2sG : List Nat := [56, 88, 57, 89, 97, 56, 57, 105, 56, 57, 113, 97, 88, 89, 105, 88, 89, 113, 97, 105, 120, 113, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [45188582037560, 80372417247320, 53984809277496]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa775c67d
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c00000c0c00000c0c00000c0c0003000300030003000300030003000300c0c0c0c000000000c0c0c0c00000003000000030000000300000003000000808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x3b085
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 122 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x31c3879870eff80fe000003c1b76e7ff800
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39dbb7d9f3effc9feb46cdbd7b76e7ffc9a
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffffffff000000000000000000000000ffffffff00000000, 32)], [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)], [(0xffffffff000000000000000000000000ffffffff00000000, 32), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_121 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_121 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_121 roots_121 goal_121 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_121 goal_121 := by
    have h0 : isConstB dom_121 goal_121 = false := by decide +kernel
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

end S_121

theorem low_121 : Lower dom_121 roots_121 goal_121 6 := S_121.noCircuit

namespace S_124
def pairsG : List (Nat × Nat) := [(20, 84), (24, 56), (24, 88), (28, 60), (28, 92), (40, 56), (44, 60), (44, 108), (48, 56), (52, 60), (52, 116), (68, 84), (72, 88), (76, 92), (76, 108), (80, 84), (80, 88), (100, 108), (100, 116), (104, 108), (104, 120), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 24, 24, 28, 28, 40, 44, 44, 48, 52, 52, 68, 72, 76, 76, 80, 80, 100, 100, 104, 104, 112, 112]
def r2sG : List Nat := [84, 56, 88, 60, 92, 56, 60, 108, 56, 60, 116, 84, 88, 92, 108, 84, 88, 108, 116, 108, 120, 116, 120]
def mpG : Nat := 0x7fffff
def pool6G : List Nat := [48500052875320, 114780590585964, 83752337553516, 83683888085076]
def xsM : List Nat := roots_124.map (· &&& dom_124)
def goalM : Nat := goal_124 &&& dom_124
def NN : Nat → Nat
  | 5 => 5
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x966cf63a965ff8fb7e6ba5aa6946ba640db77178
  | 6, 0 => 0xdb77178
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x888800008888000088880000888c40044000000000044004400000000000220022002200220022002200220023111111100000000111111110000000088880000888800008888000088880004400440044004400440044004400440202020202020202020202020202020211111111111111110000000000000000
  | 0, 1 => 0x111111110000000011111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x321805421705326105431505432105
  | 6, 0, 0 => 0x432105
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 125 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3cf1c06003833c780fe07e0c30e3e61c3f83376cfff800
  | 0, 1 => 0x1f81f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x148101690fa924600fe47eaeb7eff6dcff97776cfffc95
  | 0, 1 => 0x1b815
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 23 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 23 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_124 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_124 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56), (0xf0f0f0f000000000f0f0f0f000000000f0f0f0f000000000f0f0f0f0, 28)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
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
  scr dom_124 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_124 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_124 roots_124 goal_124 7 := by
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

theorem low_124 : Lower dom_124 roots_124 goal_124 7 := S_124.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(20, 84), (21, 85), (24, 56), (24, 88), (25, 57), (25, 89), (28, 60), (28, 92), (29, 61), (29, 93), (33, 97), (37, 101), (40, 56), (41, 57), (41, 105), (44, 60), (44, 108), (45, 61), (45, 109), (48, 56), (49, 57), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (65, 97), (68, 84), (69, 85), (69, 101), (72, 88), (73, 89), (73, 105), (76, 92), (76, 108), (77, 93), (77, 109), (80, 84), (80, 88), (81, 85), (81, 89), (81, 113), (96, 97), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120), (112, 113), (112, 116), (112, 120)]
def r1sG : List Nat := [20, 21, 24, 24, 25, 25, 28, 28, 29, 29, 33, 37, 40, 41, 41, 44, 44, 45, 45, 48, 49, 49, 52, 52, 53, 53, 65, 68, 69, 69, 72, 73, 73, 76, 76, 77, 77, 80, 80, 81, 81, 81, 96, 100, 100, 100, 104, 104, 104, 112, 112, 112]
def r2sG : List Nat := [84, 85, 56, 88, 57, 89, 60, 92, 61, 93, 97, 101, 56, 57, 105, 60, 108, 61, 109, 56, 57, 113, 60, 116, 61, 117, 97, 84, 85, 101, 88, 89, 105, 92, 108, 93, 109, 84, 88, 85, 89, 113, 97, 101, 108, 116, 105, 108, 120, 113, 116, 120]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [49603876247608, 114780070761580, 89185890613336, 123473471756372, 84856160991585, 58469074621496, 114681287103596, 53984809277496, 84787710736472, 110145331869804, 84856160925804, 110076478175316, 26836254151992, 89185891465304, 76094697453652, 114543848150124, 84856161187937, 57296228540728, 114474524686424, 89254207436897, 110144928364652]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 5
  | 5 => 122
  | 6 => 782
  | 7 => 615
  | 8 => 40
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xbd46a64cb8a1753689c68a20664d2c1f1e6e053a
  | 5, 0 => 0x8b0907e78ab60626872a91f985919a4184f06a85836539fa8162e86e7a70cc3a78d23d5e788797d1784f89ab76d444c06ff0b99b6fbfcabe6ae1066564b0c6505a719ee2598bdb70590927bd58319e2857394eda564c1a4555c96692554ff89951383a644c9cb5834966d18c45f6044944b76b0542829293422b525c3b9d99ec3710181c36480181334eba22314f2bb9308201992f5a8aca2c7abe092a242649292c434e24948cab23bddba01fce22f71f513a3a1ebc59da1e882a291ba09f9f153ffd3a11a54e750f48997f0d2a3dc70cdeb1840c56cf720bc63bec07643a1c07186cd8070e2eb1068b7afe066edb87034f900a02e2ee0b021e6a02016ff20e
  | 5, 1 => 0xff8f85b5fcced6cff75cd7c7f6b83f6ef082962aefada59ded210b7ae7287999e5b7253be49ea12fe3e8b86ee29f5e78e23dc28ddf25e191def722fadd44683cdcc1b489d7a64402d74b73fbd34946eccfc84782cd93da98cd1dc812cad125c7c82350a9c78b491cc5e3df28c5d42108c23d777dc168c2d7c13fe34bbfd7d069becf6fd3bba559eab9e3f2fdb89e0c93b4a7542db38de941b0c5bfb5b0a9ec3aaf597dc3a8b87aefa83863fda6a8706ea57e7c24a43a92afa341a1d49fa581d49ece7efb9a90ee2d992b8e4198f3ce399793d5069573391e94aaccda9105c6bd8f139e6d8d65d215
  | 6, 0 => 0x153c33cc14c2652014526162143fe34c138bdb8b137b4e3612c34a9b127cb59911d8452111b16f1a11b15b5a11af851a11700d371112a03710dfa76710cb6c2b10080ab20f26638d0eef19570ea035e60e640d340e1be2c40df2f08f0ddd32050ddae1580d45de2a0d0b2a9e0cc3eebe0c3fbd0b0bc63bec0b89de6a0b04c8690afa19400acd5a730a8f60080a89ffb00a69501c0a3c08880954741909102bc00844e4520805bff007e7170e07cdf8c50718082c070065be069306bb06578a29062260c705c30ab904adbb65046e297404463b0e03dee49703ba9b270312bcf70266483301d28d7701b6929300cc62f900b1c9cf007ad9fc004714f30014a7e1
  | 6, 1 => 0x2573773c2568ff7025616b6a24db7190249ae8e02484b33a247572652473a6a4246eea54244c592024305e3c23e9d27e23d54b90235bd708230225132300fd1522f4a5a522b29399228c0f332253daa8212f2929212adc812022b30b1fbc3fa11fafab8d1f9a28821f51282f1e8d75011e65967e1d2c4ac31d0d4b7f1ce1ef931cbbe71d1cae539b1c7c7e761c6af29f1c1167041be9c0ca1be558e81b963fe41b49abd21a3567fb1a0ec6761a077cdf19a55cc9192b317418dd18a618c897a518c4ee281870fe6b1860588f1854483417e10d0e170a483f16f9e33516e89b5416ce824b16c7717c166c1481161aa18d160ee3d515ec728c15a80ca21546ff56
  | 6, 2 => 0x3abb32213aad16a53a319b5f39ab4ac4399e14453998a0a4397ce6d2390c4ffd38fde45b38f7cefc38e1e0e238c9887d3869fc5b37948f4a3753988f3747ee9d36dcad023609838035c4c5b8350838c534ca3c1f34bbad9e34aa969a3485c21534331691341efa4133dc6fcd337fb783337f74df32c1b024328cd7d53266bc2431a02f36317e0ca23100ea3130f5696d30423de72fa98cdb2f4e6ca02e93448b2e1c3bea2e1001832e046a3a2dc0b6b12dbe8e8f2d990c412d3a61f52c8c40182c6ef4622c07dfb32b8029dc2b6341f12b5143a22b1c93522b1444d02b06bc332afa7f122a6d3a2729605de028894ab428831312275669df263466d025811f07
  | 6, 3 => 0x4f6f0cd54f0794064ef5177b4ebd86ff4e9e43c14e6977944e3f38da4dedc5e64ddf17f84d7a614d4d744abb4d1a0d4b4be5f8d74baece3f4b4d74724b29b6694b0efe334af40d254a6609294a45ad2b4a36b72149e66a6e48edf4b748e8d5b048b461a947c3654146fc238c4674f028466ff59746639e27465227e345b0565e457ac8be4553b8dd452c5f42451d981244b6c0df4419b70d43e5b03c43e3b03443d88ceb43b54c4243aad68a43a6b2884330346c432eb4c842fe07c042f524524080ea683f4ec6513f02a18f3e978a1d3e39c7203d9e334c3cb2c10f3c9ec9153c8d11103c4c11283bf046223bd44b3e3bb1548d3b92454d3b42634e3b3a3627
  | 6, 4 => 0x6503fc9c64e5f8366462c2fa63fed026638bf5136377741263703aad6341cace62d86fdf61f11f0f60914847601122ea5fc8f07f5fa184b15f3dd8dd5f01b9675e7669c75e745d0f5e078b295def3d755dd600de5db8cdc65d6a85535d0d0cc75cd04c445c1f7d795c0382955b9273165b7df2155b719aa55b4354265b127f735ac291115a4ba5845a1315a35a0e5af35a02f09759f4f82e59cd4b9c59ae2c8a5912e9a15911183958af961957ba070b5782cfe657394eda570be459565c91565638bad755193fa053f7da1e53f7d84b53ded49b53796477536558a153265a27531cd02b5253894251fd1cd851748686512d8711511967a44fc0850e4fa756d1
  | 6, 5 => 0x78090d8b774f7710773e2260769b3182768d071e7621a74e75df244a75d6438375a2f34475576ecd753d970974f4acf07479a98d7451403e7448aa7f73614435735a339873401a5d731587a7726d47af721b094571b247f570e3433d705d0b57703eb69d702ffb746fd08d8f6f76f3476e99d7ee6e678a306e6305a76e333f776e17243b6de5a5a96dafd9826da382126cb314ba6bf489496b9bc54d6b6a8dd46a78993069fc68f269be525069b7e1bd6973538f695fc44b693d2c5968f4085c68e9c140689f5db1688c9094686013be6825b96167e025356778b0986753f927670b44a8663b838f65f79fea65aa00156577d369654ccf69652fb22f651e88ea
  | 6, 6 => 0x8bb6f8028b95e0ce8b6345508b4133b68b04360a8ae7b8a78ae7a91a894f4dac88e9d2428887303f8825f89d87d3fe3887d2f28287a97dd887a7e7ef879651f3877327f3876c1b4f87222be986cf42a986b0c350869f228f868327ab861f268485f13fbb85b6ef3485476f14844cf0b2843b74ca83fc029683e0a10a83bab3198390bd4f83710225820274fc81c11138818b896f808dae42801ff7f17fa1945c7f5cf27a7f5381db7ea5a0927e89a5ae7e3323437df7bdbe7dd3cf6e7d9c75417d4ded177d1f513d7d1bc06b7d00abc77cff839b7cd13d1c7c6ec3d77c536eb57ba382d57b973b527ae814097aca74ce7a536069799dcde97992077278beddf0
  | 6, 7 => 0xa1a8a934a11e6ab9a0bce599a0237f6ba00edc789f85a6b49f6624c79f4d6ada9f249dd29f1f3bde9f075d7e9e5597e49e3e7fc79e2f2ae89e25f7369d952cbd9d4af7c29d2b0aaa9d23f1969d09e0d29cec0a559ce5b6b79ce5274e9c223ef09c026b279bbebfce9b8c32349ab270019a6127b799e2cf759940b9bc98799817980aee2e97ef52059733db0296cded50966368ee965639aa95a2e992959baac09452086d93f2f8a593c0977e938c2d629387b31c934956019316787f92e588ff91e17f4c911fdd74911ed68690fe6af690578bf49029a52b8fcc747f8f659d4c8f0abdcf8e31b54e8da967958d83114c8c51c8b08bf883ed8bd3ce848bcafca4
  | 6, 8 => 0xb84a3ffeb7d9a0d0b781a95bb7725b7bb76d299bb7368c7cb6c5b035b6017ec5b5ee9d09b5cae217b5b6dd01b59c9b98b467a265b452537db441e830b423287cb3dfcb22b399a91db35b474cb2d9644ab28456e1b230c141b2278d05b188d600b13cee68b0f209ceb0ab80f7b0a3792db00999c2b0019523afef1886afb92cfdaf7ee170af3439aeae511fbdadfaa495adf0a73badb248a3ad9a270cac6e0978abc91955ab927ca7ab643628aa2e0b08a9fc6950a9ecf39ca9bad4f2a99a88b2a8b66796a8277720a7cd922da7a25f4aa77f28b1a76ccf34a711fd26a67586dda5f7253ea57e75a7a418ba4da374cc6da368a334a35ae504a309b4fba21b6005
  | 6, 9 => 0xce189fc0ce1611bbcda56bc7cd3e92e2ccd37b70cc8fa5d9cc39bee7cc2527f6cc18950fcc092262cb3d961fcb3c8aafcb0052b7cae493f3ca43514bca288263ca1c2af3ca1ac785c9ed45e0c8ccd05ec84f6df9c7fcc984c7ca9cd8c6e23927c62f2b98c600064cc5ecabfdc5b7e8b8c47c3676c44f093dc38a1c5bc36d0657c2bc635cc288a821c2826112c26e75aec22f8e74c1d56058c1d4b4a3c19671cac0fda177c0e4c734c0d59b27c024fd49c0049df4bfd11adbbfadedfebeb426d7be9c7b0bbdc46414bd961d95bd8a5df3bd7bbb92bd77b299bc612462bc025d48bb83835bbac8316bba86b5bbba691daeb9f666ddb9bf4d07b96d3208b96c9c46
  | 6, 10 => 0xe5c23275e4a95a1de3ecab05e3e09fcfe39c3daee3804054e2b3d96fe268852ee202c54ae1c017f5e0c59993e0ba8f5ee04a872ddeff3c32def0839bde7b1dddde043250dca24469dbe97831dbe6fdb1dbd83011dba75637db515c65da71a606da2c9523da239ad4da151e22d9ed5eb2d9c0268bd9561893d93f7bded8c08433d86868b2d7ca5fdad74b73fbd6c80b49d61221bdd576cd18d4e613ddd486cea4d4525fd3d4465489d3b6ba11d3a04d5dd36beef8d2f825b7d2e0db7ad2c0acc5d274aeddd268e42fd23969edd232f8a6d2220460d20d0ab0d1f13d95d18e7747d16c25bfd08a610bd0730c99d0386bbcd02423ffd013f2b5cee367bfceaa806e
  | 6, 11 => 0xfbe22fadfb77962dfb4d3419faca8066faa712fefa8f7870fa5bcc7af8cfe029f8880436f8360871f78e61aff73e4144f6d882ecf6c02032f65a4f1ff5706f09f4b71c33f49bd009f3f248d8f3e5f168f3c55aa0f3a0d5e4f38f0183f38aeab3f37ce588f2f955d7f29951b7f23c4207f21b9273f1850a3df1755140f0e368e0f06ba186f00c55b4efb5a6deefa8b769ef878d91ee454912ee09c171edd4a31eed8c200beca24e0cec991230ec68f63eec47cc66ec451d60ebde462debbe667beb6ccd76eb63665cea0cd131e9ec69ede9ce6469e9ae97a8e96ef26be95c04d0e94daab6e8b182d2e87ea550e871e1a8e8505ed1e8244bd3e7b7dfb7e6103f74
  | 6, 12 => 0xfedf7f81fed204e9feb20dccfeafda52fd74e6a7fd35dfe4fccfb446fcb9e16dfc74a777fc4a3ffffc367617fbebcad5fbe9fb57fbe8f059
  | 7, 0 => 0x2253daa8220aa0652204f549213f522f1e355da81e1e283e1d0bd9b11b72e91a1b04a8791a3d0cf51910777818c897a518ab0c991884868717f7c4d017f6334517d917ed17c4e74e17c1540016d6ef7a16849e031568abc814d0852813fcf8381344dcd812a49be6123dccb81130180710e5719d1063e4ac103812150f4321730df7630e0d3a29250d2286620cc2a0790cadf9310c33af110a9a2e0e0a89ffb00a2338b60921466b08822e42083e9018069306bb062260c705944d0f0567ecaf04f667ef04ee346b04b6b3e704958a0f03ba8b1f03a2581003a250de03090392029385fc0250574a01cda44e01ae73400140455e00cc62f900a5407c00352aeb
  | 7, 1 => 0x397ce6d238f7cefc381d596138084f44367c16073630ac2e35cafff135a48a3435230ddc34e0e0f334ca3c1f345f24ad34546a1f33ecff2b33b9e97f3308732532ddb05532bffb4032709336324367f83178ef1d312a586c3127b7293114a8f430f88ebf30cc167830917ee4304ef99b3033b5573012a4f72f2d898b2f27c4da2e7adc7c2d51bdb92cd722012ccffc602cafd34f2ca630a72ca26dcb2c9d045f2c6628232c2e18562c07dfb32ba31bcc2acd28b42a4888e829605de0292d2cac28894ab4285450cb283dd1f726f5d5a5262edfa525160730250ca84925084a6524d67a6324349659242801fc23d79c1323938af52342180122ad81822289c631
  | 7, 2 => 0x515a0da651458ca550c6227e508e6499507e30f250684bc05039929b4fd7e0d24fc50ef64ef1d2ea4ee25a684eaa13d34e8437c64db7816a4cb638f64bcd93aa4b1d8fee4a819d574a77c03f4a5dddd34962669d49592d4e487ba0cb473051794730324846cbb1dc459f7b6245972e4c45881f9e453bdfa044bcb20b446ca8414406d36a4375749242448c64419e3b6b418b1a75414804d04129dbd7412064d34097f3e7407ad2333ef3a4de3ec7a5aa3e51f3523dc481ee3d6dee8a3d3b11083d0cca893cff10213cc3300e3c7cb3ee3c5a03943c3790273c07932d3b8fb4ae3b7592d33b7419263b42634e3b3748fe3afe52303a4b0a6739ef598b39a8e24b
  | 7, 3 => 0x66467a63663b838f65a0be52659fbbe9653f5948647dbc0564138c6a63bb97dd63777412632e031062fbb36862ecfa2a62c6480b62c57de8628f42a76287f45a6235f7ab620cf5f0614d8407614ba05e6148c222605d774d5fc134215f81ac735f0c2edd5eb15bd05dfe14075de85f745d17dacd5cafb6895be6e2555bcfeda75b944e0a5b7df2155b719aa55b3775f55aa0b1305a8e725d5a45f7895a3054da59d819a25948480c5943020458f5e1b058e28932583be0e957fd923b57d162cf5666cad455cced1d5588ceb1556ce2415549ffc45472ff4153dd725753bdf21d539acc0d53725a68533f9a9f52b3627752aa725952a23f3251e9d4fe5176a222
  | 7, 4 => 0x7d9a8d127d33b5df7caa20837c5e3cbb7bfa46d37baad96b7b7bc0b97afdd6087ae4a4077aa32a4c7967f08e794b8b527929b8e9788a667c786b1840779ea36776ae1e17765548d2763d05bb7631f954761137b4751ee1977451403e73bf584e7382905c731587a77304540b72e0ac5272d176897225d74b721b0945715ed5e2713036ec7099ceb2706a28d46fd08d8f6fbb84b66f59a2026e8678806df095d96da002dc6cfde3586cd7a97c6cc0bcea6c77def66c7613506c75b8a76c6e9d9c6c5cf9416c367c336bb7d9ef6b6a8dd46b16476a6ab0d4ae69da875b699571c568cbee9b67c202b967bab61e67ba8cf767aa7e8b66fae93366f7d17c668cf683
  | 7, 5 => 0x9a9f7b7a9a3d2acf99ca7907986f963697a5e6b596848029959baac095552ea0953079c494d710fc94ac03789408c73493a40df69274f75a91c27eee9189ed91917a8e49914146d5910b9fe390c9060990b8d5e99078ed188ff8c5c68ebe0f748e8bd9858e853fec8e582f7d8e1f30568e01b7738d7fbf248d36f7c78c062ebe8bd6bc658b6b7cfd8b6345508b457ec18b1f34328987a60b89810c4c8977090c894b72e888d5f55288a6c13786f96cfb866aabea85f13fbb85757f11847b967e8457beb883a055fe83710225832aeabf82fe925782a7888681c11138814c560f80c7b7f780a566a48029d2d77eb0962b7e3c6e7a7df7bdbe7dc6f0e47db1419e
  | 7, 6 => 0xb58465f7b47d44dcb474ddb6b44a0bb0b34f2922b2f56c25b27087acb1b5501bae218885ade548a6add226e4adcba1daadaa8fd5ad65ed55ad211a3facd24b09acb5e131ac7ce752ac714efbab927ca7ab643628aa2f3cf5a916c3b2a8e47793a863200fa8088a08a8036748a7ea8f00a7c0dacea71b8175a6fa8b67a6f7c949a63c8972a5b10dd8a5a4b668a56d0f4da4e90765a418ba4da3ef6674a3e92315a3933c6aa34183a0a2eabd56a2a39e80a28e3183a22aad33a1624a8da0bf115ea0b63a23a040bc8d9ff5a5989f80fd8e9ebd35459e38162b9e1db3529e1592759d952cbd9d511b9f9c51f1ce9c27200d9bbebfce9af6320b9af13b599acf3ecd
  | 7, 7 => 0xd5a261cad398b8aad304cdb7d1e9be63d1700e36d11059c6d0245b7ecf61a3ebcf2a72ebce189fc0cdd223a0cda41de8cccb0285cc8fa5d9cc7709d7cc42d07ecc342d97cbde24f9cbddb754ca7d32f1c8f5e218c886fbbac82ad981c7dabe12c7cb7863c730f0eec600064cc58935a8c4a94bc9c4335effc406f144c3dc1636c3d50beec357c13dc328f539c328ce6dc1e573dbc19c1e81c11280d8c104253fbff01cf3bdc46414bda258a2bd77f74cbcf88b7ebc4e2508bbd9c03abb83835bbb48ab1fbae570a2ba478b82b9e7005eb9521accb90aa342b8c42722b8614c40b85a2725b80cf6ebb7e4a98fb7bd0607b66e18b2b5cae217b5c523d7b594d144
  | 7, 8 => 0xf23743fbf233fbf9f1ef91bdf1a922a5f0d71c25f0619e8ff02ad03dedfd2574ed51842eed3dd7f7eccbf35deca01d7ce9b9e368e9a5ec47e9306eb1e90e7425e872f7aae7af6194e7a7a2bbe666f252e5f1db91e5b86cffe3630c99e347c2abe30c4f85e2ee2106e269e89ce2211ff3e1d6bd60e17f3be9e0d06799e086cfcbe04a872de0040b0ddff1c2f5df905aa3df793e45defce9f2de546924de13d225ddd5fee4ddbb5f42dd147859dce80c11dc5f0624dbc91fa7db800338db53a211db1f9cc1db14a7f9da76c2d9d9ec177fd90f5d3bd8bc3bfed8895e7cd813e0e6d80a8910d7ca5fdad7767ee9d70367f5d6db3336d6c7b8f2d6168a69d61221bd
  | 7, 9 => 0xff8b29a0ff6c283fff636637feeefbbafe053963fd9acb12fd6f3b8efd28d5c0fcfce5f2fceb4090fc77b7d3fbe9fb57fbaf3a8ffb39d4abfb0f8195fa9a03fffa0dd59ef9c9c480f941849bf8e25a5ef89b3ed9f795aff7f63140f0f5fdf40cf582319ef57e9960f578a7cdf53e36f2f5269f2ff474e2d0f45d23d1f456b53af36265a2f315a581f3050e3ef2eedfbaf2cd2f47f2905f2af23c4207
  | 8, 0 => 0xfe062aa8f36265a2f2c48082f0d71c25f0619e8fd61221bdce189fc0cdd223a0cccb0285c3e03a50bdf27411bcf88b7eaed23dd2ab927ca7a916c3b2a3933c6a9b78a86890b8d5e98b6345508b1f343282fe92577f48a6dc73bf584e7225d74b68cbee9b66f7d17c62c57de85d899d495c5491135588ceb151458ca550560ced4962669d459f7b62328aca9e3012a4f72b929a811a9e14f319fc30e913fcf838
  | 9, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccc00000000cccccccc000000033300000333000003330000033300000c888c888c888c888c000c000c000c0033330000333300003333000033330000cc00cc0000000000cc00cc00000000033303030333030303300000033000000888888880000000088888888000000033333333333333330000000000000000
  | 0, 1 => 0x8888888888888888888888888888888b3223222000000003322322200000000cc00c000cc00c000cc00c000cc00c0030300000303000003030000030300000cccccc00cccc0000cc00cc00000000030303030303030303030303030303030cc000000cc000000cc000000cc0000032323222303030003232322230303000
  | 0, 2 => 0x8888888888888888000000000000000000000003333333300000000333333330000cccc0000cccccccccccccccccccf3333333000000003333000000000000c0c0c0c00c0c0c0cc0c0c0c00c0c0c0f3003300330033003300330033003300c0c0c0c0c0c0c0c000000000000000022222222333333330000000000000000
  | 0, 3 => 0xcccccccccccc0000cccccccccccf3330000000000003333000000000000cccccccccccc0000000000000000000322232223222322232223222322232220c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0f3330000333300000000000000000000c000c000c000c000c000c000c000c0030303000303030003030300030303000
  | 0, 4 => 0x888888880000000000000000000000033330000333300003333000000000000cccccccc00000000cc00cc00000000030303030303030303000300030003000cc00cc00cc00cc0000000000000000033003300330033003300330000000000cccccccc0000000000000000000000033222222330000003322222233000000
  | 0, 5 => 0xc0c0c000c0c0c000c000c000c000c0033303330333033303330333033303330c00cc00cc00cc00cc00cc00cc00cc00e2222222222200002222222222220000c0c0c000c0c00000c0c0c000c0c00000033003300330033330033003300330000cc00cc00cc00cc00cc00cc00cc00cf3222222332222223322222233222222
  | 0, 6 => 0xcc0000cccc0000cccc0000cccc0000cf030303030303030303030300000000000000000cccccccc0000cccccccccccf3330000333300003300000000000000c0c0c0c0c0c0c0c0c0c00000c0c0000333333330000000033000000000000000000cccc0000cccc0000cccccccccccf3333333330033000000000000000000
  | 0, 7 => 0xcccccccccccccccccccc0000000000000003333333333333333cccccccc0000000000000000cccccccc0330033330033000033003333003300c0c0c0c0c0c00000c0c0c0c0c0c000033303000333030003330300033303000444444444444444444444444444444470303030303030300303030303030303
  | 0, 8 => 0xcccccc00cccccc00cccccc00cccccc0333300003333000033330000333300cc88c888cc88c888cc88c888cc88c88b3003300330000003300330033000000cc00cc00cc00cc00cc000000cc0000022222222222222222222000022220000cccc0000cccc00000000cccc0000cccf3330000333300003300000033000000
  | 0, 9 => 0xccc0c0c0ccc0c0c000000000000000022222222222222222200220022002200ccc88888ccc88888ccc88888ccc8888800033333333000000003333333300000c0c0ccc0c0c0ccc0c0c0ccc0c0c0cce2222222222200000000000000000000cc00cc00cc00cc0000cc00cc00cc00cc0003333000033333333000033330000
  | 0, 10 => 0xcc88cc8800000000cc88cc88000000033002200330022003300220033002200cccccc00cccccc000000000000000003322222233222222000000000000000000000000cccccccccccccccc000000030303000303030003030000030300000888888888888888888888888000000030303000303030000000000000000000
  | 0, 11 => 0x88888888000000008888000000000003300330033000000330033000000000000000000cccccccccccccccccccccccc0033333000333330003333300033333c8c8c888c8c8c888c8c8c888c8c8c88b3303030333030303330303033303030cccc00000000cccccccc00000000cccc0330333003303330033033300330333
  | 0, 12 => 0xc000c000c000c000c000c000c000e2222222323232322222222232323232cc00cc00cc00cc00cc00cccccc00cccf0300303303003033030030330300303cc00cc0000cc00cccc00cc0000cc00cf3222222000000003322222200000000c800c800c800c800c800c800c800c8030303030303000000000000000000000
  | 0, 13 => 0xcccccccccccc0000303030303030303000000000000000088888888cccccccc88888888cccccccf33233323332333200000000000000008888888800008888888888880000888a22222222222222233333333333333330000cccc0000cccc0000cccc0000cccf3333333000000003333330000000000
  | 0, 14 => 0xc0c0c0c000000000c0c0c0c000000000000000003030303000000000303030344444444444444444400440044004403030303030303030333333333333333300000000cc88cc8800000000cc88cc8b333000033333333333300003333333300000000cccc000000000000cccc00001110111011101110111011101110111
  | 0, 15 => 0xccccccccccccccccc0c0c0c0c0c0c0c333333333300330033333333330033008888888880808080888888888080808111111110000000011111111000000008888888888888888c8c8c8c8c8c8c8cb3333333333333333300330033003300c8c88888c8c88888c8c88888c8c888880330033003300330033000000330000
  | 1, 0 => 0xcccccccccccc0000cccccccccccc00011111111110011001111111111001100cccc0000cccc0000cccc0000888800033333333333333333333333300000000888888888888888888888888cccccccc033003300330033003300333333333388888888cccc888888888888cccc888b3330000333300003333000033000000
  | 1, 1 => 0xc0c0c0c0c0c0c0ccccccccccccccccc00000003333333300000000330033008888888888888888000000008888888b03033333030333330303333303033330000c0c00000c0c00000c0c00000c0c33303030303030303330303030303030888888888888888880808080808080833333333303030303333333330303030
  | 1, 2 => 0x8888888800000000888888888888888a222222233333333222222222222222200cc00cccccccccc00cc00cccccccccf33322223333222200000000000000008888888888008800888888888800880333330303333303033333030333330300000000000cc00cc0000000000cc00cf3003000330030003300000033000000
  | 1, 3 => 0xc8c88888c8c88888c0c00000c0c000000003333000033330033333300333333cccc8888cccc8888cccc8888cccc888b3220000332200003322000033220000cccccccccccccccccc00cc00000000011111111111111111111111100000000888888888888cccc888888888888cccd1111111000000000000000000000000
  | 1, 4 => 0xcc00cc00cc00cc00cc00cc000000030303030303030303333303033333030cccc00cccccc00cccccc00cccccc00cc0330000003300000033000000330000cccccc8800000000cccccc880000000333333000000000033333300000000000000cccc0000cccc0000cc000000cc033330000333300003330000033300000
  | 1, 5 => 0x444444444444444440404040404040433003300330033003300220033002200ccc00000ccc00000cc000000cc0000033003200330032003300320033003200000000cc000000cc000000cc000000cf300330033003300330033003300000088888888888888888c8c8c8c8c8c8c8f3333333330000003333333333000000
  | 1, 6 => 0xcccccccccccccccccc000000cc00000333333003333330033333300333333000000000000000000c0c0c0c0c0c0c0c222222223333333300000000333333330000ccc00000ccc00000ccc00000ccc111111111111111100000000000000000c0c0c0c0c0c0c0c0c0c0c0c000000033333333333333333333000033330000
  | 1, 7 => 0x88888888cc88cc8888888888cc88cc8a2222222222222223333222233332222cccccccc00000000cccccccc0000cccf3333333333333000000000000000000c0c0c0c0ccc0ccc0c0c0c0c0ccc0ccc30303030303030303033303330333033cccccccccccccccccccc0000000000033003300330033003300300033003000
  | 1, 8 => 0xc8c8c8c800000000c8c8c8c8000000030303030303030303330333033303330cccccccc00440044cccccccc004400473333333330000003333333300000000004444440044444400444444004444473333030333330300000000000000000cccccc88cccccc8800000000000000003030303030303030300030003000300
  | 1, 9 => 0xc0c0c0c000c000c0c0c0c0c000c000c33222222332222222222222222222222444444444444444444440000444400033003300330033003300330022002200c8c80000c8c80000c8c80000c8c800033330003333300033333000333330003cccccccc00000000cccc8888000000033303300333033003330330033303300
  | 1, 10 => 0xc0c0c0c0c0c0c0c0c0c00000c0c00033333333330033003300330033003300cccccccc00000000ccccc0c00000000333300003333000033333333333333330000000000000000cccc0000cccc00022222222222222223322332233223322cc00cc00ccc0ccc0cc00cc00ccc0ccc30303030303033333030303030303333
  | 1, 11 => 0xc0c0c0c0c0c0c0f3003300330033333300330033003333cccccccc00000000ccc0ccc0000000032223222322232220000000000000000cccc0000cccc0000cccc0000c0c000000000000333333330033003333333333cc00cc00cc00cc00cc000000000000033003300330033003300330030003000
  | 1, 12 => 0xcccccccccccc0000cccccccc000000033333333000000003333333300330033000000000000000000cc00cc00cc00cf3003000330000003300300033000000c0c0c0c0c0c0c0c0c4c4c4c4c4c4c4c62222222000000002200220000000000cc888888cc888888cc000000cc0000033330000333300003333003333330033
  | 1, 13 => 0xc0c0c0c0c0c0c0c0c0c0c0c0cccccccf3333000333330003333300033333000cccccccc0000cccccccccccc0000cccc0003333000000000000333300000000c0c0c0c0c0c0c0c000000000c0c0c0c00330030003300300033003000330030ccc0c8c0ccc0c8c0ccc0c8c0ccc0c8c22222222232323232222222223232323
  | 1, 14 => 0xcc00cc00cc00cc00cccccc00cccccf3333030000000003333303000000000c0c0c0c0c0c0c0c00000c0c00000c0c33003300330030003300330033003000cccccccccccccccc00000000cccccccc0000000333333330000000000000000cc00cc00cc000000cc000000cc0000033333333333300003333000033330000
  | 1, 15 => 0xc8c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8033003300333333003300330033333388888888888888888888cccc8888cccc0000000330033000000000033003300c888c88800000000c888c888000000011111111101010101111111110101010cccccc00cccccc00cc00cc00cc00cc033333333003300333333333300330033
  | 2, 0 => 0xcccc0000ccc00000cccc0000ccc000022222222000000003333333300000000888888888080808088888888000000033333300333333003333000033330000888888888888888800008888000088880000000000033330000000000003333ccccc8c8ccccc8c800000000000000033223322332233223322332233223322
  | 2, 1 => 0x888888888888888888cc88cc88cc88cf33333333300330033333333000000008888888888888888008800880088008b333333333333333330000000000000000000000000000000000cccc0000ccce222222200220022222222220022002288888888ccccccccccccccccccccccce2222222000000003333333333333333
  | 2, 2 => 0xcc00cc00cc00cc0000000000000000000030300000303000003030000030300440044cccccccc00440044cccccccc3030303030303030202020202020202c8c88888c8c8888800000000000000030303033303030333030303330303033cc88cc88cc88cc8800000000000000030303030303030302020202020202020
  | 2, 3 => 0xcccccc00cccc0000cccccc00cccc00033003300330022003300330033002200cc00cc00cc00cc00cc00cc00cccccccf3333333333033300000000000000000ccc0c0c0ccc0c0c0c0c0c0c0c0c0c0c330033333300333333003333330033330000cc000000cc000000cc000000cc033333333333333330033003300330033
  | 2, 4 => 0xc8c8888800000000c8c888880000000333333330000000033333333333333330000000000000000cccccccc000000033333333333333330000000000003333cc00cc00cc00cc00cccccccccccccccc0000000000000003300330033003300040444440404444404044444040444470303030303030303333333330303030
  | 2, 5 => 0xcccccccccccc88880000000000000003033303330333033303330333033303300c000c000c000c000c000c000c000c11111111111100001111111111110000c0c0c0c0ccccccccc0c0c0c0cccccccc0000000303030300000000030303030cccccccccccccccc0000cccc0000cccc0003333000033330000000000000000
  | 2, 6 => 0xcc88888888888888cc8888888888888830303000303030003030300030303008888888888888888cccccccc8888888b3333333000000003322332200000000ccc0ccc000000000ccc0ccc000000003332000033320000333200003332000000cc00cc00cc00cccccccccccccccccc0003333000033330000333300000000
  | 2, 7 => 0xccc0ccc0ccc0ccc000000000000000000030303000303030003030300030303c0c0c0c0c0c0c0c000c000c000c000c33333232000000003333323200000000cccc0000cccc0000cccc0000cccccccf232222230300000323222223030000000000000cccccccc00000000cccc00032223222300030003222322230003000
  | 2, 8 => 0xc0c0c0c0c0c0c0c0c0c0ccccc0c0cccc0000000000000000000000033333333cc00cc00cccccccccc00cc00ccccccce22222222233223322222222223322330c0c0c0c0c0c00000c0c0c0c0c0c00033333333333330300000000000000000cccc0000cccc0000cc880000cc8800000330033000000000033003300000000
  | 2, 9 => 0x88cc88cc88cc88cc88cc88cc88cc88cc3030303000000000303030300000000ccc0ccc0ccc0ccc0cc00cc00cc00cc000000000000000001111111111111111cccccccc88888888cccccccc8888888b300330333003303330033033300330300cc00cc00cc000000cc00cc00cc00033323332000000003332333200000000
  | 2, 10 => 0xccccccccc0c0c0c0c0c0c0c0c0c0c0c03030000030300000303000003030000cccccccccccccccccc88cc88cc88cc8b3333333222222222222222222222222ccccccccc000c000ccccccccc000c0033333333333333333333303033333030ccccc0c0ccccc0c0cccc0000cccc00033333333333333332222222222222222
  | 2, 11 => 0xcccccccccccccccccccccccc8888888b3333333000000003030303000000000040404040404040404040404040404073333333303030300000000000000000cccccccccccccccccccccc00cccccc033333333333333333333333330303030cc00cc00cc00cc00c000c000c000c0033330000333300003030000030300000
  | 2, 12 => 0xccccccccccccccccc8c8c8c8c8c8c8cb33333333333222233333333333322220c000c000c000c000c000c000c000c033000000330000000000000000000000cccccccccccccccccccc8888cccc888b3333333333333333030000030300000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c33330000222200003333000022220000
  | 2, 13 => 0xcccc00000000000000000000000000033333333333333333330333033303330000044440000444400004444000044473330000333300002222000022220000cccccccc8888888800000000000000033333330333333303333333033333330cccc8888cccc8888888888888888888b3333333332233223333333333223322
  | 2, 14 => 0xc8c8c8c8c8c8c8c8888888888888888b3303330330033003330333033003300ccccc0c0c0c0c0c0ccccc0c0c0c0c0c00000000111111110000000011111111ccccc8c8ccccc8c8ccccc8c8ccccc8cb3333333303030303333333300000000cc00cc00c000c000cc00cc00c000c0033333333333033303333333333303330
  | 2, 15 => 0xcccc888800000000cccc8888000000033333030333300003333303033330000cc88cc88cc88cc88888888888888888b3333322333333223333332233333322cccccccccccccc00cccccccccccccc033003300220022003300330022002200c8c8c8c888888888c8c8c8c8888888880110011001100110011001100110011
  | 3, 0 => 0xcccc888888888888cccc88888888888b3333333323232323333333332323232cccccccccccccccccccccccccc00cc033333030333330303030303030303030ccccccccc0c00000ccccccccc0c000033323332333233323332333233323332cc00cc000000000000000000000000033333300330033003333330033003300
  | 3, 1 => 0xcccccccc0000000088888888000000033333333333330303333333333333030c8c8c8c8c8c8c8c800000000000000033333333333333333333333333330000cc88cc8888888888cc88cc888888888b3303330303030303330333030303030ccccccccccccccccc000c000c000c0033003300330033002200220022002200
  | 3, 2 => 0x33330000330000003333000033000000cc00000000000000cc000000000000033333333333333333030303000000000cccc0000c0c00000cccc0000c0c000022223333222233332222333322223333
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7034180040582414010028000e09040010000703014008040180802005
  | 5, 0, 0 => 0x1c4c120885d40004128901e23500010440f10845400041000c1400500048140f0f87540004090582210500078240a0787540007030483800500050240f0d8694000703064001750001c12180005d4000d0603c2c0050005428120503d400040904c1e0050001c08120884140007030341e005
  | 5, 0, 1 => 0x48140f1a869400121a0281e2150005024330786940012190281e1a500048140f18885400040183c60115000101c0d0500140007048bc1e0050001c082e0280140007020b41e00500078240a1607540007048ac1e0050001c082a0503d400140503c521a50001c50090c001400260902842275
  | 5, 0, 2 => 0x94800a0788d4000703064020050001c1218008014003f0f048140f500050240a078694003e03818320f5000f80e090c03d40004090281e3d500010140f1e0014001e090ec1e1d50001c7409078014002609028722150001c0812078e1400071b8281e00500050240a0086940004110d81e215
  | 5, 0, 3 => 0x1c08120400140e0b048281e00600098240f0d885400070503c8c005000101c120500140007228341800500078880a078754001e09028721d500018320f0b0014000721828841a500024300f0b0014080304804001160001c240a079054002609028421750001c1a0c1c801400260903c42115
  | 5, 0, 4 => 0x1c120f0014140007020489e1750001c800a2708d4001e090283a1750001c9a060c801400120503c9800500098140f14885400070483c9600500078240f0e8454001e090283a4a50001c080a079254000724048140f50001c1a0c0005d40026090d81e2150001c300f23801400072002846175
  | 5, 0, 5 => 0x50240a1c869400070603cb000500098240a00885400042b958140050001c120a2a85d40007020882217500098440a078854001e0903c361d502048160a008018000702048a81150001c860a0d05d4001409028841a50014c08120503d40e0409008020060001c1252078014002609028a2215
  | 5, 0, 6 => 0xf80e0d0603d40007031841e005018241401000698001e0903c3a60500050240a2f8694000703064720050001c12181c801400042f0280200500098240a078854001e0503c521d5001744c120503d400070c83cb80050001c125b0c001400042d00c0200500050860a0786940059090281e005
  | 5, 0, 7 => 0x1c24640780140006018280200500010c60a078014001e09028021d50381006020780180014090283417502188060905001800070683002005000104a0f11845400140903c34115
  | 6, 0, 0 => 0x10240a3685800c0003810240a079b18000709028d669003000d43e03848146960001014391485800c00038101a0a0005d8000702004520008b0000e120503cb8006001a008120503c00c0003810244e0004580007020a0240008b0000e26090281e0060001c08190799c00c001f01c080f148458000409028cc160030000e04328281e006
  | 6, 0, 1 => 0x102477079d800c0003810240a3a801800070216824000bb000d4070204814006001d00e04090e400c001f010ae120503d80004090281e7300301c08120480400117000102812050002ec0039048140f388018003e03810240a2130000e0409060001760001c0812051c000c003781c08120503d80007020481e003730000e400503c00236
  | 6, 0, 2 => 0x1c08123f80422c003f010060f0004580004090ec1e160030000e04090cc720060001c080a3e8a400c0003848146d348018000409028f81600300008120180436006000f80e04091ec14c0003810f40a0088d80007021e414290030000e040503cf00060001c1439149a400c0000078240a078754003e0381014290bb0004c120503c2c006
  | 6, 0, 3 => 0x1d0a120503c00c0035010240a0b001800040909414010030000e14090281e1a60021008220503c42c0003810240a00875800070304814390030000e0409029060060001c080a07a0800c00038b80c1907801800070204814810030000e04090280a0060001d00120503c00c001f01024250503d800070210c660f003000081207858006e6
  | 6, 0, 4 => 0x1c240f34800dcc0002048140f4700180004090282c8d003000240a369a42c0060001c248c07a2c00c00038111412078018008402048140110b0000e121d83cd20060001c08123fa2422c0044048ee0f34801800040906c2c000bb0010e1e0903c360060001c08121b0002ec0003848147c34801800070204848000bb0000e04090290c006
  | 6, 0, 5 => 0x1a80e12051a400c0003810243b160018003e03810860a07b0000e041706402006000f80e92090301ec000204814810b001800741f01c08120bb00008030503d220060001c080d0786c00c003f010060a0005d800070208814390030000e04480281e0060001c085a0683c00c001f01c082e0c83d8008f038101e290030000e04078a400116
  | 6, 0, 6 => 0xf80e040786c52c0003810245100045800070216850120030000e043d0281e236000f80e04220281ec0003810240a4b001800040902802950030000e0421828020060001028120786c00c0003810240f0013d800074904818010030000e040903d281160001c241b348002ec000f048140f0007580e12048281e210d380008120524c2c006
  | 6, 0, 7 => 0x1c240a07a7800c0003a75381205001800040926c140f10b0000e120524cd20060001c08120526800c002ea1008120503d8003e0204814390b30000e7a200281e2360001c08440500400c0003810244e0d80180007020a0241b0030007c0702048021160001c08120526400c0003810240a002618003e03810240a4bb000080f1485800116
  | 6, 0, 8 => 0xf80e12050e4d2c0042010240a078858001212900140f0030000812052582c0060001d4a0a07a9000c0051810240a07801800a20204814010030000e120503d420060001c1e293480022c000204814420b0018000409094140f0030000e04090281e1d60001d40120503c00c0003810240a4f8018000702004362900300008030500452006
  | 6, 0, 9 => 0x1f808030786c00c0003818240f0004580007048281eab0030000e04550281e0060001c0812052a400c0054010060a0780180004091fc1e1608b0007c0702048147d60001c080a07a9c00c000202852160005d8003e03a98081207b0000e04090909c0060021c3c0a078a400c000390c140f000698003e038102479053000087a0503c2c236
  | 6, 0, 10 => 0x1c0818078a400c000382852690005d80007020481eb10030000e040503cb00060001c08430503c00c002b848140f34801800070910014390030000e7a0503cd2236001d00e04090002ec0003ac0240a21069800070204814af0030000e04570281e0060001c24ad0503c00c0002048140f0b07580007022b0140f0030000e1205108d2006
  | 6, 0, 11 => 0x1c240a079a43ac003a01c08125a83d80007048281e002ab0000e0409029680060001c085a078a400c0003a480c12078018000702110140f0030011e3e03810240f60001c240a07acc00c001f01c081207845800070207014290030000e041103c001160001c0812198002ec0003810240008ac9800040a0281e290030000e123f83cd2116
  | 6, 0, 12 => 0x1c0812050b03ac0003811700a0780180004218281e1600300124120603c2c00600210240a079a442c00038481a0c0780180007092dc140f0d30000e0409028005460001c0c12050002ec004781c08120080180007020289c290030000e041402852006000105c190785800c0009094140f34801800070203c36290030000eb60482872006
  | 6, 0, 13 => 0x101e1b1485800c005e810240a078018000702048a21b0030000e041b03c520060001c0824078a400c0003810240a07af18007e020281e950030000812052d02c0060001c0822050002ec0002110140f0b00180007170641e690030000e04092ec1e006000f808120785822c000381024ba078018000702049120008b00008b9090281e216
  | 6, 0, 14 => 0x1c08450902800c003a0f80e04078a5800070204814c20bb0000e04090281ec160001c081207b0000c0002048640a07801800070204814bf00301c08030483c001170001d60430503c34c001f01d7c040902980007218281e690030000eb009028721a60001024010b00022c001f01c08120086d8000753010240f0030007c040900c14016
  | 6, 0, 15 => 0x22008126383c00c000381024362880180012050e4d2160030007c0702318240f60031408120503c00c00038480269000458003e0204814160bb0007c870f048140f60001024bb0785800c0062010240a07801800070786c52690030000e5a090301e0060001028121983c00c0003910140f34801800070204814c30030007c070903cd2116
  | 6, 1, 0 => 0xf80e12051a42ec0003b28240a0780180e040182414000bb8000e060903c360060001d72120503c34c0064810240a0780180007091001e0008b0000812052fc2c006000f80e04068281ec00039680c12078018000764024140f0030000e0422028580060021c3c120500400c0002048147d0b00180004091e4141600300008120503c6a006
  | 6, 1, 1 => 0x1028120500400c0003810241800801800070204846110bb0000e040906c00b260001c240a078c400c0003ad8120f000458003e03810b41207b0000e04660281e0060001c240a3e9a400c001f01c08120e029800074e849960a0030000e123c828d2006000f80814090281ec0000050240a078694003e03810241807b0000e040682802006
  | 6, 1, 2 => 0x11a20a0785800c0003848800a0005d8003e03810140114b0000e04093401e0060001c08120d0442ec00038119e0f14801800070204814ce0030000e042d048020060001c080a288a400c001f01c0812051398003e0381050120530011e040903c2c00600010240f0b00022c001f01c08120786d80007020881e1b0030000e04090299a006
  | 6, 1, 3 => 0x1d6c09050002ec001f01c08121203d8000702364140f0030000826090281e2160023c0e12079a400c00038481e69000458000702360140f003000e8070203c520060001c081207b5c00c003a01c081207845800046b00c140f0030000ebe02048140060001c24340503c00c006a810240a07801800d403b4c240a07b0007c0702348240a6
  | 6, 1, 4 => 0x1024010d85800c000a048140f0006980007020486c010030000e040902800dc60001c08121200400c0003b6c240a0780180007020cc1e290030010e120503c3e0060001c08c60903c00c0043878240a0780180004090281eda0030007c040903c361660001c08124486c00c001f01c08121b03d80007580481e1a08b0000e04110d81e006
  | 6, 1, 5 => 0xe090c03c00a0003811bc0a0780180012079a42c0008b0007c070903c36696001f808030500400c07020a0060905001c0007030281e290030000e04068281e00600011ba120503c00c004201c08120885d80e042d00c120f00380008250503c00236000f8fc04018281ec0003810243b078758000702048580008b0010826090281e216
  | 6, 1, 6 => 0x1024250538800c004401024771c8018003e03810140f14b0000e0409384140060001c085a0903c00c00038101429002c980007090043669003001080409028422760001d6012050682ec000900c140134801800040a048140f0030000e260902872006000000e060c83c00a0003b80240a07801800741f01c081200b0000e040903dbe116
  | 6, 1, 7 => 0x1d6c090c03c00c0003811a41205001800e702048140f10b001cc04090281e0060001c24400513800c0003810140f7288d80007091001e1b0030000e04720281e006000101a0a0785800c000381024e307801800070204872003730007e0702048140f603848120a0080034e00038105012050018009d0215c240a0030000e04090ec72006
  | 6, 1, 8 => 0xf8080a078a42cc00020481e1675801800070202912290030000eb61402414006000f80e0409028a2c0003810440a28801800075b0241e1b003000085a0903c2c0060001c080a07ba800c0002048380a0b00180007023a4240f0030000eb62d0241e0060001c08441d83c00c0003810240a7400180004090601e16003000240a3485800176
  | 6, 1, 9 => 0x1c241c051a400c003a0f80e040903d80014090281e69003000fc04018281e0060001c2418079a400c000202802290b001800ed090281eec003000d43e038102411603810c4120482800e000384880240780180004090289c160030000828090282c0060021c3c12050b000c00020481e1b0b001800070226c140f11b0000e0d0503cd2006
  | 6, 1, 10 => 0x1c08391480022c0002048480f0b0018000702049de0f0030000e042d0641e006001d00e040900400c0003848144e34801800071404814690030000e0409028001060001c240f0d9a400c0003bb8120a078018003e038281e2934b0000e5a0903cd20060001c08b70503c46c0073878240a078018001503ac0240a07b0016014090281e1a6
  | 6, 1, 11 => 0x1c08121606c00c00038481e697a80180007020281e290030000e047a0281e00600010240a07bcde4c0003811e20a07801800070204866010030000e04091b4001160001c080d0603c00c0003828022934801800f00f048140f003000087a128281e2360001024360785800c0003ac0240f0d8698003e03810243307b0011004091dcfa006
  | 6, 1, 12 => 0xf80e040902964c0003810247c00045800070210c14420030000e043d0287223600010240a0b00020c000903c36690b00180007090d81e690030000e121203cd20060001c0c120500400c0003898240f00045800741f010240f0b30000e400503c520060001de0120503c34c0702048160a07801c00f60204814010030007c0703048140f6
  | 6, 1, 13 => 0x102425050e400c003501c081200045800070204814390eb0000e0409029f40060001df2090503c00c0003810440a00801800741f01c240f34b000080a078a42c0060001c4c120503c42c003f00c140f348018000702048fe3908b001f004050045200600010246d0b00022c0002088140f000858003e03810440a07b0000e040503dee006
  | 6, 1, 14 => 0xf80e040902912c0003810243b0005d8001e090281f020030011004091dc001760001c08120503e02c0003810b403078018000702400ac0a0030000857093fc140060001c080a07bf800c003a01c081207801800070204814fd0030010804090287221600010240a00bf000c000381024fb05001800071304814000bb000081e090281e1d6
  | 6, 1, 15 => 0x4207c070204814c0003c1c240a078018003e0204814010b30000e0417064720060001c08124980022c000204814510b0018000702080240a0030000eb00503c521a6000f80f060204814c000381025050004580007020480017373000080305004002360001e08090503c00c00038481469818018000702110140f0eb0000e0a078a4d2006
  | 6, 2, 0 => 0xf80e1205004d2c0003810880a1c8018000a078a4d2160030007c0702048721160001c240a289a400c0003811200f00045800870f048760f00301c08030482802007001d008120785800c00038105c61078018000703048140f0030000e0421828720060200c120a0780042e0003810142c1480180007490481839003000d43e03810241b6
  | 6, 2, 1 => 0x1c24090c03c00c0003848140f8586980006090281e160030000857048281e006001d00e12079a400c001f01c24400503d8000702048840008b0000e0405428520060001c08123686c00c001f01c08120503d8000702088140f00300008121983c2c006004240e040902800c0003810721b148018000702178140f0030000e048018414006
  | 6, 2, 2 => 0x1d60121983c34c0003810247c0d80180004018281e001830000e040902a1e0060001c08620902800c0087010060a0780180007090cc1e690030000e04050a61a0060001c0829000442ec0003848800a0080180007130481e1b0030000e06093fc1e0060001c0812860281ec0003818241907801800042b8481e0008b0000e043d03c46116
  | 6, 2, 3 => 0x1c120a0c03c00c0003810240a0044d800075b02414010030000f0602048140060001c08128903c00c0003810240f8884580004090941e0008b00008123686c2c0060001c08120787422c001f010240a078598000702048141d25300008220503c2c00600010240a0b00164c0701824140f00069c003e03ad8120a07b0000e0407c4052006
  | 6, 2, 4 => 0x1c080a07c622ec001f01c240a079a580007110281e690030000e04091fc221760001c240c07c5800c0002048140f8a8018000709028d20059301c080905004002370381006090503c00e0003810f40a1185d80007130486c0f003000d4070204836006004200e040902800c00350f80e04050a580084020481e2108b0000e040903e28006
  | 6, 2, 5 => 0x1d60120500434c000381024930d801800070204814550bb0000e04090281f1c60001c08430780022c0002048060a49801800040909414000bb0000e040903c601160001c0812050742ec00038495a0f00045800070204a360f0030003c120503c421a60023c0e04090e400c000204814890b001800041700c14010030000f1a0503e32006
  | 6, 2, 6 => 0xf80e04090e436c003a1a87c070204980007020b832000bb0000e1e090281e1d60001c4c0a078a400c001f048140f34859800070902912690030000e042203c001160001c091e0503c00c0003848800a078018000702474140f0030000e04090081e006002100812050842ec00038105c0d078018003e03810240a1630000e04051b452006
  | 6, 2, 7 => 0x10240a0785800c00038101e29001b980004051b452160030000e0421828001760001d2412060002ec0003ad8120a0780180007020ec1e2900300008140902884006002200877078a400c007c010240a008018000702028f829003000240a009a42c0060001e3e090503c00c0043878240a0787580007020b8241c00300008121c85800116
  | 6, 2, 8 => 0x1c08120503e48c000215c240f0d801800071304814510030000e043d03c362360001c24393480022c003501c080a14801800070211014000bb002460702488140f6000f80e04090442ec003f010060a498018000702048152100300024400503c2c006000fa4007020481ec000381024420d801800070300c140f003001ce040902802006
  | 6, 2, 9 => 0x1c08120786c3ac0003ac0240a078698000013048140f10a8016c090503c2c0060001c240a079a400c00038125c0f96801800870f04814390030000e040902a58006000f80e040903e20c0003810247d00045800070206c52000bb00008129583e540060001c240a07ca650c000381025270500180007021e8144e11b0024d2502048140f6
  | 6, 2, 10 => 0x1c08120c0e400c00024d0240a078018000749034180f00300108040903c362160021c3c440503c00c0003810f4240788d800049984814010030000f32090281e0060001c080a498a400c009881c087a0503d800070203414390030000812128289c0060001c240a07cc000c0003810240a07cbd80004090941e1b0030000e4d0304814006
  | 6, 2, 11 => 0x21008121b03c42c0003810860f0d801800040a048140f0d30000e049b84814006000f80e0409028dac040900c140100069c000409094480f003000e86a0381024006002c0240a0785834c001f01c080a1c8a5800070216824390030000814218281e00600048140f3485800c0003810240f9b0018003e9a81c081205300008140902872006
  | 6, 2, 12 => 0xf80e0409028f8c0002048060100045800042b8281e290030000f3b090281e0060023c0e04090002ec0003810253a05001800040182414010030000e042203c3600600010240a07ce400c0013048140f000858003e03898240a07b0024007020481e0060001c4c220503c00c0003810253805001800070202884290030000812050b02c006
  | 6, 2, 13 => 0x1f80803050e400c0003810140f148758013c02048140f0030000e04090ec020060022008123b80400c001f01c0812079b9800070902858690030007c0409028da1660001d6c0a0791c00c0002048721b0b00180007021fc1e2908b0007c0702048760f6000f91004091dc1ec000381024361c801800070204848390030000e260902802006
  | 6, 2, 14 => 0x1e82120503c00c0003848721b34801800040905800110bb0007c070204836176003e0080a07d0000c0043878240f000458000703048ee0f00300108040503c522160001c0812054fc2ec0003810240f9f00180007021141a0a003000d43e03810240a6001d07c070204872c00038102401001b9800070203c533d00300008250503c52006
  | 6, 2, 15 => 0x1d240c078a400c00038102547078018000702018320f0030000e04048601e00600010240a07d1842c0002514140f7e0018003e03810240a49b0000e040683c001160001c084d0902800c0003810240aa2001800040a048145f0030026a07020481400600010240f8805800c0003810247d0d80180007020481f430030000e04090281f426
  | 6, 3, 0 => 0x702528140f0030000e1207c40d20060001c080a07d2400c0043878240a0005d8008402048145110b00008140903c001160001c08090e02800c0002520240a078018006a1f010240a0b30000e04090cc84006000000e0d0603c00a0003848d2000885d8000702048146d0030000e040903c3a606
  | 7, 0, 0 => 0x1d3a120503cd20070001c08120506402007000000e04090ec1e006000011004091dc1e006000000e0409028f80060001c094d0903c00117001a87c0702048140070001c3c120503cd20070001d60120503cd2007000f80e04093fc140f70001c08120503e98007000f80e0409028320f70001c08120500042177000000e26090281e0060001c08120786c006e70052c0e040903c36007
  | 7, 0, 1 => 0x1d6c12048281e0070001ea204090281e0070001c080a078a400237003500e04090281e0070001c0812a803c00117000000e040906c00176002200e04090280017700000d40702048140060001c0812050e4001170001c080aa783c520070001c08120503e9c0070001200120503c2c007000000e040903c006e6000000812051b42c0060001cf4120503cd2007002100e040903c36007
  | 7, 0, 2 => 0x52c0e040503c52007000f80e040900c140f70001c08123f828720070001c082e0903c360070001c081205030020070054c0e04090281e0070001ea404090281e007001f80e04090281e007000f80e0409028180f70001c08120786cd20070001d240409028720070001e4a04090281e0070001c080a078a4001a70021c0e040903c001170001e00120503cd2007002100e04090d81e007
  | 7, 0, 3 => 0xe043d0281e2360001c08120503eac007002200e040903c360070001c0955090281e007001f808120503c2c0070001c08120483c00117002100e040503c520070021c0e0409028001770001c08120182802007000007c0702048143960001c0812055501e007000000e04078a4001160001c08120786c002170001c081207858001170001024030503c002170001c08120503e80007
  | 7, 0, 4 => 0xe04090281e1d60001c0812055641e0070001c0812055601e007002100e0409028a2007001f80e120503cd2007000000e04091fc1e1160001c080a3b83c520070001c0812ab8281e0070001024ff0503c2c00700010240a0c83c2c0070001c08120503e8c007000000e04050a4001760001c081205058001770021c0e1e090281e0070001c08123c8281e007000000857090281e006
  | 7, 0, 5 => 0x1c082e0503c52007000f80e04090281e2370001c0814090281e0070001c24ff0503cd20070001c08120503e2c0070001c08120503c015c70001eb604090281e0070001c0812050e436007005680e04090281e0070001c240a0c83cd2007000010804090281e216000f80e040902872007003b40e04090281e0070001c080a078a4d2007000000812128281e0060001c08120482800177
  | 7, 0, 6 => 0x21c0e040903c360070001c0812b08281e0070001c0960090281e0070001c08120503d56007000000e04170641e0060057c0e04090281e0070001c0812055781e007000f80e04090281e1a70001d24040903c001170001c0806090281e0070001c081205004002370001c080a078a4002170001c08120503eba0070001c0812018281e0070001c080a07c60520070001c0812a803c36007
  | 7, 0, 7 => 0xe04220281e006000007c07020481e1160001c08127f8301e007000fa960702048140f70001c08123f83c001170001c08120503cce00700010240a0603c2c0070381024090503c002180001c080a078a4011770001c240a079a516007000000e04218281e006000000e92090301e0060001c081205004001a70001c081205000221770001c087a0503c002370001c0812055881e007
  | 7, 0, 8 => 0x2100e04110281e007003b40e120503cd2007000000812050e42c0060001d6c0409028720070001ec604090281e007000000e0409004001160001d24040902800177004987c0702048140f70001c0812050e4520070001c08120503c00557000000e040786c520060001c08120503c011170001c08120786c2c0070001024030503c2c0070001c08120503c001d7002200e040503c52007
  | 7, 0, 9 => 0x7c0702048141760001c0812b38281e0070001c24030503cd20070001c08120553c1e0070001c08123f82800177005980e04090281e0070001c082809024140070001c08120786eca0070001c08120483c36007002100e0409028020070001c085a090241e007001f80e04018281e0070001c08120503c016470001c240a0603cd20070021008120503c00217000f9080702048140f7
  | 7, 0, 10 => 0x1d2404068281e0070021c0e040503c52007000f80e04090281e697000f80e040903c001170001c08120503c001a7005a00e04090281e0070001c0812051dc020070001c5c06090281e0070001c08120503dca0070001c080aa803c520070001c08120503c002370001c08120503c00307000000e04091e414006000f80e0409028ee0f7000000e12050e4d2006004380e04090281e007
  | 7, 0, 11 => 0x11e07020481e006000000e040903c001160001c08120503c006e70001c08120503ed8007000f80e04090281e2170001c0945090281e0070001c08120503c016b700010240a07858002370001d3a0480048140070001ed404090281e0070001c08124d8281e007000f80e0417048140f70001c08120e0281e0070001c081205004d20070001d600409028840070001c0812055a41e007
  | 7, 0, 12 => 0x1c08120506c001770001c08120503eda007002100e04090281e007000f80e0409028001770001c08125b8281e0070048c7c0702048140f7004980e04090281e0070001c0812050040021700010240a07858001a70001d24040903c360070001c08c8090281e0070001c0812200281e0070001c080a078a65a0070001c080a078a42c0070001c082e09028020070001c0828090281e007
  | 7, 0, 13 => 0x1c240a079a4001a70000008120785800116000007c07020481e1b60001d6c040903c00117000128a120503c2c0070052c08120503c2c0070001c08120503e520070001c0812078a400117000f9100702048140f70001c096e090281e0070001d6c04048281e0070001c08123f83c3600700010f412128281e0070001c08090503c520070001ce404090281e0070001c240a079a400237
  | 7, 0, 14 => 0x1c808120503c2c0070001c087a09028720070001c092e0503c520070001d6004218281e007001740e04090281e0070001c089c090281e0070021008120503c2c0070001c081e09028720070001d60040902872007000000e04090043600600000081201828020060001dec04090281e007002200e040902802007000120057090281e007000f80e04090296a0f70001c08120503c016f7
  | 7, 0, 15 => 0x1d6c040902800177000010e1e090281e006003e00e040503c52007005c80e04090281e0070001c0812050a4001770001d6004090281e1a70001c0812b88281e0070001c087a090281e237000000e12079a400116000f80e0409488140f70001c080a078a4001170001c08120503dd8007001f80e0409029260070001c08120503cd2007005c00e04090281e0070052c0e120503cd2007
  | 7, 1, 0 => 0x1d3a04093fc140070001c0976090281e0070001c2409050301e007000000e04068281e0060001d24040503c52007000f90e0702048140f70001eea04090281e0070001c08120503ee80070001c08120503c0021700010240a3b83c2c007002100e120503cd20070001ee604090281e0070001c08120503e30007000f80e040902aa00f70001c082e090281e0070000008120505800176
  | 7, 1, 1 => 0x105c120503c2c0070001c087f0503c520070001c08030503c00237000000814090281e0060001c240a3b83cd2007000000e04090601e006000000e12051a4001760021c0e0409028020070001c08120503c0117700010240a079a42c007000f80e040903c360070048c0e04090281e0070001c240a07ca4d20070001c08b9090281e0070001c08120503df80070001c08120503c013f7
  | 7, 1, 2 => 0x10240a07859f8007000000e0405004520060001c094d090281e0070001c0812218281e0070001c0812050042c0070001c240a079a5d8007000000e041404814006000000e040903c360060001c082e093fc1e007000007c07020281e29600010240a07858002170001c082e090641e007000f80e04090281e167002200e04090281e007000000e042d0481e006000000e040907014006
  | 7, 1, 3 => 0xe04090d81e006000000e04090901e0060001c08120786c520070022008120503c2c0070001c08120503ef00070001c081204828020070001c0812910281e0070001c240a079a4002170001c0812220281e0070001c0812bb83c001170001c08120503de60070001d6c04090601e0070001c5c120503cd20070001c08120503cec007000f80e0409024140f70001c0900093fc14007
  | 7, 1, 4 => 0x2200e120503cd200700010240a07bcc2c00700000e83e03810240f6000f80e04090281e1170021c0e04090281e007001f80e04090287200700000fc04018281e0060001c08122b0281e0070001c087a0903c001170001c0812bc8281e0070001d3a040903c00117002200e04093fc1e0070001c081e0903c001170000008120786c2c0060001d60040903c001170001d6c040903c36007
  | 7, 1, 5 => 0x1c087a09028001770001c09000903c00117000000e040503c52006000f80e9202048140f70001c08120503c2c0070001c24090503c001a700010240aa803c2c0070001c0900048281e0070001c081e09028001770001d600409028001770001c081205064720070001ddc04090281e0070001c08120500400117000000e120786cd20060001c080a0786c52007000f80e040503c52007
  | 7, 1, 6 => 0x1c240aa803cd20070001c08120503eca0070001c0812055f41e007000f80e04091fc140f70001c0812048281e0070001d4a040503c520070001c0812460281e0075401c0812048281e0080001ef804090281e0070001d24040902802007005ec0e04090281e0070001c0812bd0281e0070001c0812308281e0070001c0826090281e0070021c08120503c2c0070001c08120503e32007
  | 7, 1, 7 => 0x1ea2040903c001170001c081205030720070001c0812970281e0070001f0004090281e0070001c08f9090281e007000007c07020481401600000080a078a42c0060001d6c040503c520070021c0e120503cd2007001d07c07020481e0070001efe04090281e0070001c08123f828020070001c0812658281e007002100e26090281e0070001c082e018281e0070001efc04090281e007
  | 7, 1, 8 => 0x1c081e0903c360070001d60040903c36007000000e04090cc1e0060001e0804090281e0070001c081201828720070001c240a079a632007003e00e04090281e0070001c08120503c01817000000e0a078a4d20060001c240a079a42c007002c00814090281e007000f80e0469848140f700000e807020481e0060021c0e0409028580070001024090503c2c0070001c08123f82912007
  | 7, 1, 9 => 0x1c0982090281e00700010240a0785800117000f80e04090281e1b70001c0809050641e0070001de004090281e007000000e06090281e0060001c087a090289c0070001c08120503c00f270001d2404090281e0070001c087a0903c360070001c24090503cd20070001d3a040903c360070001c08120503c009470001c248c0503cd2007001f80e040903c001170039c0e04090281e007
  | 7, 1, 10 => 0x1c087a090901e0070001f0e04090281e007001f80e040902800177000007c0702048140f6000000e04110281e006000000e040902800b260001c08123f8281e0070001c081205004360070001c0812638281e0070001c0812a803e200070001c08127f83c00117000f80e040902802007006180e04090281e007006140e04090281e0070001c0812c20281e0070060c0e04090281e007
  | 7, 1, 11 => 0xf80eb602048140f7000f80e04090281e2970001c08d3090281e0070001c0812050e40023700010247f0503c2c0070001c08120503f100070001c081205064001770001c08120503c8e00700010240a0785800f270001c09000903c360070001c08120503d220070024808120503c2c0070001c240a079a4001170001c0933090281e0070001c081205000422770001c0812068281e007
  | 7, 1, 12 => 0x1c247f0503cd20070001c087a0503c520070001d3a040503c520070001c08120503e040070001c0812056241e007000000812050042c0060001d6c0409028020070001c08120786e9c0070001c081e0503c520070001c0812050e4001a70001d60040503c520070001c081205004520070001c082e091dc1e007000007c04090281e1660001d24120503cd20070381024030503c001a8
  | 7, 1, 13 => 0x21c0e04090ec1e0070001c08120503c00c270001c0812051b42c007001f80812018281e007002a00e04090281e007002200e04091dc1e0070001d2404090301e007000000e1205004d2006000000e04090e400116000007c07090281e6960001c08120503ce20070001c08120183c00117000f80e04090281e0070001c085a090281e0070001c080a078a5480070001c0803048281e007
  | 7, 1, 14 => 0x1c0812051dc720070001c0812958281e0070001c098a090281e0070001c08127f83c360070001d4a04090281e0070001c0812018280017700010240a0786c2c00700010240a07858e20070001c08120503e16007000f808120503c2c007000000e12200281e0060001c09000503c520070001c091a090281e007002100e0409028720070001c08120503000177001f80e040903c36007
  | 7, 1, 15 => 0x1c082e09028720070001c098b090281e0070001c081207800461170001c08120786eac0070001c0812050e4d20070001c08090503c002370001c240a0786cd2007001a87c0702048140f7000f80e120503cd20070000008120503c2c0060001d6c04090281e007001d07c0702048140f70001c08120503c52007000000eb6048281e0060001d6004090cc1e0070001e3e04090281e007
  | 7, 2, 0 => 0x1c08120503c01287000f80e043d048140f7000f80e9d02048140f7006300e04090281e0070001c0812051b41e007000103c120503c00217000f80e040f048140f7000f80eb002048140f7002d808120503c2c007000000eb0090281e1a60001c0812050e40021700010240a078a42c0070001e34120503cd20070001c0812078003411700010252b0503c2c007000000e120503cd2006
  | 7, 2, 1 => 0x240a079a42c0060001d6c120503cd20070001c08120183c360070001c0857090281e0070001c080a078a6800070001c240a078a4d20070001c087a09028020070001c08120500046177006380e04090281e0070052c0e040903c0011700010240a0785a540070001c08120503c421a70001c08120503c018d70001c081e0902802007001f80e040503c520070001d60040902802007
  | 7, 2, 2 => 0x1c0812056481e007001a80e04090281e0070021c0e04090281e1d70001c0812128281e007001d00e04090281e007000f80e0480048140f70001c0991090281e00700010240a3683c2c0070001c0812056401e007002100e040903c00117000000e04090e4360060001c08ff0503c520070001c081205000341770001c080a0c83c52007002200e0409028720070001c08120503f1e007
  | 7, 2, 3 => 0x1c08120503d2a0070001c08120503dbe0070001c08120503c3e0070021c0e0409028720070001c081e090281e0070001d6004090281e0070001c0812079a400117002100e0409028001770001c240a079a4012870001c0812055dc1e0070001c0812110281e007000000e040903e20006000000e0409000221760001c3c120503c001a70001d60120503c001a7002100e04090281e217
  | 7, 2, 4 => 0x1c0812051dc001770001cf412200281e0070001c08120786c00237000540e04090281e0070001c240ac803cd2007002200e0409028fa007003507c0702048140f70001c082e0903c001170001c08120503d480070001c087a090281e0070001c080a0603c52007005c80e040903c001170021c081e090281e0070001c08d6090281e0070001c0812c98281e00700000d43e03810240a6
  | 7, 2, 5 => 0x1d4404090281e0070027408120503c2c007038102403048281e0080001d2404170481e007000000e0409028da006000f8fc0702048140f70001c0812051a400177000103c120503c2c007002c008120503c2c007000000e04050e4520060001c0812050e42c0070001c08120786c001a7000f80f2502048140f70021c0e04220281e0070001c08030503c520070001c08120780042117
  | 7, 2, 6 => 0x2200e040903c001170001c082e09028001770001c08120482872007001f80e0409028020070001c0994090281e00700010f4120503c2c007004c40e04090281e007
  | 8, 0, 0 => 0x3810240a0780042e07020b8240a07801c0e04090281e6900381c0812051dc1e0070001c0812050002ec8403810240a07801c0007020481e0008b52c0e04090281e00703810240a0780034e0702048140f0008dc000702048143900301c0812018281e00703810240a0603c00e0702049fe0a07801c0e0409028320f0039f80e04090281e007
  | 8, 0, 1 => 0x3810240a078a400e0003810240a0780180e04090281e1b0038f80e04090281e0070001c08120500400c001f01c08120503d80e04091fc140f00381d2404090281e00703810240a0780022e0702048120a07801c0007020281e2900301c08120503c2c0074381c08120503c00e0702048155007801c0007020481e1b0032200e04090281e007
  | 8, 0, 2 => 0x381200120503c00e07021e8240a07801c0e9d02048140f00381c081e090281e00703ac008120503c00e0003848140f3480180004090281e1600301d6c04090281e007
  | 9, 0, 0 => 0xe04090281e006
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 49
  | 5 => 58
  | 6 => 67
  | 7 => 76
  | 8 => 67
  | 9 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffc0003fffc000000003c003ff0039fb40783c0e03e003f803ff1c0000007f0000381e380003fc0000003366c00ffffffc000000
  | 0, 1 => 0x399b7366f32000000337ec000001e000783fc0000003c003c3fc3e00007f0000381e3bc78bc300000000003fc0001e03f7efc3
  | 0, 2 => 0x399b4000000003fffc0003ff1fc1fffffffffffc0003f8000003be1c7c7883c1c01fc007f3fc0381e38000000003fffc000000
  | 0, 3 => 0x1fffffc07ffffe000003f80000fffe0000000000039fb737eff2fc7e1c438743ce03e0000000000001e000783c00001e03c783c3
  | 0, 4 => 0xe03e003f80000ffc000007f0000381e380783c01c01fc00000001c01fc007f000ffc00000000000000003366ffc
  | 0, 5 => 0x1e000783c01f81ffbc7fbffe07fe043f87c00038003366f320000003c783c3e3fe03c07f3fce3fe03ff80c0300399b7366ffe
  | 0, 6 => 0x3c003c000ffc0381e3bc78800003fffc07ffffe03e0000000000381e3bc003c3ffc00000000001fc1ffc07ffffffc1fc0000000
  | 0, 7 => 0x1fffffffff0000003ffffffffc00000003ffe3c1fc3f80ffc0380003c78bc30001e03c783ffffc6648c990cd0381e3838743c
  | 0, 8 => 0xffffffffffc03fc3ffc3fff0030039fb737effe1c0000007f3fc1c01fc00003fc00399b7300332e03e00007fc00e03e0000003fc
  | 0, 9 => 0x381e3800000000399b406633000399b7f66fff1ffe00007fffffffe1fc387c3c00380000000001c01fc3f80c031fc1ffff803ff
  | 0, 10 => 0x1c0000337fc0000019800663fcfc3ffc000000000399b4000000003fffffffc000001e03c003c300399b7366c000001e00000000
  | 0, 11 => 0x33000001c0000007f000003ffffffffffffffffc3ffc000039fb7f7eff30381e3bc78bffe001ffff80000fffe1fff87c03
  | 0, 12 => 0xe07e0043804000039fbf366ff31c01fc007fffc1c401c7c077c31c3e03c07f0030000003366c000001f8007e3f00380000000000
  | 0, 13 => 0x3fffffffc7e1c4000000003ffff366fff1fb9ffc00000000019b7366c0000399b7ffffff1fc1ffc07fc00ffc0003fff000
  | 0, 14 => 0x380003c78800003e1c400003cffc66480190cc0381e3bffffff0039ff40003fee03fffff803ff003e0000003ffffc6048c8100d
  | 0, 15 => 0xfffffffc78bc3ffc1fc3fffffc0001833366f02ffc0000c9900000399b7f7eff3ffffffc07f3fc00399b7f66ff3e3fe03ff80003
  | 1, 0 => 0xfffe003ffffffffc0640c990cce03e003f80332ffffffffffc0000399b7366fffe3fe03ff80fff003f9b7366fffe03e003f803fc
  | 1, 1 => 0xfc7e1c7ffffff003fffc0003fc00399b40003321fc1fffc7ffc30381e380788000381e3bc78bc300399b7060b02ffc1e3bffffc3
  | 1, 2 => 0x3366f32003ffff366f32e3ffffff80fffe03f9b40000000001983366f30e3bfe3bff8bff003e03c0000030001e000003fc
  | 1, 3 => 0x399b7c003c31fc1ffffffc03e03f9b7fe6fff00380033003feffffffc07f000ffc6648c990000039fff366f32ffc0000000000
  | 1, 4 => 0xe3fe03ff80c000381e3bff8bffe3fe03ff80fffe03e003f80003fc00003fffc00fc00003fff0001fc1ffc07f000e03e003c003ff
  | 1, 5 => 0xffc6648c180c11c01fc00663fc00000000003fc0001f8007e3fc03c003c000c001c01fc007f3fc00399b73e7f3effc0003fffffc
  | 1, 6 => 0xffffffc0003fcfc3ffc3fff3ff0000003c78bc3003fffc0003ff1f81ff807f800ffc6648000000fc7e1c4387400ffffffff803ff
  | 1, 7 => 0x39ff7366ffe00399b7fe6fffffc0003fffc00fffffc00000000381ffbc78bff0381e3bff8fc3ffffffff800001c01fc00783fc
  | 1, 8 => 0x380003f7ec000381e3bc7fbffffc600bfffc01ffc0003fffc00ffc6648c99001e3bfe38000000fc3fff4000000fc7e1c400703c
  | 1, 9 => 0x38003bc7880300399b7366f32ffc6648c800cd1c01fc007f3300038003f003f3e07e007f807ffffc0003fe6c001c01fc3c7f3ff
  | 1, 10 => 0xfc7e1c438003cffc1fc007f3fcffc0003ff8800e03e003ffffff0000003f803ff00399b737fffe1c01ff807f3ff0381fffc78bc3
  | 1, 11 => 0x38743c1c01ffc07f3fcffc0003c7f8000039fb4000000e03e003f803c3003fffff80fff1c01fc00000001c01fc007f3c0
  | 1, 12 => 0xfffe003fffc00ffc0003fffc030000003f80c0300000000783fc0381e3bcf9bcf000000006600000399b40003fce03e003f80fff
  | 1, 13 => 0x381e3bc78bffe03fe03ff83ffffc1ffffffc001fc000007fc000381e380003c3e3be03bf808030381fbbc7ebff003f9f7366f3e
  | 1, 14 => 0xe3fe03ffffc03e380003ff88000381e380788001c01e0007f3fcffffffc0003ff003fffc0000001c000000003fcfffe003f803ff
  | 1, 15 => 0x3b9fbff7eff3e3ffffff80c0300399b737ff320001fc00003fc000000337ec00ffc0608c990c1fc3ffc007f3fcfffe03ffffc03
  | 2, 0 => 0xe000003f803ff0000003fffc000001833366c00fc3ffc3f803ff00399b4066c000001ffc000000e3bffbc0000001c39ff737fffe
  | 2, 1 => 0x399b7fe6f33ffc1fc3fffc0000399b7300c02ffffffc000000000000007fc000038037366c02003ffffffffff0000003ffffff
  | 2, 2 => 0xe3fe03c0000001c401c4007400e3ffffcc803fffc7e1c430643000399b400000003c1e3fc78fc31c39ff40000000381e3b060b02
  | 2, 3 => 0xfc3e003fff3ff1c0198007f3fc1c01fc007f3ffffc1ff80000000381e3bc78bc31fc1ffc07fffc1c01fc007f000ffffffff80c03
  | 2, 4 => 0x3f66c00ffc0003ffffff0000003fffc00ffffffc0000001c01fc3ffffff000000007f3fcffc664809900c0381e3bffffc3
  | 2, 5 => 0xffff9b4000000e3ffe3fff8fc3038003bc00803ffc6000c990cd03bffffc78bff0001e380003c3ffffffc07fc001fc1ffc000000
  | 2, 6 => 0x399b7366f32fc3e1c038703c00399b7ffff32ffc000337fc001f80003c7f8000038003f003ffe3fe03fffffff1fc1ffc07fc00
  | 2, 7 => 0x1f81ff8000000fc7e1c43874000381e3bc00803e380003ffec00e03e003f803ff0000003f66fc3003fffc0003ff0001e0337efc0
  | 2, 8 => 0x381e3bc7ffc300000000003ff1c3fffc07f3ff003f9bf366f33fc7e00038743cffffe38000000e03e0033003fee3c0003f80c00
  | 2, 9 => 0xe3ff9bffe6f33fc400003874001f81ff807f3fc0000000c990cdfff99b7ffff321c41fc407f7fce3fe003f80c031f80003f7fc00
  | 2, 10 => 0xffc1e3bc78bc3e03e00038003cfffffff37fffefff99b7366f32ffc1e03ffffc0fffffffff8bffe3bfe3bf803fffffffff366f32
  | 2, 11 => 0xfffffffffff32ffc0003c78800fc4604008100cffc1e38000000ffffffffff3fffffffffffffc31c01fc00783c0e03e003c003c3
  | 2, 12 => 0xffffffff7eff3ffff9b7ffffff1c001c000703c0000000000000ffffffffe6ffffffffffc003c31f81ffbc78bc3e038003f80332
  | 2, 13 => 0xe000000000000fffffffc7fbff1fc0648019000e03e003300332fff99b4000000ffbfffbfffbffe03f9b7366f32fff9ff7fffffe
  | 2, 14 => 0x3b9fbf366f321f81fc3c7fbfce381e3bff8bc300066480000cde3bffbfffefffffc1e3bfffc001c01e0007f3c0ffc1ffbffffff
  | 2, 15 => 0xe000003fe6c00e3be003ff8bff1c39ff7366f32fc3fff7fffffffffffc3ffffff1c0198007f33003b99b7f7ef32e3c6008c80001
  | 3, 0 => 0xe0399b7fe6f32fff9fbffffff3ffffffffffffce3bfe3bc78bc3ffc0003ffffc31fb9ffff7ffff1c00000000000fc01fc3fff3fc
  | 3, 1 => 0xffc0003366c00ffffe3bffffff03b9fbc000000fffffffffffff1c399b737ff321f81e3bc7fbc3ffffffc0783c01c01fc0066330
  | 3, 2 => 0xe000003f803fc0000000000000fffffffc78800e000003f803c31ff9fff37ff32
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffe1527fffd54d21eadbdab3ff2df9fb767cfe2f23eadbfab3ff9d015015ff154db9fefbdfbbff24e1127366d10ffffffea54eab
  | 0, 1 => 0x24f99b7366f32bde15277ffd549915ec15fb3fc420aa1bc283c3ff3ffdbfff3ff4b8be3bc78bc39014ac15ab3fc6febf3ff7efd3
  | 0, 2 => 0x24f99b6244e22001ead80002ab0dc15255ffd54ffe1527fffd544b954e3c789689d15fc15ff3fc4b8be3a850a8324ffbfe244eab
  | 0, 3 => 0xddfffc054eabf220003fab154ffffffea54eab2df9fb777eff2b4741c438743cf23eadaa002ab0901e014783c04b0be1bc783c3
  | 0, 4 => 0x24e1126244c00f23eadbfab3ffffe1527fffd544b8be3bc78bc39d15fc00542a89d15fc15ff3fcffe1526a54c00b4f5be77efffc
  | 0, 5 => 0x4b0be1bc783c3df9fffbdffbff2961e056787c024f99b7366f324b0be1bc783c362ea03ffabd5762ea03ea00c03b4fdbf77efffe
  | 0, 6 => 0x90d4ae55abffc4b8be3bc78bc3001ead80002abf23eadbfab3ff4b8be3bc78bc3ffe1527fffd540dc1524054c00fff5fe6a54ea8
  | 0, 7 => 0x15ab15400000015ab154ffe1526a54c0062f4ae6a00ea84b8be3bc78bc3db1fedbdfb3ffdb06648c990cd4b8be3a9d3a97
  | 0, 8 => 0x6feb53ea54c036f2b51aa54003bdfdff77ffffe9d15fc15ff3fc9d15fc15ff3fc24f99b7366f32f23eadaa002abf23eadbfab3ff
  | 0, 9 => 0xdb9fefa850aab24f99b7366f32f6ffbfffeffff0ddfffc054eabb4f41e4387c3c24f99b6244e229d15fc00542a80dc15255ffd54
  | 0, 10 => 0xbde15277ffd549415bc15ef3fcff3ffdaa542abb4fdbf6244eaa001ead95ab3ff4b0be1bc783c324f99b7366f324b0be1a850283
  | 0, 11 => 0x24e1127366d109d15fc15ff3fc001ead95ab3ff2de1524254c006ffbfbff7eff3db9fefbdfbbfff220003fab15466ea13ea04c03
  | 0, 12 => 0x206000420040024fbbbf366fb39d15fc15ff3fc464ab1fc2c7c39d0b5195ff157b4e11277efd540d11f8157e3f04b8be3a850a83
  | 0, 13 => 0x15ab154b4741c420442824ffbff366fbbffffffea54eab24e1127366d1024f99b77eff760dc1524054c00ffe1527fffd54
  | 0, 14 => 0x4b81423c7894000140c0000028db06648c990cd4b8be3bdfbbd7001cad00002aaf23eadbfab3ff001ead80002abd20604888100d
  | 0, 15 => 0xfffffffe7cfebfff5fe7fffffc24e9937366f12db00400c9904424f99b776ef72fffffffffffff66fbbbff6eff362ea03ea00c03
  | 1, 0 => 0xfffffffffffffdb04640c990ccf23eadbfab3fffffffffffffff24f99b7366f3262ea03ea00c0324ffbff366fbbf23eadbfab3ff
  | 1, 1 => 0xb4741c57af57c001ead80002ab24f99b6244e224fcbf3fc7cfc30981420050800db8be3bdfbbd724f99b7264f22ffebf3fffffd7
  | 1, 2 => 0x24e1127366d1024ffbff366fbb62feafea00eabf6ffbfea44eab24f19a7366f30fbbfefbffbbff000a0180000039915ec15fb3fc
  | 1, 3 => 0x66fbbbfe6cfe30dc1524054c00f6ffbfffeffffb03cad37ab3fefffffffffffffdb06648c990cd24f99b7366f32db00400810000
  | 1, 4 => 0x62ea03ea00c034b8be3bdfbbd7f2feafffabfff622a01aa00003ffe1527fffd54ff21503fff1540dc1524054c00f23eadbfab3ff
  | 1, 5 => 0xdb06648c180c99d15fc15ff3fcd21eadbdab3ff9d15fc15ff3fc00c0024000c009d15fc15ff3fc24f99b73e7f36fff5fe7fffffc
  | 1, 6 => 0xfffffffffffffff3ffdbfff3ff000000142814024ffbfe244eab0d81520054800db06648810089b4741c438743cfffffffffffff
  | 1, 7 => 0x24fdbf7366fba24f99b77eff76ffe1527fffd54ffffffea54eab4b9fefbc78beb4b8be3bc78bc3fffffffffffff9d15fc15ff3fc
  | 1, 8 => 0x6fe1527f7ed504b8be3bdfbbd7ffe352ffffd55fff5fe7fffffc4b02408810001fbbfefaa50aabffffffea54eabb4741c438743c
  | 1, 9 => 0x4b8b43bc78943b4fdbf7366fbadb06648c990cd9d15fc15ff3fc623aa9bf2a3f3f27eadffab7ffffe1527fffd54df1ffdbdff3ff
  | 1, 10 => 0xb4741c438743cfff5fe7fffffcffe1527fffd54f23eadbfab3ff00000015ab15424f99b77eff769d1ffd95ff3ff4b8be3bc78bc3
  | 1, 11 => 0x1830149d15fc15ff3fcffe1527fffd542df9fb6254ea2f23eadbfab3ff001ead80002ab9d15fc15ff3fc9d15fc15ff3fc
  | 1, 12 => 0xfffffffffffffffe1527fffd5400000000000009915ec15fb3fc4b8be3bcf9bc724e1127366d10b4fdbf77efffef23eadbfab3ff
  | 1, 13 => 0x4b8be3bc78bc3fb3fedbffb3ffffe1527fffd540dc1524054c004b8be3a850a8362aa03aa00803df9fffbdffbff24fd9f7366f3a
  | 1, 14 => 0x62ea03ea00c03fba1423ffb9544b8be3a850a839d15fc15ff3fcffffffea54eab001ead80002ab9d15fc15ff3fcfffffffffffff
  | 1, 15 => 0x6ffbfbff7eff362ea03ea00c0324f99b7366f320014ac00002a82de152777ed50db02608c990c5ff3ffdbfff3ffffeb53ffffd57
  | 2, 0 => 0xf23eadbfab3ff24e11277efd5424e9937366f12ff3ffdbfff3ff24f99b6244e220000000000000ffffffea54eabbdfdff77ffffe
  | 2, 1 => 0x24f99b7366f32fff5fe7fffffc24f99b6244e22fffffffffffff000000000000024e9137366d1224ffbff7effff24e11277efd54
  | 2, 2 => 0x62ea03ea00c030440104004400421ead88002abb4741c430643866fbbbea44ea34bcbe3fc78fc3bdfdff6254eaa4b8be3b870b83
  | 2, 3 => 0xff3ffdbfff3ff9d15fc15ff3fc9d15fc15ff3fcffffffea54eabdb9fefbc78beb9dd5fe55ffffc0d01500054000ffffffea54eab
  | 2, 4 => 0x66e1127f6ed50ffe1527fffd5400000015ab154ffffffea54eab9d15fc15ff3fc00000015ab154990444009100c4b8be3bdfbbd7
  | 2, 5 => 0xffffffea54eab6bebe3fe78fc3428a03a800803db06648c990cd4b9fefbc78beb000aa18000283ffffffea54eab0dc1524054c00
  | 2, 6 => 0xb4f99b77eff76b4341c038703c24f99b77eff76ffe1527fffd54df81523dff954f23eadbfab3ff62ea03ffabd570dc1524054c00
  | 2, 7 => 0xdf9fffa854aab24601042044004b8be3a850a83ffe1527fffd54f23eadbfab3ff66ebb3ff6efd3001ead80002ab2de1f2777efd0
  | 2, 8 => 0x4b8be3bc78bc300000000000009d1ffd95ff3ff24fb9bf366f33b4741c438743cffffffea54eabf23eadbfab3ff62e0026a00c00
  | 2, 9 => 0x66fb9bfb66f33b460104387414df9fffbdffbff0000000489044fff9db7ffff769d55fc55ff7fc62ea03ea00c03ffe1527fffd54
  | 2, 10 => 0xffebf3fe7cfc3b0340c038303cffffffffffffffff9db7b76f32ffe1f27ffffd4ffffffffffffffbbfefbffbbfffffffffb76fbb
  | 2, 11 => 0xfffffffffffffffe1527e7cd40900404008100cffebf3ea54e83ffffffffffffffffffffffffff9d15fc147c3e8f23eadbe283eb
  | 2, 12 => 0xffffffff7effbfffffffffffff94141c018703c9014ac00002a8ffffffffffffffffffffe7cfebdf9fffbc7cbebf238893fab376
  | 2, 13 => 0xf220002a00000fffffffffffff0900400010000f23eadbb223bbfff9db6a54e22ffbfffbfffbfff6ffbffb66fbbfffdff7fffffe
  | 2, 14 => 0x6ffbfbfb76fb3df95fe3dffbfcfbabe3bffbbd70006248000089fffffffffffffffebf3fffffd79d01f015ff3d4fffffffffffff
  | 2, 15 => 0xf6e1127fefd54fbbfefbffbbffbdfdff7376fbaffffffffffffffffffffffffff9d11d815ff3746ff9db7f7ef724202008800001
  | 3, 0 => 0xf6f99b7feff76fffbfbffffff7ffffffffffffffbbfefbe78bebffebf3fffffd7fffffffffffff9d01500054000ff35fc3fff3fc
  | 3, 1 => 0xffe1527b76d10fffffffffffff6ffbfbea54ea3fffffffffffffbdf9db77fff76df8bf3bdffbd7fffffffe7cfeb9d15fc11763b8
  | 3, 2 => 0xf234ac3fab3fc90000015ab154fffffffe7cfebf22aa1bfab3d72df9db7376f32
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 405 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 405 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 405 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 405 then wireAt i else 0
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
  | 5 => 14
  | 6 => 241
  | 7 => 208
  | 8 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xfe009280fc367617f1f499ceaad365228d9b9c897dde5b657d8fa01c6e99d7ee6e17243b4e5e62481c18738006a22bc6059933ef010dfb63
  | 6, 0 => 0x3936a9f937f2c65237b2f0cd3638f790359d13c135515e4a345f24ad33a05d3d328aca9e31a1daee3178ef1d30882d4c2f16d1f42e9317ff2e2099fb2cf3c1892b66a4102a359b2129f2464029cec54c26999602252a8831251607302482e91b240d023123d79c1323c3b826233786312289c6312255d5d4213df3e02110a0be2034d4b71dc0b8401c6130921b29756f1a674d611a3d0cf51888d63517c5553e12a98a23126dcb6411c601df11b9e98910c24293108f54380e27f31f0dda10080d7bc9b30c33af110ba6ce520a84350208acc538085788d0083565f406facc4b04b6b3e704958a0f041372e903ba8b1f0327f05002d240a40290684f018427ba
  | 6, 1 => 0x7c36c4927963f96178df3d9878867312765548d2746d3b2273bf584e7305d38072e6ebcd715ed5e26f59a2026ebda9806e8678806a4f947e69f8d11b68b466ed66e702de668cf68365f3be5465d851dc64723b28636462985eb15bd05e2abadc5e183dd65dfe14075ddecfdf5cac0bfa5c5491135bb9c71f5b4aadca5a95da12536bc11452813980515a0da651458ca5510dcc9d4b9e0e7049cc69fc4809b61847837c4e46e102344686cdda466991da46680b5f45fb889a45c486fd45881f9e44bcb20b440860c84406d36a43658218435de62e41910e8e4172320d40be235c3cc3300e3c3790273bbe54363b58acc63b4fe2bc3a97dfeb39677c0d393ffb76
  | 6, 2 => 0xc104253fc04d30f8bff01cf3be0c908ebdb1529abd5abfd7bcce91e4bc0a9f66bafe1cf4ba4800e1b90aa342b8ccf3b1b885eb7db81483f2b7613c29b6360cc6b6130e91b60709fbb598b56bb4d3b0fdb1f3d490b09bfb8aaf549bceaf07b6a3aed23dd2aa2f3cf5a9f80026a9c682e7a97ae1c4a39b7a2aa0e0154c9ff5a5989ed08ebe9e0611689d821b439bd36bf49780e0d5973fdff5968480299635c2c6959ab849954d414493bc411d938ceb789368964492cebc579134567f9073636a9068eff98f0b16608ede1a508bfd437b8a4dd5cf89be0f6b88dbec3a85de2e418514743f82fe8b507f4e21bd7ea157677e59f2337e53d7de7d9a8d127d33b5df
  | 6, 3 => 0xfec42837fdbb9490fa0dd59efa0b8c15f9b01c77f80f6eadf7eb15a0f5673d9cf27bd3f8f16e8120efe7a84bedfe5a04eca01d7cec075da5ea05cb00e9b9e368e830f7b0e4eafe78e499f0cce4656865e3f6a79de3e43b92e36028bce269e89ce03775b3def78aafdcf8bdc8dbd7da04dbb4c77fda148bf9d79220fed5ff1043d54bd490d2ed71f3cfb870f4ce6045d9cdd9f9c8ccd9e6fdccc565fcccb3eccbcc84240ccc404e90cb8d06c7c95033d4c8784b1ec6565a70c3e03a50c22591eac156b1d7
  | 7, 0 => 0x4f8a7d514f3bfa6b4ee9cfaa4ec8a5d24cec19ca4c664e5c4babda644b98c8ea4b57c66646e1023443b258674368eb0741a9e68f412ef61b4020f5e03d0fbf4d3ced43f43bd6bdb43bcef5e83b48106f3b2375eb3979f2f737980d69377b755736d3393f328aca9e308eb735306a1fcd2d1008de2b929a812b73aa482b5f4e6628f27bbe26f090da24066418235b0c0722b07b8222aef98621e213ef212c354e2034d4b71da72a371c6130921a9e14f319fc30e919e891f219830eaa195cf20b17bcfd9f151e41c013941bc212a98a230fb02c820f4aa93a0ee265060d68bb470b300bb5089344dd083565f40656eec8059018750151682a0122d05000fcfdf7
  | 7, 1 => 0x9c87305e9b8d29699b78a8689a7a3d5299ead6d899972713998b3e85991f32b996a7afdc967a816b96300526954d41449443ae4b92c034ee92be174f91f154db9041d7e28f158e358e8822a58bf79fb68b38d7458b2767598948a54189000b0587b8ef6b85690eca834234f4817b45b77f48a6dc7f4288057e9240707e417bfd7dcf1e9b7bac0ae07b948c4a7b08e1b777f41a39746d3b2274349ffe73cd11c073a9e20d7272a328726799d3714cfb16702cd9806f6b31c26f4922f36cb0baf66af4774b6a3aaa5e67b5f9c061a0d872616f10d05f017a0e5d899d495c82e9fc5c5491135b66dde157c4e2e25410a2e253a66a6f537aaab651929d0650560ced
  | 7, 2 => 0xe8ca63b0e859e6d3e6fab65ae55ac7d8e52045c7e47895f8e3ce0f26e37c50acddb68404dbd7da04dbd48d29db71b87fdb3e6c64da9975a1da733c72d7333782d5ff1043d3126545d2dc12e9d28f9980d19c27b9d04ccb5acf41a2fdcf1d97a7ce944870ccd3c6ebc9db4ee7c7cda8d5c77acc7bc766d1a2c6df454cc6d76162c5845fa1c4e216eec3e03a50c2887bd5bf8f4a80bf009d3bbdf27411bd43fcffb98cbdc5b94e6a10b8fd3be8b8f7ecd6b87262dbb71e4c67b598b56bb5000b69b4a579f5b3126bb6b0fb8ceaaed23dd2ad3a7fcfabdaa921a8360081a761833ea273bf4fa0eafb2a9f7461539e2987239dd986329d56f2c99d1ec7109d157ed7
  | 7, 3 => 0xfe861f44fe062aa8fd5a369bf9ff35f9f7626ed9f5ff2f27f2c48082efceec07efa7721fedf3372aed426656eaeeef9eea28c15bea2146efe95910f5e8f82e2a
  | 8, 0 => 0xd19c27b99041d7e28bf79fb687b8ef6b3979f2f70fb02c82
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x61010a101021010e10112101000011010100000c410184100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x42498582461446441731224622543121
  | 6, 1 => 0x22404224422438742429622239241222
  | 6, 2 => 0x44224424447022928252424263254123
  | 6, 3 => 0x22349422222582844658237941624737
  | 6, 4 => 0x52926252343544184224635734495422
  | 6, 5 => 0x82385231126057176242224244432462
  | 6, 6 => 0x49249476244223442929227471822426
  | 6, 7 => 0x22948242425432438
  | 7, 0 => 0x22442285434426634344444242444449
  | 7, 1 => 0x49229784246442744744147224224222
  | 7, 2 => 0x42225424542445245442432244924944
  | 7, 3 => 0x42268429446442464434424444474424
  | 7, 4 => 0x44427424254224424424244284484243
  | 7, 5 => 0x44244484446224294422444224222238
  | 7, 6 => 0x4444544444422474
  | 8, 0 => 0x444444
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 1 => checkCutEntry dom_124 roots_124 7 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_125 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_124 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_125 goalM u ys) : RunD dom_125 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_125 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_64 : ∀ i, 64 ≤ i → i < 80 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_80 : ∀ i, 80 ≤ i → i < 96 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_96 : ∀ i, 96 ≤ i → i < 112 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_112 : ∀ i, 112 ≤ i → i < 122 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 10 112 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 122 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112)))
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
private theorem z6_768 : ∀ i, 768 ≤ i → i < 782 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 768 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 782 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176)))) (range_split (range_split (range_split z6_192 (range_split z6_208 z6_224)) (range_split z6_240 (range_split z6_256 z6_272))) (range_split (range_split z6_288 (range_split z6_304 z6_320)) (range_split z6_336 (range_split z6_352 z6_368))))) (range_split (range_split (range_split (range_split z6_384 (range_split z6_400 z6_416)) (range_split z6_432 (range_split z6_448 z6_464))) (range_split (range_split z6_480 (range_split z6_496 z6_512)) (range_split z6_528 (range_split z6_544 z6_560)))) (range_split (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split z6_624 (range_split z6_640 z6_656))) (range_split (range_split z6_672 (range_split z6_688 z6_704)) (range_split (range_split z6_720 z6_736) (range_split z6_752 z6_768))))))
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
private theorem z7_608 : ∀ i, 608 ≤ i → i < 615 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 7 608 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 615 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 (range_split z7_352 z7_368))) (range_split (range_split z7_384 z7_400) (range_split z7_416 (range_split z7_432 z7_448)))) (range_split (range_split (range_split z7_464 z7_480) (range_split z7_496 (range_split z7_512 z7_528))) (range_split (range_split z7_544 z7_560) (range_split z7_576 (range_split z7_592 z7_608))))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 32 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_32 : ∀ i, 32 ≤ i → i < 40 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 32 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 40 → Z 8 i = true := (range_split z8_0 (range_split z8_16 z8_32))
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 10 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 10 := S_125.noCircuit

def isoMv_126 : List (Nat × Nat) := [(0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_126 : Lower dom_126 roots_126 goal_126 10 :=
  lower_iso isoMv_126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125

theorem low_127 : Lower dom_127 roots_127 goal_127 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 96, 97)] (by decide +kernel) (by decide +kernel) low_126

def target (x : Fin 7 → Bool) : Bool := (340277152994772219446842766310816874496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 12]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [4, 15]⟩, ⟨.or, [11, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_102123__k11_aux

theorem PEqualNP.Outside.V_meta_102123__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277152994772219446842766310816874496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340277152994772219446842766310816874496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_102123__k11_aux.upper, PEqualNP.Outside.V_meta_102123__k11_aux.lower⟩
