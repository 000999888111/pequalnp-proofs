import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95863__k11_aux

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

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x1357575713575757135757571357575713575757135757571357575713575757
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x1155337733777777115533773377777711553377337777771155337733777777
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0x1357135757575757135713575757575713571357575757571357135757575757
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x1155135713575757115513571357575711551357135757571155135713575757
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_95 : Nat := 0xffffffff00000000ffffffff
def goal_95 : Nat := 0x357575703575757135757571357575703575757035757571357575713575757
def roots_95 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0x5550f5f0f5f5f5f55555f5f5f5f5f5f05550f5f0f5f5f5f55555f5f5f5f5f5f
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_111 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_111 : Nat := 0x357035757575757135713575757575703570357575757571357135757575757
def roots_111 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0x155035703575757115513571357575701550357035757571155135713575757
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_31
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (11, 10), (26, 10), (13, 12), (15, 14), (30, 14), (19, 17), (21, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (29, 28), (30, 28)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 26, 13, 15, 30, 19, 21, 19, 26, 21, 23, 30, 26, 27, 29, 29, 30]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 10, 12, 14, 14, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 28, 28]
def mpG : Nat := 0xffffff
def pool6G : List Nat := [16557350650113]
def xsM : List Nat := roots_31.map (· &&& dom_31)
def goalM : Nat := goal_31 &&& dom_31
def NN : Nat → Nat
  | 4 => 1
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x429d6d17
  | 5, 0 => 0x1f16380d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff0000ff00ff00ff000000f0f0f0f0ccccccccaaaaaaaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6884
  | 5, 0, 0 => 0x58885
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 19
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 32 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff900fc8fe0fc8900e72e5a9eddb57376ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfff000f80fe0f80000c70e1806cd94303063
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 24 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 24 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_31 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_31 goalM u ys) : RunD dom_31 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_31 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_31 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_31 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_31 roots_31 goal_31 6 := by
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

theorem low_31 : Lower dom_31 roots_31 goal_31 6 := S_31.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(3, 1), (3, 2), (11, 9), (11, 10), (26, 10), (42, 10), (19, 17), (49, 17), (19, 18), (26, 18), (26, 24), (27, 25), (57, 25), (35, 33), (49, 33), (35, 34), (42, 34), (42, 40), (43, 41), (57, 41), (49, 48), (51, 50), (58, 50), (57, 56), (58, 56)]
def r1sG : List Nat := [3, 3, 11, 11, 26, 42, 19, 49, 19, 26, 26, 27, 57, 35, 49, 35, 42, 42, 43, 57, 49, 51, 58, 57, 58]
def r2sG : List Nat := [1, 2, 9, 10, 10, 10, 17, 17, 18, 18, 24, 25, 25, 33, 33, 34, 34, 40, 41, 41, 48, 50, 50, 56, 56]
def mpG : Nat := 0x1ffffff
def pool6G : List Nat := [29803231117569]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 1
  | 5 => 7
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xc213b552
  | 5, 0 => 0xcf7e460e9113e54390a66f0b6ecbae435bafac8c0f0260ba0bb58c45
  | 6, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x303030303030303f000f000f000f00c0c0c0c0c0c0c0cc000c000c000c00f0f0f0f00000000f0f00000f0f0000c080c080c080c08a0a0a0a0a0a0a0a
  | 0, 1 => 0x50505050505050500f000f000f000ff0a0f0a0f0a0f0a00000000f0f0f0f
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0x3265b53250a5329505265085326075326505325405
  | 6, 0, 0 => 0x326505
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x4c284073c78f2cf5eff470e3cfff8507e17f42cf5efebcf9cf
  | 0, 1 => 0xa183180c3870ffffffe000f5f
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcf3e62e3870f0c30674000038fff0007c07f000000700c78c5
  | 0, 1 => 0xf9c39d1c78f0f1cf9fa001fff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 25 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 25 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 12 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 12 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 12 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 12 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_59 == dom_59) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_59 goalM u ys) : RunD dom_59 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_59 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_59 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_59 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_59 roots_59 goal_59 7 := by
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

theorem low_59 : Lower dom_59 roots_59 goal_59 7 := S_59.noCircuit

def isoMv_47 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_47 : Lower dom_47 roots_47 goal_47 6 :=
  lower_iso isoMv_47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31

namespace S_63
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (11, 10), (26, 10), (42, 10), (13, 12), (15, 14), (30, 14), (46, 14), (19, 17), (21, 17), (49, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (57, 25), (29, 28), (30, 28), (35, 33), (37, 33), (49, 33), (35, 34), (42, 34), (37, 36), (39, 38), (46, 38), (42, 40), (43, 41), (45, 41), (57, 41), (45, 44), (46, 44), (49, 48), (51, 50), (58, 50), (53, 52), (55, 54), (62, 54), (57, 56), (58, 56), (61, 60), (62, 60)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 26, 42, 13, 15, 30, 46, 19, 21, 49, 19, 26, 21, 23, 30, 26, 27, 29, 57, 29, 30, 35, 37, 49, 35, 42, 37, 39, 46, 42, 43, 45, 57, 45, 46, 49, 51, 58, 53, 55, 62, 57, 58, 61, 62]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 10, 10, 12, 14, 14, 14, 17, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 25, 28, 28, 33, 33, 33, 34, 34, 36, 38, 38, 40, 41, 41, 41, 44, 44, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60]
def mpG : Nat := 0xfffffffffffff
def pool6G : List Nat := [60710285541633]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 2
  | 5 => 19
  | 6 => 53
  | 7 => 20
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfee071fe59acd2d6
  | 5, 0 => 0xed2c2fbed9a11190cf1c932cc640542bb33d6b16b3325261b2d15508a5ee940e9baaef728793047a714fbeb96da33aa355997f51476cd513383827793753cb8c1f8e0eb81a59990d055a4663
  | 6, 0 => 0xf57b24d7f02ec572e6b7ca32e2a22ed1dea4ce9ede199192db2c04c2da288db6ce1b7673cad7f953ca3cd449c7b59285c5ee501dbebd2cbbb2d15508a731acbaa2753f318c0b847c84fccbd184e5599f80d7cfdf7d2b761571bb3e2371a8d4f06e13b8366521bac35e301ff55a57824c55239fa4532064854c11abda43cfd0223cc117773c1a330d3bcc4b8e37c160c635b892d335031cd034bd92e32f164a2a2c369acc2bdf030a20c3fe2c2039fdd71e4065cd1ce6066914e281d511f61ac0107a54a00eccb74006e4120e04e466b6031fab5e
  | 7, 0 => 0xf61649e1eab44034c0a94172bc1d1430ba47a138b749d50ab158ad0fb03b1c5fa423463090600b518302b3d68061f03262a89ff7448b58423ef2c9303e51fe3b3ba45360242a74e0196926bf0566de44
  | 8, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00cc0000000000ffffffffeeaaeeaaeeaaeeaaa8a8a8a8a8a8a8a8ffffffff00000000ffff0000ffff0000eca8eca8eca8eca8aaaaaaaaaaaaaaaa
  | 0, 1 => 0xeeeeeeeeeeeeeeeefca8fca8fca8fca8cccccccccccccccc0303030303030303ffaa0000ffaa0000f0f0f0f0f0f0f0f0cc88cc88cc88cc88fcfcfcfcfcfcfcfc
  | 0, 2 => 0x8888888888888888fcf8fcf8fcf8fcf833ff33ff33ff33ffffaaffaa00000000ee00ee00ee00ee0033773377337733775555555555555555ff00ff00ff00ff00
  | 0, 3 => 0xff00ff00cc00cc00aaffaaffaaffaaff00ff00ff00ff00fff5f5f5f5f5f5f5f5ffffffff88888888ffaaffaaffaaffaa0055005500550055f8f8f8f8f8f8f8f8
  | 0, 4 => 0xcc00cc00cc00ccaa00aa00aa00aa00ff33ff33ff33ff33ff88ff88ff88ff88fc00fc00fc00fc0033333333333333330000ffff0000fffffcf0fcf0fcf0fcf0
  | 0, 5 => 0xffffffffffff0000ffffff00ffffff00ffffccccffffccccffffaaaaffffaaaaff00ff00ff000000ffccffccffccffcc5500550055005500
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc214440c20404
  | 5, 0, 0 => 0xc22855d4309624050c2200554308a240550b28d01430884c050c2289454308a01250c21c011430881d150c240f114308e340508a240194308700c50cb28901422070065
  | 5, 0, 1 => 0x308814050c220901430981c05
  | 6, 0, 0 => 0xc2287017640a34084660c240d00c60c220d1c060c242034060c27ca34060c229334060c228d78060c220d01d609020d00660c241c340609a50a34060c240a3d766c240a340609a28d00660c228d0196
  | 6, 0, 1 => 0xc240d00460c228534060c290a34060c240a24060c240835160c228d24060c222334060c268a35160c228702260ca34702160c228089d60ca34076160c24081c0609028088660c228d01560c24083c06
  | 6, 0, 2 => 0xc240802260c2a4a1c060c228d1d160c268a02260c228d45d60c228d46860c280d1c060c228d02760c268a366600308a24050c268834060c294a34060c240a46260d028d46160c268a24060030881c05
  | 6, 0, 3 => 0xc228d02860c294a02260c241c35160c2a8a34060c24183406
  | 7, 0, 0 => 0xc240a3cd01c00c240a02260c240a34075c00d028d02160ed09028d01c00c240834060c240a34099c00c268a34060c240a34089c309028d01770ec09028d01c00c240a35160c269028d01c3ac240a34070c240a34045c00c228d1c06
  | 7, 0, 1 => 0x308a34075830a940a34070c240a34701ee0c240a3407
  | 8, 0, 0 => 0xc240a3406
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 46
  | 8 => 40
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xa923908e43ba0000000dfeddfffffffffffffff46966b59accffffffff2012200ffc804fffd100efb7fbdfeffff56de6f79bccff
  | 0, 1 => 0xfffffffffffffefb7fbdfeffffada3d98f67bb51048042010000ffc804fffd100ce34e2d38bc5aada3d98f67bb5efb7fbdfeffff
  | 0, 2 => 0x4824909248b5efb7fbdfeffff56dc6f71bc45fffffff2012200f93f90fe43fe0525c26709844aa921908643300f93f90fe43fe0
  | 0, 3 => 0xf93f90ae43ba056de6f79bccff06c06f01bc01fef35f2d7cbf5affffff2936ab5fffffffffffff0000000000000ceb6ebdbafcff
  | 0, 4 => 0x480490124015501e007800ce0fb7fb6fedbfeafdbfd9ff67ff5e93790de43fe0525c26709844a0037fb0002effef37f2dfcbffa
  | 0, 5 => 0xffffffffff300ffff94fffffe0ffebddffffbb5ffde6ffffddfff93f90fe43300fdbfd9ff67ff5a921908643300
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3b80000000fffffff000e07381fbe30000000000000ffffff0000000ffc000fffc0000000000003b80000e07381c063
  | 0, 1 => 0xd8edf3b7fbf7c03000c003f800d80d80363b94304f073c1c063f00000fc1c000ce30e0c383c180000000003b80cfb0f8c3e3f9c
  | 0, 2 => 0xce30e0c383f98fffffffffc47ff03f070000000000e003803be0fffffffffc47ffff1f8c7e3f9cf03f00fc03fe0
  | 0, 3 => 0xf03f000003b800fceff3bfc07f0fc0ff03fc01ffff1f8c7e3f9cffffff0000000f03f07fc1ffe30fc0f803e001cce30e0c383c18
  | 0, 4 => 0xd80d80360014000e003800060f27f27fc9ffebf03f00fc03fe0c03000c003f80f27f27fc9c46b003fff0003fffce30e0c383f98
  | 0, 5 => 0xfffffffffc000ffff00fffffe0ffc0d8ffffb94ffce07fffc063f03f00fc00000fdbfd8ff63ff4f03100c403f80
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 52 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 52 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 47 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 47 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 47 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 47 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 7 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 5 => 6
  | 6 => 28
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xd35eb637a63d882f80d7cfdf7f26840a74aa55931d7b8cde
  | 6, 0 => 0xfed07470ebed4b1aeb0c2808e9a59627d11892cec73fdecfb7ef4a6cb116ee2facd99b96a8fc3611902d5b0c7922d59573ce235972141cea7011161a69904ec960c081b75cfc81f0423af0bd3d7b1e3a30b17a1b21f40ce01ae554351658ec560feca8e60306fda900f8abef002afec6
  | 7, 0 => 0xf92dd199d43a869fc68acfd0c02871dea0e187959437159c8ff96af68f8b65ae77cbd18269904ec94e31041e44efaef63d084ce72b694f541957081117a485a0167ebc1d
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x86080d10812000010820000000002884090051081200
  | 6, 0 => 0xc20000000000004088000084100000000020021040000050800000000000000002000084000000001000061000010220000038400004208000000000000142000000000000408800000000100000002000184000007080000000020000000000000008000000100002100
  | 7, 0 => 0x2000000000000000000000000000000000000000000000080000000000000000000000000000004000000080000001
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 6 s ws hint
  | 2 => checkCutEntry dom_31 roots_31 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 31 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_63 goalM u ys) : RunD dom_63 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_63 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 19 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 3 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 19 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_48 : ∀ i, 48 ≤ i → i < 53 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 48 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 53 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 20 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 20 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 9 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 9 := S_63.noCircuit

theorem low_95 : Lower dom_95 roots_95 goal_95 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xffffffff0000000000000000, 28, 92)] (by decide +kernel) (by decide +kernel) low_31

namespace S_125
def pairsG : List (Nat × Nat) := [(5, 1), (5, 4), (13, 9), (13, 12), (21, 17), (49, 17), (21, 20), (29, 25), (57, 25), (29, 28), (92, 28), (37, 33), (49, 33), (37, 36), (45, 41), (57, 41), (45, 44), (108, 44), (49, 48), (53, 52), (57, 56), (61, 60), (124, 60), (69, 65), (69, 68), (77, 73), (77, 76), (92, 76), (108, 76), (85, 81), (113, 81), (85, 84), (92, 84), (92, 88), (93, 89), (121, 89), (101, 97), (113, 97), (101, 100), (108, 100), (108, 104), (109, 105), (121, 105), (113, 112), (117, 116), (124, 116), (121, 120), (124, 120)]
def r1sG : List Nat := [5, 5, 13, 13, 21, 49, 21, 29, 57, 29, 92, 37, 49, 37, 45, 57, 45, 108, 49, 53, 57, 61, 124, 69, 69, 77, 77, 92, 108, 85, 113, 85, 92, 92, 93, 121, 101, 113, 101, 108, 108, 109, 121, 113, 117, 124, 121, 124]
def r2sG : List Nat := [1, 4, 9, 12, 17, 17, 20, 25, 25, 28, 28, 33, 33, 36, 41, 41, 44, 44, 48, 52, 56, 60, 60, 65, 68, 73, 76, 76, 76, 81, 81, 84, 84, 88, 89, 89, 97, 97, 100, 100, 104, 105, 105, 112, 116, 116, 120, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [67333225775361]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 9
  | 6 => 9
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xecbcdb0f
  | 5, 0 => 0xf2d1af56aaa16f82a2b0cd54617c3fa46027a01946bd72793e3dd3d707255bf6050396c3
  | 6, 0 => 0xf2d1af56ce189fc0c3e03a508b6345508a12999173bf584e6de29805328aca9e0437be2d
  | 7, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccccccccccc000000000000000303030303030303030303030303030300000cccc0000cccc0000cccc0000cccf3003300330033000000000000000000cccccccc00000000cccccccc0000000333300003333000033330000333300008888888888888888888888888888888b0203020302030202020202020202020
  | 0, 1 => 0xcc00cc00cc00cc00cc00cc00cc00cc0003300330033003333333333333333330c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0d1111111111111111111111111111111cc00cc00cc00cc0088008800880088030003000300030000000000000000000cc88cc88cc88cc88888888888888888b0203020302030203020302030203020
  | 0, 2 => 0xcccccccc00000000cccccccc0330033003300330033003300330033c0c0c0c0c0c0c0c000000000000000033333333333333332222222222222222
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x188204
  | 5, 0, 0 => 0x311824570c460a8c416914623308a31182b5188c1528c46485462404ea3304a45
  | 6, 0, 0 => 0x311824513cc199d862798276188c191d862798316189e169d86279a016189e661d862304e46
  | 7, 0, 0 => 0x62798276
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 34
  | 7 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xffffffc20400b3d7bfeb6edf03d01783680fe78f1e420400fff8507ff920fc2fe87c97f05e7ce7bdfbffb3d7bfeb6edf
  | 0, 1 => 0xe78f1e73c78c1870e1bdfbff4c2840149120a18318420400e78f1e73c78ca3871e420400ffffffffffffb3d7bfeb6edf
  | 0, 2 => 0x7af8006df1870e18c3873b3d7bfc20400ffffffffffff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffff80000030c19d6b264a07f01f83f80fc70e1e000000fff0007ff800f80fe07c07f0063c6280d9b500001c000000
  | 0, 1 => 0xc70e1e73c78c38f1e1ffffffcf3e6294d9b5f9c39d7f264ac70e1e00c18400001c000000c73e7e80d9b500001c630608
  | 0, 2 => 0xfff8007ff38f1e18c387330c19d000000ffffff80d9b5
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 20 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 20 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 20 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 20 then wireAt i else 0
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

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff00ff00ff000000000000000000ff00ff00ff00ff00, 56)]]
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
private theorem z5 : ∀ i, 0 ≤ i → i < 9 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 9 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 9 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 9 0 = true)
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

def isoMv_111 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]
theorem low_111 : Lower dom_111 roots_111 goal_111 7 :=
  lower_iso isoMv_111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95

namespace S_127
def pairsG : List (Nat × Nat) := [(3, 1), (5, 1), (3, 2), (5, 4), (7, 6), (11, 9), (13, 9), (11, 10), (26, 10), (42, 10), (13, 12), (15, 14), (30, 14), (46, 14), (19, 17), (21, 17), (49, 17), (19, 18), (26, 18), (21, 20), (23, 22), (30, 22), (26, 24), (27, 25), (29, 25), (57, 25), (29, 28), (30, 28), (92, 28), (35, 33), (37, 33), (49, 33), (35, 34), (42, 34), (37, 36), (39, 38), (46, 38), (42, 40), (43, 41), (45, 41), (57, 41), (45, 44), (46, 44), (108, 44), (49, 48), (51, 50), (58, 50), (53, 52), (55, 54), (62, 54), (57, 56), (58, 56), (61, 60), (62, 60), (124, 60), (67, 65), (69, 65), (67, 66), (69, 68), (71, 70), (75, 73), (77, 73), (75, 74), (90, 74), (106, 74), (77, 76), (92, 76), (108, 76), (79, 78), (94, 78), (110, 78), (83, 81), (85, 81), (113, 81), (83, 82), (90, 82), (85, 84), (92, 84), (87, 86), (94, 86), (90, 88), (92, 88), (91, 89), (93, 89), (121, 89), (99, 97), (101, 97), (113, 97), (99, 98), (106, 98), (101, 100), (108, 100), (103, 102), (110, 102), (106, 104), (108, 104), (107, 105), (109, 105), (121, 105), (113, 112), (115, 114), (122, 114), (117, 116), (124, 116), (119, 118), (126, 118), (121, 120), (122, 120), (124, 120)]
def r1sG : List Nat := [3, 5, 3, 5, 7, 11, 13, 11, 26, 42, 13, 15, 30, 46, 19, 21, 49, 19, 26, 21, 23, 30, 26, 27, 29, 57, 29, 30, 92, 35, 37, 49, 35, 42, 37, 39, 46, 42, 43, 45, 57, 45, 46, 108, 49, 51, 58, 53, 55, 62, 57, 58, 61, 62, 124, 67, 69, 67, 69, 71, 75, 77, 75, 90, 106, 77, 92, 108, 79, 94, 110, 83, 85, 113, 83, 90, 85, 92, 87, 94, 90, 92, 91, 93, 121, 99, 101, 113, 99, 106, 101, 108, 103, 110, 106, 108, 107, 109, 121, 113, 115, 122, 117, 124, 119, 126, 121, 122, 124]
def r2sG : List Nat := [1, 1, 2, 4, 6, 9, 9, 10, 10, 10, 12, 14, 14, 14, 17, 17, 17, 18, 18, 20, 22, 22, 24, 25, 25, 25, 28, 28, 28, 33, 33, 33, 34, 34, 36, 38, 38, 40, 41, 41, 41, 44, 44, 44, 48, 50, 50, 52, 54, 54, 56, 56, 60, 60, 60, 65, 65, 66, 68, 70, 73, 73, 74, 74, 74, 76, 76, 76, 78, 78, 78, 81, 81, 81, 82, 82, 84, 84, 86, 86, 88, 88, 89, 89, 89, 97, 97, 97, 98, 98, 100, 100, 102, 102, 104, 104, 105, 105, 105, 112, 114, 114, 116, 116, 118, 118, 120, 120, 120]
def mpG : Nat := 0x1fffffffffffffffffffffffffff
def pool6G : List Nat := [131354981368065]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 13
  | 5 => 161
  | 6 => 351
  | 7 => 601
  | 8 => 342
  | 9 => 27
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8b8f2b0e3153a4cd5b3329bab883b5f9afb4766954d822c8c4b7b678283881c71d729bf59b46ffa57225b4141b80fbb169a9165
  | 5, 0 => 0x53d52da7539e1f84539befca52ff4bed52db67ba527eb848524ac5b250b583da4d9cfedc4ceb12304c42881d4bc6a4ab4b916f394b81e74d46b13616464e3f98459e68a441e2326d41bae84e3ff34f4c3f4884343f2c3a073c3d1e363c0931cd3ba8fdab3acf86eb38f503e13872deb037faa48b371902103716b44e34a9d91e32a0b88431deac7a315294d4314f7eb42ea2bbe42c3ae7c02b02c6b726ddb312260696aa259c34cc2511a29b24d9f03c24a4d59421795317213b2ed51e9b97c61dc8efd11d4cd9421d2d34b61a3a5b4a18050d5216297ef91241c7cd10e0c78a102d56dd0d6089710d22e0910b68873e05be0368047ab55d01fb82b6003cb61a
  | 5, 1 => 0xb486f4ebb24d761db027b751ae400283ad514610abcb0435ab883b5fa7b9ced5a7099008a45283ada3f8f750a2cf2073a21488a1a210ca179f8353b59bdf4ad79a6d09f49708bb1c9564d15a934c12dd9216281691f725da915a20b29148db898f9715108f1ea82c8ecfb2178e48568c8e2cd04e8c5dd8eb8bf304358a9a1552871cb7a38532f8ed81682508805275db8009402f7c5bdd6378073585771fb23376a1a2e3758a705b738b76cc72e0bc6f708fe4d9708d2c6a7056d3ce6ef83fba6e64b9276df7318269d8d8b768337e08682fbc1665616f0164737220647246cc6189003b5f0fffcc5efd28ef5d7b579358341a09561b5b8c55d228b455346152
  | 5, 2 => 0xfff8fc62fe4c7029fd9ecf9afd6b12e1fcc90d44f7343eccf273ddd3f0b32aa8ee99a271ee148282e8027125e7389cbfe6f807b4e1833afee16ae075da04dc6cd95be16cd92efb52d206b3d0ceaa59f8cea72230cd911b6aca7d3789c779f9ffc4f8233cc4a3875bc03a5b90bf6f80cfbba85d9cba03877bb9743a2bb6b7127eb54cc94e
  | 6, 0 => 0x232ddb3422433207218167d91fd3246b1f95eb1c1f73b4001ec228c11e4f93111e2b64fc1d29e9031c887eef1b977ede190d96261854f0c917f6bf5a17aeb14d170eb777163c5c911556c8971353a68c1305e77911e9ae6c11bc563111b75b6b11569e8f1109384210dc52281047f39b0faca6a30f38bbe20e2c98760dc6bd170cc7a8590c23e3590b95907d0b6f78680b1fe2b00b18782e0b0109470ab00f2a0a174203091f3a600905a0d808d57d5d0891e0f9083555f70819924307ff224d069db0d8059ca2a00599b7b605172ff604ee6444043a86fc03a1ab330374c519035965db027a37a20229af0201fb82b601a0375f017e49d500a8849c0086150e
  | 6, 1 => 0x4f576c624ece41dc4e9ae83f4e36b64c4e2c07c74c2c66094be4ea2e4b95a2444b69f4b64a711b024a1b5994482e09b347cd286f477cdb394772fe7d4721b1af4490ecf94472ae94428ef48c42120a1a3fcde0f03f7d50303f5f3ff33eaf01263c8e03c73bf7f4cb3b9676733b3725e73b114912397fa3bd37fd3e163727b16b34f2403b34097a8333f544c5335f2d8833451aee32fdaed33298d10230d6b87e2f9b69452f4a5c322eda4a6a2db9bb202daf282f2d51ea342cefcb832c35395e2bd0682d2bce46582b02c6b72a1cdd2229bb993428ff0bed286aad602855ba2727fe3dd527ef7bca275e69d9273c862e26950835268a984625d2416c244a0c98
  | 6, 2 => 0x7a64705e79befaa7798d5e437928ac1c7910519377d2b72c770c27bf73ea750c73c048f97375b4ec727cddc1722a203271a401e671020dda70b9d6af70ada2a17094095f706a8ec56f6beb316e9dae606d6b9b2d6c50ef856c00b2156ba1e36869d8d8b7676c14fc673539ea6682e7fd65e67b666583939a651550b26484aa1162a2198a61094ac960e8fae560b30b41602f02255f27f00b5efaa1095ef58f045e943c8e5e0cd01e5d498ba25d3c52a35cbef9715c79585a5c2e24445bfc9dec5b6f63755a833d865a41f0c759e0bd64593f708958ac727058341a0957dfccae568cf73555eabcaa55e3830b54da8b8c54b2104e51fca94e5091d2514fe1fe93
  | 6, 3 => 0xac91f3bdac8447f9abf3df6caad586e4aa8e1345a9ef601ba8665d49a8042aa4a7a04abea6481acda61b8e5ea4cdd443a45283ada239ec02a1657bfa9fe0d4de9fd03a229f4c76519f12e7489e93e7289dc9d6909d3934889d2686369ce7303f9ccbb2049a9c9d9599b4e6a2987dbc0697e22738979e6d80951083ff92c5c735927947cf91b018088e0b42c28dc8b2628d7f7f8a8d7d17c28cdb9e198bff38ff8bf833ab894ff5cc880fba2987fc54a487c5dc2b8503e13b8369290f835527ed83477a2882e6cf4581a949c1806125538017f27b7f7fabbe7f60a06b7f4532ae7e4b4a1b7e35f8b97dfb966e7dc325a37da16b587d8fdf547c6af5b27b61e3b6
  | 6, 4 => 0xe336e057e306ac18e1e52835e16ae075e0fcdc45e01c21f1df992baadf43e29bdc1f9799dc0c6786da7c7749da55f295d9be20edd7bd5d3dd6d1ab25d610cdfcd511ab82d3f8d954d3aea2ebd39d96d4d35a50d1cfa015a9ceac47dbcd4dae33cd14ea3acd122830ccbcdf21cc5693decb6129a8caf969b3ca53b30ec98802eac8f4efd2c85e2c0dc6e639f4c49568e0c44f99bbc2b146b3c263b03ec20e2109c1bc1cc0c0cfce1ac0c8c239bfaa9b21bd91dca4bca64e8dbc7f615abbca430fbb4571cbba03877bb9a7704ab99345f8b96c66bcb92986fdb6eafe19b64108e4b5b1724eb47c2549b267d858b0e3cb31b0cd202cb078cd7aafaa7e70aecd0909
  | 6, 5 => 0xffedf317ffe1fe04fe767000fe122b3bfd9ecf9afd7abbeffc3daac1fc17b7eaf98c09cef92e7159f7f98656f72cfa27f2c5873befaaac33efa3322cef3384dbee899545eb7a9ec5eb4cbab6eaa4bd0bea80d8d8ea4398d8e9f036d0e987c03ce8301b33e7389cbfe5ff3ff5e4695acae4690b11e44a4ddfe3e7f93b
  | 7, 0 => 0x166030cc15f0bb39156896c1155681451546dc7614d2674613d6764c139d02e913878ed212fdd98c125130c2117e668611646bc5114ef781114b95441129b4bb10fb50760ff450c10fdba6720fad786c0fab1de90eee0ab80e150fb00d6fc8200d4d055b0d332b7f0cfbb5f60cd661dd0c8c19630bfe21200b93d92c0afd52620a6028130a3902170a35e04f0a15f3e709ec8617097cea9c0932ec6308c85770085313bf08397a7d080a374607b4a9cb07a040240794bd6307115c4f06831b44061fc4200591c4670563dda104d04f7504a0aa31045ad59204107b140347548602672d60025d3194024c98df0249834b01c0a2e7017e49d50170ff4900ffc2f1
  | 7, 1 => 0x3178ab47316cf70f2f6365902f2ce4cc2ea612b62ea2529b2cf5210b2cd3970b2c5edd722bb7946e2a9d14172a1eb8ed29c99296293cc1c129018c1128992fa027e49961276891f82757fe6826bde4b625716239252288e0247db3ba239da4c922b84d1c2294191922324d6c220c733d21d3c5fa21818d0420ef1be120b4ed75205f1cf51fe298bf1fba2ef91f6b4d491ee7482a1ee5f3951ec295651e084ac21d9019571d44e4c11ccd1a951c8e841f1c6f07e31c3b05ca1c1b4f211be51b771b7574581aeceb461a2f70fa1a0290a4199a189d197734701935201219011df918ba0559182e0b5d1827dd85180b5bb71806967117bd63991771e3811739aab6
  | 7, 2 => 0x4cdbd53a4cbe08404c9572374b6bad354b13d9c649970542481e3e9847b1b976471f2c504624709c45cdce36446036eb4429b917438dfe464342e753426320434131d7c840f90b7240cc913640c25cdf406cbef2405e5a713f90b02b3f8284143f66c3a93edfd4b83eb2ee9e3eaf8c613e4910f33e38fa333dcec4d33dc0ff7c3da1925e3d57ec1e3c2f78333bf7f4cb3be7ddd23b7906cd39ef9572395d73d2395be00239529d45390aed1838f7d04938ef14a438452399373b2c483698b3b83648cb9a36233708356f47ae354c267034dea5a634cbf754348ca15d347febe2336504273346cabc33234393328181fc32699c3932420eb33229ed3631b38147
  | 7, 3 => 0x62b01d8d6284f4e462209dc1621bbf00613fa0c060b50e8f601fdef660039d2b5fe579195fac0b8c5f62d8b45f5e41165f150e3e5ec75ceb5cc9d68f5c283b275bf685265bf3cfaa5be9bf4c5b026d0f5a968c415a56b7d15a09215c59ff99ab59a704a35956dee758d0a0aa589dbf2d589860b058753f3858010b3457500c3f56d5a86356b4bc8f566d1cd255cc3bc95568822a5548907e55374dc25428944e54091a8c5406d17553e2c52953be1ef9539bc092530a33db52eae2e9524136d651fcb45e5194edea5138b716512b831d50cef81b504c60714fdeef984ececa0b4e906f374e1cfbd54e03728f4dece3b94deba5f44deb8f024d56e36c4d0d4c4c
  | 7, 4 => 0x7c0ecbe87befbefd7ae8fca07a04f53f79e783ce7959983a7910519378d64f7c78a24d63782a745a77e08a2a77a1ec97779190027672f2df75e24c3e75afbe7d75a54e8e758df98c744af4ec72be9fe87266ecf6725cb80171c42e087063e139704f65bd6fe6b1e46fd55a546f15d29a6e7d88a06e7d2a636e295eb96db63f1a6d6a49596cb71ca06c0251666be0dfb36bd795376ba5a53a6b9f92f46b60f4c16b32bbf06a31dc9469ea68f5695fa92f68e0f9be68afb55267fb20c5679d80696760805466f01cdb66a2d9a9668803276651b8f96629239b660fb27b660f9d7e65cc2a05655712d964ba5b5864b2fce3647c582d63fc04fc63acc2b7639ec264
  | 7, 5 => 0x98640f4297d00e1e97acbdb197876f2296c5a9eb96905e249651628e961e062a955f17e293c53f1393a9f4c292a8f0ed91bec780918e143a917594a890d264e29062e7d58fe170df8f8c27d08eed81818dc897df8dab6a4f8da15e9c8d9813808cf93f138c53eb798bdc0dc58b47615b8b22f7b48b2028188b1a20ba8a9595e787e64047875bae1687501d518748a34a86f2950e86a89dff864267b3862f06638532f8ed84ba33098496e31e848f9194842b7a7b8387c25f83174b8c82f22bd48279e3d0825fd13681f1ab8c81ba4da88185127c8122161680b0623380980f6f802fc3ba7fd58c517dc6b32f7da4b1137d5e54427cc9de777c716c6f7c7112d0
  | 7, 6 => 0xb1bccfd2b12ddc4fb0fb069db07990e8b0708975afa095e0af102889ae842863ae295431ade1cdafadc0bf04adaef2d6ac9d4b7eac7561dfac5708ebac34a959abfa3fc2aba17a17ab3bbbaeaa07e56ea961c74fa95ccc89a89574a1a891ac12a890d603a8672d85a817e59ba7d2f4cea768ec5ca5c41861a5a7ad7da46d1977a4497af1a4424806a3fe465ba3d6e9fca2d4b0bba28b022ba2558048a1c11182a06a4b90a0537a37a01f16fa9ef5815a9e8729b19df28d6e9d1992669cdcc2dd9cbca1149c744ad69b471c519b1a36379b02a3d69affa0769afed6f99ab0588c9a5a1d3399a0f3d499895715996d5c56995bc4f1993a630599360fdc991a769d
  | 7, 7 => 0xcf96f108ceef7ed1cecd2289ce8706cace5fe8f6ce3ec117cdd53e1bcdb77154cd660063ccf20270ccbc21a0cc97b159cb6129a8cb049ea6caea8c0ccaaf67a4ca7d8983c9e8694bc9ba5a53c8d9b0efc82302adc60939eac5d9c776c5498051c4c86879c377cd4bc2906b34c1c24e40c0fd4ca2c047c27ec01bb681bfc77b96bf365e0bbea24833be3a7953be300964be20855cbdd75284bc865175bc6e8374bc6501cbbb9f4ed8bb561c00bb346a95bb167fe5bad34c52bab069ccb9e8a325b8656707b81c342fb7a5bcfab7789589b72d0294b6410378b55bb435b4557887b42df00db41c3e82b3823670b33ceffcb2da7db1b2c31e27b202cd8ab1f388b1
  | 7, 8 => 0xf2f92d24f189779af0af8180f09c7637f08ac9bdef7869e9ed88f429ed6a09b3ed4b5bdbec53ead0eb2cbddde9aa969be87a7702e837436fe806f20be7e61875e7876fb1e7289e1ce6fcdd80e57930bde4ed39a5e4dbbbece40f66dfe38a5b4ce33b1362e28c4cdce1bcb766e03e74cee0277a65dfd37ad1df224c57dec722cdddb4360bdd048cfddcf1666fdca3a57fdb2d59dedb12e9f3daa84752da412c30da3465aad969bdaed8ac235ad722c14ed6413dfed616b9e6d60f97a1d5f30b0dd5dac71ad5723b89d52ac7ead49a3faed46da0e1d40bad95d30007ded2a0df49d27d0784d2266466d219092ad1ad720ed1623d78d1083d4ed0b02092d038a7d8
  | 7, 9 => 0xfedaab08fe7764c9fe28591bfdcab722fcbac1d0fc5978d2fb93dd83fb763187fb244aa9fae56269f9bb77dff923a70bf8d00629f81bf5def74c6068f639adacf616136bf5961e58f586f9caf55246cef52da651f417d57ff3d39562f37799e5f329fba9
  | 8, 0 => 0x24159b892406283b22dc08b3220c733d214e365b211ed8781f598dcd1de7d8d11d29cf891cd86a0b1b7a5e6c1a69146e1a1f54ee1a05425419adf71319532120194af0fa19056fde18d249fc168f19c11651137814e4c63814643699137f559c13172ba712f6841612afea60128e6dbe12034bf411aa665d10fb98ac100673930ff450c10fd78a7a0fab1de90f3ac6df0f0eb80d0d552f9b0d4abfac0d3268a60c5d09e50b0609310ab35a530a7b81a90a1fa6d608f35af207fa4b25078c2302072f7f9a06e49bf7069910f8050fba770480527b04802b8e0417da74039fa6b5030b9f2e02c61e3b029f3d0300e34df100ddf2a300cfb35b0028e6e6002734cd
  | 8, 1 => 0x50b290c550675c2f4f3dc68f4f23b3f54ea4dd984d8d1a604d2508124cbd84ea4cbc900b4c197ce34999d4f84982a83a4881287347fcc98a4747e7a8466966fb45e81771455463f4454ab35b44c2a65444a1f91243f310de4291700b4273a13c416b83fa40bb73743f0e5d7a3ac240543a2319be39423b8e392c4c5d357fa90235758c3a353ad8eb349376b73415ef4933c66001333a7a1732a511943255c9aa321af5983194b8c530f8a76830f503c12f407caf2ee480802e1d54c32dbc729b2cb9b1a42c07c3d52b7606152a2fc9032a134ad929cf964b29c14690298a64c9281f5435279214552740100c266e0b13258b089324ebbc0224e530ff24582c84
  | 8, 2 => 0x7433b9e773effae7739aba4d737e3fee72b85b1172aeaa7872533f0b711983c970c409cc709007b36ffad12e6ea32dac6ddf9bf86dbc2b046ce1db266ccba2d86c3fb0cc6b6945db6aad1ab56a50845a69be7a4869a020e9696c7d4d67c38335673c622666a632ab66a00faf668492776673a3f365a3f96a658d4dec6589e6d0657e3cb16566bcb9653f8376650b7181646192be6322c2e662d2117961c4ca0961aab76f615fcb7160f9e00960de9ed760c1d61d607f220d5fe8db155f4393855ec4e5225df314645dd1ec855d9313835ccd19515c99a7b05c09abb45be9bf4c5ab1743c590f5ba358d9d417559dd18c54faa4b6547a381d53064a7252d9dbb3
  | 8, 3 => 0xadfc068cadb40031ad2b887fac70e75eac5d42a3ac0707d9ac03c689ab8dad2dab2aaa4ca923d7a4a8249728a7d6ccb2a6132c8fa2a2c380a2059931a0953c5ea02f27be9fc0af1e9fa8003b9d5ec7469d5b548d9c2c93259a6fb15599f209fd9980045f98a02c3397a009e0971b78fa96d0746a96bfd52d95beaa369575775e93d785fd93bd73639307f08792eddded91564f799086ba038e2780a48d7d2b808d4cd2328cf9d90f8bf9ac1f870d60aa86ca8c498655e290863dcb34847d64f583f95bee83a757a58059a2527fdacc907e29b6107be06ce07a72d5957a4a86af776da1b87703944876b4b50676517f1f75e51f907506df3b748f851c748c1881
  | 8, 4 => 0xe7f1d18fe60659a2e5b3348ae5039f0ae4ee52bee39c45fae1b53c44e1b418c1dfbd8b23df9c6344df752a01def13f23deea97d0de19c3cddd4a2e57da37531cd980a4dad967bda6d63dc9fbd5ee8211d44daf35d303e22ad2ef6187d0cad57ccf7e006acf2bfc21cde3f3a2cc72b8d1cb9ed109cb4cccc0cb0a7545c6ac745fc423cc4ac401c7bcc31a71ffc1809138c16f03b4c01f313fbf8a0a7fbf64b0b0bf0c9503be9151c1be46a967be3cff8dbdb80d55bdb4ab18bd9dfabbbbbd219dbb73ec4eba7e2584ba5dd02cb917cd8fb91526ddb8c5c946b7fcef00b7054faab458c049b36f1e86b3294770b2840b19b1c03c6db0ede802afe6373aafb0ccd5
  | 8, 5 => 0xff42f187fdb18cfdfcfc83f7fce1f787fcdb4e29fb443382f616136bf4d53b27f4a87c20f2d80fa1f2721ab8f1ba713ef0c94cbff08bbb4aeed3e918ecee019cec708c20eb9a0147ea37daa7e955a311e90c618ae8ed1c5b
  | 9, 0 => 0xf4ea3e47e5ab5162e4dbbbecc56e85b2c2f82f95be137c31b777c4cfb398956ea11191f485e9baae7be7163e7b9511f56bf320536aa615615c4f4d0e586cdc5d4d8b8bdc4328eb013dd5d1c13d421e442a92cbe415d59321120d0f3e11f2fca40f8bd8ba0c51f0e90542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff000000ff00ff00ff000000fcfcfcfcfcfcfcfcececececececececffffff0000000000ffffcc0000000000ff000000ff000000cc000000cc000000ffff000000000000ffff000000000000fcfcfcfcfcfcfcfcfcfcfcfcfcfcfcfcff00ff00ff000000cc00cc00cc000000aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
  | 0, 1 => 0xffffff0000000000ffffff0000000000ff000000ff000000ff000000ff00000003570357035703571357135713571357ffff0000ffff0000ffff0000ffff0000ffaaffaa00000000ffaaffaa00000000ffffffff00000000ffffffff00000000fca8fca8fca8fca8eca8eca8eca8eca80000ffff0000ffff0000ffff0000ffff
  | 0, 2 => 0xff00ff00ff00ff00cc00cc00cc00cc0000000000ffffffff00000000ffffffff55555555555555555555555555555555feaafeaafeaafeaaeeaaeeaaeeaaeeaaa8a8a8a8a8a8a8a8a8a8a8a8a8a8a8a8ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000ffaa0000eeaa0000eeaa0000ffaaffaa00000000eeaaeeaa00000000
  | 0, 3 => 0xf0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a003ff03ff03ff03ff13ff13ff13ff13ff03030303030303030303030303030303ffffffff00000000ffaaffaa00000000ff00ff00ff00ff00ff00ff00ff00ff000303030303030303131313131313131300ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff00ee00ee00ee00ee00
  | 0, 4 => 0xaaaaaaaa00000000aaaaaaaa00000000ffffffffffffffffaaaaaaaaaaaaaaaaffaaffaaffaaffaaffaaffaaffaaffaaaaaaaaaaa8a8a8a8aaaaaaaaa8a8a8a8ffaaffaaffaaffaaeeaaeeaaeeaaeeaafcecfcecfcecfcececececececececec00fc00fc00fc00fc30fc30fc30fc30fccccccccccccccccccccccccccccccccc
  | 0, 5 => 0xffff0000ffff0000cccc0000cccc0000ffff0000ff000000ffff0000ff000000ff00ff0000000000ff00ff0000000000ffffffffffffffffccccccccccccccccffaaffaaffaaffaacc88cc88cc88cc88ff03ff03ff03ff03ff13ff13ff13ff13fc00fc00fc00fc00ec00ec00ec00ec00ffffffffaaaaaaaaffffffffaaaaaaaa
  | 0, 6 => 0xff00ff0000000000cc00cc0000000000ffffff00ffffff00ffffcc00ffffcc00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000eeee0000eeee0000fcfcfcfcfcfcfcfcecfcecfcecfcecfcaaffaaffaaffaaffaaffaaffaaffaaffaa00aa00aa00aa00aa00aa00aa00aa00ffffffff00000000ffffcccc00000000
  | 0, 7 => 0x550055005500550055005500550055ffaaff00ffaaff00eeaacc00eeaacc00ff00ff00fc00fc00ff00ff00ec00ec00fffffffffcfcfcfcfffffffffcfcfcfcfcfcfcfc00000000fcfcfcfc00000000fefefefe00000000fefefefe00000000aa00aa00aa00aa008800880088008800ffff0000ff000000ffff0000cc000000
  | 0, 8 => 0x3570357035703570357035703570357fca8fca8fca8fca8fca8fca8fca8fca800550055005500553377337733773377aaffaaffaaffaaffbbffbbffbbffbbffff00ff00fc00fc00cc00cc00cc00cc00fcf8fcf8fcf8fcf8eca8eca8eca8eca8ffa8ffa8ffa8ffa8ffa8ffa8ffa8ffa800fc00fc00fc00fc00ec00ec00ec00ec
  | 0, 9 => 0xfefefefefefefefeeeeeeeeeeeeeeeeeaaaaaaaaaaaaaaaa8888888888888888ffaaffaaff00ff00cc88cc88cc00cc0000ff00ff00ff00ff11ff11ff11ff11ffffffffffffff0000cccccccccccc000000ff00ff00ff00ff33ff33ff33ff33ffffffffffffff0000ffffffffffff0000ffffa8a8ffffa8a8ffffa8a8ffffa8a8
  | 0, 10 => 0xffaaffaaff00ff00ffaaffaaff00ff00fefe0000fefe0000eeee0000eeee0000fefefefefefefefefefefefefefefefefffffcfcfffffcfcffffececffffececfcfc0000fcfc0000ecec0000ecec0000fffffcfc00000000fffffcfc00000000fffcfffcfffcfffcffecffecffecffec55005500550055005500550055005500
  | 0, 11 => 0xfffffcfcffff0000fffffcfcffff000000550055005500551155115511551155fffffffffcfc0000ffffffffecec0000fcfcfcfcfcfcfcfceca8eca8eca8eca8ffffffff00000000eeeeeeee00000000ff00ff00ff00ff00ee00cc00ee00cc00ffff0000ffff0000ffff0000cccc0000ffa8ffa8ffa8ffa8eca8eca8eca8eca8
  | 0, 12 => 0xfcecfcecfcecfcecfcecfcecfcecfcecff03ff03ff03ff03cc00cc00cc00cc00fe00fe00fe00fe00ee00ee00ee00ee00feaafeaafeaafeaafeaafeaafeaafeaaffffaaaaffffaaaaffffaaaaffffaaaaaaaa0000aaaa0000aaaa0000aaaa0000fcfcfcfcfcfcfcfca8a8a8a8a8a8a8a8fca8fca8fca8fca8cc88cc88cc88cc88
  | 0, 13 => 0xfffffcfc00000000ffffecec00000000ff03ff03ff03ff03cf03cf03cf03cf0355005500550055004400440044004400feaafeaafeaafeaacc88cc88cc88cc88ffa8ffa8ffa8ffa8cc88cc88cc88cc88ffffff00ffffff00ffffff00ffffff00ffffffffffffffffeeeeeeeeeeeeeeeefc00fc00fc00fc00fc00fc00fc00fc00
  | 0, 14 => 0xaaaaa8a8aaaaa8a8aaaaa8a8aaaaa8a8fafafafafafafafac8c8c8c8c8c8c8c8eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0000fcfc0000ffff0000fcfc000033333333333333333333333333333333ffffffffffffffff000000000000000000000000000000003333333333333333
  | 0, 15 => 0xff00ff00ff00ff00ff00ff00cc00cc00f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0cc88cc88cc88cc88cc88cc88cc88cc88ffffffffccccccccffffffffcccccccc000000ffffffffff000000ffffffffffffff0000ffff0000ffaa0000ffaa0000ffffffffff00ff00ffffffffcc00cc00ffffffffff00ff00ffffffffff00ff00
  | 1, 0 => 0xffffffffffffffffffffffffccccccccff00ff00ff00ff00ff33ff33ff33ff33ff00ff0000ff00ffff00ff0000ff00fff0a0f0a0f0a0f0a0e0a0e0a0e0a0e0a0fffffffff0f0f0f0fffffffff0f0f0f0fff0fff0fff0fff0ccc0ccc0ccc0ccc0ffffffffff00ff00cccccccccc00cc00f0f0f0f0f0f0f0f0a0f0a0f0a0f0a0f0
  | 1, 1 => 0xfcfcfcfc00000000ecececec00000000fffffffffcfc0000fffffffffcfc0000ffffffaa00000000ffffffaa0000000055aa55aa55aa55aa55aa55aa55aa55aaffffffff00000000aaaaaaaa00000000ffffffffffffffffccffccffccffccffaaaaaaaaaaaaaaaabbbbbbbbbbbbbbbbffff0000f0f00000ffff0000f0f00000
  | 1, 2 => 0xffaaff00ffaaff00cc88cc00cc88cc00fffff0f0f0f0f0f0fffff0f0f0f0f0f0fff0fff0fff0fff0fff0fff0fff0fff0aa55aa55aa55aa55aa55aa55aa55aa55fefe0000fefe0000fefe0000fefe000003030303030303035757575757575757f0f0f0f0f0f0f0f0e0e0e0e0e0e0e0e0fffcfffcfffcfffcfffcfffcfffcfffc
  | 1, 3 => 0xaaaaaaaa55555555aaaaaaaa5555555500000000000000005555555555555555ffaaffaaffaa0000ffaaffaaffaa0000fcfc0000fcfc0000fcfc0000fcfc000000ff00ff00ff00ff00cc00cc00cc00cc00000000000000001111111111111111ffffffffffffffffee00ee00ee00ee00ff03ff03ff03ff03ff03ff03ff03ff03
  | 1, 4 => 0xffccffccffccffccffccffccffccffccfc00fc00fc00fc00cc00cc00cc00cc00ff00ff00ff00aa00ff00ff00ff00aa00ff00ff00ff00ff00aa00aa00aa00aa00fafafafafafafafafafafafafafafafaffffccccccccccccffffccccccccccccffffffffffffffffffffaaaaffffaaaa03ff03ff03ff03ff03ff03ff03ff03ff
  | 1, 5 => 0xffffffffffffffffffccffccffccffccffffffffffffffffeecceecceecceeccffccffccffccffcceecceecceecceeccffff0000cccc0000ffff0000cccc0000fe00fe00fe00fe00fe00fe00fe00fe0000550055ffffffff00550055ffffffffffff00000000ffffffff00000000fffffffffcfcfffffcfcfffffcfcfffffcfc
  | 1, 6 => 0xffaaffaaffaaffaaff88ff88ff88ff88ffaaffaaffaaaaaaffaaffaaffaaaaaacccccccccccccccccc88cc88cc88cc8800fc00fc00fc00fc00fc00fc00fc00fcff00ff00fc00fc00ff00ff00fc00fc005555555555555555444444444444444400000000000000003300330033003300ffffffffffffffffffaaffaaffaaffaa
  | 1, 7 => 0xff000000ff000000ff000000ff0000ffaaff00ffaaff00ffaaff00ffaaff00ececececececececececececececececffffffffffffffffffffccccffffccccfffffffff0f0f0f0ccccccccc0c0c0c0fff0fff0fff0fff0fcf0fcf0fcf0fcf0ffffffffffffffffeeeeeeeecccccccc00ff00ff00ffffff00ff00ff00ffffff
  | 1, 8 => 0xfffff0f0fffff0f0fffff0f0fffff0f033223322332233223322332233223322ffffffffffffffffffffffffaaaaaaaaffff000055550000ffff000055550000ffffffffffffffff00ff00ff00ff00ffff00ff0055005500ff00ff0055005500ffffffffffffffffaaaa0000aaaa0000ffff00ffffff00ffffff00ffffff00ff
  | 1, 9 => 0xeeeeeeeecccccccceeeeeeeeccccccccffffffffffffaaaaffffffffffffaaaaffffffffffffffffaa88aa88aa88aa88ffffffffffffffff000000000000ffffff00fc00ff00fc00ff00fc00ff00fc00ffaaffaaffa0ffa0ffaaffaaffa0ffa0ccccccccccccccccddddddddddddddddfff0fff0fff0fff0aaa0aaa0aaa0aaa0
  | 1, 10 => 0xffffffffffffffffaaaaaaaa00000000ff00ff00ffaaffaaff00ff00ffaaffaaffff0000ffff00ffffff0000ffff00ffffffffffffffffff00ff00ff00000000ffff5555ffff0000ffff5555ffff0000fffa0000fffa0000fffa0000fffa000011111111111111111111111111111111f500f500f500f500f500f500f500f500
  | 1, 11 => 0xffaaffaa00000000ffaaffaaffff5555ffff5555ffff5555ffff555555550000555500005555000055550000ff00ff00ff00ff00ff00cc00ff00cc00ffffffffffffffffaa00aa00aa00aa000000ffff0000ff000000ffff0000ff00cccccc88cccccc88cccccc88cccccc88ffffffffffffffffaaa0aaa0aaa0aaa0
  | 1, 12 => 0xff00ff00ff00ffffff00ff00ff00ffffffffffffffffffffa8a8a8a8a8a8a8a80000ffaa0000ffaa0000ffaa0000ffaaffffffffffffffffaaffaaffaaffaafffffffffffffffffffcfcfcfcfcfcfcfc00005555000055550000555500005555ffff0000ffff0000aaaa0000aaaa0000ffffffff00000000cccccccc00000000
  | 1, 13 => 0xffffffffffffffffaaaaaa00aaaaaa00ff00ff00ff00f000ff00ff00ff00f000ffffffffffffffff00000000aaaaaaaaffffffffffffffff000f000f000f000fffffffffffffffff0303030303030303ffffffffffffffff0033003300330033ffffffffffffffff0055005500550055f0f0f0f0f0f0f0f0f5f5f5f5f5f5f5f5
  | 1, 14 => 0xffff0055ffff0055ffff0055ffff0055ffffffffffffffffaaaaa0a0aaaaa0a0ffaaff88ffaaff88ffaaff88ffaaff88aaaa8888aaaa8888aaaa8888aaaa8888ffffffffffffffff00aa00aa00aa00aaccddccddccddccddccddccddccddccddffffffffffff0000aaaaaaaaaaaa0000aa88aa88aa88aa88aa88aa88aa88aa88
  | 1, 15 => 0xffaa0000ff000000ffaa0000ff000000dd00dd00dd00dd00dd00dd00dd00dd000f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0accffccffccffccffccffccffccffccffffffffff00550055ffffffff00550055ff00ffaaff00ffaaff00ffaaff00ffaaff55ff55ff55ff55ff55ff55ff55ff55ff005500ff005500ff005500ff005500
  | 2, 0 => 0xffffffffff00ff00aaaaaaaaaa00aa00ff00ff00ff00ff00fc00fc00fc00fc00f0f5f0f5f0f5f0f5f0f5f0f5f0f5f0f5ffffffffffffffff0505050505050505ffffffffffffffff0000000000ff00ffffffffffff000000ffffffffff000000ffffffffffffffffaaaaaaaa88888888eecceecceecceecceecceecceecceecc
  | 2, 1 => 0x55ff55ff55ff55ffffffffffffffffff000000000f0f0f0fffffffaaffffffaaffffffaaffffffaaffff0000ffffaaaaffff0000ffffaaaaaaaaa0a0aaaaa0a0aaaaa0a0aaaaa0a0fffffffff0f0f0f0aaaaaaaaa0a0a0a0aaff00ffaaff00ffaaff00ffaaff00ffccc8ccc8ccc8ccc8ccc8ccc8ccc8ccc8
  | 2, 2 => 0xffccffccffccffccaa88aa88aa88aa88ee00ee00ee00ee00ee00ee00ee00ee00aaaaaaaaaa00aa00aaaaaaaaaa00aa00005500ff005500ff005500ff005500fff0f0f0a0f0f0f0a0f0f0f0a0f0f0f0a00f0f0f0f0f0f0f0f0a0a0a0a0a0a0a0a000000ff000000ff000000ff000000ff55ff55ff55ff55ff55ff55ff55ff55ff
  | 2, 3 => 0xffffccccffffccccffffccccffffcccc0000000000000000550055005500550000ff00ff00ff00ff55ff55ff55ff55fff0e0f0e0f0e0f0e0f0e0f0e0f0e0f0e0ff00ff00ff00cc00ff00ff00ff00cc0000ff00ff00ff000000ff00ff00ff0000ffee0000ffee0000ffee0000ffee0000ffaaffaaffaaff00ffaaffaaffaaff00
  | 2, 4 => 0xffff000000000000ffff00000000ffaaaaaaffaaaaaaffaaaaaaffaaaaaa00003333000033330000333300003333ffffaa00ffffaa00ffffaa00ffffaa00ffffffffffffffffaaaaaaaaaaaa0000000000000000ffff000000000000ffff00aa00aa00aa00aa00aa00aa00aa00aaaaa0aaa0aaa0aaa0aaa0aaa0aaa0aaa0
  | 2, 5 => 0x555555550000000055555555f0fff0fff0fff0fff0fff0fff0fff0ff000000000f0f0f0f000000000f0f0f0ffafafafaf0f0f0f0fafafafaf0f0f0f0ffffffccffffffccffffffccffffffccffffffffeeeeeeeeffffffffeeeeeeee0000aaaa0000aaaa0000aaaa0000aaaaeeeecccceeeecccceeeecccceeeecccc
  | 2, 6 => 0xfffffffffff0fff0fffffffffff0fff0ffeeffeeffeeffeeffeeffeeffeeffeefff0fff0f0f0f0f0fff0fff0f0f0f0f0aaaaaa00aaaaaa00aaaaaa00aaaaaa00f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5f5ffccccccffccccccffccccccffccccccaaaaaaaa88888888aaaaaaaa88888888000f000f000f000f000f000f000f000f
  | 2, 7 => 0xaaaaaaaaa0a0a0a0aaaaaaaaa0a0a0a0ffffffffffffccccffffffffffffcccc00000000aaaaaaaa00000000aaaaaaaa00ff00ff0000000000ff00ff00000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaaff00f000ff00f000ff00f000ff00f00005050505050505050505050505050505dddddddddddddddddddddddddddddddd
  | 2, 8 => 0xff00ff00cc00cc00ff00ff00cc00cc00ffffffffffffff00ffffffffffffff00ffffaaaaffff0000ffffaaaaffff0000fffffffffafafafafffffffffafafafaff00ff00aa00aa00ff00ff00aa00aa0000330033003300330033003300330033fffafffafffafffafffafffafffafffa0000ff000000ff000000ff000000ff00
  | 2, 9 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000fffffffffffff0f0fffffffffffff0f0fffffffffffffffffafafafafafafafafaf0faf0faf0faf0faf0faf0faf0faf0ffffff00ff00ff00ffffff00ff00ff00fa00fa00fa00fa00fa00fa00fa00fa00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x5030121540503028134058480c004050301200401040220040604012004078380c00405030000d40602c1200405024000840181c0c00402808080040180802004
  | 5, 0, 0 => 0x503054060028281806148554500c0d8184ea0a060244c0050500846000428284a12030014140c0105c48a0a0608c4400505030040010a82c24200007d4140c030003ca0a0b8003a08506070360600282818000d0654140c0106000a020b80010165
  | 5, 0, 1 => 0x1a84022200028281825000694140c0d82400a0a010d030005170b440000fa82818220b8014140c1281800a0a060cc64005050300c170028281825030c543606000202ca300d8085e0050503054000d283c18020b80145c2d010b000a0a0600856155
  | 5, 0, 2 => 0x50304a420028281823000754140c2081800a0a060180040505030042900282818020c0554140c030007ea0a060087c005050307a0600282818060a8654780c1d85c00a0c1d0082e0050503004231ca8e06a201b8014140c0d81848a0a1b00808005
  | 5, 0, 3 => 0x503004232728300423080014140c0113400a0a06008004c50186c044b002828040025021492030105c00a0a240082e00505030580023a8281846158014140c010008aa0a060d41200505030044400283016020b8014140c0110c00a0f0606c0c005
  | 5, 0, 4 => 0x50300c0900281418020b8014140c0108c00a0a060940c15505118580004282818550b84d414540d94c00a0a060084631505030040100282836000d0214a40c0105c00a0a06144520050506c0c000428281806001414140c030c800a0a0606c9e135
  | 5, 0, 5 => 0xd808b63400282818020b80140607010b000a0c059185800505030045a002828180025075414590105c00a490186c0c00505030122c002828901b030014140c0116000a0a0615c0c005050082e150428283656030014180b0d81800a0c010402e005
  | 5, 0, 6 => 0x50302e150ea82818641604d4141b0305410a0a060182a5050518c04173128281823048014140c0c000c2a0a06008c0005050085600042828be020b80140607100003ea0a030a4000850503004002f2974181b030014140c0a01800a0a0606cb8005
  | 5, 0, 7 => 0x50086817002828182504801414020c00010a031a880020050503012170028280c000c8214000a060240080c05808560050503004230aa8281802001294140c3401800a0a060600c00505030ce170028281807030014140c330003aa0a061940c005
  | 5, 0, 8 => 0x50940c000429bc181b030014140c1980032a0a060a400615050300409002828186e000754140c0119800a0a06024400050503036420028281802001b54140c011b000a0a06008d6005050308c2c002828182b000754146a0701800a0a06118d2005
  | 5, 0, 9 => 0x5030ce2b0028281806000654140c01054daa0a06118c0005050308c2c0aa8281802370014140c2305c00a0a060a4001350503036150d28281846001c14140c0d8182aa0a060a4001a50503004152528281802158014140c0c0003aa0a0d8d00c005
  | 5, 0, 10 => 0xb0900858005
  | 6, 0, 0 => 0x60d420200b80180a0c1a8802e006050304000308658140c0d808ec0060503004680b8018140c0d9d40c0060506c04341600181425010b0000860503004171b8018140c1005c2a74606080001f0c8598000a0600830005051cc3602160018140c1a88c400060503036061005585c2d1a800e4716
  | 6, 0, 1 => 0x50303602348558140c231d4007163e028181b030018140c011a058156070d440003d9c58147a0d880001f63c8306a201b8018140c0105c00396050300435118018140c0186c0c0063c0305a200007d818351000094166050308c200a9c5814351005c2a086050303602161dd814121a8802e006
  | 6, 0, 2 => 0x50300c20000658140c0105c00086050b86a200b8018140c420802e0064182818020b801814630606c0c006050303602410018140c0d80902006058480420001c58141b1a080001f60509440000f8218147e3e80010716051646a200b8018140c100010019605030fe02160018140c3f1f44c006
  | 6, 0, 3 => 0x50300469000658140c012280019605030402b001d18140c0d8091200605030362600069910071a880007160d8d4b6341000190e0a060082e0060606c04692d801818021605c00166050310c02001c18182505808580060181c6a2c100018140c341d426716062146a20001c58140c1a96840006
  | 6, 0, 4 => 0x50304a7d0007d8140c010bc2e006000281825030014140c0d808004a60518c6a200b9898182505880001f60602cfc7d001c58140c1605c001d64703036021600191a121a88000716050306a20461c581435100ac00086050305a020b8018140c0105c004e6050306a20001798140c0d818008b6
  | 6, 0, 5 => 0x503004231600192c071a8800071605030fc20158018000a0105c00085050312a020b8018140c1288000616170b40420001c58140c1a881287160506d260216001814351184440006050303620002498141b1a244400060503120020b8018140c128b0001d6050303606478018600c0d80858006
  | 6, 0, 6 => 0x50300435001298140c12818400060503036024c8018140c0c08000746050303646160018140c0d8082a7060602c6a20158018140c1a88c4015605031302c000758140c1a880004a605030369110055816121a8804c006050303606000218140c1a8812e0060584840003a1c58140c0105c00316
  | 6, 0, 7 => 0xd8085800040598140c030a44c00601a746a20001c581e0e1a8b0400060181c6a200a9c5814351a0802e006051a818020b8018140c011a42e00605030362d03001816123f0800071605030049c0b8018140c0d8082e156050d43020000218140c010b0009b61403036021609d8140c0d808009a6
  | 6, 0, 8 => 0x50303606001858141b160003a086050308c35160018140c0d818009e6170b440003a1c5816121a9f400716000283606000214140c1a880006d60503004170004d8140c0d8184c156050300400380658500c0d8804e1f6050312068160018140c4888000196050304a02348018140c1280858316
  | 6, 0, 9 => 0x503004350b8558140c010b000a06050d818020b801806071a800e47160506c4000308218500a060082e006050304000239c58140c0d9a400616050300417000658181b1a8813e716050304a201887d8000a0605c001d50d880001f0405985c2d1a8804c0060503004750c0018140c0d81800316
  | 6, 0, 10 => 0x78303602160018140c0d9a40c00605030042c001298140c0d87c2a72605030aa020b8018140c0309800196050308202160018140c0108c2e006000281802118014140c100c800806050303602158018140c010b0003f60503036061480181e121a8800071605030042c0a8658140c4c00858006
  | 6, 0, 11 => 0x503122200b8018140c0105c00156051184000041c58140c1a8802a4a6050306a2015801944071a88000716050308c20130018140c100003e3f605030360600069814200b800e808605030401f0a8658140c1299c580060506c0c2000021814a10606c0c006051a8181b030018140c010604c006
  | 6, 0, 12 => 0x50304a02001c1806a51a88000716050300435158018140c010b00050605030042c190018140c0d81800a46050304a91100018140c0105c001d6050300417001c1814540606c0c0060783036200007d8141b011a4000860503004a30b8018140c340b00013605008d02c000218140c0d81800136
  | 6, 0, 13 => 0x50304a02160558180b2308000716050303602530018140c100003e5060503040320007d8140c010b02e1565486c6a20001c5814a8060082e006050304a020b8018140c5386c0c0061e030363b160018140c011a14c0060503036020c0018140c0007ce41960503036060006581e0e1a8802a716
  | 6, 0, 14 => 0x51203602160018140c3f1f42a71605030c802160018140c0d81800156050303602258018920a060082e00605030ae02160018140c0105c00276050315602160018180b0d80858006050304a06130018243510001547161a8802e0004059816121a8b040006050306a200a9b5806070108000716
  | 6, 0, 15 => 0x506d2220000218140c010b05600605030d020001858140c0d9f4001f605030ae200007d8140c118800074605030c820099c58180b0d880001f6050303669000758140c340b0001d605030041700129958071a88000716000281802001294140c010d4300062480c3602160018140c128803e156
  | 6, 1, 0 => 0x50315e020b8018000a0611858005050306a7d002918140c0d808d24e60181c40003a1c58141b0105c00086050303602570018140c1a88056156050303602568018140c0d95458136050304a000f9c98000a0606c001a5050304a1b030018141b01000e0086050d4462000021892030d880001f6
  | 6, 1, 1 => 0x50d46818100018140c011a4300060506c0c26000218140c010b000b46050316602160018140c0d80800b260002818020b8554920a0606c0c0060503036060009d8140c0d80800b16050304a46160018141b010b02a08605030042c0a941806071a8804c0061806c6a20178018140c5806c0c006
  | 6, 1, 2 => 0x50316e0216001806b61a88000716050306a3e10001814021a85c0008605030042c530018140c1a88c40396050303602450018140c0dad4001f6050300418160018141b1007c2a086058486a200a9c58140c0380858006050308c20001c58140c1007c2a506050303620000698140c011a0d2006
  | 6, 1, 3 => 0x50306a20220018140c0d85c001d6018d440005c1c58000a0600856005051a81c02160018000a06018520050506c001f39021816121a800e4716050306ab5002918140c01118580060503030200007d8140c0d800e01d6050300e200007d8140c3f0802e006050306a1810055814021600032086
  | 6, 1, 4 => 0x50303620308558140c4300858006050306a23101398140c0d80976006050306a20001318061b1a8809600605030a21b03001892031a8802e00605030362c0a8758140c128085600600028181b030554140c012e82e0060503036025c8018140c10000947460503006020b8018140c1a88000456
  | 6, 1, 5 => 0x140c160003a1960503036020aac98140c342f40071605030364f030018000a0601800195050306a17000758140c011a000706050306a23100c58140c030a440006050306a20008018140c11a1040006050303091100018140c0d9d400616052f03602178018140c0d80846006
  | 7, 0, 0 => 0x600840000c858e2e0a060946a00631c5d8a0a0606c40000fb8285c1b10000e871705310363510054e2e0a0601c40003a1c5c140c1a800e4c30cb8281835118802e00705031843510054e2e0c0d8d4400060859c000a0606c040038302818b01a88000a47053006a20002fce2e00050306a2310001818251a800e41638b82818be1a8804c007
  | 7, 0, 1 => 0x50315e1b010b000e0a063286a20001c5c141b001c8e80838b8280e35100001071705048367e10000e2e0a061a06a2013001c140c0d880007461b828181b1ab2440007050306a181009800e0f0606c6a2c10001c142e0d8d44026003828181b13000e47470503036351000190e0a0601c6a2013001c140c1a8b040002538298e0c1a8802e007
  | 7, 0, 2 => 0xc0e3510000e2c0a060d44000281c5c140c65808400038b828181b3488000747050306a2019000e2e0a0d8d4400061821c1420001d0320838b828363513000e40870503c1c3510000e2e0a128486a200a9c5cf00c16808400038b9a81e0e1a88000717050306a201900186e0a340d44000041c5c140c1009800740cb800140c0d8082e006
  | 7, 0, 3 => 0x606c40153a058e2e0a060d44017001c1c141b1a9a4400004382c241b1a880007170503146351005c00e0a128084000041c5d9c030d8d4400038b828181b1a88000cd705030360216000c4e0a3986c0420001c5c140c128084026003800140c0d80858156050306a200b8002ae0a1a8804c000c821c140c100003a1938b828181b1a88000cc7
  | 7, 0, 4 => 0x50306a2000065a8e0a060946a20001c1c14d30d8d4401538b8306a200a9402c7170606c6a20130542ce0a0606c04203b9c5c14630d880c47438b828d40e10000e871700028181b0309800c0a690946a20001c5c14120d8d4fa0038b828181b01001a2717050306a2c10000a0e0a060d4582019001c140c680d4401538b828181b0133c00717
  | 7, 0, 5 => 0x503004683a800e2e0a0606c6a206b855c1425090d4007238b828181b1a86040007050316c3510000e2e000503036200f8558140c0d88000a43a382818d61a880007170606c6a20002782ce0c0d8804c000f859c140c011a0401538b829aa1b1a880007170518c363510098c4e0a350386a2013001c363510054101638b8483635100002c717
  | 7, 0, 6 => 0x2818021600032c0a0606c6a206d855c141b1a88000da38b8a0181b1a89ce47170002818021a85c00c0a060d458200b855c141b1a88000a404382818251a8802e0070506c04351600010e830601c6a20001c5c18be1a880001638b82818251a8802a717050304a356c800e2e0a0606c6a2000361c140c0d88000620fb828181b1009800617
  | 7, 0, 7 => 0x60946a200037ce2e000503036000f9c9814480d8d4400038b82818251a8c4e471705030c83510000e2e1b1a800e4080b1c5c182505808400038b8281835100017071705031563510000e2e0a6f06c6a206e9c5c500c1a8804e1938b82818251a8b040157050303602349d400e2e0d8d440000b1c5c9203038d4400038b82818dc1a8b040007
  | 7, 0, 8 => 0x50306a200035c32e0a06008400061865c140c0d8d4404b003800140c100003e1962482818351005c00e0a0615c6a2c10001c140c1a8802e0013b828363510189c471705030061b010b000e0a060d440151f9c5c140c0d88000e10fb8d440000c8202c7170503036350035ce4e0c0586c6a2c10001c140c0d81840260038281835103802e007
  | 7, 0, 9 => 0x3186c6a2031058e2e0f0606c6a200a9c5c14630606c042c003800140c1a880004a6050303675100003ee0a128800074041c5c140c0d8d400db3939e05a35100001071747030360210000e2e0a0d8d44000729c5c92030d8d4582000382818251009800747051e836351009800e0a0606c6a2072001c140c718d440170038b8362d1a88000717
  | 7, 0, 10 => 0x5030363510001d4e0a0da4c0420001c5c140c0186c40000fb82818251a88000e970503036023a84ce2e0a0606dd02013001c14bc060d440170038283602100980008705031ce3510000e2e0a0d8d4682013001c14251a8804c000438281825100003a7170503036023489800e0a0606c042000399c140c1a88000db0cb82818351005c004a7
  | 7, 0, 11 => 0x50306a2019054e2e0a0606c6a20003b1c140c0d8d458000eb82818253f0804c0070503036200b800e8e0a3183036200007dc141b1a88000700438f0140c0d80858007050303620003ac3ae00078386a20001c58140c1a800e43f38b82818350a9c832717050306a2c100ac00e8d060946a20001c5cf80a0606c40000fb828181b10000e0747
  | 7, 0, 12 => 0x50306a20003a47ee0a0606c58200a9d1c140c0d8d4d220273828181b23080007170506c6a200b80010e0005030042c0b80181e0c0d8d4007238b828181b1a88000f170503036355708000e0a060946a20781c5c140c0d8d4400077b8284a7e100001071705031302000074e2e0a063b86a20001c5c140c0d8d55a200038303635100002ced7
  | 7, 0, 13 => 0x609416351009800e0a058486a20001c5c140c129f4007438b9e4140c1a8802e007050304a3579000e2e00050304a02160018140c1a8b0401528382818351000168717050303602340b000e494b06c6a20001c5c140c598d4400038b83c18351000032717060941620001d0e2e0c058386a20001c5c140c578d44017003828181b1a88000617
  | 7, 0, 14 => 0x5030367e10054e2e0a7b86c6a20001c5c140c038d4400038b828181b1a88000f6705031ea3510000e2e0a0606c6a20002c9c000a060d440170ab028c61b1a881e8717050304a353e89800e25058d44000041c5c500c0d808402738b828181b1a88000f370503036754888000e0a0606c6a20002c5c500c128d4402738b8283635160802a087
  | 7, 0, 15 => 0x281825100003ec0a1a88000c30c821d060a0606c042c003800140c3f1f400716050304a02100c4e2e1b0108000080b1c5c140c7c0d4400038b82818353486040007128d4400004058e2e0a060d40050391c5c140c1a8c8007238b82818251a880a0717050304a35100c8e2e0a2c86c6a2c10001c140c10000e8c30cb8284a353e80010717
  | 7, 1, 0 => 0x602c363510054e2efb060946a20001c5c140c1abc8003f38b829f43510000107170503036354508000e0a0d8804c003a021c140c481a0400038b8304a0b3f08000717050304a351036c62e0a0606c042c00021c140c1a860582000382818f91a880a071705030360210001aee0a0601c6a2c10001c140c128d440006bb828181b011d42a717
  | 7, 1, 1 => 0x43828181b010b000e0a062dc6a2c10001c140c0d80840006db828362000074107170515dfe3510000e2e0a06254d020001c5c140c230d4400038b82818357f08000717050304a3510001b6e0a0606c6a7d0a9c5c140c2b8d4401538b828181b10098001d7050304a7e3e800e2e0a0606c40007e9c5c140c1608000740cb828181b013f000717
  | 7, 1, 2 => 0x50303602160009cf02060b46a20001c5c1825058d4fa0038b828181b100003e08705030042000280e2e0a061f840000c9c5c140c128d42a7238b828181b1a88001017050306a20190fce2e0a0606c0500001c5c140c0d8086a69003828181b0108000eb705030367e001c8e2e0a06008d03516001c92030d8d4401538b8286a2c1000032087
  | 7, 1, 3 => 0x503036355c88000e0a0600c6a200b801c140c0d808582f00382818023a800327170602c3635001c8e2e0a0606c6a2000411c000a060d4402b003028c61b1a8b040627051a81c351608000efb060d440001f9c5c140c01080003f38bb14181b1a880008b70503036351000206e0a0600840150c9c5c140c4c008400038b828181b1680858007
  | 7, 1, 4 => 0x2836021600010c0a06254360216001c1e0c0d808400038b82819061a8b0400070503036e8100013ce0f060946a20001c5c92030d8d4007238b82818353e8003271705030363510001dae0a060946a2015801c180b1a880001938b82818ba1a8802e00705030820210000e2e0a06240360216001c140c2b8d4007238b82818258288000717
  | 7, 1, 5 => 0x50304a20189d0e2e1b10000e8080b1c5c14bc0d8d4402f003828181b1a88c40007050306a2084800e2e0a060946b08001c5c140c0d808580018b82818861a8b04000700000140c0105c00a0a318306a200b801c140c0d8d400c638b92406351000032717050303635100020ee0a06094ce20001c5c140c0d8b440000fb828181b1a88176007
  | 7, 1, 6 => 0x503058200b800e8e000506c40000f8218000b090d4400038b0281868100002671705008d02000020e2e0a0641440001f9c5c14251a880620838b828181b100983e1578606c6a2000058e2e0a3186c6a20859c5c140c1a881c8000cb8281802340804c0070503036200035ce8e0a060946a20130c5c140c0d8d4400085386c6a201300010167
  | 7, 1, 7 => 0x506c6a200036c10e495106c6a20001c5c140c0d8d4407738b828181b1a8802ab270186c0e3510000e2e0a0d8d4d23410001c4a0b090d4400038b8286a2c1005c00087050304a2c10000e8e0a0606c6a2000439c140c0d88000310fb828181b10001b674705030042000140e2e0a0606c40000fa79c140c01080640038b82a1a121a88000717
  | 7, 1, 8 => 0x50303635101d800e0a0606c6a260a9c9c141b1a8d058200038284a35160800008705030d03510054e2e0a35030360216001c140c1a8802e37003828181b011a458007050304a7e100c4e2e00050306a18100018140c4e8d4400038b8f0181b1d88000717050303635100021ee0a0606c2a723a1c5c140c0d809382c00382818071a8802a717
  | 7, 1, 9 => 0x50306a200027832e0a1a880003f041c5c140c10098001f0cb8281825010802a717050d440150c820e2e0a0606c0435001c1c140c1a8802e001cb828183510098003f705030363500278e4e0a060d440260a865c140c0d898001f39382836350a9c8107170503040003a0fce2e0a0606c6a200ab0dc140c10054e81938b82818350a940e4717
  | 7, 1, 10 => 0x602c360210000e2e0a0601c6a00391c5c140c0d8086a17003800000a0606c0c0050503036351020800e0a0606c6a2040801c140c128d4fa3138b82818357f0802a717050304a3510440e2e0a3503036200007dc140c0d9a440000fb82818253f0b040007050304a023a800e2e0c1282c6a20189c5c140c0d808580009b828181b1a9a440157
  | 7, 1, 11 => 0x503036021a8b02ae0a2406c0420001c5c140c3f080003f38b828181b1a800e4c3705030c80210000e2e0a06000e4740c9c5c140c0d8804c008938281857010800071705031560210000e2e0a060d4401700021c146a070d4401538b828181b010b000197050386a2000444e2e0c038d44000139c5c000a0606c58000eb02818351000032f37
  | 7, 1, 12 => 0x50304000281d0e2e0a0608064003a1c5c140c34080001d38b828181b1a88112007050303620002903ee0a060d440008a1c5c1435001c8320838b82818258988000717050310c3510000e0e0c128d44000551c5c140c0d8d440a40ab8304a0b1a8b040007050306a26001c832e490186c0420001c5c000a0606c400030b12406251a88000717
  | 7, 1, 13 => 0x50306a7d000fce2e0a0606c6a75099c5c140c168d4401700382818351005c004e7050d4400028020e2e0a1a8806400041c5c140c0d954042c003828181b1a88000e670602c6a20000fce2e0a060d4402600141c140c1a880642600382818027e000327170503036200007c32e0a060d4d22000065c140c128d4411538b82818354508000197
  | 7, 1, 14 => 0x50304a200a9d0e2e0a060d4400052065c140c0d80a2c0038b828181b010b0001570503004351600032e0a0606c6a00521c9c140c0d954401338b800140c1005c007460503036694888000e00050303606100018141b160800074043828181b1a880004a7050314e1b100003ee0a350386a00391c5c150c0d8d4400038b828181b1a88000e97
  | 7, 1, 15 => 0x28181b011a400c0a060084015281c5c140c1a8802e0018b828181b010804c157050303602160003ae00050300468160018140c528d4400038b82818251a8804c15705030360216000e0e0a0d9f84000041c5c140c0d809462c0038281835118b04000700028184610000e2c00050d44017000218140c4a8d44017003828181b1a88001177
  | 7, 2, 0 => 0x602c36351009800e0a0606cfa003a1c5c140c2b880007438b82836023a8001071705030363579000e2e0a0606c042000185c1519128d4400038b830161b10000e8717050303602100013ce0a060948c20001c5c140c0d808ea2600382818251a880009e7050304a20130003ee0a0d8084015041c5c140c8c0d4400038b8284a351005410717
  | 7, 2, 1 => 0x50300e0210000e2e0a0609400723a1c5c140c129f8401538b924061b1a8804c0070506c6a7d00020e2e0a06094360216001c140c1a880011a38b82818d01a880007170503036354c88000e490186c40003a1c5c140c0d8d4fa26003828181b1a8802a7070503036200007c2ae0a0606c042c0b801c140c0da8c401338b82818021000168717
  | 7, 2, 2 => 0x50304a351608062e0a0606c6a2000475c36351608000080b382818258e080007170503004201300032e0a060946a20001c5c140c1a881c832003828d40c1a8802e007050306a691005c00e0a0606c04200030dc140c128d4400061b82818251a8980072705032363510000e2e0a0606c6a200b855c140c1a8b040004db828181b1a880009a7
  | 7, 2, 3 => 0x547c0e3510000e2e0a060d4401561865c140c1a880623f38b828183510001407170503004351605c00e0a06094fc00391c5c140c1a88000700cb8281802230800071705030363510001d6e4905030360216001c140c128d4fa1538b828182510001fa717050304a1b100003ee0a060946a6910001c140c0d8d440008f3828181b3f1f400717
  | 7, 2, 4 => 0x503036200a874e2e490503036200007dc140c0d880009e3a38281835100982a5070503036021000148e0a060946a2000291c140c1a8802e000cb8281835100007e717050304015281d0e2e0a06094043516001c140c1a880652138b828181b100982a74705031303510000e2e0a060d4ea1810001c140c5806c40000fb82818251a88240717
  | 7, 2, 5 => 0x28181b1a8805600705030367500074e2e0a060d45820000fdc140c0d8d4400091b8281835160802a1970186c6a2000488e2e0a061046a20001c5c140c0dc14400038b828181b1aad44c007
  | 8, 0, 0 => 0x281835001c832717050304a021a880007180506c6a20000541071843828181b1a8b040008050306a2000054a0718418a0181b1a8800071805030363510098001583c0303635100002c718050324c1b1a88000718050303635100024a7183e028181b1a8802a718050303635100024271805030362000054e871805490181b1a8800071805030061b1a8802a7180003c181b1a88000717
  | 8, 0, 1 => 0x28183510000a071795028181b1a88000718000281835100c8007170503036021d880007180506c6a20000225271805030362d1a8b04000805030363516080004e8050303635940800071805031201b1a880007180506c6a20000224e718140303635100002c7180506d463510000107180606c6a20000642c7180518c181b1a8802a7180503036a31a8804c0080503036358008000718
  | 8, 0, 2 => 0x5030372e1a880007183e0281835100003271805094363510000107180503006351000032718050304a1b1a8804c008050303635100025a71800028181b160800074705030372c1a88000718050304a1b10000e87182482a3e1b1a8800071805030061b1a800e4718050303635160805e008054ac181b1a88000718050306a7510000327183c030362d1a880007180629c3635100002c718
  | 8, 0, 3 => 0x50304a3510000c47180503036200009ce871800028181b010802a7170002818251a8802a71705031601b1a8804c00881028181b1a880007180518c183510000327180503036351608000318050303635100026071800000140c1a8802e0060518c181b1a800e4718638303635100002c7180002836351608000087050312a1b1a8b040008050303635100025e7180531c360e1a88000718
  | 8, 0, 4 => 0x2818571a8800071705032641b1a8800071805434181b1a8800071800030161b1a88000717248283635100001071805288181b1a880007180506c6a200009c1071805030363510002407180518c363510000c471824828181b1a8804c008050303635100980027800028181b011d400717050304a1b3f08000718050303635100026271805030360210000c471824828181b10000e8718
  | 8, 0, 5 => 0x50303635100026871805030363510000267180002818251a800e47170506c04351000010718050304a1b1a9f40071862828181b1a8804c008051a8181b1a8b040008050303635348b04000805030363510054107180503036021a8804c00800124061b1a8800071706094161b1a880007183c0285c1b1a8800071841828181b1a8802a718050305a0e1a880007180503037331a8802a718
  | 8, 0, 6 => 0x14028181b1a8b0400080503036351608000198418281835100003271805030061b0108000718050303635001c8107180503006251a8800071824a0c181b1a8800071805030362d1a8802a71841828181b1a800e47189b828181b1a88000718050304a353a88000718050326c1b1a8800071805030363510001861980002818021000032717050326a1b1a8800071800028181b1a88000c17
  | 8, 0, 7 => 0x28181b1a880009e700028181b10098001f70002836351005410717050312a1b1a8802a71805030363510002727180518c181b010800071800028183510054a07170518c18251a8800071800028181b1a8804c1570503036551a880007180503036359c0800071800028181b10054e8717050306a2000064107180518c061b1a8800071805030363510002447183e02818251a88000718
  | 8, 0, 8 => 0x67028181b1a88000718050303635100003a7180002818681a88000717050303635100027a718050306a200006678718054ec181b1a8800071800028181b001c8e87170002818071a8800071705030373a1a880007181e028181b0108000718050305a3510000327180531c181b1a8b04000805030362d1a800e4718050306a200006642718050303635100c42a718050306afc1000032718
  | 8, 0, 9 => 0x5300181b1a880007180503036023408000718050304a1b1a8806271805030363516080007080503036a31a8b04000800028183510098001970547cc61b1a88000718000283635001c810717050312a1b1a800e47180503036358b080007180503036351009800e189f028181b1a8800071800028181b1a88000c370503036351608000158000281820001d03271700028181b1a89800727
  | 8, 0, 10 => 0x506c6a75100001071805030061b10000e8718052a0181b1a880007180503282251a880007180503036353a8804c0080506c6a200002280718050306a20000c432718051a8181b1a8802a71800028181b1a9a4400070002818250108000717050303635100022271805030367510000e8718050303635100027e718000286a200006410717050303635000c4e4718050312a351000032718
  | 8, 0, 11 => 0x518c181b10000e87182482818071a880007183e0283635100001071841828181b0108000718050304a1b1a8b0400084182818251a88000718050304a0b1a880007183e028181b1a8804c00800028c61b1a880c471700028d40e1a8800071705031f21b1a8800071805030061b1a8804c0083e028181b10000e8718050303635160802e008050325c3510000327180503036351000284718
  | 8, 0, 12 => 0x24828181b1a8b0400080503036351608000278050314e1b1a8802a7180503004681a88000718051a818351000032718050303635100007e7180503036351005432718051a8181b1a800e47180518c181b1a8804c008a2028181b1a88000718050303602100001071800028181b1a88000a47050304a3510000107180503037431a8800071805378181b1a8800071800028181b010d458007
  | 8, 0, 13 => 0x2836021000010717050312a1b0108000718000284a351000010717050312a251a8800071800028181b010804c0070002818251a8804c00705031201b010800071805514181b1a8800071800028182510000e8717050303635001c8327180547c3635100001071805030362d01080007180503036359c0802a7180503036e31a8b040008050304a2d1a8800071805030363510001e0718
  | 8, 0, 14 => 0x503037481a880007180002818253f080007173e030362d1a8800071841828181b1a8804c008050303620001d01071805030363510001b63180503037471a8800071800028181b1a880007070503036a31a8802a718318303635100002c7180503036021000062718a3028181b1a88000718050304a351000062718050314e35100003271805030363510000a0718050303635100c800718
  | 8, 0, 15 => 0x2818251a9f40071705030362d10000e871805031f21b1a8802a7180543418251a88000718051a8181b01080007180503036a31a800e4718050306a200005432718051a818251a88000718000304a0b1a8800071700028181b1a8b04015705030363500054e4718050304a1b1a8802a7180506c6a20000202c71800028181b1a8802e007050315e1b1a8b0400080503036351009800088
  | 8, 1, 0 => 0x503036351000280718000283620001d010717050304a1b1a800e471824828181b1a8802a71805300183510000327180503036351009c2a71800028181b1009800747050303602100002671800028183510001861970506c5a35100001071805524181b1a8800071805030ae1b1a8800071805378181b1a8802a71805030362d1a8804c008050314635100003271805030363510001a2718
  | 8, 1, 1 => 0x50314e251a880007180506c6a20000c4107180503036021a8802a7180503036351009800318050303635349d4400080525436351000010718000281835160800019705030363510098009e80503036021000032718418303635100002c718050303620000c4e8718050304a351000032718000283635100980008700028181b100003a717050312a1b1a8804c008050326c251a88000718
  | 8, 1, 2 => 0x503004351000032718050304a35100002a718051a8181b1a8804c008050303635348804c00800000140c0d80858006051a8181b10000e871805030363510054a071805030374a1a880007182482818351000032718050306a200009c327180503036550108000718248303635100004e71824828181b1a800e47180503036350009ce471805030061b1a8b0400080503036021a9d400718
  | 8, 1, 3 => 0x281835160802e00705258181b1a88000718050303620001d0327180503036351009800a483c028363510000107180503036681a8800071800000140c0d880001f60503036071a88000718050303602100003a71800028180234080007170002818251a8806271705030363510002207180006c6a20000202c7170503036025188000718050304aa31a88000718050303602100002a718
  | 8, 1, 4 => 0x281835100007e717050303635100029a7180002818351005432717a6028181b1a8800071805030363510055ba71805030374b1a8804c00800028181b1a854e47170503037331a88000718050314e1b1a8804c0080002818251a8b040007050304a1b0108000718050314e1b10000e871800028181b1a88000db705032821b1a88000718050306a2019000327180503036351009800198
  | 8, 1, 5 => 0x503036357e0800071824828181b010800071805030363516080000882482818251a88000718050304a35100007e7180503036353a8802a718
  | 9, 0, 0 => 0x50303635100004e71800028181b1a8b040007050304a1b1a880007180503036a31a88000718050303635100002a7180531c181b1a88000718050314e1b1a8800071814028181b1a880007180503036351000032718051a8181b1a8800071805030363510000627180002836351000010717050312a1b1a8800071800028181b1a8804c00700028181b10000e871705030362d1a88000718
  | 9, 0, 1 => 0x50303635100001071800028181b01080007170002818251a880007173e028181b1a8800071805030061b1a880007180503036353a88000718000281835100003271700028181b1a800e471700028181b1a8802a7170503036021a8800071824828181b1a88000718
  | 10, 0, 0 => 0x28181b1a88000717
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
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
  | 0, 0 => 0xf53f50fd436c03f27f90ff219806fcffdbff7ffffefbbfdf7fbfffffffd520049200fffae504024401ea4001fa824806a400018e41100ffe00480100003ff880410080006fcffdbff7ffffefbbfdf7fbffffd4fd43f50db00d498e431c8660055f15fc57927f95b3cde79bccff
  | 0, 1 => 0xffff5480124803ffff9410091007a90007ea09201f904007f904400818012004000008220104020001ffc009fffa4807ff1009fffd100ffffff80124803ffffff10091007fffffc0092401ffffff880488037e7fedffbfffff7ddfefbfdfffe003ff60005b7f800eff60002eff
  | 0, 2 => 0xf53f50fd43ff83526390c721dd00000003ff6dbfe00000077fb77ff541d40750db00d4986430c86601fffffffffffffffffffffffffff0a98ab62ac93fc8d166b2cd667ffff0027ffe9201ffc4027fff4403ff8013fff4900ffe2013fffa201ffffff00249007fffffe2012200
  | 0, 3 => 0x9e15e2578bf16a8c5462a8c462d157057c15e003e16c437886f007c818012004000008220104020001ffffff00249007fffffe2012200f53f50fd43ff83f27f90ff21ff010300240080000104402080400002b02bc0af001f03601bc037803fea7ea1fa87ff07e4ff21fe43fe0
  | 0, 4 => 0x2af8af80100000ad9e6f10080007fffffffffffff56ef37de6f33ffffffffffffffffffffffffffffe55f15fc57927f95b3cde79bccfffffffffffffffffffffffffffffefcffdbff7ffffefbbfdf7fbfffc2a02ac0ab001f23451aca3588beb317325ccf1daab647b28f67bb5
  | 0, 5 => 0xffe004fffd24035b0000c7b28807ff0027ea89201ffc4027f944403d4fd420009200fc9fe404004401fffffffffffffeb6c7b38f67bb5ffffffffffffff5b63d9c7b3ddafabfaa7ea9ffc1f97fca7f94ff83547d41f50ffe0f49de43bc87fc1ffffffc57db7fffffffe79beeff
  | 0, 6 => 0xf53f508002480352639000011007fffaa7fffffc1fff5ca7fffee827857895e2fc5ae71d38ba7178b5ffc009fffa4807ff1009fffd100df9ffb7fefffffdf77fbeff7fff957c57f15e49fe56cf379e6f33fc80e00380024e02807800f0019c1ffffff00249007ffd7ba2012200
  | 0, 7 => 0x7fffaa7fffffc1fff5ca7fffee83d4fd43f50ffe0fc9fe43fc87fc1fffffffffffffffffffffffffffdf9ffb00024803df77fb00011007fffffc0092401ffffff8804880080e00380024e000008001001141ffc009faa24807ff1009ae51100
  | 0, 8 => 0x2060048010000020880410080006fcffdbff7ffffefbbfdf7fbfffc00000000000002927098e13089455f15fc57927f95b3cde79bccfff53f50fd43ff83526390c721dd06fcffdbff7ffffefbbfdf7fbfffffeffefffbffffffdffefffdfffe150156055800f81a00d601ac01f
  | 0, 9 => 0xfffffffffffffffffffffffffff957c57f15e49fe048124824922d7fffffff54ffe0d6d8f671c8774015815e057800f81b00de01bc01fffffffffff6c035b63d9c7b3980056057815e003e56ce379c6f117ffffffffffdb00ffffffffffe601fff15ffffb6fffff3cdffffddff
  | 0, 10 => 0xfffffffd53ff83ffffffff29ff07ff0027ffe9201ffc4027fff4403ffffffffffffffffffffffffffffffffffffffffffffffffffffffdf80007fed2403df0000eff68807fffffc0092401ffffff88048803feffefffbffffffdffefffdffffaa0ea03a86d806a4c3218643300
  | 0, 11 => 0xffffffffff6c03ffffffffff9800000000000000000000000000003fffffffffdb00ffffffffffe601bf3ff6ffdfffffbeeff7dfeffffffffff80124803ffffff10091007a9fa87ea1ffc1f935c87f90ee83ff8013fff4900ffe20135eea201ff7ff7ffdfffffbeeff7dfeffff
  | 0, 12 => 0xdf9ffb7fefffffdf77fbeff7ffffabfaa7ea9ffc1a931c86390ee83d4fd43f50ffe0fc9fe43fc87fc1ffffffffffffffffffffffffffffff8affffdb7ffff9e6ffffeeff957002715e000056c4021e6f00037e7fedffbffffa3559aeb3599ffbf3ff6ffdffffeb6c7b38f67bb5
  | 0, 13 => 0xffffff80124803ffffff10091007abfaa7ea9ffc1b975ca6b94ee83541d40750db00d4986430c86601fffffffffffffeb6c7b38f67bb5ffbffbffefffff5b63d9c7b3ddaffffaa7fffffc1ffffca7fffff83fffffffffffffffffffffffffffaa3ea0fa87ff07a4ef21de43fe0
  | 0, 14 => 0x2af8afe2bc93fcad9e6f3cde67fdf7ef7fbdff9ff8cb164e2c9e2d5efeeffbbfe7ff7fefffdffffffec3d43b50e81d28c7163a2c743a5ffe004fffd2403ff8804fffe880533a3368cc3895526e135c26112bfffffffffffff801000200000000000000000000149384c709844a
  | 0, 15 => 0xf53f50fd43ff83f27f90d721dd04f0af12bc5f8b5ce3a7174e2f169662e64b99e3b556c8f651ecf76bffffff5cef9daffffffeaf77bb50000ab7fedb7fc00006beff6efffff0027ffe9201ffc4027fff4403fffffff54ffe0fffffff5ca7741fffffffaa7ff07fffffffe53fe0
  | 1, 0 => 0xffffffffffffffffffffd7bbddafa9fa87ea1ffc1fb7fdb7fb6ffabd4fd420ab921ffc9fe40435c43f3c2bc4af17e2d738e9c5d38bc5affffffd79bf96bfffffff9cdf2d7f9ff97fe5fff5ad31e863d0eec3fffffff54ffe0d6d8f671c877413c2bc4af17e2d518a8c55188c5a
  | 1, 1 => 0xdf9ffb00024803df77fb00011007fffffffffb601ffffffffffcc03fffffe0049200ffffffc4024401bf8ffe3ffed8febfc3ff87ff31fffffff80124802adde6f10080007fffffffffffffaff1ffe3ffeefcabe2bf8af24ff2b679bcf3799ffffc009af324007ff1009f399000
  | 1, 2 => 0xffff54ffffff835b6390c7b3dd07ffaf36bcdf8b5fffe737ce6f16bfcffcbff2fffaff9ffcbff97ff4407001c0012701403c007800ce0ffe004fffd2403ff8804fffe88010300240080000b954ca2994cc027857895e2fc5ae71d38ba7178b5ff7ff7ffdffffffefff7ffeffff
  | 1, 3 => 0x2af8af9d512400ad9e6fd32888000000000000000a910c82190cc03fffffffffdb00ffffffffffe601bf0000ffda4807be0001dfed1000ac0af02bc007c090049009200a8000000000000000000000000003ffffffffffffffc9fe43fc87fc1eafea9faa7ff07e5ff29fe53fe0
  | 1, 4 => 0xfdbfd9ff67ffd7fb7fd9ffb3ffaea8fa83ea1ffc1a931c86390ee83d4fd43f50ffe0fc9fe43fc87fc1ea7ea1fa87ff0540bc017800ce0befdeff7bff3ffbdfeeffddfe7ffff5ced73bc76bffd5eeabddeed7ffffffffffffffff79bffffbbfe55c15f057800f85b10de21bc01f
  | 1, 5 => 0xfffffffffffffffb7fd9ffb3ffafffffffffffffffdbfecffd9ffd7f6ff67fd9fff5fedff67fecffebffc0095cea0807ff1008af75100f53f50fd43ff83f27f90ff21ff00000003ff6dbfe00000077fb77ffff801200424ffffe201040219fffffffffffffffffffffffffffff
  | 1, 6 => 0xfffffffffffffffb7fd9ffb3ffafffffffffffffffffffffffffffd662e64b99e3b556c8f651ecf76a150156055800f81a00d601ac01ff53f50fd43ff83f27f90ff21ff06a83a80ea1b601a930c86190cc0000000000000002807000e000881fffffffffffffffffffffffffff
  | 1, 7 => 0xac00402bc00000d800400de0007fffaa7fffffc1ffffca7fffff816e6eedbbbe7ff77cdfedbfdffffffffffffffffffffd7bbffffbb5ffffffd79bf96b5b63d9c181d087f9ff97fe5fff5ef3bf977f2ffebffffffffffffffffffff5eef76a15815e057927f81b00de01bccff
  | 1, 8 => 0xfff5e6fffff56bfffce6ffffead533a3368cc3895526e135c26112bfffffffffffffffffffef37ddffffc0093aa24807ff1009a651100fffffffffffffe0dc06f80de00ffa9fa84ea1b601f93fc86990cc03fffffffffffffab72012f378001ffc15ffffa48ffff10dffffd11f
  | 1, 9 => 0x7bfbbfae778ed5ffbfff57bbddafffffffffffffffffffffffffffffffffffffffffaa57926f2499ebfffffffffffffc0080010000cfff53f50fd43ff83f27f90ff21ff07fffffffedfff5fffffffff6ffe9662e64b99e3b556c8f651ecf76bfe7fe5ff97ffd558bcc57988cfa
  | 1, 10 => 0xfffffffffffffeadde6f90080007a9fa87ff7fffff93fc87ffbffffff8013fff491fffe2013fffa23ffffffffffffffc1b80df0010000ffe754ffff6c03ffe994ffff9807ff0027ffe9201ffc4027fff4402101100440180080100020000001aa2ea0ba87fa07a4eb21d643f40
  | 1, 11 => 0x7fedb7fc000000eff6efffff3aa7fffb601fff4ca7fffcc035400007504900d4800030c82201ea7ea1fa87ff07e4d721fe43ba0fffffffffffffea05e00bc00670000ffd80016dc0003bfd8000bb81662e64b99e3b556c8f651ecf76bfffffffffffffd58bcc57988cfa
  | 1, 12 => 0xf53f50fd43fffff27f90ff21fffffffffffffffff46ab35d66b33fc007fec000b6ff001dfec0005dfffffffffffffffd5bbcdf79bccffffffffffffffffdf77fbeff7fff8003a8000124000030c800008803ff8013fff4900ab62012f378001ffffff00249006b6c7b20002200
  | 1, 13 => 0xfffffffffffffeadde04bcde6707a9fa87ea1fe81f93fc87f90fd03fffffffffffff8010002b3599fffffffffffffffc03801b0034005fffffffffffffe20c80490080007fffffffffffff0260134026002bfffffffffffff801000200000013c2bc4af17e2d7bcebe5d7cbf5a
  | 1, 14 => 0xffe004fffd2403ff8804fffe8807fffffffffffff56ee335e6f316bffff77ffffff5fffff77fffffea55d11bc57905a95b149a79bc8b5fffffffffffffe0dc06f80de00facc5cc9733c76aad91eca3d9eed7fffffffffdb00ab779bef378000517113c44927a9523c927924cf5
  | 1, 15 => 0xffe004fd512403ff8804ff288806a87a81ea1f741a931c86390ee8187a876a1d03a518e2c7458e874ab7977e5dff1dfabf47fe8fffbbfffffff80124803ffffff10091007a9ffdfea1fffff93ffdff90ffffd4fd43f50ffe0fc9fe43fc87fc1ea4ea1fa86d807e4d321fe43300
  | 2, 0 => 0xfffffffd53ff82adde6fbc086707a9fa87ea1ffc1e93bc87790ff827857895e2fc5ae71d38ba7178b5fffffffffffffc8482210440300fffffffffffffe00400080d600ffffffffea9b601ffffffff94cc03fffffffffffffab779be526916af37733dccf3fabf67fb2ff67ff5
  | 2, 1 => 0x15fa1ff43ff98fffffffffffffff00200043190697fffffffffffffffffffffffffffffc009fffb6fffff1009fffddff2af0a6e2bc9168ad9c663cde62d7fffffebcdfcb556ef37dc663168ab82bf8af001f2b621bcf37803eb317325ccf1daab647b28f67bb5
  | 2, 2 => 0xfdbfd9ff67ffd6a95e49bc9267ab89d887621cfc0f91fc83f90ff80abe2bf80424e02b679bcf0219c0000156000000f80000d6000001f9e15e2578bf16b9c74e2e9c5e2d30f50ed43a074a10c5068a0d02940002ac000001f00001ac000003fbf8ffe3ffed8febfc3ff87ff31f
  | 2, 3 => 0xffeb9dffffaed7ffabddffffdda80000000000000a910c82190cc002b02bc0af001f57e87fd0ffe63f3c2bc4af17e2d738e9c5d38bc5af53f50fd43ee83f27f90ff21dd0056057815e000006c037806f0003ff8013fff4900ffe2013fffa201ffffffffffff07fffffffffffe0
  | 2, 4 => 0x1ffb000248000077fb00011007ffc57fffedbffffcf37ffff77fc005188000144a00150880000895fff009fffb6f07ff3c09fffdde0fffffffffffffeadde6fbcde000000000000049fe000000000033fc2b02bc0af001f03601bc037803e547145c51127d1583cc47988cfa
  | 2, 5 => 0x1d412400000000c3208804f6af7abdff8bfcefa77f4eff17c000000a1901a5000000018c834b7dfbdfaf37e2d77bfddff39bc5affffddffffffd7ffffddffffffafffffff77fefffffffffbffffffc0062ac00024ff00059ac00019fef7d73bddff1dabff57baffffbb5
  | 2, 6 => 0xffffffffdbffebffffffffedffd7ffffffffffffffffffffffffffffcffcb5e2fe5aff9ffcbe717cb455f009c57927015b3c0879bcce0df17f25fcbfd6bde75f2ebe5fad7ed5ccffb3d76bfd95ecffd9eed4abe2be88d20b52b679bc526916a01801a0068002803001a0034005
  | 2, 7 => 0x2af8afc2989168ad9e6f38cc62d7ffffffffff76bffffffffffeed40000018ab24ff0000000b3599fe15815e002000001b00de0010000fff8afe2bc93ffff9e6f3cde67ffa9aa07ea1fa81f93e407f90f501040840210030010804400880601bb1fb27ecfddaeb6c7b38f67bb5
  | 2, 8 => 0xf53f50ac43ce83f27f905721dd07fffffffffffc1ffffffffffff83ffe2bffff4900ffe79bffffa201ffffffef7ff7fffffffffbbfefff53f50e002db83f27f903c01770012013004c00140240130026002bffffffffffffffffffffffffffe003ea00005b70000ef200002ee0
  | 2, 9 => 0xabe2bf8af00002b679bcf378001fffffffffffad7fffffffffff5affffffffffffffbdfeeffddfe7fdf1ef17bc5f9f5de3f717ee2f3ebfffd53f54ffe0ffffe53fca7fc1687a81ea07e70760fd01fa03ce0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xe03e00f8000003e07f00fe000000fc0fc03f1ff380d806c00d8ee53fff8000000000ffe00000000001c00001f00000000000000000000ffc00000000003ff800000000000fc0fc03f1ff39cfb87c70f8fe7380f803e0000000000000000000000700fc0380318001c0e381c063
  | 0, 1 => 0xfffe0000000003ffff0000000007000007c000001f000007f000003fffffffff007fffffffffff88ffff8001fff80007ff0001fffc000e03e0700000003e07f0700000007fffff80000001ffffff80000000000000000ff8000000000007700007ffe0007fff800fffe0003fff
  | 0, 2 => 0xe03e00f803ff800000000001dc00000007ffffffe0000007fffffffff1fe07f8ff9cfffc7e38fc7f3800700fc03fff18001c0e381fbe30000000000000000000000000007000007c0e0001f000007f070003800003e07000000000007038001c07c0e00000000001c0e0000000
  | 0, 3 => 0x1e01e00783f06000000000000007ffffffffe00ffffffffffff11ff81f81fe0700631823c1c78380c7fffffe00000007c0fe0e0000000e03e00f803ff83e07f00fe01ff0703f03fc0e00c7f27f93ff2711ac7f07fc1ff001f07e03fc07f803fc07c01f007ff00001c003803be0
  | 0, 4 => 0x380700000000000e0700000007ffffffffffffe0007038e07018f80f81fe07ffe3f81fc1ff83ffc600700e00000000001c0e0000000e03e07f81fff8c000e071c0fdf18cc0cc0331ff280d806c00d8ee507e07e01f8001ce7dc3e387c08383303300cc71ca03601b00363b94
  | 0, 5 => 0xffc000fffc00001b000001b00007fe0007c000001ffc0007f00000380f8000000000f81fc000000001fffffffffffff83601b00363b94e03e07f81fff8c0000000001dc0703f03fc0fffc7f27f93ff27ffac000000000ff8000000000007701ffffffc038031ffffffe381c063
  | 0, 6 => 0xe03e000000000000000000000007fff007fffffc1ffc0007fffee007807801e0fc18e71c3838707831ff8001fff800003600003b7c0001f81f807e3fe701f00f801f1dce0ffcfff3fe00fe0fc77f8eff01fc00e0038000060000380070000c1fffffe00000007ff01b00000000
  | 0, 7 => 0x1fc1f807e000701f80f801f000e701f007c0fffc00000000e07ee0380f800000ff80f81fc000007701fffffe0fc7fce7ffffffc3e3f9c1f81f8000000039f70f800000000fdcff80000001cfbf7f8000000000e003800006000000000000001ff8001f0000007ff00000000000
  | 0, 8 => 0xfffffffffc01fc7f8fff1ffe03f8000000001ff01c038007000fe007f07e01f8001cffffffffff88fe3ff3ffcff803fffffffffffc47fe03e000003fe000000000001dc00f00f003c1ff300000000000ee0380f803e00ffe0f81fc03f807fc03f03f00fc000e03601b00360014
  | 0, 9 => 0x1fb9ffe7fffffc1b0edf1dbfdfb801c03f00e00c60000000000000380f81fe00ffe0000000000077003f83fe0ff800ffffe3ffc7fc41ffffffffffc00001b00d801b00000fe0ff83fe003fffffffffff11fffffffffff0000ffffffffff8001ff8001fff80007ff0001fffc000
  | 0, 10 => 0xe03e07f803ff83e07f07fe01ff00fc00073fe00000d80000edf00007ee7ff9ffffffe7dfbfff7fffffff83f1fffffce7ff01b1ffffb941f800007e000001b000001b00007fe0fc00000001fff87c00000003feffe3ff8fffcfedff63fec7fe9c00c003007fc07c0e201c403f80
  | 0, 11 => 0xffc1f8fffc0003fff0f8fffe0000fe0fc03f00039fff8fc71f81073fffffc1f80000ffffffc06c00003f03f00fc7fce00000000003b80ffffff000000001b0edf0000000701f007c01ffc00000000e00ee03ff0003fff0000ffe000006c0001c07c01f007ff000000000003b80
  | 0, 12 => 0x1981980663fe539b70d8e1b1fca703f03fc0fffc60000000000ee0000e003800ffe0000380070077c000700fc03fff1f00fc0ff81ffe3fff807fffc018fff8e07fffe031800000700e00000000000e0700007e07e01f8ff9c000000000000000000000007fc000000000003b80
  | 0, 13 => 0xffc1f800000003ff80d80000000703f03fc0fffc63047838f07ef8f801800600ff800000000000770000700fc03fff180000000003b80e03e00f803ff800000000001dc07fff007fffffc1ffff807fffff83fffffffffffff06c3b7c76ff7ee0000000007fc0700e001c003f80
  | 0, 14 => 0xe01c00000000001c0e0000f1cf3f3cff8f60c006000c0e04066e67f99fe3f706c3b7c76ff7efc3fc3ff0f81f38c71e3e3c7c3e7ffc00007e00003ff8000e1f0000733f33fcce38d7f27f93ff2711affffffffffffff0000000000000000000000000007c9fe4ffc9c46b
  | 0, 15 => 0xe03e00f803ff83e07f000001dc00000000001f801c038007000f000000000000e38000000000007701fffffe0cc71ca7fffffe0363b940001fffffffffc0000fffffffffffe0007ffe0001f000007f070003ffffffe00ffe0ffffffc0007701fffffff007ff07fffffffc03fe0
  | 1, 0 => 0xffffffffffffffffffff01b1dca701f007c01ffc1f27f93ff27ffaf80f8001ff001ff81fc0007f803e0000000007e0000000000003800ffffff0783f063ffffffe1c1e0c7f1ff07fc1fff00c006000c0ee43ffffffe00ffe006c036000077003c03c00f07e0c03801c00380018
  | 1, 1 => 0x1f81f8000000001b00d800000007fffff83f00001fffffff0f80003fff81c0000000ffffc1c0000001c00c0e303ffc1fc0e20fc41ff83ffffff00000000000e0700000007ffffffffffffe0fc07f80ffee7c00e01f8070063f93fc9ff9388d7ff80000f000007ff0001c380000
  | 1, 2 => 0xe03e00f81fff800000000001dc07fe0f003c1f831fff87070e0f063f8ff83fe0fff8ff1ff83ff07ff03ff3f1cfc003e03f1df03be007c1f8000e7fc00039f0000fdfe000703f03fc0e00c7fffffffffffffc7807801e0fc1806003000607021ff7ff1ffc7ffe7fefff1ffe3ffc
  | 1, 3 => 0x38071fe3fe70000e07e3f1fce00000000000001fff8fc71f8fe7380f81fe070000f81fc1ff8380003f00000fc000073e0001c3e00001fc1ff07fc007c1b00d801b000a00000000000001f2789071201023fffffffffffff000380070077c1c0fc0ff03fff1fc1fe0ffc1ffe3
  | 1, 4 => 0xf9bf98fe63ffd3fb7fd8ffb1ffa0000000001ff000000000000ee0380f803e000060f81fc03f8000c1c07c01f007ff00001c0038000601e39e7e79ff1ef9c7ee7fdcfe3dffe0cc0331c729ffc06c00d8ee53fffffffffffffffe381ffff80c7fffffffff803f8ff1ffe3ffc07f
  | 1, 5 => 0xfffffffffffffffb7fd8ffb1ffa7ffffffffffffe0d876c0ed8efd3e6fe63f98fff406c3b6076c77e9ff80000cc00007ff00000360000003800e003ff83807e00fc01ff00fe0fc7ffffffe0fc07c7fffffffff0000000ffffffe00000007fffff83f1fffffce7ffe1f1fffff9c
  | 1, 6 => 0xe03e07f81fff8fe07f00fe01ff0701f03fc0e00c7f03f83ff07018c660660198e394000000000077003f03f00fc000e03e01f003e001ce03e000003fe03e07f00e001fc07fe3fc0ff1ff380d806c00d8ee500000000000000f81fc03f8008c1ffffffffffffffc0fe0ffc1ffe3
  | 1, 7 => 0x1fc00007fc00001f800001fe000701f007c0fffc1f03f807f07ff80660660198e39406c036006c7729ffffffffffffffff01b1ffffb94ffffff0783f0601b00d80181c087f1ff07fc1fff1ce387070e0fe63fffffffffffff06c3b7c06c77283f83fe0ffffff83f01fe03fffff
  | 1, 8 => 0xffc1e0fffff063fff0e0ffffe0c701f03fc0e38c7f03f83ff07118ffffffffffffffffffffc70380c7ff80003fc00007ff0001c7e0000fffffffffffffc1f80ff01fe00ff01f000c01ff01f03f807100fe03fffffffffffff00000007038001ff83fffff800ffff01fffffc01f
  | 1, 9 => 0x19b99f06638e501b0edf01b1dca7ffffffffe00c7ffffffffff018ffffffffffffff000380070000c1fffffffffffff80000000003fffe00000f803fe03e07000fe01fc0701f03fc01ffc1f03f83ff00ff80660660198e394fffc7e38fc7f39fc7fc1ff07ffc0001c003800060
  | 1, 10 => 0xfffffffffffffc000e070000000701f007c0fffc7f03f807f07ff8fff0003fff001fffe0003fff803ffffffffffffff83f01fe0000000ffc7f8fffc0003fff1f8fffe0007f00007fce0001fe00007fe700039919806601c08f93c4838900811c00c003007fc07c0e201c403f80
  | 1, 11 => 0xf81fff8c000000fe0fff1ffe3fc7fffff39fff8fc7ffffe73ff00007f80000ffe00038fc0001c07c01f007ff07c00001fc03b80fffffffffffffc000e001c00030001fff8001ffc0003fff8000ff80660000198e38006c000006c7701fffffffffffff8001c003800060
  | 1, 12 => 0xe03e00f803ffffe07f00fe01ffffffffffffffffe0000000000000000f81c000ffe3001fc1c0007fc7fffffffffffff83f1dfe3bfc07fffffffffffffff9f70f8e1f1fce0003fc0001ff380038fc0000fe73ff0003fff000000000007038001fffffe000000003601b00000000
  | 1, 13 => 0xfffffffffffffc000e001c0e030701f007c01f801f03f807f00f003fffffffffffff000000070380c7fffffffffffff807003e007c007fffffffffffffc608f071e0e031fffffffffffffe0240138027002ffffffffffffff07e03e007c00383c03c00f07e0c7ffe3f1c7e3f9c
  | 1, 14 => 0xffc1f8fffc0073ff80f8fffe00e7ffffffffffffe0000000e07000380f803e07ffe0f81fc03f83ffc0000001c0380000000000381c000fffffffffffffc000007000e0018fe0fc03f1c7380fc07c00f8ee73fffffffff0000000381c7038000007001c0000300001c003800060
  | 1, 15 => 0xe00000f8000003e00000fe000007003000c01ff01f038807100fe0380f81fe0703e31803c1c78387c63f83fe0fff1cf83f01fe03ffb9fffffff07e00073ffffff01f000e701f03fc01ffc7f03f83ff00ff8fffffe3ff8fffcfffffe3ffc7ff9c00c01f007fc07c0e201fc03f80
  | 2, 0 => 0xfffffff803ff80000e071c00030701f007c01ffc1c038007000fe007f07e01f8fc1ce7fc3e387c7839fffffffffffff8c702300460384fffffffffffffc00000001fe00ffffffffc000001ffffffff000003fffffffffffff000381c0000000337331ccc71fa0361db03b63bf4
  | 2, 1 => 0x3fff1ffe3fffcffffffffffffffe0000000f1f0f9ffff81ffffffe3ffffc1ffffffc7ff8001fff8031fff0001fffc063000000e01c00000000001c0e0007fffff83c1f830000703800000007f07ff9ff001f07e03fc77f803e3003000c071c803001800303b90
  | 2, 2 => 0xf9bf98fe63ffd0000e001c00030001c007001c7c00007000e00ef8000e01f8000060000381c70000c03f83fe0fc000f83f01fe03e001f1e00000783f0039c7000e1c1e0070ff0ffc3e07ce0007038e07018c0007fc000001f00003fc000003fff8ffe3ffffcffffe3ffc7fff9f
  | 2, 3 => 0xffc198ffff8e53ff80d8ffffdca00000000000001f038807100fe007f07fc1ff001ffffc7ff8ffff3e3003000c07e08730e181c303c10e03e00f8038e03e07f00fe01dc00fe0ff83fe00000fc07f80ff0003e60003f9f0000fec0003fef8001c07c0ff03fff07c0fe0ffc1ffe0
  | 2, 4 => 0x3fff00000000007fff0000000701c03fc0e00c7f00703ff07018c00f99c0001c6b001fc9c00008d7fff001fff80307ff1c01fffc060fffffffffffffc000e071c0e0000000000001fffe0000000000fffc00001c0070003000001c0038006007001c0000300001c003800060
  | 2, 5 => 0x1fe3fe70000000e3f1fce0fe0ff83fff83fcff87ff0fff07c000003e1f03e7000000078f87ce3c73ce0f07e0c738fdcfc383c18ffff98ffffffd3ffffd8ffffffa7ffffff33fc7efffffff8edfefdc00e01c0000063000381c00000c6330331ccff1ca03601b03b7fb94
  | 2, 6 => 0xffffffff83ffe3ffffffffc1ffc7cdfcfff3fffeffdbfefffdfffdff8ff801e0fc18ff1ff838707830007001c0380300001c00381c060ffc7f81fe3fe73fff1f8e3f1fce7cc0cc7f31c729fd806c7fd8ee5000e01c0000000000381c000000003803e00f8003807003e007c007
  | 2, 7 => 0x380700000000000e0700000007fffffffffc729ffffffffffee500000038070063000000070380c63f83fe000000003f01fe0000000fff807e01c018fff8e071c0e031f000007c01f801f038007f00f003871860618038418e046008c0709ff8ff03fc7fce7ffe3f1c7e3f9c
  | 2, 8 => 0xe03e0000038e03e07f000001dc07fffffffffffc1ffffffffffff83ffe01ffff0000ffe381ffff8001ffffffcf3fe3dffffffffb9fc7be03e00e0000183e07f001c0003003203380ce00160240138027002ff8ff9ffe7fffbff1ff9fff3fff6007c000007ff0000fe000003fe0
  | 2, 9 => 0xe01f8070000000381c7038001ffffffffffe0c7ffffffffffc18ffffffffffffff9c7ee7fdcfe3d8f1cf073c1f8f1ce3f707ee0f1e3fff803e00ffe0ffffc03f807fc0007001c007e30700fc01f803c60
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 109 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 109 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 334 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 334 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 334 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 334 then wireAt i else 0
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
  | 5 => 13
  | 6 => 162
  | 7 => 581
  | 8 => 442
  | 9 => 24
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xe2627677e04a4303daaae67bd675cbb7c566b2e1b792078ab66d1de8aa07e56e8ef6734b4571a09e28e5857b0f7e64ca0840e94d
  | 6, 0 => 0x60abbbe46045a83d5baf8bd75a8a89e855be49a753da37ea53a60af65374ed30513604a0510718705001308a4ed2a8b24ccf15654a464eba49c0e36749058b1047046de14624709c45e2d24144b5620643cb7641434a6cbb429122ba4270b010426017bf42309c3341a696fa41525d383faf2da93f697fe23d63e7b23d20bf173ac85673394e06ca34bdaeee3347c4c7293e3aa326c13bd1200766951ce191ec1cd86a0b1bddf84a1b6b6a931b3906eb1b18e4731abc59711a2adf8918ba055915013b1c14fc20a2132f8816121fadac11d2754710fb5076100d35c70e2fe5ca0e0be4280c1cb3780a09f3fe0840e94d06feb750065cdbe701ba885501b1e652
  | 6, 1 => 0xcb784446ca9e9475c8c80c5ec8528980c66b6c2fc42a8e7ec377cd4bc346093dc24d3e81bf2e5e71bf03b44fbdc26b8abba1d1b6bb68311ebb564858ba2ee8e3b988ad5fb7ba3451b5cafb00b37505bab202cd8ab143ba27aa07e56ea9c0dc27a87f5299a7d4409fa58b7f15a0aa9e4b9f95bb2a9f0c854c9a6ecfa499a0f3d49754f55096c6976195932e6094e9476494817448910a18038ddd0f368dd454b68bafaf9688cf2b1c8348c094832eb277824dc7e2806064867e8314897e7928317d0aa94f7a646b857a57d5bc7a1415af790e398d7868620275214cf2721aa0736f916b116cfe66d46c00fbea6a2e04b068ef6bc463a58e29612844d5610e9967
  | 6, 2 => 0xfe95edc7fcc92f69fc494a6ffbd1ac69fadac852f91a22c5f8e8ad16f67322a9f280cb72f21f9167ef4a2af3ebef358eea14dc8ae958ae9fe848d435e6a0c7c8e5f8b4abe3835321e1b53c44deb8bc5bdbd3981bdba64e26d9a1ec7dd80a0dc6d6df6bc1d643d17cd4b96a99d44daf35d3736f58d236e250cf96f108cde2787fcc10eecccc10c579
  | 7, 0 => 0x157f69d514afd45f14872f92146ac20b1453429013e77ce4134569fd12ad2eae12942db31268587c12373fbc1212276e120d0f3e1155d4ae101efc050ff749110fb609380f8bd8ba0f41c54a0e4914b90d6c65e30c51f0e90c50b1400bb97c800b7efc6a0b09dca10a035224093845fc09380fd4091d346408a4efb708501e4907ef270a07a686a90798688406fe7dbd06f32c2d06e6829306702c4b064302cb060a6a3f05d6688d05af99e505adbcb60587632c05521b8603be1c4f0380f9750307533202ee86d902dd727602c3a51a028fbc02025a284c024094bf023408b500f8bb3f00ef0bbb00e522ed005f6598005e706f00554b50002734cd00241436
  | 7, 1 => 0x2dd621082dbeb0872d6203c12cef1b112cb9b1a42b30777a2aee4e632a2fc9032a23a6d429019fa528a985ec2836015e27ebf91a2711305e26d81385268e3e2926284f6825828054254d36b0246d3a3f24162ede23daaaca2398168022ee679722b6e41b22776461226c49f922471dc4221fe48121b0ac8821af3d442195525020ed1b2620a3afea2099b2251ff62ddd1f87ffb41ed7b4ba1ec9a6f71e703cce1dd253aa1d92d0e51cfd2ec71cc6865b1cbc460c1c923b1e1bf5e1041be55f3a1bbc80bc1b15c9c41ad6f8951a8dc5bd1a8af6b419f6988819b0e46b1974aa80190017cc18a97400184fb25217e67a6017588bd2175861371720c06615aefde4
  | 7, 2 => 0x4ac4243749da3a1a49cd048248f8e88a48d1af4748471d164842edb3483e998a470d966146c385fb458105a445553f88442f350e4424e3624401cc054361a93f432fad3542d1ef4d42a97f844262d82b41e127b1418495e24154813e41525d3840f555e2407b7d1c406ff8b64062af313fb60ec53f761e8b3f710af23f2839c23ee14a163dab0aa53ca5bc673c26095c3c1464d73bdb4f3c3b09ebd638c0cdeb3816df6337a98c5a379c5978378655d4375336a0364414c635bb7e10357ce21035136af3351270d73468a50d3437b002342ef2dd3374073f335a973e33215d393150b2e730c7799b305d900f301fda2b2fc67d4b2f541e0f2f0fa6db2df7d7e6
  | 7, 3 => 0x664bf56965e432356587e99d6586c333657ad6806524d4b464e7d4c564e4a61b64b72dbd647e4f74644e1d58641bf16463e0daa363bac07e6333ab20630f26e162636f976237f40360c81bd360c1d61d60927ba85f7298b15eb618ab5e0501665dfc1d035de078495d43336e5d121f9a5c739df85c1c1bfd5a48bd525a25d2055a206e6359c7dc1a59c2f26f597731125807afe6573113fa5703317c55e8acb9558e6c9d554f9bc4548918885465500e530da23c52fa8c4c52b8583f529f0b415255d86952052695512e1e7d50ea70ae501adb384f95f2914ebea1d94e868bff4e2db7b74d2508124cafc42b4ca055284c65ece54be314eb4b1a76d84adcdeec
  | 7, 4 => 0x82af60f181ae02be80ef5cd97fef43e77fca414b7eea365f7e66151a7e18317f7d4c2e8a7cfd474b7c0430ef7becf60e7ba6b1a07b8ba6dd7b72af877b4e07a07950d60779470c087907a32f7746b30e773e3137770b0b9976517f1f75dbf21974a149527467bfaa73a361e87318b3507293c37e72311bb17188da7f708c04e07086a13e7029254a6f882ad06f646c246f5e2abf6ec382776eb8785b6e21c6c16e1219f96d33b51a6d17df0d6cda83836ca771dd6c9024d66c49f5e96bf320536beaa7626b61bafd6acb82e96a92bb126a5d6d8d6a27a0ed69d70fb969bc484e6983ba1369374aad6918c59368b49459677801c7673c622666ec538866cc6720
  | 7, 5 => 0x9e9479cc9e5cb1dd9deffbfd9dede79d9dea985b9d8d1c679c97ef9c9be9cbad9ba497f59b641de09ad956759abdff369a9a9c9d9a552cae99a96ef6982f7a0698053683979aec3396a7e8639689017e964f252a961636ea94b41c9b93e1bf7c938c4e49936339c592f80c7e92e62c8992ac29d2929e12dc9288cbd191e8810f91c827d09145e2eb9119dd4e8ff38e718ff1716e8fcfc2928fca90598fc75e458fa3d0dc8f58542e8e48e7328de348168d4973298c7e9dfa8c388df98b68f8838b21d22f89a4f14a88f9f6598872aad687fb68ad87acb578872bd33786aa7b2e868e905286824475867edc2c86000cb385ad787d840328a083b3d10982f263ba
  | 7, 6 => 0xb65ded76b60e4c3cb60d5220b5e44287b4a80ba7b487030ab45d2689b458c049b3f2876fb398956eb33ac233b2df2d80b24d02d7b211c25bb1a43039b17be717b1243211b023b70cb0047d23afb30629af8f6a00af85d5b5aecb9c02ad89a750ad59dc9babf9e026ab2aaa4cab1a4f76ab032462aafa63baaaca421faaa356f2aa6898b7a9a5ec08a97aad3aa950ed2ba8e14650a8b1febda84eb3eaa82e5aaba75ee906a73b2015a72663dfa6785f5aa659c14ca5475634a4c3c76aa491ba0ca46f8489a44f2b4aa3f728d6a34b63daa29ec0d4a19e9133a13bc272a11191f4a0d8e4b1a08de753a07ca7059f1be6d29ecd34f39eba2dd19ea4286e9ea2e0ca
  | 7, 7 => 0xd682407dd661e73ed63069a2d5b2ab07d59251c8d58a8fbcd5669d3bd538babdd508b2f7d485885ad43ee6d4d41b1af8d3e910a0d3bdb869d317b4a8d1ab605bd130158dd0e5aa67d0891898d06dac55d0673ba9d028c3cfd002b7f1cf007eb0ceb9b6ddcb214f4fcaed35e5cabe6fb9ca70cbecc97f26a6c945605bc8a5b13cc89752ecc76ff2e0c72e71cbc5c6f0c8c56630fac560cd58c5464492c5035164c4cb2b35c3e3d4c8c2bfcca1c25b0dedc25a6ca3c1ef4465c1653676c1609695c1496cc6c0e3abc1bfba1f23bf245ce1befd5c2bbecab730bd816734bd55688bbb0557aab8deae60b89a4bd5b7df36a2b7a1f54db777c4cfb6f41cf1b6818d58
  | 7, 8 => 0xfdf82894fdc43424fd0886c5fc207a69fbabf493fb33ed66f9ff19d6f9d3f21af8db926ff8512d02f84c2abff737edbcf6a95778f5e18264f3e928d1f354fcf5f25a7e4bf17aa4aaf0a6c10cf02ed9c8eeb07172ed34f022ecb0f16cebd59006eaebbb35ea7f0b18ea57d1d5e9cd3fa4e9b89e12e9a9c4c8e906d8e5e8058559e7aea8f4e7a6a1a8e6ef4b73e67819d0e668c321e5ab5162e505ec6ae4cb9d88e36e1681e33aab69e32ee5ede2ad2a9ae123dac1e10e0a44e07c1b2bdfb0da9bdf9c6344dea2a43dde88292ede2370f6db8d692edb47a8dbdb17a115dabdd3b8da23aeafd9ec8cf9d9c8a6edd94ddc09d8ee7ca3d823e535d7a72a1fd70ef100
  | 7, 9 => 0xfff47b90ffd7375eff8b23f4fe65bf22fe0072e4
  | 8, 0 => 0x1cd5a4781cca14431c923b1e1bfa5e071b23c1681aea0a4d1a8a871e19cec22117beeb92179e9253173498bd165c071915c9f8f41526407d143b447a13ed5e2f13d5d671131dc8b9127e0843120ef87c11f56dd8118dea88113f630611337061111e3cd8102591bf0fc3b1df0e6d5e210e0815b50dcb36fc0c773f860c0d30c80bfe0a830bec28f30a944c7d0a6e173a0a39349c09d68ccf09b19a3509362f25089092cb0833f08108194032068a02260630f1ee05a2ea1504d9263804c063540449746d03c2c1ef03b7b6530335e21d02c99fc802364b0c0207384501f7827101dbcf08019a688e01203cb5011ae94c00e490f200be36b100274461000e139f
  | 8, 1 => 0x3e8e344a3e70b6583dcde5873d5b38783d421e443cecc7523cd658e83c82caf53c5a87423c4fa66a3ab9038338e1339038b598033794f8c737933a5536c157f036b8da2f357573b835630c2d351f28e734f2412834bd8eb9345e83af33edf9433396ca9332f7a626326090e2320ae77e31e4c1ee2ecb0af82e8161812e5ad0f42e4d59812d8b3b7e2d0125432c54b4db2c4e2eb92be20e382b7e99432b6edaf12b1278c22adb030f2a8b9da72a4383fa299e18fb28e43b1e28c93b4a28560be227b71d742786766c277001772629e4ba25050bbd23c8f7f12337f35b224ab55920d44a1520b83af5209f67771f6c42e51ec5cdd51dedaf2f1cf51ab41cefb712
  | 8, 2 => 0x586cdc5d5843cc14583b584c5783654a5717c7b157071c3856f6dacc56cab36256bc14ea565f831b5648323b55eec6f455ce8c7e55ca6f1f55c2959054b7c9be549db7245497707f545d714d53a138d5538ddbd752f4ce4052c2d7205288adbf5259d3f651e8ca4851b693ab50a5f51e4fd860234f47666b4f07d6a84ef8d9b44ed2f40a4e3841324e0b92d54e035e944d654bd94d1f0d0a4c976bcf4beff0934b3b30b148b8799548729a874824c61847eda46b47aa86504738fc714719203d46710d20460f7327455186bb45189047446de8f6431145a4426fb33d4127055140fbaa5140c7e707404f1c0b404bf1993fff186a3ff68f7c3fddf2f03f3c6838
  | 8, 3 => 0x78b37b6278684b4e77a3a0f87761408c775fe21d77564bb976f5200b7610422375ae762f75a338447588bd35758352767579939174b9889f744b2fc673f5bfea73c806ee723112c2716e180b712464306ffb47d66fe334a96efb5b9c6ecbe70b6e9f6f316dc9ac696db13d6a6d3d86646c9dac1a6c2af9786bdfc9916ba28d86698745fb6905f1de687be4eb6731f4e2670c27f9669636966633c4bb64fe0ced640b0b2163e0daa3634f8431632cf8986256236e611f4c9560941d755fc487ff5faa0f485e9e16115e76f40d5e48a0085e46c38d5e10b92b5d8d47e55cd9d4965b642e405b104e755abc8ed05a3189ca59c2f26f58afec9558804da1586e33b0
  | 8, 4 => 0xa37439409efa078e9e7fde839e6b37349c97ef9c9b8568679b1796dd9a352d209a24df7599f3538199a889eb99563c299754d10995a5e402953fb48c94701f1693ef512a93b4f3169358614792e0a5cc92b76c1d92271bc392251e7690cc628290bdf7529089b0018fba1a8b8ebfc4d98dfc005e8dbb17a38cf5db518ca08ee2898adeb087d44ae6878bfb77873abcfc86c9be12869920c38677b9c985d3a58185618e7785096e758379858d82912c538245fc6c81f3a59081825f1680f8674380bf2f297fecd8c47f3218677e66cd0b7e439ce07df89e587dbe67387d7af2fe7cab5d887c5139427bf5a68f7b71e4607b6994847b4f81ea7b34b1e67b0410d4
  | 8, 5 => 0xcddad769cd80cb62cd75390ecd087d4bcad798a1caa8a944c93813c2c8f62405c894752ec78e6c5ac76bee69c749d4ecc625c1e1c5abd254c4fea445c4f361c0c4c3a943c3c94e1ec25a6ca3c1c961a3c1a17268c0eaf8b0c0b1d38bc01b633abf043721be91d0bebe7b3d42be3fcc75bd29a123bceb6dddbbec2fc5bbe65413bbaadb1ebb055daaba6412eab94a71c2b6b87180b607d779b5f3d32ab5416367b5384203b4a29fe5b3951b0ab2c58594b0c4b8e6b07988ffaff52370afa9f389aec60e88ad50cfe1ad3efc7bac905a35ac857047abf439c8aba72f48aa8f5ebaa9dcb0daa9167427a787170ba75b7a56a6c36e48a69ea38aa5b90342a443ceb6
  | 8, 6 => 0xfdcbb131fc481500fad91c3efa227f4ffa15893bf84c2abff69e198df6434feef50052a3f4ea3e47f3b5d1abf3481209f11ca230f0a5c57bf08df936f023cf4befbe63c0ef56e089ef463ff4edbd9712eb5d2db6ea8d9840ea52f08fe9c11186e7919837e6c9add1e5b9d19ce5439b84e48b24f7e47ff537e3db6be9e3bc4c74e1daa23bdffc3c88dff6d8e6dfe85ed1df995cf2dd2676c2dcdb46dbdcae7700db78bcafdb22e5a3da5a1057da3e4308da3bba91d8a058a1d87e4693d76b586dd6d9413cd5a17579d51ac2fbd4950c5cd4029aa7d3360f72d0512d86cf539ec1cf1ff9efce24560e
  | 9, 0 => 0xfbb07c3fd54d50f2d292fa8ecd3d5fe9cd087d4bb2f317faac905a35aa179779a68b95239222e770904481bd6ec382776992b6f763e0daa33f2081f1343d60ba31caa44b2efa42272eaf1240227957f719d9378513753dcd0ebf39420a79ceff
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x51081201000346210a6000017181250c0b92c62a0a8a000000051081201003006210a60000048c4214c0000090b2401800018131085300000046210a6000067085304c0000c210a60980000c436085300
  | 6, 0 => 0xa2102402000000003840400ce10a60980000000000a101000004c02a404000000021040400000004088080000000021010000000108202005418c544c0000001300a901000000688520000000c21024040000094038808008e29aa61800000000000001000004a00c404000008503880000000b00a90100000160152020000000108202000000043040c000010a0b100000000001210100338429826000000000204404000018842900000003108520000000000000020062184304c0000000b00a9010015063151300
  | 6, 1 => 0x10220200710c1048c0000000004208080184028c130000310c2182600000005805480800c62a0a898000000610c120000000c09284040043158434c00000000042080800dc10485300000004a01c404000000000000400003084090100012610c130000000c090a400000000043040c0000308409010018c541513000000000108202006100a304c0000ce10a6098000000464852000000042982400000018430480000001b2429000000000000001000002c02a40400000000000040000188429000000036085200
  | 6, 2 => 0x2000008503880000862b086980000000000a10100000c210240400000000184040000000070808000000006101000000d128404005710d430c0000003024a10100118560c130000000c2102404000008500880000000000108080000260152020033842982600000005805480800c62a0a8980000000010c10400338429826000056184304c00000000000000800002601520200000428244000062184304c000000288409008000061081202000002c02a404000018420480800c22b060980001c021441300
  | 6, 3 => 0x310c2182600000018125080800003284090100000000021010000000218206000008530480000000b00a9010000016015202000000010220200000c421480000ce10a6098000000068942020000000000002000000021040400001b042900000001601520200000000000020000000018404000000000000800000008410100000c010a40000000940188080000000000008000025002202000006210a400000018420480800000b00a901000003108520000000429884000000080304800008c2b0609800000026015202
  | 6, 4 => 0x20000098054808000032840901000001601520200230ac1826000072550544c0000003004290000000160152020038860804600000000021040400001b0429000000026015202000004c02a404000009401880800003024a101000000010c10400000000000020000000028404000012801101000000008410100000001082020000984304c0000000b00a901001d83048530000000c2102404000001a21480000003084090100118560c1300000002090a400000000021040400c0082429800000000000001
  | 6, 5 => 0x10a01100000000010c103
  | 7, 0 => 0x1024400000000000000000000000000200000000000000000000000008000010d0388000000000030808000000084101000000000420400000d80088000000182091000000000000002000000000000000000000000100000000000008000000000003000008680c40000000002044040000000000010000054412200000000000000200001442048040000000090810000002802200000000d18240000000c50488000000000000008000006885200000000000c20400000002104040000000000020000000002100
  | 7, 1 => 0xa690a400000014d30480000002b060900000000000a1010000042982400000000000000800000000000100000460c1200000000000000a00001883048000000000070810000003806200000000702440000000000000000000000000000000000080100000000002a20400000000000000000000050810000000085100000000000c204000000a008800000010201100000000000e102000006c10a40000001584348000000000408808000000015102000000002420400001883048000000000000000000000000000
  | 7, 2 => 0x20000184304800000000040881000000001510200000c628a4000000081018800000000000001800000008110100000ac18240000000002044080000000000008000000000003000000000c20400000000000000000000070808000021416200000000002c20400000c105880000001b001100000000640e2000000000000000000000000000c0000280a0900000000000000100000c298240000000c9008800000010a60900000000000000400000c2182400000000000000000000000000200000008c1200
  | 7, 3 => 0xc20000000022148000000000000000000030402200000000000000800000c901880000000000108100000000000040000000000002000000043040c0000000070810000030406200000002c02a404000001a2148000000000000008000000000001000000002a204000000003840400000000108080000000941020000000100200000000a0488000000000000018000000006102000004081c400000000003840800000000000080000360852000000060980400000000000840400002a0a89000000005812200
  | 7, 4 => 0x1282040000000000010000000040881000000294d200000000000c204000015054480000000000000080000068c12000000000014202000000025040800001b2a01000000000000006000000101c400000009903880000000000308100000000021010000000000004000015830480000001b0011000000000006101000000000000400000020188000000000000008000000000004000002090a4000000058054808000000000000000000000e10100000001022040000000210408000001c649000000000002102
  | 7, 5 => 0x1c204000000e01880000000b00a90100000360852000000060980400000001604880000000000a8810000000000003000000000000200000d9400800000010a09100000000000000400000ac804400000000e2148000000310609000000052402200000000010a2000000158434800000030042900000000000000300000a6824400000008504880000000000508100000000000010000000000000000000000000c0000000000018000050141200000000002a20400000c10188000000000000018000000806200
  | 7, 6 => 0x102440000001490388000000000010800000000000002000006c00440000000d921480000001b0429000000052406200000000700c40000000000000000000132011000000002802200000000010820200001592148000000000408810000036002200000000c81c400000000000000c000000000000800002148120000000409824000000158434800000010a011000000016402200000000000000000000d80088000000000070810000063151200000000018820000000000284040000000420808000016015202
  | 7, 7 => 0x210408000000042080800002140220000000001022020000085038800000000001081000000000e1010000001182400000000000000400000000000000000000061020000000000000000000000000400000000000100000000941020000000000002000000000000c000000000000800000000e10000000a682c400000001a304800000000000000800000080e20000000001082040000184304800000010a64900000003608520000000649824000000000000000000010a609000000000806200
  | 7, 8 => 0x702440000000020388000000000000008000036540200000000d10a400000000000000000000004088100000000000000000000000008000000000000800000000000080000560c1200000000900c400000000025040800000040310000000000000000000000128204000001a214800000001407100000003640220000000000000060000000000004000000007081000000009410200000ac21a4000000000000000000010a209000000036085200000000000000400000001044000000014031000000063151200
  | 7, 9 => 0xc202000000000000400000146090000000000000010000000000008000000000000000000004a081000000008110200000408244000000000000000000000000001000002140e20000000802024000000184204808000021a86100000000000a102000006c00440000000002044040000032071000000000000004000006080c40000000002504080000000600800000000000001000000000c204000000000000800002a0a8900000000000e101000000000420400000000000040000182429000000003806200
  | 7, 10 => 0xa880440000000d821480000000006088000000008c5200000000001420400000d8008800000008242900000000000000100000c62a2400000000000000c0000000000008000000002100000006c10a400000000000000000000044290000000008c1200000000000000200000c9048800000000005081000006255020000000a490a40000000000000000000292609000000030412200000000001420200001193048000000000000010000000094102000000000000000000000000000000000050810000030406200
  | 7, 11 => 0xc62a24000000002214800000018203100000000000a10200000608244000000002304800000000000001000000000e1020000000000000000000000000400003086090000000000021020000000000008000015054480000000000000000000028c1200000000000000000000000000000000000010810000000084102000000000000200000d9500800000018201100000000000000100000ac18240000001883048000000132011000000000000001000000001c2020000041214800000010a609000000000812200
  | 7, 12 => 0x500c400000000020440400000040310000000214c1200000000001c2000000000204408000001c09100000005440e200000000000000200000c1018800000000000000800000000e101000000718a40000000000000080000000000008000000000001000000900c40000001510188000000000000008000036002200000000710a400000018430480000000000108100000008062000000000000004000000000000400001b042900000000000000100000ac18240000000850488000000000000008000000094102
  | 7, 13 => 0x102204000000020440800002b060900000000001510200000001282040000000008404000029209100000000000e10000000001022020000002018800000021a86100000000280220000000000142020000058054808000000000000800000000210200000000142040000012018800000000000000800000000e100000000000000800000002044080000000000010000000084102000000101c400000000005440800002b06090000000038c12000000000000002000000000840400000000000080000620c1200
  | 7, 14 => 0xd10a400000000000000c00001b0429000000000006102000000500c400000000a0488000000318a89000000002802200000000000000600000000000040000302429000000000000000000000001c2000000000028404000000000000000000000a101000002c02a4040000098054808000010a09100000000000210100000000000000000000000004000000003080800000008110200000a6a98400000018430480000000040910000000000000020000000014204000000203880000000000a8810000036002200
  | 7, 15 => 0x428244000000151214800000000000001800003041220000000a898240000000000284040000000000000000036085200000000010820400000022148000000000000000000010485200000000000000000000c131480000001826010000000000061010000000000000000014d008800000000442900000004241220000000000000000000099008800000010a609000000003812200000000000420200000120188000000000050808000000812200000000000000200000000000040000014071000000036002200
  | 7, 16 => 0x1082040000000210404000001c4290000000360412000000000000006000000e2148000000000408810000000006102000000010a20000000000000000000000860818000000000000000000001c202000000005440800001b0011000000000000001000006c10a40000000000000040000000408810000000000002000000110a400000000000000000000000000100000008c12000000000000002000010d4308000000000010810000030485200000000000c20200000004304100000300429000000000000001
  | 7, 17 => 0xc498240000000000000040000014a89000000000094102000000100c400000000a314800000000000000800000000000100000000042040000000204404000000003081000000000000000000051824000000000000004000000001080800000008410100000001282040000000000004000030860900000000000a102000000010a20000000003104000000000000000000000084101000000710a40000000d82148000000182601000000005812200000000d182400000000001840000000000a8810000000015102
  | 7, 18 => 0x28c12000000000000000000000e0088000000000000008000000000002
  | 8, 0 => 0x2c20000000004244000000000000010000000002100000000000420400000000000040000000000020000000000004000000000000400000000000080000000a2880000000000a102000000000000000000005404000000000000010000000000001000000000000400000000000080000000000008000000000000000000002c200000000000000800000000000200000000061000000000000006000000000000800000000b0800000000012102000000000000200000001044000000000050808000000085100
  | 8, 1 => 0x19220000000000084000000000000000000000002100000000000000200000000000100000000000000000000000003000000002420000000000000000000000050800000000000001000000000000000000000000080000000090808000000000001000000000000600000002044040000000010800000000085100000000000c20000000000000000000000608800000000000002000000000420000000005304000000000010800000000101100000000000000200000000000080000000800800000000000002
  | 8, 2 => 0x420400000002044040000000000010000000150100000000010a2000000000000008000000060880000000000000000000001022040000000404400000000000000800000004110000000000000060000000038400000000000001800000008510000000000000040000000304400000000020880000000000e100000000000c20000000000384000000000000010000000006100000000001c20000000003004000000000050810000000000004000000000000200000000000040000000030800000000012100
  | 8, 3 => 0x484000000000000008000000000001000000001c20000000000000080000000000010000000000001000000000000400000000000080000000000000000000002102000000001420000000000484000000000428800000000000001000000000420400000004344000000000000010000000101100000000000000200000000000080000000a48800000000081102000000010a200000000000000400000000708000000000c5100000000000000600000005144000000000030800000000000001
  | 8, 4 => 0x40000000304400000000062880000000008110200000000000060000000028408000000007080800000000210000000000000040000000504400000000000002000000000e100000000029820000000000084000000000000010000000006102000000000000400000002044000000000000008000000000002000000000000800000005404000000000000008000000000002000000000000200000000084000000000070808000000000002000000010220200000000000040000000000010000000000003
  | 8, 5 => 0x420000000000384080000000000008000000000000000000010a200000000000000800000000000080000000000030000000000000000000021440000000006088000000000000030000000000008000000000000800000000a88100000000121000000000192200000000000000000000004288000000000000030000000182200000000002840000000000000000000000061020000000000008000000000000c0000000a6080000000000210000000002922000000000028408000000042880000000014d100
  | 8, 6 => 0x1420000000000000100000000000000000000081100000000001c200000000053440000000000b0800000000000001000000000000400000000000000000000010800000000006100000000001c200000000003840800000004288000000000c11000000000004202000000005440800000000308000000000c1100000000002420000000000384000000000000010000000000004000000000c20400000005244000000000070808000000006100000000000420000000000484000000000600800000000109100
  | 8, 7 => 0x2a204000000000000c00000000a8810000000016100000000001c2000000000000004000000009081000000000a101000000001420000000003044000000000608800000000000000000000000c204000000000000c000000000001000000000000200000000000020000000018404000000001081000000000000300000000000080000000000004000000001080000000000000400000002982000000000000004000000000000000000010d10000000002a220000000000084000000000010808000000000003
  | 8, 8 => 0x1922000000000028408000000000001000000000a10000000002a220000000004144000000000a008000000000c5100000000001c2000000000000004000000009080000000000e10000000000142020000000000004000000003080000000000e102000000002420000000000384000000000600800000000006101000000010a2000000000008400000000005080000000000000200000001022040000000008400000000000002000000000000300000000242000000000324400000000007081000000000a100
  | 8, 9 => 0x10220200000002044000000000000000000000000001000000000000400000003044000000000010800000000000001000000000000200000003144000000000000008000000000000000000010a200000000000000800000004288000000000c1100000000021a20000000000000000000000428800000000000002000000001c20000000000000000000000070800000000085100000000000000400000002144000000000608800000000000003000000000000400000000000080000000090800000000000004
  | 8, 10 => 0x4000000000000800000000000080000000061000000000000002000000000000800000000000080000000000030000000102204000000000000400000004288000000000c1100000000010a2000000000000004000000060880000000008110100000000000060000000304400000000060080000000000a100000000018a200000000000840000000000b0800000000000000000000001c204000000000000c0000000050800000000015102000000000420000000000384000000000a00800000000000001
  | 8, 11 => 0x2a020000000000000080000000010800000000006100000000000000400000003244000000000000000000000041100000000010a2000000000204400000000040881000000001210000000000000040000000204400000000003080000000000000200000002a2200000000000000400000000708000000000021000000000024200000000021440000000000000180000000c1100000000000000200000005444000000000030800000000140100000000001c2000000000048400000000000001800000000a100
  | 8, 12 => 0x1420200000005444000000000000008000000000001000000001c20000000000084000000000030808000000006100000000002420000000000544080000000000000000000012100000000001c2020000000018408000000000000000000000a10200000000000020000000000004000000005080000000000a101000000018220000000000284000000000010808000000000002000000000000400000000000000000000608800000000000001000000028a20000000000084040000000000000000000000001
  | 8, 13 => 0x10000000006101000000000000400000000384000000000000010000000000001000000018220000000000184000000000000010000000012100000000000000400000000000080000000000010000000000001000000010a20000000000084080000000608800000000012101000000010a200000000000000800000004288000000000c1100000000000000200000000084040000000050800000000000004
  | 9, 0 => 0x400000000000000000000000000000000000000000000000000400000000000080000000000008000000000002000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000008000000000001000000000000000000000000000000000000000000000000000
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_63 roots_63 9 s ws hint
  | 1 => checkCutEntry dom_59 roots_59 7 s ws hint
  | 2 => checkCutEntry dom_125 roots_125 8 s ws hint
  | 3 => checkCutEntry dom_111 roots_111 7 s ws hint
  | 4 => checkCutEntry dom_95 roots_95 7 s ws hint
  | 5 => checkCutEntry dom_31 roots_31 6 s ws hint
  | 6 => checkCutEntry dom_47 roots_47 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_111 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_95 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_127 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_127 == dom_127) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_127 goalM u ys) : RunD dom_127 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_127 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
private theorem z5_160 : ∀ i, 160 ≤ i → i < 161 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 160 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 161 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64))) (range_split (range_split z5_80 (range_split z5_96 z5_112)) (range_split z5_128 (range_split z5_144 z5_160))))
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
private theorem z6_336 : ∀ i, 336 ≤ i → i < 351 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 15 336 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 351 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64))) (range_split (range_split z6_80 (range_split z6_96 z6_112)) (range_split z6_128 (range_split z6_144 z6_160)))) (range_split (range_split (range_split z6_176 z6_192) (range_split z6_208 (range_split z6_224 z6_240))) (range_split (range_split z6_256 (range_split z6_272 z6_288)) (range_split z6_304 (range_split z6_320 z6_336)))))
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
private theorem z7_592 : ∀ i, 592 ≤ i → i < 601 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 592 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 601 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 (range_split z7_112 z7_128)))) (range_split (range_split (range_split z7_144 z7_160) (range_split z7_176 (range_split z7_192 z7_208))) (range_split (range_split z7_224 z7_240) (range_split z7_256 (range_split z7_272 z7_288))))) (range_split (range_split (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352)) (range_split (range_split z7_368 z7_384) (range_split z7_400 (range_split z7_416 z7_432)))) (range_split (range_split (range_split z7_448 z7_464) (range_split z7_480 (range_split z7_496 z7_512))) (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))))))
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
private theorem z8_336 : ∀ i, 336 ≤ i → i < 342 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 6 336 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 342 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 (range_split z8_96 z8_112)) (range_split z8_128 (range_split z8_144 z8_160)))) (range_split (range_split (range_split z8_176 z8_192) (range_split z8_208 (range_split z8_224 z8_240))) (range_split (range_split z8_256 (range_split z8_272 z8_288)) (range_split z8_304 (range_split z8_320 z8_336)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 27 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 11 16 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 27 → Z 9 i = true := (range_split z9_0 z9_16)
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

def target (x : Fin 7 → Bool) : Bool := (1770640969873369945107719480952706903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [1, 12]⟩, ⟨.and, [11, 13]⟩, ⟨.or, [0, 14]⟩, ⟨.and, [9, 15]⟩, ⟨.not, [16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_95863__k11_aux

theorem PEqualNP.Outside.V_meta_95863__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1770640969873369945107719480952706903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (1770640969873369945107719480952706903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_95863__k11_aux.upper, PEqualNP.Outside.V_meta_95863__k11_aux.lower⟩
