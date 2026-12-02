import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129622__k12_aux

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

def dom_7 : Nat := 0xff
def goal_7 : Nat := 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_35 : Nat := 0xf0000000f
def goal_35 : Nat := 0x33333333bbbbbbbb33333333bbbbbbbb33333333bbbbbbbb33333333bbbbbbbb
def roots_35 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 5 0]

def dom_44 : Nat := 0x111100001111
def goal_44 : Nat := 0xf0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000ff0fff0ff000f000f
def roots_44 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xbb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb00bb
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_21 : Nat := 0x330033
def goal_21 : Nat := 0xa0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f0a0a0f0f
def roots_21 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_25 : Nat := 0x3030303
def goal_25 : Nat := 0xaa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff00aa00ff
def roots_25 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_38 : Nat := 0x5500000055
def goal_38 : Nat := 0x3333333303030303333333330303030333333333030303033333333303030303
def roots_38 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0xffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff0000ffffaaaaffff
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xffff00000f0f0000ffff00000f0f0000ffff00000f0f0000ffff00000f0f
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xb000b000b000b000b000b000b000b000b000b000b000b000b000b000b000b
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff00ff
def goal_23 : Nat := 0x8a8a0b0b8a8a0b0b8a8a0b0b8a8a0b0b8a8a0b0b8a8a0b0b8a8a0b0b8a8a0b0b
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0]

def dom_39 : Nat := 0xff000000ff
def goal_39 : Nat := 0xb3b3b3b30b0b0b0bb3b3b3b30b0b0b0bb3b3b3b30b0b0b0bb3b3b3b30b0b0b0b
def roots_39 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_43 : Nat := 0xf0f00000f0f
def goal_43 : Nat := 0x33003300bb00bb0033003300bb00bb0033003300bb00bb0033003300bb00bb
def roots_43 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_46 : Nat := 0x555500005555
def goal_46 : Nat := 0x3033303300030003303330330003000330333033000300033033303300030003
def roots_46 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_51 : Nat := 0xf000f000f000f
def goal_51 : Nat := 0x88883333aaaabbbb88883333aaaabbbb88883333aaaabbbb88883333aaaabbbb
def roots_51 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x88aa00bb88aa00bb88aa00bb88aa00bb88aa00bb88aa00bb88aa00bb88aa00bb
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xa000f000a000f000a000f000a000f000a000f000a000f000a000f000a000f
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0xa0a0ffff0a0a0f0fa0a0ffff0a0a0f0fa0a0ffff0a0a0f0fa0a0ffff0a0a0f0f
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x333300000303000033330000030300003333000003030000333300000303
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff00aa00ff000000ff00aa00ff000000ff00aa00ff000000ff00aa00ff
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_60 : Nat := 0x1111111111111111
def goal_60 : Nat := 0xf0ff0000000f0000f0ff0000000f0000f0ff0000000f0000f0ff0000000f
def roots_60 : List Nat := [xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffffffff
def goal_31 : Nat := 0x888a000b888a000b888a000b888a000b888a000b888a000b888a000b888a000b
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_47 : Nat := 0xffff0000ffff
def goal_47 : Nat := 0xb0b3b0b3000b000bb0b3b0b3000b000bb0b3b0b3000b000bb0b3b0b3000b000b
def roots_47 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xa8a8b3b38a8a0b0ba8a8b3b38a8a0b0ba8a8b3b38a8a0b0ba8a8b3b38a8a0b0b
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0x8888003388aa00bb8888003388aa00bb8888003388aa00bb8888003388aa00bb
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x303300000003000030330000000300003033000000030000303300000003
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xa0a0f0ff000a000fa0a0f0ff000a000fa0a0f0ff000a000fa0a0f0ff000a000f
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xa8a8b0b3888a000ba8a8b0b3888a000ba8a8b0b3888a000ba8a8b0b3888a000b
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (5, 1), (2, 3), (7, 3)]
def r1sG : List Nat := [2, 4, 5, 2, 7]
def r2sG : List Nat := [0, 0, 1, 3, 3]
def mpG : Nat := 0x1f
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_7.map (· &&& dom_7)
def goalM : Nat := goal_7 &&& dom_7
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xd4bda944
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0ccaa
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 8 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x5b34
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x31c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_7 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_7 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_7 goalM u ys) : RunD dom_7 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_7 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_7 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_7 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_7 roots_7 goal_7 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_7 goal_7 := by
    have h0 : isConstB dom_7 goal_7 = false := by decide +kernel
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

end S_7

theorem low_7 : Lower dom_7 roots_7 goal_7 4 := S_7.noCircuit

namespace S_35
def pairsG : List (Nat × Nat) := [(2, 0), (2, 3), (35, 3), (34, 32), (35, 33)]
def r1sG : List Nat := [2, 2, 35, 34, 35]
def r2sG : List Nat := [0, 3, 3, 32, 33]
def mpG : Nat := 0x1f
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_35.map (· &&& dom_35)
def goalM : Nat := goal_35 &&& dom_35
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xa0489875
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf00000000c0000000ca0000000a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 36 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x73f4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x60d6
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 5 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 5 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_35 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_35 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_35 goalM u ys) : RunD dom_35 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_35 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_35 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_35 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_35 roots_35 goal_35 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_35 goal_35 := by
    have h0 : isConstB dom_35 goal_35 = false := by decide +kernel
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

end S_35

theorem low_35 : Lower dom_35 roots_35 goal_35 4 := S_35.noCircuit

namespace S_44
def pairsG : List (Nat × Nat) := [(4, 0), (8, 0), (4, 36), (12, 44), (40, 32), (40, 44)]
def r1sG : List Nat := [4, 8, 4, 12, 40, 40]
def r2sG : List Nat := [0, 0, 36, 44, 32, 44]
def mpG : Nat := 0x3f
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_44.map (· &&& dom_44)
def goalM : Nat := goal_44 &&& dom_44
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x85c1e5a4
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x4444000000022000000220101000001010
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 45 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30e8d
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3ca2c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_44 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_44 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_44 goalM u ys) : RunD dom_44 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_44 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_44 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_44 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_44 roots_44 goal_44 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_44 goal_44 := by
    have h0 : isConstB dom_44 goal_44 = false := by decide +kernel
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

end S_44

theorem low_44 : Lower dom_44 roots_44 goal_44 4 := S_44.noCircuit

def isoMv_11 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_11 : Lower dom_11 roots_11 goal_11 4 :=
  lower_iso isoMv_11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_21 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_21 : Lower dom_21 roots_21 goal_21 4 :=
  lower_iso isoMv_21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_25 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_25 : Lower dom_25 roots_25 goal_25 4 :=
  lower_iso isoMv_25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_38 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_38 : Lower dom_38 roots_38 goal_38 4 :=
  lower_iso isoMv_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

def isoMv_49 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_49 : Lower dom_49 roots_49 goal_49 4 :=
  lower_iso isoMv_49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35

def isoMv_52 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7

theorem low_15 : Lower dom_15 roots_15 goal_15 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_11

namespace S_23
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (16, 0), (5, 1), (2, 3), (7, 3), (7, 23), (16, 17), (21, 17), (18, 19), (21, 23), (22, 23)]
def r1sG : List Nat := [2, 4, 16, 5, 2, 7, 7, 16, 21, 18, 21, 22]
def r2sG : List Nat := [0, 0, 0, 1, 3, 3, 23, 17, 17, 19, 23, 23]
def mpG : Nat := 0xfff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_23.map (· &&& dom_23)
def goalM : Nat := goal_23 &&& dom_23
def NN : Nat → Nat
  | 4 => 8
  | 5 => 11
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfadbc351e89b402e8a1670c087f6a35c5885da27319304d213e0678d11c09a29
  | 5, 0 => 0xe75ece4ebe8db99ab98739f59907ccfb8a1670c087f6a35c6874ab8064332150521f5dd5435130c21475c3a9
  | 6, 0 => 0xb98739f5
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff0000330033aa00aa0f000ff000f0cc00cc5500550000ff
  | 0, 1 => 0xfc00fcff00ccff00aafa00faa000a0aa0088
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x7a29473284725447321472144356042540432104
  | 5, 0, 0 => 0x7325957d32550732547325450725440732147a3255c73255b73255032504732515
  | 6, 0, 0 => 0x73254
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
  | 5 => 24
  | 6 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 24 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf8458e568295d6aa71a9707b
  | 0, 1 => 0xf7bff5fecd6a568560
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfc018fff83bfc40e7000703f
  | 0, 1 => 0xe70ff0ff8ff8c40ff0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 14 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 14 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 14 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 14 then wireAt i else 0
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
  | 4 => 5
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xb98739f54ba2125c435130c241ed9eeb17eb0134
  | 5, 0 => 0xbf0ce86eb9049c2f6de027f7155da402
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | 5, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 1 => checkCutEntry dom_7 roots_7 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_23 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_23 == dom_23) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_23 goalM u ys) : RunD dom_23 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_23 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 8 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 8 0 = true)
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

namespace S_39
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (5, 1), (2, 3), (7, 3), (35, 3), (4, 36), (5, 37), (7, 39), (34, 32), (35, 33), (35, 39), (38, 36), (38, 39)]
def r1sG : List Nat := [2, 4, 5, 2, 7, 35, 4, 5, 7, 34, 35, 35, 38, 38]
def r2sG : List Nat := [0, 0, 1, 3, 3, 3, 36, 37, 39, 32, 33, 39, 36, 39]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [7726763606016]
def xsM : List Nat := roots_39.map (· &&& dom_39)
def goalM : Nat := goal_39 &&& dom_39
def NN : Nat → Nat
  | 4 => 13
  | 5 => 13
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf1a2cef2e7213d63e439d967db6b3943cb872bd7a71197397ea6ce1f6ec2c0b36a014ba2630cbc935a1d3e362abfbed414657225
  | 5, 0 => 0xba6e77ceb6f5a4a5a7119739a58940fe9b5b93198fe2317a76e5fe7b708f5669661cc8033e9727f53bfcf2ea2b6625b429f1a578
  | 6, 0 => 0x76e5fe7b
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff8800000088cc000000cc4400000044ff00000000f0000000f0bb000000bb3300000033
  | 0, 1 => 0xff000000ccfa000000faff000000f0ee000000eeff000000aaaa000000aa0f0000000f5500000055
  | 0, 2 => 0xfc000000fc
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x114c741a8094188a141950941890041894042a9274128074194c94115074188c04188a44188204
  | 5, 0, 0 => 0x3808aa500caa4a00625011e31154a0188a841b8455280622a91a31154a3115405008aa3a0c4c2a95631154a0188a64
  | 6, 0, 0 => 0x188aa4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 40 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x77cd30fce7209f8831d637d80c6
  | 0, 1 => 0xfce7df6ffdbfbdfed0db438a724b
  | 0, 2 => 0x3fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe938a4e0000ff039c0fffd6c7
  | 0, 1 => 0xffe3dfcff02dbcfff2dbc18fd243
  | 0, 2 => 0x39f8
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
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
  | 4 => 16
  | 5 => 9
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xf027716ee91c8972d8a9a924bb4da4f5b96977bfb6f5a4a59b5b931976e5fe7b6d592d153e9727f53694e4722ffd691d2ffabb1e29f1a5781e5b4ca9192ff349
  | 5, 0 => 0xc4a547d2a7717904a25e479892bf07eb8ac538fc5e2627a4385d57c42b3eec7d195b4b5b
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x58658511
  | 5, 0 => 0x29941
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 2 => checkCutEntry dom_35 roots_35 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_39 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_39 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_39 goalM u ys) : RunD dom_39 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_39 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 13 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 13 0 = true)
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
  scr dom_39 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_39 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_39 roots_39 goal_39 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_39 goal_39 := by
    have h0 : isConstB dom_39 goal_39 = false := by decide +kernel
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

end S_39

theorem low_39 : Lower dom_39 roots_39 goal_39 7 := S_39.noCircuit

theorem low_43 : Lower dom_43 roots_43 goal_43 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0000000f00, 0, 8)] (by decide +kernel) (by decide +kernel) low_35

namespace S_46
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (8, 0), (4, 36), (12, 44), (34, 32), (40, 32), (38, 36), (40, 44), (46, 44)]
def r1sG : List Nat := [2, 4, 8, 4, 12, 34, 40, 38, 40, 46]
def r2sG : List Nat := [0, 0, 0, 36, 44, 32, 32, 36, 44, 44]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [50775875125248]
def xsM : List Nat := roots_46.map (· &&& dom_46)
def goalM : Nat := goal_46 &&& dom_46
def NN : Nat → Nat
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x4d8e4990
  | 4, 0 => 0xcfc4b0457bc1298c52830763067b17a9
  | 5, 0 => 0xc59b7b69
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000000014140000141400000002aaad50000005500a0a00000a0a155400001554282800000000444400004444
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0xe984f0648c548c84
  | 5, 0, 0 => 0xf184
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 47 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xf816507f54a6bdea02a1
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe06701f10e6398e6000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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
  | 4 => 6
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xdbeeb815d9456f18c59b7b693677dc1a21492f4a0fd73424
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x4
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 1 => checkCutEntry dom_38 roots_38 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_46 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_46 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_46 goalM u ys) : RunD dom_46 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_46 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 1 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 4 0 = true)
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
  scr dom_46 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_46 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_46 roots_46 goal_46 6 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_46 goal_46 := by
    have h0 : isConstB dom_46 goal_46 = false := by decide +kernel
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

end S_46

theorem low_46 : Lower dom_46 roots_46 goal_46 6 := S_46.noCircuit

namespace S_51
def pairsG : List (Nat × Nat) := [(2, 0), (16, 0), (2, 3), (35, 3), (16, 17), (49, 17), (18, 19), (34, 32), (48, 32), (35, 33), (49, 33), (35, 51), (49, 51), (50, 51)]
def r1sG : List Nat := [2, 16, 2, 35, 16, 49, 18, 34, 48, 35, 49, 35, 49, 50]
def r2sG : List Nat := [0, 0, 3, 3, 17, 17, 19, 32, 32, 33, 33, 51, 51, 51]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [38633818030080]
def xsM : List Nat := roots_51.map (· &&& dom_51)
def goalM : Nat := goal_51 &&& dom_51
def NN : Nat → Nat
  | 4 => 17
  | 5 => 12
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdbda296ed57ca0a7cc3cd03ac5df4773b6e75c00b2508c7eafd4401097fb2e1095e2481f919da5495b724b8453d06fe250add61541107ce13bb62692236823630d0f8b7c
  | 5, 0 => 0xdbda296ecc3cd03aa20b34f17edf20c84ae3d7b64213af592e5ade2929c5ac2a26366b082368236318e3986409463f30
  | 6, 0 => 0x29c5ac2a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f0000f0000000ff000f000000005000500050005f000c00000000f0000000f0000c000c000c000ca000a000a000a
  | 0, 1 => 0xf000f000a000aa0008000a000800000000a000af000f00050005f000a0000000050005000f000fa000a000000003000300030003
  | 0, 2 => 0xf000f000f0000e000e000e000ef000c000f000c
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1052441040741048742810647882942882e46082041040d46082445882041040a4101284101074284864288244188204
  | 4, 0, 1 => 0x104094
  | 5, 0, 0 => 0x8204a004101d0a20808af288205914410280a10190a28840a02882042c0410280a20910a20812a5104075
  | 6, 0, 0 => 0x288204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 52 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x15ca8dfea21d7fea3572ab35e28
  | 0, 1 => 0xfea1e280003ffffca21d778a1532
  | 0, 2 => 0x3ffafbb7fff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x1fc78ffe00183e003870e133e7c
  | 0, 1 => 0xfff387c01f3f83f8001fff8007b3
  | 0, 2 => 0x3ff0f9f387c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 19 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 19 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 19 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 19 then wireAt i else 0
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
  | 4 => 5
  | 5 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xd9ab99157316d6a0587818bd4213af5929c5ac2a
  | 5, 0 => 0x77ee626857b2db944b5405dd09277e36
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x19
  | 5, 0 => 0x7
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_51 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_51 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_51 == dom_51) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_51 goalM u ys) : RunD dom_51 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_51 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 17 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 17 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 12 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 12 0 = true)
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
  scr dom_51 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_51 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_51 roots_51 goal_51 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_51 goal_51 := by
    have h0 : isConstB dom_51 goal_51 = false := by decide +kernel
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

end S_51

theorem low_51 : Lower dom_51 roots_51 goal_51 7 := S_51.noCircuit

def isoMv_27 : List (Nat × Nat) := [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)]
theorem low_27 : Lower dom_27 roots_27 goal_27 7 :=
  lower_iso isoMv_27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23

def isoMv_29 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_53 : List (Nat × Nat) := [(0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff00, 8), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]
theorem low_53 : Lower dom_53 roots_53 goal_53 7 :=
  lower_iso isoMv_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39

def isoMv_54 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]
theorem low_54 : Lower dom_54 roots_54 goal_54 5 :=
  lower_iso isoMv_54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def isoMv_57 : List (Nat × Nat) := [(0xf0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f00000f0f0, 12), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_57 : Lower dom_57 roots_57 goal_57 5 :=
  lower_iso isoMv_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43

def isoMv_60 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_60 : Lower dom_60 roots_60 goal_60 6 :=
  lower_iso isoMv_60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46

theorem low_31 : Lower dom_31 roots_31 goal_31 8 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xf0f0f0f0, 0, 4)] (by decide +kernel) (by decide +kernel) low_27

namespace S_47
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (8, 0), (5, 1), (9, 1), (2, 3), (7, 3), (11, 3), (35, 3), (4, 36), (5, 37), (7, 39), (12, 44), (13, 45), (15, 47), (34, 32), (40, 32), (35, 33), (41, 33), (35, 39), (38, 36), (38, 39), (40, 44), (41, 45), (43, 47), (46, 44), (46, 47)]
def r1sG : List Nat := [2, 4, 8, 5, 9, 2, 7, 11, 35, 4, 5, 7, 12, 13, 15, 34, 40, 35, 41, 35, 38, 38, 40, 41, 43, 46, 46]
def r2sG : List Nat := [0, 0, 0, 1, 1, 3, 3, 3, 3, 36, 37, 39, 44, 45, 47, 32, 32, 33, 33, 39, 36, 39, 44, 45, 47, 44, 47]
def mpG : Nat := 0x7ffffff
def pool6G : List Nat := [16557350584320]
def xsM : List Nat := roots_47.map (· &&& dom_47)
def goalM : Nat := goal_47 &&& dom_47
def NN : Nat → Nat
  | 4 => 4
  | 5 => 66
  | 6 => 87
  | 7 => 18
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xf959f1a7b4404de748e198633792bf44
  | 5, 0 => 0xef0a9c04ee438d4ce751e625e43552a9e24e2be1e1be5abcddb8521ad98186fad18f0d01d063a2ccd05050edcdf6bb8bc6db4152be3d9487be108a12b6efb193b5104226b19a4efcad675019ac3be5e49f84c9c29f4d69029bb5178c9845a47794999d538c433b9f7dabaf807d67b6d87b25ac1a76397b3871032cd869b364946813567f6437be4762c64a3e61df72e55b4053b45983f29857a8023e54070b67522dc7b6508c880548dd25c244b15d9044a13d1e41b6593040deee973d248047371896cc348c4dd42bd5a7282b8dcb5d29ad6990284267f723b08f0e21c567681d8e9c4818fcc35f163312ce133258ec1261b5ef07adea400291f4ec024aa9d5
  | 5, 1 => 0xfda943e2f9be67b3
  | 6, 0 => 0xb855a192b7e37ecfb49d7906b4931f91ac515e29a8d0f915a6cab6eca3ae23709c70c63f98fa57c1958f6af29107ddc88d7de1dc8d6f8c528a2428ec865412198592500382e9254a7cf4cfdc7b86ccb6744376e46cee0d7a6ce020e06b6a5fa76b4aab856acb8a7f697534115ec168625cb65ad257be753e520a4c404fc8a2854ded6c714c7768a74ab32bdd4970cc8e4617139e45e89c56414f33eb3aac697b38e425023654b14c3370cdf62d532f8b2ba0e59d23941d5b235c5f34204879841f7033c91bd883b61a35c4a819fcdcbd19e066be14bc681a13a6f857137fdc2e125502070f49110e0bde243f09e86dfb06a6168f0514ee4f0352024a012f29f7
  | 6, 1 => 0xff34a24cf7665bf7f6d4dcd0f69f542df4051e9bf3ffd0e7ed3fa77ee7bb38bedd60eb97dd076d0fdcbcbfbbda8bdfaed99c8040d8bda17ad628af5ad2ad1fe8cfd813ffcf99e309c6197f3cc6174aa0c20ac5b3bfbf85dbbd2214a9
  | 7, 0 => 0xf2e99ebdec19ac9cd975ad84d37ae575cec1e1d5cb56f506983672418151f4be7f3856a27bde9db26bca2ef0499cf9b33f42ac8c3c6da0a32c66de410bf0396e058fe46505616d1d
  | 8, 0 => 0x3b576e79
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xffff00000000c3c30000c3c3aaaa0000aaaabbbb0000bbbbff000000ff00fcfc00000000f0f00000f0f0444400004444
  | 0, 1 => 0xaaaa0000888800000000ffff0f0f00000f0f333300003333fff00000ff00cccc0000cccc888800008888cccc00003333
  | 0, 2 => 0xfcfc0000fcfc555500005555000f0000000fbbbb0000aaaaffff0000f0f0f0f000000000ffff00000505fff00000fff0
  | 0, 3 => 0xc0c00000c0c003030000030300000000fafababa0000babacccc0000000000000000333300000000fcfceeee0000eeee
  | 0, 4 => 0x555500004444ffff00000303333300000000a8a80000a8a8fafa00000000545400005454aaaa0000bbbbaaa80000aaa8
  | 0, 5 => 0x30300000303000000000ccccffff0000aaaaffff0000ccccffff0000eeeefefe0000fefeabab0000ababff300000ff30
  | 0, 6 => 0x50500000505ffff0000fff0ffcc0000ff00fffa0000fffaffff0000fcfcfafa0000fafa000000005555fafa0000aaaa
  | 0, 7 => 0xfcfc0000ccccfffc0000fffcffff0000fafa0c0c00000c0cffc00000ffc0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc120541c318540c204440c20404
  | 5, 0, 0 => 0xca58d39472c114c51d004a014128554e51c3054314304930e50c128439530d228951c324c35470ca10d544304a154740128f50c128039470ca00d50c204531472c12895
  | 5, 0, 1 => 0x1c37c5794304430e50c128575470c170c540129639470c430d51c129655530d214c51c35c1114740a58d50c16c5694304a15950c2058154740124c51c35c101474012845
  | 5, 0, 2 => 0x1d048a25470c112550c530d39470ca90d50c204a915004a24e51c128955438c114c51d0289354308129651d004431470c12a250ca24d39470c12a151d048a59474012a05
  | 5, 0, 3 => 0x1c328f35470c12a951d0485314305630e51e804531470c12a754c348a59470d630d540114c39474012a450c204a254704531551d014c35472c1296598304a154304a90e5
  | 5, 0, 4 => 0x1d0056314304a3ce5
  | 6, 0, 0 => 0xc160a14e61c304532f61c304a24d600304530e51c304a15a61c360a14d64c70c128960130d228550c12853ae60070c530d51c35c114c6b4304a14e6b070c12966ac70c128561c3a8128560074012895
  | 6, 0, 1 => 0x1c35c160561c304530d6b070c128961c304a58e60070c158c54c70c114c61f440128561c305228961d005828560f204a14e600740114c5cc70c128561c3c8a14d61c304a1716b4740128561c3c012856
  | 6, 0, 2 => 0x70c128451d05c12856b070c114c60070d77c550070c128051c305214c600328534e502c0c16c551c30453256007d4128550d704a14e61c35ca14d6b070c128f60038c128550d708128561d0c812856
  | 6, 0, 3 => 0x7e0128551c304a15e60f28c128561c304a1776b470c114c61c35c12a46007412285500304a58e5d8740128560070ca58d51c35c1296601004a14e51c304a24e600704a15550070c124c500740a14d5
  | 6, 0, 4 => 0x304a24e50c128530e60070ca24d5e870c12856b0304a14e61c35c128961c3c8114c61c304a58d61c328530d6b070ca14d64c70c129660070c110c51c3285379600308128551c304530e60074012965
  | 6, 0, 5 => 0xb470ca14d61c3f0128561d004a14c61c305229660072c12855b0740128561fb4012856
  | 7, 0, 0 => 0x304a14e51c304a6c560070ca14d51c35c128561c3c8128561c305828561c304a14e60070c114c5b470c128560070c128951c304a14c6b070c128561c305228561c304a14d60070c129654c70c12856
  | 7, 0, 1 => 0x740128551c304a7c56
  | 8, 0, 0 => 0x70c12855
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 28
  | 5 => 34
  | 6 => 40
  | 7 => 40
  | 8 => 34
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 48 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 6 0) :: stateWires n (ids >>> 6)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfff0201bd52150c736ec1cf7fdef8ae129cea0403183f256308021
  | 0, 1 => 0x31c9380001fbfce7c0da8c5361efeae129ceb27848524e073ab71e
  | 0, 2 => 0xe75ffd79c6489c0540909cf6dd8ffffe958c00003ffc092ff57ede
  | 0, 3 => 0xc6090803140050003f6d18e7fdae750200000d878003f75fbeedf9
  | 0, 4 => 0xce30043ffe045062800010a6dc8f7c02018c2488cc73fef18e6dd8
  | 0, 5 => 0x6c140012387fff6ec7ffc9e1fffdbf3efbffece7b6ee7c5769e
  | 0, 6 => 0x83004bfffff7bfff8ca7ff7fdefffffd7ef9ff68000913fbe6dd8
  | 0, 7 => 0x73ac9e1ffffffffffff688540d0ff578d4
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffffc014bf207ed736fc7fffffff80e001fe1f803fc3f000000000
  | 0, 1 => 0xb5cdbc000007fc03c0ffad7b61fff0fc014a127829424f0528481f
  | 0, 2 => 0xff0ffc0946481c03c0ffffffff8ffffc01fe1f803ffff03ff87e00
  | 0, 3 => 0xa50900001e007c0000fc7fe7ff8a509000000007c0000f05ae6df8
  | 0, 4 => 0x4a32401ffff87d6bdb005a86de0ffcfc009404802d736ffda86de0
  | 0, 5 => 0x5a06c000000783fffffc7ffffe0ffffff1ff9ffe2d7f6fffd07600
  | 0, 6 => 0x3000fffff803f43c007fe7ff8fffffc1ff9ffe0000003ffe7ff8
  | 0, 7 => 0x7f87fe0ff0ffc1fffffe00000f07e87800
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 27 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 27 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 61 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 61 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 61 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 61 then wireAt i else 0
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
  | 5 => 150
  | 6 => 253
  | 7 => 15
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x6a51b02968bf73a267d2b1806604007864b0ba19634764975f9de47a5da8ce8b5a51b825598e37ee5958a1c15900d0c557be753e57063b515673e09d5575390f4efd6d194c067c424bfc22cd4bc014ee499cf9b34902df06465417d645bf42a244e8f5f74150a48140ad272b3c16750c3ba04c273b576e7936dcd79e35a2d5933504006b3318fcfa3105c0982f6376102f2604472e61774d2cca1d5228384469281c7a4a2800360326631afb25cfefb025bcf4cd2472512422fc8feb22c0355e21f6eb2a20d9ffae1e2cc11c1dc192ce1d09f6e119a50bc1176e2bb316e96b4a164522a214ef6d5d0f8615460f50a5820e10540d08e9c98a058fe465023a23f0
  | 5, 1 => 0xd8e8e4d9d6e6fc7ad5bdf369d37a8644d18f380bcfdcf13bcfd82637cec1e1d5cdbdb488cc2d8c50caa5aecfc7373b89c69b2cccc6197f3cc5245a88c2dfa2d3c20ac5b3c0de7469bca2d123bc6487bfb625d094b6185129b4caa61db1ef0574b19d52f9b190c9b4ab52b9b8aa8f3550a05c4fff9d9b4d3c9c2757e19bd4b8309bb53fb49b67e9f39ade7bad992b84ca928514f292235da68fa5d1258c322c8f8c0fe4ea8bfa6e688bb319d68a612d2489cc57f088e688b8876f91f786b00c508592500383c5a162828e177e7fad61757bde9db279afeae179aaad77799cf5f7791115b974bf80bf74b0d2a8744376e474329700724116657026a4b66d1cc3b5
  | 5, 2 => 0xfed4d303fe35fddbfc6c44a5fbd99af9fa6469a4f8dcd0cbf884ffcff6a1ebc0f67eea60f2fd050cf2e99ebded6201eaecf8ab4aeb28e89aeabb4136ea19ed93e94c1770e8bd0804e731a5c1dbfd3be7daaa3971d975ad84
  | 6, 0 => 0x43aa6ef040f974af406189c53f42ac8c3eeadb903d6e2c573b576e793b388eb53b28c1d23adc66a73aad94143752c90a37397a4e36ca86e636b08dcd3645a9003602a4dc35ad773a349424f7348c761633ec86d53321440532acd74431b9e72c30d6ffe22f9f757d2ece6e812e016b932ca0dbd52ac37c4c29ce8d862966ff6c26e19bf926cd203e23f7e92422c0355e22bc7a4a21de4b0821c360111facb8561ec7ac1f1e8492181bb76bd818d1728818257607140214ae13cdd30612a2c9fe117b9b0a115886ef112d08c510c838450ffda3820ec2a82d0e7023560bf0396e0b40e5b709bd6021097b22780641460f0628cfec05427a1e053fdb7b02ef017b
  | 6, 1 => 0x7fa40e6c7f841ff87f3856a27df55b907df175d97cb1d1a97c8fff5c7c1ba1ea7b34c34d7a2ae7427a0fba2a794e7baa78c299417620d9db759fbe6d7436c2fc735d5bff71f6c462719924807167d63b708ba283704d23286eef96c16e9aaffb6dfce96c6d13ab906ccdcd166c512b576bf371d96a6fe8176917dfb567cd6ed167a88b0a676f700467243b1366e558d165d0755f643bcb12641f6b81626ee82d6199633c60e5074d604660c6604338f95fee8cf75e850c2e5ba028a85ac8c95f5929e4ca5916ad9956115ce055d9e0475580c95555659c3d532edde450d3c35450ae33c75014fdb04ff25d8b4d8837c64b8a6aaa4a4e5b5d460f770545dc8d81
  | 6, 2 => 0xb942854cb8b5244fb83c4765b7640795b656a56fb6522288b603d9b0b37fd439b317d927b2fcac0fb120c0deb0b497b9ae962dd4ae223ad8ab6c1705aa0e7879a892be35a8640d78a848e060a835d8cba8076183a7a8cba9a6972a93a67bfd7ba58c2fe5a426fadaa3e855aea3abdce0a3a686d7a37fac28a145a79aa0165d289fb6d0a99fa9b1759db35b619bc5e50598f2bb2898cbe07998c5d9dc9812195e9774e46f92c26ce3915af28d8f977ff88f6d2d8d8f55c2028ebfa1028eb098a68db76d598d9cd6c78bf6bb2a8b0d15b98aafbc5e8a37eba789bd03a7897d8e16886387fa87659d5886e30040869b2c72855cdd6b82168d2980538a1c7ffebd7f
  | 6, 3 => 0xfd811e5cfd31b98dfb1f86a4fae0e8cefaa79ad1fa8c0fccfa5f37d6fa4cf9fdf78ce987f71d06d6f5a92930f3adac55f365579cf34f8eabec8120f5ec42ee19ec224d2aeb7fc965eaf55d81e9dd8801e8457dafe645f105e5148e63e4de95fbe412e5d9e3f90e85e3be9f8ae36264dde35cd0e7e1e8a0f2e1ccd6d3e1c070afdf139509db51547dda270f2ed7c2ee4fd70574bbd4683e24d0d157b6d08351f3cfc0bdb8cf73437fcf0cd2a7cef53eedcc8bca60cc709d48cc33711ecaf0158eca851d4cc8a5e75ac38269b2c1d923f7c066cd23bfeb6912bfd1519dbe9f478ebdcaf761bdc60a32bcf39d61ba9381bdb98a0a69
  | 7, 0 => 0xe9475e4de2354b11ddfd62dfdb303c9fd0d157b6bcaa8a54a7be4e76a2db35a467219c70578aea253c08d0233b576e7914f99a1c14de6d04058847cc
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xd020481400000070201881614c4200c932081400851000603881400000000003840340852050602881400061004003881400c910302028815000a20500000019000620500310400000a10585210814000000500000004440620550008814000000400008400280e205c53108140000003020388140000002
  | 1 => 0xc51050032441400c11000020441400851050032041400411000021041400411050001841400401050031041400c110500008414000e105
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x18940f08f38818208908000c34c2ca2402071851000c2040
  | 5, 1 => 0x5c850d59550619118634900018d5094c604648f18244a086
  | 5, 2 => 0x15809224201701a19318d24621a190646180198018005148
  | 5, 3 => 0x48818a3d55c45c924618650808465a6c219524718f090180
  | 5, 4 => 0x3067c625861b28644078f69d689704
  | 6, 0 => 0x62598c9608420a51586069008050a328f88c6181a1182802
  | 6, 1 => 0x5e062519828932b28924018c62aa631941982981a8182967
  | 6, 2 => 0x3d808091461825834930262060a19814518624c246624960
  | 6, 3 => 0x60980500c9609586173e330682108ca6c5d4aa160028c242
  | 6, 4 => 0x61818a30002561a19828a9ca009240600ac66a08642a7806
  | 6, 5 => 0x896180069215d790230a240854521b65618602249800180
  | 6, 6 => 0x9461ae26084c6219a132981a698902609182609982a406a2
  | 6, 7 => 0x29586093060a4ba024618c90a28c925949b58246949
  | 7, 0 => 0xa28a61828a28a28a29860a
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 1 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 2 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 3 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 4 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 5 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 6 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 7 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_47 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_47 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_47 goalM u ys) : RunD dom_47 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_47 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z5_48 : ∀ i, 48 ≤ i → i < 64 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_64 : ∀ i, 64 ≤ i → i < 66 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 2 64 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 66 → Z 5 i = true := (range_split (range_split z5_0 z5_16) (range_split z5_32 (range_split z5_48 z5_64)))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 87 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 7 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 87 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 18 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 2 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 18 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_47 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_47 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_47 roots_47 goal_47 9 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_47 goal_47 := by
    have h0 : isConstB dom_47 goal_47 = false := by decide +kernel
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

end S_47

theorem low_47 : Lower dom_47 roots_47 goal_47 9 := S_47.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (16, 0), (5, 1), (2, 3), (7, 3), (35, 3), (4, 36), (5, 37), (7, 23), (7, 39), (16, 17), (21, 17), (49, 17), (18, 19), (21, 23), (21, 53), (22, 23), (34, 32), (48, 32), (35, 33), (49, 33), (35, 39), (35, 51), (38, 36), (52, 36), (38, 39), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55)]
def r1sG : List Nat := [2, 4, 16, 5, 2, 7, 35, 4, 5, 7, 7, 16, 21, 49, 18, 21, 21, 22, 34, 48, 35, 49, 35, 35, 38, 52, 38, 49, 49, 50, 52, 54]
def r2sG : List Nat := [0, 0, 0, 1, 3, 3, 3, 36, 37, 23, 39, 17, 17, 17, 19, 23, 53, 23, 32, 32, 33, 33, 39, 51, 36, 36, 39, 51, 53, 51, 53, 55]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 5 => 47
  | 6 => 178
  | 7 => 105
  | 8 => 13
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xf1605d1cefd00741e5445540de75e2e1d63a629fc485c4fcbfd304d0b57c9b8eb0c7181baa55d5baa4c59462a07abdef9f8e71f195d35825927c1be68e61eadf87c4d34b7d4b283a7c6d03d37255c0cb6a08c829677079be67564619630b6fa65e04e4d75d79e4bf59b95df34e70e58f4a260f1c464ea70b41a81fd33d5d496037ce35ef33dede7b3268119226dcea7526cc887022f0795f1dcc26681b0464c619c560d715dda0e110dcc4ce0e483a6e0c10507e09c0252605013c6f
  | 6, 0 => 0x582a88fd510aa6c84f45e3c44cc421894c991b384713af8846d030c246b9204045edf6e042c8d915420c8e5b3ca643bb3bd9b31c3b973c6f39b45b9237cf8283374c65fc33dede7b2b5eb6ea2a4887162a29494029ff020229ea2ade29a7f88726cc88702571b4e2243258612383bed722f0795f214399581cf088851cb2f15d1cb1a2c91c497f741c0ef2ae1b9699041ae3feaa1a5e0dc7191c9542183a9025179a38261720025616eecb761517936a14f4359e14a4c49312a3f503122742e710f1d9f410d7a64f0de625890c8ccfdc0a14032d0850394d07c5a5280719d3fa0536c5c3051c921e04bbf4cb03c11eb902f39b3e02d38adc02b4c9e201abe933
  | 6, 1 => 0xad0c653cacd132e9acbc00e0ac7656afac246742aab19eeaa8865c76a83bd64aa753a14ba701bacea52d3158a3f0ffd7a3805151a357d679a33da2d4a028835a9ffd8ab59f5d15779f58c82f9f3e948a9ef2cc619935f85d97ec6c14974563039580ab3e940885de93a195a19230f6c491ca21e68e860bee8cd92be78a3b357b89d80328888e5574846ff4d183bb0f4a817ab7b0816fdb0c811fdb767fcd1dba7f5605327e5bb52f7c4c31b37c36f0b57c33dd857b74bc34784d236978015b4077e7279b6f6a38ad6e8a1b9e6c8104156b2551fe69f0c01c68645bea67ba10b06476d7706283f10661e2ae815e4444f25e2515675cee8f9a58dd5fc058649411
  | 6, 2 => 0xfdd74ff1fd046ad1fbe7ba73fbc0e648fa140641f9bc4fe7f1107970f0950fbeefb49827ef8b011fec4a394bec425a7deb98503dea6e4ecae9e6352ee8395527e65194e8e59b5ebbe5812b16e3ee7eb4e3d44b0fe23956eae090e36de076afc8dbe219bbd988cf2cd7d9d4add6b6569cd67ddbf9d2b5907fce65d4aecc9bca8ccb7efe93cb5fefc1c6f41a55c550e95cc362aa04bfd304d0bef810dabe2624c9ba5e2504b9853ea7b7261a46b39a3af3b364f025b0cc2e26b0ba74b7b077ed90adbe503aad174729
  | 7, 0 => 0x66643a24635fadec63069edd62b8a4db5a3bd4ed59a155e6582448a857f475df56baafed568436f9566a035454cfd6d553206d325245951b51b0349f4dd5ab314c28cb2a49a9e39047bdbdb244b1e242439cd636416dcc4a40c6c3393f020b743d22f5d73c701abe355327d833531ba12f7892332e5c7c902dcbb22c2c2660292afc17e62aa13bac2911a7e12666bb4725cd91e924b9db4022166f9821ce839f2182bb76216887d11fe4139a1e286fb21cd880781bd8c2d1180b7bd41760dd5a1617511115704800153da8bc14a6b234146a710a13c367f911d60545110cd5c31085cab81065ccb20e7be9980cb0f0eb0b0410e401e5f4470138461700d1709f
  | 7, 1 => 0xfe51a01efc6186b5fab4a6aef64c3086ecb5009beb082094ea8085d1e7aa854de2a34922e0ba0062d70844bdc53e9485afec2b2daecf7acfa542467e990c61559519b073944bf0cc93bb1ec8936795648f1cbef18f028b4c8a3b6098895fdb3b856379f18544b8f7811e803b7e36a1b87c89c1b179ebcb45783eeb3e77e734e474e14ff77342a81b727d77ed7171fa216ed249926ebff4bb6ddf7d246ce40a3a68111a2b
  | 8, 0 => 0xfc6186b5fab4a6aef7570b67bf98b147bef1a836a5e2e6eb963660d167d0cec227b801ee236d2b7b11927a610322b61c003c1023
  | 9, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ffff00ff0055004455004400550044ff000000ff0000f000f000f000f0cc00cc00cc00ccaa00aa00aa00aa00000000fe00fe
  | 0, 1 => 0xfe00fe00000000aa00a800aa00a8fa00fa000000005500550055005533003300330033ff00ff00010001aa008800aa00880f000f000f000f
  | 0, 2 => 0xff00ff00050005f500f500f500f5aa00aa00aa00bb00000000fa00faaa00bb00aa00bb55005400550054ff00ff00000000f500f400f500f4
  | 0, 3 => 0xf500f500f500f05500550050005000000000ff00fcfa00f800000000aa00ab00aa00abff00fc00000000550077005500770000ff000000ff
  | 0, 4 => 0xf000f03000300030003ff00ff00f000f0aa00aa00aa0088a000b000a000b055005500550044ff00ff00000003aa00bb00000000
  | 0, 5 => 0xff00ff00ff00fcaa00aa00a000a0fa00fa00fa00f0ff00ff0055005500000000330033ff00ff00fa00faff00cc00f000c0fe00fe00fe00fe
  | 0, 6 => 0xff00ff00a800a80000000005000500000f0000000fff00ff00aa0088fa00fa00fa00faff00ff00ff00f05400540054005400003300000033
  | 0, 7 => 0xff00cc00ff00ccf000f300f000f305000500050005ff00f000ff00f0ff00fa00ff00faff00fa00000000ff00ff00ff000055005500550000
  | 0, 8 => 0xff005500ff005500000500000005ff00ff00ff00eeff00fc00ff00fcff00ff00aa00aaa800a800a800a800005500000055ff00aa00ff00aa
  | 0, 9 => 0xff00ff00ff00cc00001100000011ff00cc00aa0088ee00ee00ee00ee00000000030003aa00aa00aa0000cd00cd00cd00cdfa00f800fa00f8
  | 0, 10 => 0x110011fa00c800fa00c8ff00ee00ff00eeff00ff00fe00feaa00aa00880088ff00ff00ee00eeff00fe00ff00fe00000000550055
  | 0, 11 => 0xcc00cc00cf00cfff00ff00000033fc00fc00fc00fcff00ff00cc00ccaa00aa00af00af000000000000ffcc00cc00dd00ddf000f000f500f5
  | 0, 12 => 0x11001100110011ff00ff00ff00aaff00ff00fc00fc0000000000003300000300000003
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x221010510a3418116614b8406080a970858101522101822aa101820251488406089a91080c1125221080218a107830431420304383a841a0c60b5141018202a10109101d430406082a8406080805
  | 5, 0, 1 => 0x22c4180ea4421f043142030430a291085811e5080c1013aa682030425420c16203a83182cc075223058830a10e03042548840608da9a080c10c5080c1190ea44202322143040608628406082875
  | 5, 0, 2 => 0x682030439430406080a910809208522108020aa44202268d488420080a91080c1055083418212a442030489508406080a8406089875221011310a5c203022d4203044d028406045945
  | 6, 0, 0 => 0x1008b101d4003022cc0755e4420304058011022c4185544420304b988845a0c101658442020221820304053076221010110ad88830404c2b65444203022d88a9080c101608a0182021d88830404c276220c1014c61929108581016
  | 6, 0, 1 => 0x2210b0202f58d3c080c101676e820304059c8406080ab6221018218e19b91080c1016221018202d988840608635668442030425823306080946080c101601d9911080c10c6221018218c5888406086056221010110c1888406089b06
  | 6, 0, 2 => 0x221010111058017080c101522f020202999911080c08b6864420305099c91080c60b608a068304059c91080c124600101820251488406045c162e1198304059d40080c10160044203044d48840608981634fc203040588847c0c1016
  | 6, 0, 3 => 0x4a4421604319c910804588622ec2030431820d073010162210182032da38406086076221198305298884072410162212403040588c7080860862210182031988bf080c1136724420218218203040608768a44203040588c4080c10e6
  | 6, 0, 4 => 0x220e602186188d1080c101608cc182181d888406045d069e4420304319291080c10967e1068304058011080c124522ec203022d888406080ce62e4420304059611080860868644203042588cd080c1016080c101841d8884660c60b6
  | 6, 0, 5 => 0x221018116f58884040448862212b0304058233060458762354203043188bf080c124622f0203182daa11080c101622cc1811661888404044506080e602181d8884060809e62210101a621a791080c1096a4442030431888498086086
  | 6, 0, 6 => 0x80c1017a1d888406080d76a4442020221a91106080986233010110618216060808767e10182181d9e040608607608cc68304318011080c10e522fc2021821a7910808088623542030425800406084875080c101121d801108084885
  | 6, 0, 7 => 0x22101d90405aa8406080876221240304259e04060458762e1018202f582331a0c08b6235420202219f84060848762212c030405a21a080c10160010683043148bf0808488608341820231824c040440760730101301d88c4080c10c6
  | 6, 0, 8 => 0x83418202f59291080c60b6737020304318011080c10557e10101101d8884060808560010683022d6191080c60b658101820341820f660c10162210182b6059a11080c10162210182196988c4080c109622fc203043988bc080c10e6
  | 6, 0, 9 => 0x4418c1661488402305886220c08c16619d3c080c101686442011621a191060459862210182189d88bf080c105622101df0405af11080c10169e4420304918884060861e622f025d04318011080c11958810182021da19108086086
  | 6, 0, 10 => 0x221018212c1800404304075080808c101d9e04ba08087622101820381a384060808760858182181d9511080c10c6231c2020221929106045986221018218c19cdc08080886001018c161d42030230587622fc2030465801108305885
  | 6, 0, 11 => 0x221018203858884660c1096
  | 7, 0, 0 => 0x45f840608630022f020304318011080c1015cc02791080c101622fc2030404639178101820231c8bb781018202f0c8bf080c1017018888406080b4322f02030405c884660c1017ae00011080c1095004420304044b002211983022d9291080e60202e0088406080d06
  | 7, 0, 1 => 0x46a8406080b0022f0203022d88d5080e60202e008bf080c109600101cc04043b117e101820225f1b9221018202e02911080c1016004424c04044300220e6020261a911080e60202e0088406080bd64a45f8406080bb24a442030405c004660c1010ec008842c0c1016
  | 7, 0, 2 => 0x86442030404638023102030405a7dc221018202e46abf080c1017c57088406080b807e10182021d803c080c1010ec002331a0c10160045f84040443622212e830405c011080c101c8d708c0080c101701708840608634f22fc2030405ee11080c10118e46004ba0c1017
  | 7, 0, 3 => 0x4420302305b1188fc2030405c043221018116c4623c080c101700442030406d3004a4420304319c9108cc18202e94884060808c7004600406086300b8442020221805c220c10130c0088406080ca622ee00406080bc322101820341e191801018202e02191080c10c6
  | 7, 0, 4 => 0x4420304053300221140304058000080c10c0ea00203040460760000884043042802210101182180117812e8202c0219108080886a50c88406080ba5221018202b9c88450cc18202e01291080c08b6004638406080b002210b0304318039b81018202c00011080c60b5
  | 7, 0, 5 => 0xb0884060863002210182030980118e1018218c45f84660c101722fc203040583800010101101d402a221018202c0088406080b06221198398080bb92212e830405c000080c08b0ea00011080458850000883022cc28058442030405951108cc18202e0088406080a76
  | 7, 0, 6 => 0x4600407301017000088406086280221018202319525221018202e00884660c10c62211983040463aa86442030405e19108cc18202e9488406080a77
  | 8, 0, 0 => 0x11080c10c522101820231a191080c101622fc203040588bc080c1016004420304054884660c101672442030405800406080875004420202214011080c08b54a44203040588c0080c1016
  | 9, 0, 0 => 0x11080c1015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | 9 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3dfbffffe6855e70e4815fa2bf804c70397aaa5d6467118f1b7680003d7bb
  | 0, 1 => 0xfff4204018f1b768dff02040e70e48975a29b98efffc284418f1b66038fc6855
  | 0, 2 => 0xfffc6855e70fdfbf18f1b7ea000397aa18f1b7eae70e4897fffc2040e70fdfbf
  | 0, 3 => 0xe70fdfaee70e00820003dfbfdff0204018f1b768fffc2040e70e499f05d407fb
  | 0, 4 => 0x481518282804ffffb7ea18f1b660000197aae70e4815fffc204018f02040
  | 0, 5 => 0xffffffff18f1b768dff3b7eafffe68d70001998effffb7eaffffb660fff7f7fb
  | 0, 6 => 0xfffdb7680000481500d40051fffdb660dff3b7eaffffffeee70640930000018a
  | 0, 7 => 0xfffffe75c70397aa200c4815ff2bffaefffbffeefff82040fffff844e70e4804
  | 0, 8 => 0xff2ff89700040011ffffff7dfffffffffffdb76800d1976805040093fafbff6c
  | 0, 9 => 0xfffffe7500000082fffdb660bdf7f7790000080418f1b040a5de4e75dff3b7ea
  | 0, 10 => 0x886dff3b660ffffff7dfffff7fb18f02660fffff779ffffffff00024897
  | 0, 11 => 0xa5d64e75fffc21cae7d7d7fbfffe667118f1ff7d000007bba5d64ef7c703dfbf
  | 0, 12 => 0x42080886ffffff6cfffff7fb0000018a00000000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x2fa7ffffd058000000000f883fa00d7438780acc2c670fcf3ff780002fa78
  | 0, 1 => 0xfff10580fcc3ff70fff10580030c0087533d398ffffd0587fcc3fe7028bc787f
  | 0, 2 => 0xfffd0587d74f8787fcf3ff7f0002fa78ffffffff03000080fffd0580d7438780
  | 0, 3 => 0xd74f8780030c00800002fa70ffc10580fcffff7fffc10580033c018f077c05ff
  | 0, 4 => 0x787f003c380fffff8780fcf3ff70d7438780030c0080fffd058ffffd0580
  | 0, 5 => 0xfffffff0fcf38700fff3ff80fffd05870000380ffffffff8fcc38600fff3fff8
  | 0, 6 => 0xffffc7f000000007003c007ffffffff0fff3fff8ffffff8003000080033c018f
  | 0, 7 => 0xfcc3fe70d77f878f000c0007ffc3ff80fff3fff8fff10580ffffff80030c0080
  | 0, 8 => 0xfb8ffa87000c0007fffffff8ffc3fff0fffffff8fcc3c770030c0087fcf3ff78
  | 0, 9 => 0xfffffff0030c0087fcc3fe70fcf3ff780000380ffcf3ff00accec677ffc3fff0
  | 0, 10 => 0x7fcc3fe70fcf3ff78fffffff8fcf3c770fffffff8fff3fff800000007
  | 0, 11 => 0xacc2fe7ffffd058fffc3c7f0ffffc7f0fcf3ff7f0000007facc2c677d7438787
  | 0, 12 => 0x30c0087fffffff8ffffc7f00000000f003c000f
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 101 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 101 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 101 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 101 then wireAt i else 0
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
  | 5 => 138
  | 6 => 733
  | 7 => 259
  | 8 => 10
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0x5b25076f5a76da33592cd02b577a4fb256fd9d965611d01b55a2ed885588b9e3513de37050020ec14eae918e4d2c34134d12006e459a373b4541b3524456728d414c54cd40e78cb640be152240205d0339ce3642384b5e0237e869943704956c34da291531fb3535306eaaec2e30eb002d4fda512ccdbc532c40bd8c2b8298462b27ef9727700aa226b3da4c24afcc3f22b775e820f876d81e96858a1e5f29db1d677ecc1d0ee6a31ca9c1c91c508e2e18fff75418c5c5b1181ee6a5170fc9e01664013214c9e1ca144a90d1140d7a371192ca6e117896c90cb0f0eb0bf61cd90a94271c08edc95d07ab466605dc4b3205c2178d04a667a503ce6b89007e9981
  | 5, 1 => 0xe98f2bb3e8c75a86e2febe19dcc2c6c3dc92d2d5d91c54bbd877f050d6a07c95d369a426d18b5db3cc9bca8cc64635bbc1a046dbc041420bbf2046cbbbf66b98b5872e0fb3d7163ab169230bae5d1749addcae58ad3bbddead3ab699a842a7a8a680ae8ba5e2e6eba542467ea51e7041a456cd009dafe53e9cebaad1980aca32940885de94009f72936795648f1cbef18f028b4c8ea00cd58a5d7e458a5605dc859b0d8782e0322b81e542a5817c9e6a816d69d37e36a1b87c66e88e79ebcb4576b9559e75f2dbf573a768176d6cc1456c3e07ef697359ea68111a2b67ba10b065288377650e4fd261c6e3346093ce115e103a325df6068d5d28b2145bc52625
  | 5, 2 => 0xfbdb7352faee234af8970279f736dad7f4e43a9bf294aae9eddbcd3fed1230f9eaf705d5eacdb503
  | 6, 0 => 0xd8586aa0d5e10590ccb26cc0c107b9b0b6b61cb0ac680e60ab5c2050aaf61a90a89d50e0a5f70130a5e13fe0a3b91c10a3a35b209fa3b3c09d6d65809bd739109819c360962b23b08748adf0811f40a07ccfd6307c3c96307ab71830790ff9c075a5968073e02a9073894f4066ea6de0639c07605c2aad8055869790547c13e052c7e4105069f1204f7d9f5042a54d80429b46c040f80c703c71d97038d27750377ae37033abe290322b61c02faf5b502edbe8102cefd870267e20a025a554802524f20024a52df024021a3023ef8540211824901d0fbc6018699b001733b760138de8101035ad000fd529700c943e90099ec3e007a1d53003c102300141c50
  | 6, 1 => 0x1eb8ce721e37fce31e2578691e1730151dd0f9471cf4bd0f1c719a5f1c3c52361b9f9a8a1b87f9fe1af3d06e1ae17c581a5d71ed1966ede9191b49bd1869743c184f4097183709d6183175cc1815f6ca17fcb75317ea05341760dd5a1696a5e51635af2f1617511115d5ae1b15bdd65d158e7f7715704800150df7d61488cf281464d7531410f65613f97b1713403cda1311a6fa12f7772312de0bea129b6c74128b312f11d05d1d11a9267b11927a611153a2c6112ba981112b33e110c257b210aca41e109c79651093e550106642801040c136101e66530fd06be30f8070a30f663cfe0f14e1e50ed4e76f0e89c5a80e3447020e0315ab0dc7bc530dbfd07f
  | 6, 2 => 0x30a0eeab3082f97a2f95c6212f8be73b2f7892332f0ff4d52ee013912ebe6e842eb040c82e8679302df2fc7d2dc853b52d86e4872d45653c2d2b31972cbe81932ba428fd2b66a2db2b5bf8922afc17e62a1df22e29d0300429c4b64e293ddf2b28f2f27328c26ce728780ad1283f0ffc28174bb7280eff9628025d7a27f4cbf127b801ee2730c647269d1cb72682e912267dc72e2666bb4725de3ba025bfb236259f071625779fac24da81442485f879246101f7244c32be242d345e23e5580c23de2f34236d2b7b231add8a22afdb28228159f92275b3f72226e0be22082c8c21ce839f20fc0e5420430dda200db0151fe6b5b11fddea591f3d119a1ebb5266
  | 6, 3 => 0x4210332a41e0a93841d80bf841a72548418c2a6840d45cfa40832250406e0ea34024898f3fec254b3fc7fc693f73862f3f5ae55d3f2c01463ef5a9fa3edb76553ed527903e6ed2d73e6c27083e3823683d8e9e233cfaa5c03cf994a23c65f63c3c4f2ad53c31eb7a3c2338303c09048b3bbf7f773aff7c4b3a6bdd0f39ee06c339e241bd399e8c803993e2b9385dd415379f8a16379323e63732325736fd3f803657f3fc3629c27235d155d235761ae2356a32e534b93686349cc1f03420cbf633bd52de3385ed6e32798afa326207383251e72131c5221731c166cb31bcf485317f27453179e0ab3142d1e9313e8e2f30ee27fb30d2d2b930b8edaa30a7eb2f
  | 6, 4 => 0x56da9a8256baafed5692bc1a562d6b1d55f00b9955e3307255bb0108559afae655557d3b552838bf54b49f255492894d5445d5f352b8392951ca9d7851a7f7de518c533e518a336f510f05c350f0732350db4b96504983f15024e4144f0a3c464f08f1d64ef387e64ebb82534dff5d574dd713ec4dd5ab314dbdef234da762f84cda2d654c6993d84b9682884ae228234adeac7c4aa5547e49e47ad249cdb59c49264d27486d09e1482dc50a47cf14f847839132477f15a44768597646de753746998ff5469707db46753d424599d24e454d86b4448b5707446534ef4440e88144375dae43e1347443a5387d436c7203431d830342b7d8334287af7d422a66cf
  | 6, 5 => 0x67eee85b67d8fdf367d2429067d0cec267aa494b6783373667302e5566ebaf6266db712966643a246626aa26660d30a96553873964cf7c70637e0c0a6307a35f62ec7f2c62e99f1f62cb243d628f1b656207ec0861bc0a1561aedb276182b0ae61116b9b610874d8601ba6245f12804e5f088e455ee0d3b95ed6a2bf5e9ec8ac5dd006335dae20ab5d796c975d36dd0e5cf08ee25c4907235ba866b65aedabc05a82c2c75a7264d35a53a3d95a33e5085a184e0b59e3124d59a155e659852fc0598100db595034955940cbb9593c854458c60c1d58a92b8458902213581e7f2e5806309d57b8a32957adc6a05750106957226b93571bd677570672f656ea3325
  | 6, 6 => 0x7a8ce3ae79f9b19779ebcb4579c3ddef797f7b047917d0e878e6e9d878d1490b78b39ca4789968ff7886a01978608461783eeb3e77d759c877ccbcb776b3a45a76b32d5976a70d61768e42077651888a763754e575b8886c75a2f16f753af60b74a70f7c74a418337461500273f3ac3e7332d73f72dbea28721e3a5471be67f071727038711da46170f01f9870561bff6f61ea846f524f406f149ea96ebff4bb6eb5a9a06e7e90fd6e1b4c376de4b9b46ddf7d246d6cc1456d66ae636c2fe09c6bbfe13e6bbc48866b3d15f66b28cecf6b07bbb56acbee926a592c6b6a3f452b69935443699035ef69428e05693b3d83691bd7f068c866b2685ead3f68111a2b
  | 6, 7 => 0x8d7e17158d324eec8d27fdf38d181b478cbcf43e8bc0ed918bbd515a8ab9d66d8a3b6098899ceb2b89883cf1892a728788e0a70288b299b58883a0eb885206a28843c1e1873ceed1873c77f586a7f61686a5269b8661dfde864426f985a4927c850fd915850518fa84c2d98484507ccc840c3d0f83e69d4c831070d082a68ba2826cac618202ddc981f9508681c6e487811e803b8118f01381117c4180f1761f80ed3c32807eb3f8805645aa7f9522d37f8193347f7038d77f60c37d7eab52fe7e6c312f7e3954d47e36a1b87df95a5e7da826697d76d1867d2242b07d011d587c9b17cc7c89c1b17c19a9e07bfb40777b26855a7b0cbde97b0498437ad112b5
  | 6, 8 => 0xa9fff9b7a8db3933a8d2894da836089ba82b803ca8114c97a7b7b271a5e2e6eba5a33190a5a1cebaa5565f31a4f74958a4943c8aa3a39ea2a2c5d619a258f19fa1f06101a0973221a061ecb9a022b60a9ff26b249e5b66339bb4d83c9bb2b4429b70914b990c615598ca0cb698afd9119712c3bf96abab5c967bcd37963660d1959c931f9595c0649553c75a954c8cce94eb21ea94cf060b94bf93e89491b8bc947513f2941ee1eb93b0ee0093a8602a93a7de82938503d9933de6cb9339a36f9322260492fa8c9092e058eb92c7ed4c92c6e9dc925ba5d792164ebd917d255f9070db0e9046e249901282838fd40b788f8803a08edc73df8e01ad318db0d221
  | 6, 9 => 0xcbf24d8ecaeeea85cac213c4c9a42ffbc94157b6c9089eaac8e6da34c83077e3c7342820c6fe0feac63a4ff2c61131c0c5933e73c5595988c53e9485c52a458cc3601c39c346c10dc2ec775dc2d2d611c1c3eb7dc16b656ac0912a16bf98b147bf6b3dd6bef1a836bee0e5c1beb385e3be665036be5107c9be36d424bd7adb4dbc8c5004bc89dbf4bc67f6b4bbced012bb68fdbcba700d75b9c7af9bb8e470deb8c41bd0b860bf69b71e2749b6f53a3bb655d6a8b6181962b5a15a81b56e4836b5597706b480edc0b3835d26b1f3c0c1b0d5e014b0261a32b014c865aff00714af6a0ba6af5dab68af4377c3aec879c3adabb50eadab2812ad1d5fc0ac3a71be
  | 6, 10 => 0xec5c8e22eba3f5dfeb69c1b4eb3e33b2ea7f32e2ea68ecece9876d17e8d7346ee865353ee861f50ae652ab42e537b481e4dbb9e0e480dc81e396c85ae17ca09de0e79b51e0ba0062e04d8504dfcfc096df52b608de724b62de66f858dd4747c9db7670e9db6b439edb38a8c2da6f8831d9f00b22d98f109ad9252b6cd8a1bf30d8939db0d887ca38d831a0fed818a8f8d803c9bdd7abe5d8d72b9a76d7063986d6f4df29d6a57379d68a8424d66bc8f1d4dd58c8d477fa28d3cdd285d3b39ee0d3461684d331015ed263e949d220f27ed206bed9d1ec1174d11b23bdcfaac634cfa1ef83cf4fe8d5cf0ace5fcdf50f7ccd80acdfcc7d14fdcc372836cc262de7
  | 6, 11 => 0xff59d8fdfd2ff8d3fc6186b5fc5e6debfab4a6aef9e33ab1f88edcd3f7570b67f6b66afaf65b8d9bf4e43a9bf4c6081ff4c285dcf4b734dcf3a5d57ef3375a94f231540cf14a9113f0ed9ce9f0afd4c1f0447a19f00df44feec746bdee94fa1cede69525ed1a66b6ece08e9decb5009becb00bb1
  | 7, 0 => 0x2a6e16e52a057987288ab1cb27e3a8ba27b801ee27486ede26f831bc25dd97ca246f6b23246780ac236d2b7b2249aae021a2a1cf20fda0a31c3177671c29bcc41c0f70781bda94ab1b3fc82619f1da7f194ad16e183709d617a9b9cb176dd38516bdbeac16ad550e15ef63bb14872d8c141b4aa413c0a56112c3ee3b12bc9db91249c6e811927a6110aca41e105f56e30ffabc5e0fe011240fa80a5c0effc4170ed4e76f0e50dca60cea776a0ba228d00b063f8a0a5f36790893e08408922b2d079c5f810728131f06f5567006a9707f066ea6de064e77b904e4426f04c1c6d7046f0bf60322b61c02f294c3029d40ce0211824900c30f6700804d26003c1023
  | 7, 1 => 0x5d6f512d5d65a0475c49ea615ad9765e5acf0d6c5a0805005996289b5970e6a6588af1ec584fd6aa582cb4a057e3e8db56438df555bbd1f4550dcfe65496da985496adee53d161ef4eae918e4e90445f4ba99e664b2664564973cb5a483fbe5d47cf14f8479e5ac5462234f1460f4bda4560d26644a985df446534ef44608fe243f7124543e8630842c499aa42b854e8421910453f5ab9a13f1df3553ed527903e5066413e3416ee3ceab78b3c7becc63c61b9213baaec023abf377539f23b443993e2b937b848e436a95e293639c19a34b409c8347e308a3312632532abd2bd31d366d8300f6a4c2f28a1762e91394b2d73b74a2bff91442b5888332b4844bd
  | 7, 2 => 0x93a6e75391f62c1390aa027290494c0c8ffb421a8fd40b788c5f2bff8a68fb8787e8588e86b568b9863cd90784f7d11f84d010b882092a6e8186991e8175d60680acfaac802b286e801eba6980055dc77df95a5e7cb261947a847ae5792c266a78d1490b77779b6075a9ceb2744373fa7325903172c2b7ec725ca454704adfe86fbbb0286f8996196f719c506f149ea96edab9be6eca933f6e01e2966d263ee76d05db7a6cf22bba6c5436476c329d1d6c14b6a06b454bb36adaf0ae692e10a768c866b267d0cec2671b86ab65d3afb56553873963f25c0d63cc237f63bdeb6463a6a73262457c0660769a7160490beb5fd736de5f12804e5e74fc5b5e165a3e
  | 7, 3 => 0xf3763002f150752eede69525edb8bde4ece08e9deb33ae96eadbf83ce7d6134fe1a3ef14dfe6ef12df48f99fdf0d205bde3a0f0bde1e2226dbfaeb30d8a77292d891550bd887ca38d831a0fed6daea31d37d4eead3461684cf4fe8d5cda308cec6d401cbc5933e73c3e65e6cc391b47ec229f7fac16b656abfb70f65bf98b147bef1a836bc5f6c20b7ee5f6eb437223bb2fba125b1452999b12f08fdb017b92faff00714af70b01eaf45221caeadde77add0b0a7ac3a71beaa8d91b7aa84bb06a72ff670a5e2e6eba2103d09a1388df39eb9b91a9e3895129c14f6c19bbef4ca9b17ebb99ae7da409661eed3963660d19553c75a94777ece941ee1eb94009318
  | 7, 4 => 0xfc39995ff7570b67f3a1be04
  | 8, 0 => 0xf150752eede695259661eed382092a6e55bbd1f444608fe23ed527901249c6e80ed4e76f0893e084
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x301c4061220080014031018000000468102402c000880e0062900940022014800440100314809a042901b240e200010144060000000902011010080e2034280c400850088040001081000000058010a4070012480500071001000e20100004206d100880c80051008080620001014400000000040c0710000806203
  | 1 => 0x80192400c500880520011008080a20248004404000000002007101844062016800a406d0008801a0029001240e2006810a4000600880c00000018440a2000501c400d01048000c0510103806202609804060a03880d220110112402200400144008503880580031018080e2000000000c0602880d02031010180a200
  | 2 => 0x500c4000020040000050809240e2024081c400000084012201101800c0103208044040020040c0005081a0406200000922000003840000070818000a10200182200000184018a011000000e1020100c404000144040005080324062008010a4000a0088090003100340812036281440206008809024010032402200
  | 3 => 0x10a204002344098a05100000411036080c400c102880000000042440220100082200002044000020080a140e2030000c2044100880400428818000d10228804402002044080060880800c91000018a202002144010207100800811030001c2020030440c0000005000021010000c2020a0388040003081800c5100
  | 4 => 0x4080c406003004000040081000491012080440000104404000488100000009208044060010040d8a0110100040102628044060001440c0407100b040620301014402001004000040080c00852010018a20400204404a201101000c91010000a20002018804000000380041102608044060032440c82051011040e202
  | 5 => 0x2144040024881800c510342804406003044080060080a340220220814400c10088048207101b140a202628144060002440da20110040049203
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x1e1d1c1b1a19181716150b14131211100f0e0d0c0b0a09080706050403020100
  | 5, 1 => 0x181f3120301d012f20122e2d2c0c2b2a29282726181e25242310032221201f17
  | 5, 2 => 0xb162f012f3006373606003025101c10101c350d3424241604033332012f0c2f
  | 5, 3 => 0x16454424434204413f400c3f122412043e3d063c0b1f2e0b3b3a010b391a3810
  | 5, 4 => 0x39064812074739094612
  | 6, 0 => 0x70b070c0403540c53123152514e4c503a314c4f4e4d244c024b4a490c3a0231
  | 6, 1 => 0x5d4f600d5f5e0d5d3a5c3112493a3a515249245b5a071c02595851075756553a
  | 6, 2 => 0xd581c6a02693c680267623a310c666564123e3a643a01504c63565262025261
  | 6, 3 => 0x71701c6f51613a1600073a6e616d0c0403516c28314b0766075a515802076b07
  | 6, 4 => 0x511c7b7a795e78752f020d3164555f513131073a312377764f753a747371723f
  | 6, 5 => 0xc51316c5a83824907126c310c81807f1c610d76237e3c0d5e7d2f3a642d7c2c
  | 6, 6 => 0x6b645e0643646479316d5a55643a0d0264515a126010500c87668612850d6184
  | 6, 7 => 0x38d6e8c513a677e0d5a5e315f552d2c58735a5d5a6c8b7c8a898288644b791b
  | 6, 8 => 0x3c85615312765a733a1c925a0c319151027724880c820790006112348f8e6404
  | 6, 9 => 0x3a640792314f9713730c0b966e95945a67853163935079310c0c0202310d531c
  | 6, 10 => 0x5231509a1212505a3a51615e0c85074e67025a3a6602005e7163310d23998298
  | 6, 11 => 0xc0706020c7c50989c5a5a0c649b71163a675d0d8451600c075a6607029a0d5d
  | 6, 12 => 0xa1124e31a0530264104e6651070d2f9f0d0c5e1d7c1d9e075d5e64645f649d5a
  | 6, 13 => 0x3a9a07a4317502124e49665e0788a35e128585a28a1c5e52071c550c6c510024
  | 6, 14 => 0x129e4e5a778ea52a85946c8b1d61313163490d498b071c7e310d1c534e3a0712
  | 6, 15 => 0x4f4e104984a798020d6c76070d58315a100212715a3a520da6295107651f850d
  | 6, 16 => 0xa8510d0207070c673a67121c820c5a49070764584e0c5e52075d64553a066564
  | 6, 17 => 0x610c4e6a61634f3a1661319a85843a1f316c5e125a613a070d66012f9d768b31
  | 6, 18 => 0x581631126767630d0d125d075a5282126a51606ea9070031124e491c0c58520d
  | 6, 19 => 0x120c00240d964998714e100c6404644c58123a070752513a12310d3a6651671c
  | 6, 20 => 0x6c0731526167071d616e635212864e4951118b4e4977020d730d717331551c61
  | 6, 21 => 0x6131070c073a310b5d218f07734b5350100d0b505a7307490d1f128549850d61
  | 6, 22 => 0xc0b0d310d0c0712503c073a77ab49070712510158aa51518e51070767
  | 7, 0 => 0x23a649a02313a64023a9a6d3a5331607102317c076c3a073a31988a61123102
  | 7, 1 => 0x12660202123a31633a3a31ad31ac31653a0252020251128865778b021c310202
  | 7, 2 => 0x82124f076c66121231ae843102acae31025d51127731ae313a6c6e02ac02023a
  | 7, 3 => 0x53073a681266613a8b827e7e3a121c123a84126076313a685a315a6e6b3a073a
  | 7, 4 => 0x51888b024e7e3a3a6e31310c88310202640264316412126d6412316d3a07773a
  | 7, 5 => 0xd126712025d5d5131313a121231028a313a7c6d63126312123a3a615212313a
  | 7, 6 => 0x315071121231987131313131840d0d73123a313a76311271311231310d7c6731
  | 7, 7 => 0x313a3161070731667731310c31123a023107310766500d0d9a64640c0273313a
  | 7, 8 => 0x121231
  | 8, 0 => 0x3a313131123a12020231
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 1 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 2 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 4 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 5 => checkCutEntry dom_54 roots_54 5 s ws hint
  | 6 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 7 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 8 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 9 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 10 => checkCutEntry dom_7 roots_7 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
private theorem z4 : ∀ i, 0 ≤ i → i < 0 → Z 4 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 32 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_32 : ∀ i, 32 ≤ i → i < 47 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 15 32 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 47 → Z 5 i = true := (range_split z5_0 (range_split z5_16 z5_32))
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
private theorem z6_176 : ∀ i, 176 ≤ i → i < 178 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 2 176 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 178 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80))) (range_split (range_split z6_96 (range_split z6_112 z6_128)) (range_split z6_144 (range_split z6_160 z6_176))))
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
private theorem z7_96 : ∀ i, 96 ≤ i → i < 105 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 9 96 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 105 → Z 7 i = true := (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8 : ∀ i, 0 ≤ i → i < 13 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 13 0 = true)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_55 goal_55 := by
    have h0 : isConstB dom_55 goal_55 = false := by decide +kernel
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

end S_55

theorem low_55 : Lower dom_55 roots_55 goal_55 10 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (16, 0), (9, 1), (2, 3), (11, 3), (35, 3), (11, 27), (16, 17), (25, 17), (49, 17), (18, 19), (25, 27), (26, 27), (34, 32), (40, 32), (48, 32), (35, 33), (41, 33), (49, 33), (35, 51), (43, 59), (49, 51), (50, 51), (57, 59), (58, 59)]
def r1sG : List Nat := [2, 8, 16, 9, 2, 11, 35, 11, 16, 25, 49, 18, 25, 26, 34, 40, 48, 35, 41, 49, 35, 43, 49, 50, 57, 58]
def r2sG : List Nat := [0, 0, 0, 1, 3, 3, 3, 27, 17, 17, 17, 19, 27, 27, 32, 32, 32, 33, 33, 33, 51, 59, 51, 51, 59, 59]
def mpG : Nat := 0x3ffffff
def pool6G : List Nat := [47464405008384]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 2
  | 5 => 25
  | 6 => 37
  | 7 => 8
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xd7c055702373db4a
  | 5, 0 => 0xf223f341e1813b6bda75e7a6da5625b6b61e3bbbb0c9d09d999b26b28828babd7025b56a6eecf485699167cb5e1c458f5bd1cdf85b794efd4d50896b47490c79461e16cb39ce784a302618601ac5590b1979d5c7187107f614554aac06ada57b038be1c9
  | 6, 0 => 0xf5a25667dc502ae6ca1aedeac7a7fedaa01711039db3591492cc13e38b8e7110883e11d28823e42e7f60166a7cdff2217bb00366795292f67522eb457504d45e7025b56a6b26dd0e69e39a5d641c84cb5e119dbf5d06a59a5366037950fd74fb495a244b3de9876c34c550773416765831a80ded29dfe9031c2b91e019da4062134e83c4125ffa720e310d2b0a8b09b9090c8210
  | 7, 0 => 0xcf7e460ebc640ccdbc5f363ebb341e12a967b5095bafac8c3d5622630d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf050f000f050f00505050505050505c0c03030c0c0303a0a0a0a0a0a0a0af0f0f0f00000000f000f000f000f00c0c0c0c0c0c0c0ca0a05050a0a0505
  | 0, 1 => 0xf0f08080f0f0808a0a00000a0a0000505000005050000505040405050404f0f0f0f05050505303030303030303f0f0f0f00000505f0f00000f0f0000
  | 0, 2 => 0x30300000303505070705050707f0f0f0f05050000a0a08080a0a08080000f0f00000f0ff0f0c0c0f0f0c0cc0c00000c0c0000d0d0c0c0d0d0c0c
  | 0, 3 => 0xf0f0f0f00000303f0f0f0f0c0c0000f0c0f000f0c0f00f0f0a0a0f0f0a0aa0a0b0b0a0a0b0b000050500000505f0f05050f0f0505808080808080808
  | 0, 4 => 0xe0e0e0e0e0e0e0e0000c0c00000c0cd0d0d0d0d0d0d0df0f0e0e0f0f0e0ee0e0a0a0e0e0a0a0000a0a00000a0a202020202020202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xc214440c20404
  | 5, 0, 0 => 0xc204e694364204d52c20464d4348239850c24445d432020565548081194308151350d2091194320240650cf081394b20204d50c8081314b20210a524808111432070465
  | 5, 0, 1 => 0x308629357c808111434824545788081194321d04650dc08e294320205b52c808161432020545
  | 6, 0, 0 => 0xc808111460dc08111360dc08110e60c20444e160dc20204660c808112060cf202044600308429350c808438a600320218a501e20204450c204429360d920204460c808118d60d220205460c808418a6
  | 6, 0, 1 => 0xc808139860c80a404660c808111760c808111a600b20204650d208111360c808160660c8081446600348244450d220211862c8081106600320205450e320204460d2202046600370204e50c80a20446
  | 6, 0, 2 => 0x321d04450c20444e560dc20210a600b20204450c80811936
  | 7, 0, 0 => 0x320204650c808111860c808110660c808144460d2202044600320210a50c808110a60c80a60446
  | 8, 0, 0 => 0x32020445
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0xe96eeba81e917a12a0297e16e8fff110324b2aaac9a3c548d613
  | 0, 1 => 0xfecff91481600a04a412816915fffb55d4d970efff114fc93f04
  | 0, 2 => 0x12002a85e91ffffb5117a16e00db03effb7ff5a00a002b369f5
  | 0, 3 => 0xfff112bffec40e92eaabff3fec5fa5ba800c013f27fc5c3200e0
  | 0, 4 => 0x3fe7ef90c903c6b3e9f7ffdfff7fe3ee80d803a14c1608
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xc80c20001c007fffe23ffe3ff8fff0003203080fc0e3c3f1ff87
  | 0, 1 => 0xfc0ffc3f03f800000000000000fff001c0fc70ffff001ff03f80
  | 0, 2 => 0x3f003c0fc00ffff0003f03ff003f01fff03ff0fc0e203f038f0
  | 0, 3 => 0xfff003ffff880fc0e203fe3ff8ffffffc01c007fc7fe1ff038f0
  | 0, 4 => 0x3fe3ff800001c3f1f8f7ff8ffe3fe3ff803801e00e0708
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 26 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 26 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 39 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 39 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 39 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 39 then wireAt i else 0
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
  | 5 => 66
  | 6 => 119
  | 7 => 17
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xef2fc12ee0ff092fd91be07fd6920a4cd6146af8d4e27b33d1a6ffc1cfef02f3cf7e460ec7a7fedab3b99276b23cce00ac83e7e0a952a3d99eedcefd9dcd6cfb9bebc4eb99fdc88a99040e1698dcc3ad91715b768fd7308a8823e42e846d62a8842a729e81d2e59e7e94a18f7cb1d5ec7567c40372b8b3546e5a87dc695e936466878c345ff288a35d15bada5bafac8c5b42a793556e89b0556ba3f04c1250dc4b60933049b9836348b114b545cb7ad4424fa2393dacd5ea3d2dbb4036ea1c8633d7e0372a971f5127882bf82348de19216da0791c8d003c15c7fb38136022b00f0260ba0dcc620c0a3568b70756f21106476028053ff4f804ac3d3b03f3e906
  | 5, 1 => 0xfb64177ff23739f3
  | 6, 0 => 0x53f08e0653de0391518fca97501b71054ee98b7b4db527d74d507cb84d0b67864ca2224f4c2eb4744bc13e3c4bbcd9454a25c114494e4b3547979cfd44c40fa442ab7d4b42ab3da9429830fc3f6479383e7591563e70bac73d5622633d45a29b3ce606333c55fb053983e33f385ec8e5378eeb7934996d143483af6e3060454f305ed37a2f4793972eb3dbda2d2ec19c2cc19fda2c18e5692b79399225991dde24bd8a782476f5f62407673222e0944b20a80f5e1f67255c1c311d641c2d5a561c2883c71afd6b9b19c45e5412b0cbe00f0260ba0e5af45c093102920911589f07e169e406b4a15706a72c5f0657c9850620e99a0447e24702ba013b029e0a34
  | 6, 1 => 0xfd61eb87f1474e22f0dc2aa3efa8af33e63fe7e1d57ca830d4c054a7c9193029c60bfdbac1a61b66c1a144d7c0762cabbffd4df6bf94ae4dbf8fd7bebc5f363eaea9c3a2ac2d6267a4a5e337a3f04d9fa1d413bfa15648f79f150c9a961dd61193621e3d8feb42498f8041d08be91fc3895ee12088352f618715e09a82d598f575b96b5372b8b3546d380ad0696d0a13670c46a4640fd9c661acb03860f1bb255fa23d215f9e7a135f99a3845f90f1ee5ebcee5f5e6e8b585e63dae35dd032dd5d6d0d235d0e41fb5cf4d2525b7c3a935af908cd54a8fd2553f56495
  | 7, 0 => 0xff8168a2ff13f26aebb17d13b23cce009374a8b29113e54389a9dbc0771306257407ca1a6ecbae436cb2dc48638b81de4638bc0343cbfcf314446f53104786800f0260ba
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x10a2060000840c00050818000610362804400d121080c8203100038062000000000a8521080e0042901904402034090040691310800000000000000004000042000a01880c00000009044020001014406410388000403101b14c42008018a4000000000c8201100304c020068804406020388009a0710000000002
  | 1 => 0x6100000822000020040c0042081800c0100000902060010040c00608800000e10000080200003104000020881800c5100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x34d44e4cf48c4430833503ce34c2ca2480071850c40c2040
  | 5, 1 => 0x6cd2163585c72433911d045a6992126070d735159154f513
  | 5, 2 => 0x595
  | 6, 0 => 0x44f45e1a87e74663cd9609233e27611a180d34f7cd45e75c
  | 6, 1 => 0x3cf79d90045d81c72b3c6aa401d72499e72918d91c79c79e
  | 6, 2 => 0x95146175d90090d3eb91da5d7248cf3c08863d102c00db23
  | 6, 3 => 0x1e89e36419e80d99ea5e99e79f78690db0f
  | 7, 0 => 0x6186451191186446451186446
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 8 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 1 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 2 => checkCutEntry dom_43 roots_43 5 s ws hint
  | 3 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 4 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 5 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 6 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_59 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_59 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z4 : ∀ i, 0 ≤ i → i < 2 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 2 0 = true)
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
private theorem z6_32 : ∀ i, 32 ≤ i → i < 37 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 32 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 37 → Z 6 i = true := (range_split z6_0 (range_split z6_16 z6_32))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 8 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 8 0 = true)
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

theorem low_62 : Lower dom_62 roots_62 goal_62 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x4444444444444444, 0, 2)] (by decide +kernel) (by decide +kernel) low_60

def isoMv_61 : List (Nat × Nat) := [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]
theorem low_61 : Lower dom_61 roots_61 goal_61 9 :=
  lower_iso isoMv_61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47

namespace S_63
def pairsG : List (Nat × Nat) := [(2, 0), (4, 0), (8, 0), (16, 0), (5, 1), (9, 1), (2, 3), (7, 3), (11, 3), (35, 3), (4, 36), (5, 37), (7, 23), (7, 39), (11, 27), (12, 44), (13, 45), (15, 31), (15, 47), (16, 17), (21, 17), (25, 17), (49, 17), (18, 19), (21, 23), (21, 53), (22, 23), (25, 27), (26, 27), (29, 31), (29, 61), (30, 31), (34, 32), (40, 32), (48, 32), (35, 33), (41, 33), (49, 33), (35, 39), (35, 51), (38, 36), (52, 36), (38, 39), (40, 44), (41, 45), (43, 47), (43, 59), (46, 44), (60, 44), (46, 47), (49, 51), (49, 53), (50, 51), (52, 53), (54, 55), (57, 59), (57, 61), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [2, 4, 8, 16, 5, 9, 2, 7, 11, 35, 4, 5, 7, 7, 11, 12, 13, 15, 15, 16, 21, 25, 49, 18, 21, 21, 22, 25, 26, 29, 29, 30, 34, 40, 48, 35, 41, 49, 35, 35, 38, 52, 38, 40, 41, 43, 43, 46, 60, 46, 49, 49, 50, 52, 54, 57, 57, 58, 60, 62]
def r2sG : List Nat := [0, 0, 0, 0, 1, 1, 3, 3, 3, 3, 36, 37, 23, 39, 27, 44, 45, 31, 47, 17, 17, 17, 17, 19, 23, 53, 23, 27, 27, 31, 61, 31, 32, 32, 32, 33, 33, 33, 39, 51, 36, 36, 39, 44, 45, 47, 59, 44, 44, 47, 51, 53, 51, 53, 55, 59, 61, 59, 61, 63]
def mpG : Nat := 0xfffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 5 => 1
  | 6 => 213
  | 7 => 757
  | 8 => 632
  | 9 => 135
  | 10 => 15
  | 11 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0x2e215f01
  | 6, 0 => 0x43ec81a742c2ded241cb2f7d41493d1a3f85d91f3ebbe70f3e90df733d6bdae63c61aa353b5b6c6339556331383a77d13607fd7735809e63356395b035135a92327810262f20b8fa2e1978222e1042742e0be9032dd996a62cc3722a2c94985b2b87eb7429ae9e0824ff643b24b8a0c524289874234953f3215c8f6521580eed214bd6bc207e92ee1fce27b61dadd4111cbedfe71bcf1f221528a3061433aa55139f049b136ba8a9124f9d42120703ae0f41d00f0eb7633a0d1ff3e30d1556d50d07887a0cfc27430b1e95b40b1e2c590a532bb407f2f6cc078450b7077f8d9a0520f889051a53e7050dc79c0407d0890292421f028f33e20146139c00eeb92d
  | 6, 1 => 0x90b71c8c8f9427f58ee932258ecbe6338df38bc98b9e465188c9b9608892e0518635660882041b7d7eaa72137e1fb6747d56143e7cc901a57c5422317c2f02277c06efb27a5a4a5e78d00ae578b49162783c3ea976db8c287642737e72378caa71b3923a70e1c80670dbc5486f38e24b6f1f8591678a92a16493b3bf6455d767637dd5906274901761464e0560ea38b25ecee7485d935b2d5b9d99f25af7157a5aed86685a5f0988582300b1580cb1f55751b62c570f1fcb5654240253c5434153446ca5532e82e353254d3552e165e652cbef1d4f1ab7504ea404a34e0c2fa54ddb31f34cfdee1b4cb765ac4c965f7b4bccbd454899d5c948157945470455ef
  | 6, 2 => 0xe9ea5278e8004c14e6098af3e067d8c0df8d447ede9fe6a8de7f607bde59df5dde3d1583de06f7badc460029d9b7bba9d5b4e917d545b475d3d53c61d0ac122bd04f33c9ce47d2becce0339ecba1397eca521861c7dc2c33c786c4bbc49f0a49c42f0c8dc2ac5c15c1e3006cc1d282b2be23ef6abbdcaa69b7b3bddeb6df0a5fb6b62bb4b666292db4a55e68b24d3a00b2088cdcb14fa7d6b0b6d59eb008d498af510c46aead9061ac670e66aa31e821a989727fa972a6e3a93b1749a7f11b9ba7cbca77a7454040a6d16d75a60a15f1a5ec2720a5d01f99a5a151cda55d2c05a26b1effa219dcb6a1692cf29f13c7d39eec29f89c1a15d6976e0b879189fefe
  | 6, 3 => 0xffe2aa5ffe704d7afe0b37eefd79c479fc82920afbedec50fb4445d5fb2061e7fa4c435ef965832cf7908869f6540d94f61e3ed7f5877cc6f5643e8af4ef9557f0210aa7ef544357ef4b0da9ed10d340eacd94a8
  | 7, 0 => 0x128d7c1711df659711cb7f7311989085115cb7dc114a0817110cc05510735fbc1070f42a10480d290fbb460a0fababa60f86d0f50f1da8c90dbb75a60d9cf2380d5413620d4addb40d20ec500d07887a0c8cd7ba0c797e720c6516830bd58f190bade4ce0b75427b0a532bb40a3ffa880a30e3c30a11402c09982feb095f1bbb0943fdbd091f386d0888d172087f97a407b700d907a63638079f654507962f970754a5a105ea34b805dd193d05d8062d04c9684004b013c603ba08630393901d0336655c03355b7303324de702f1d26102e126fc02be699c024bab2d022df9ed01d50e7b01bb5ee90197becf00c69a2100a63659009978f5005988590053985e
  | 7, 1 => 0x23f75e1423cb04a12374b284234953f3230156e022ced8f722b6566322a7481821d146cd212f37ac20ba9ffc207423dd206db6e4205214d01fb044db1ed60db61eceb49f1ec73d511ec00dd31e86b4f51e4e8fae1e42de181de8a87b1d8ba8c91d4984731cecf7d11cdd84c81cdaf6801cb171101bef65a71b6239871b61c6421b4d485b1b44a8681ae5a0821ab71a8719ff9fbf198626c6196aff9918f19aba18a5ac801877b26c183ccd4f182cffc617ebaab7171aba5916ee58ed16ee2ebe16c35fea16ba847b1697694316364eb21635238515fe90b7145fb08d143e3f2f13f359da13deb8c613d5b50a13c8738213a4b4c4133b295012f052d512d73ef4
  | 7, 2 => 0x34d050cb349e101c3446dcc033e4c89e33c982ea33a07df2335e657433480d123331475a3323400232973f77324ff11a323ceade3233b5303209c3cc31d20da531b75f863191696e311b69cb30a2b30530858622307b7070304e42992fc31cab2f8c0ce52f7a593a2e8da5ac2e48818e2e3fc55d2e28c90c2dcd84702dcce42c2dbe0c0e2d8616582d7e8f0b2d1bf3952cdbe01f2c7629942c03b82e2bb7a4452b0cf04129952654293a2fad28ec4f5e28c54be128ad3dcb285a835a2826295727d3c5bf276013242706847526e3e5c926be2fc0268ead1d261bfe0525cca52525b6951125af719d255a193624f88a6824b8a0c5244d3a5024435b38243554d1
  | 7, 3 => 0x463780834602ef1345b093f5457dfc7745606a72453df04d44f722eb44c18b894460e9c6442feb4843e3bf6043d566c843ae3d63432f9fdc428c2e1b4274d382417741584121a5e840d36954405e561640503c044043206a403c545c3f97b82d3f8dd89b3f25064f3f133f2b3f112b6f3f06c4103f0577493e94fe143e90df733e6f480b3de715403de25b293d6089e83c9b086a3c2936b13bdfa6ed3bab72733b865db73b32eb1c3b1d97c53ae9fc343a30fc433a07d20839a5b50a39082c3d38e04ff7389a03d8388eaef9386bb847383a77d138032d1b378f8a6437675acc372cb5aa3719ac2536c1d3ac3670dd2e362f138835ba85b83527b10f351ce716
  | 7, 4 => 0x5be103935b3679c95a8d1c8a5a8086835a3694c45a2959ba595528235917e73458e96a1d58d2ed5058d2be3358b315c4586d3cc25738c89654c5d7ac549f93e8540e76795402772653e6f40b53db6e1452ed81e752b88ea55243f6f55241889851e2c97c51db6bc951ccfdab5132729350c33df14fb7fb584f40a2af4f3e5aec4f18c6514eaf01274e764eca4e59c85c4e4dc9094e4a16304e23dcbe4e16cdd04d78bca04bf8f08a4bccbd454ae8014f49b9f440496fc96949656a45495f9130494281b949292e3348fa530a48f11d5c48c9efdc4887d5014855f5924819470e47cc5db247cbc76547281ccc46f0c85346a956ea46908f80468b98e94644426d
  | 7, 5 => 0x7105f32d710533a270e1c80670cbb0cc70acefd26ea038986e379f326dab59446d818abb6d63b5d36bdc69c46b8c865f6a9ed5a36a234a006a005aa969fa379d69f2a0e3697cc79168df475c68c77f1368a82d58676913a367653369674e766567261e1566ffd37d66f3d56366d7d85166c337a56684e6b965fb2e7b65d4f50965bc40d065af793f6493b3bf6462275e644bac8c63f1828363aa08d5637dd590633fa2a1631ac0676319bdd862ba08d1626b06386207617e61464e056110a97b60ab5d01607d91026051b9d56030cf3f5fb5199a5f7cdfb05f3b6d975f3958a85e6e7c865e5967f95df55ab85ccb67fc5ca83b365ca44f715c7861e05c1ad574
  | 7, 6 => 0x813129977fe62b827fd36d297fa493ca7f511b9e7ef94ed67eebece67ead80397e9ace177e88f09c7e8281917e35ff047d8247837d73dc467d56143e7d2fbb377cb1df327c71a0247c018e7f7bf6dd337bb44d087b79c4b17abce35e7ab6d2f37aa8ab1e7a5eaa027a0093b9798320cc79551e5e793dc3c57904d64378f74df578eb4ea278333f61781326f877cd996677bc775f777c571d76cbb6fe76b2a9657679c0a776213398753611f974d433ae74a646f5742c04f374297a2b7406bc767397d8a37365eaae7331daed732cfb6a72e7b55272e3697d72e0fbca72c63a4b72aafce1726c2b3f725e1c9f719bc8537199754b7194d82d7162a69371352622
  | 7, 7 => 0x98612f4a984fdcbc97af11c797577197971bbaca96aa672196415b42963399dc95c704e595619a8e9550990f9543c91895365bd994bf67aa93ff393d93dd7751936d3fb49369d028935da0669255c333920940fa918e7167912d3347910109f590e11e0590ddcfe79045f74a8ff9f8558fa793c48ee932258ed29ae68eb7b8528d74adab8d4e37aa8c04574e8bcab4f88bac35148b6e8b368b5db98b8b199f858a8ecaa48a26ba7289aeefbc89707a548936231e8892e05188452f2888126ac488027c7f875ddcd8874164ea8704e06486b5459e863566088564c50d84a09b03848584ff844fcaf1844e636983cadf918272283a824f475a81b23d3a81415251
  | 7, 8 => 0xaf89cf09aefc2fa4adf599a2ace77424ace237ffaccc001dab97ace8ab517824aa7b785baa53e5faa9d91ea5a9d70228a9d520eca99a137aa989727fa973473fa962f66fa8f4ccc5a8dc77eda8723009a832c616a81b34aea7749ddfa6cff53ba5f43dc4a5e6fbaca4ff5232a4c61d36a4796088a4247088a3f52102a33f1342a327c9d0a31791a2a2c16744a2bdd185a2b83196a26b1effa219dcb6a1f0f9f3a1cbfaf79ff647739fa621f09f8683ec9f5b66f19eb587b89eae6be09ea032bf9de7b4f49db0d9b69d8a65259d4cc1059cfaa3079cda18e19cd7c5d99c6d12319c1a15d69b80f48c9b1266999a4b1cba99bd0b2a99ab4586990ad88598a2a5cc
  | 7, 9 => 0xc7a5e244c7643611c73ae754c737a559c6fe62adc6bfb2d2c6aef5d0c54a0554c4e99614c4d2d360c47d1868c3a85e1ec389e2d7c22c90a6c2152cbbc1863937c16b4722c16a8456c09d2fc4c09b264ac08d9038c0711acfc031bb3cc0318490bfe3de61bf0da41fbedac6ebbec4ba5fbead1807bea02c32bc773581bc73a829bc70ee1cbc1a074abc17d123bba6394dbba372bbbaecf1cfbade0e91bad8e21bba67c2a2ba39708bb9ce8621b973daaeb9516d9fb84f830cb841a0acb7ef9157b7b00138b799b219b78daf53b6dc2dbdb66e46f1b5b49bd3b598cd3fb4f26c7ab4c68827b3320cd7b2c37ee4b18b9460b176f6bfb11c7785b10e2473afff5aba
  | 7, 10 => 0xe2addbace26a02e1e21a6867e131eaccdf81a434df510990df4cd3f7de555716dd652544dd1d6b6adc6756afdc0e7f8fdc04cf54db8008bbda65cee6d9fd9391d9bc1d0fd94e518dd8c72c1fd8ad1670d7ebba1bd786ab45d68bdf36d651447dd64f742fd61ca662d57e77fbd57038afd52c05efd4c4bdedd4b120c9d472a685d460ddbfd3f36a3fd3eb25ddd32841fdd3222be9d2e5c8fed2498611d0f6113fd0c787a2d091c35dd07435c9d0481837d012a617d00e67d6cfec6ca5cfd2190dcec1f621ce8f2dfece5eef62ce03f398cdc54f69cdc1be1fcd0a4b85cceaf828ccc6c203cc9bbd92cb5d45a6cb45bbadc97cfcb3c8b52d0bc878273dc827eabe
  | 7, 11 => 0xffaf151fff4ea662fe607c77fe08f972fc5e1004fbb1f94dfba8c39ffb31b123fb2061e7fa1b1b2cfa1a6728f9c8dbc2f99d3ff0f8d39dbaf8b1e46ef8b168f7f8abce5af89202c6f8111979f733c134f6482e0ff54eed13f34b6090f2aa959bf0f3621cf0641de4f029832beff537e7ee81ab03ee688cfcee26ede2edcbfb76ed2150faecac4b1feca7733eec631e49ec23bed0ec11f60aeb6e5f9deb46553ceb300eb1ea4bf4ade9e7de21e9bc5a0de9a37503e97e1246e83fab8de7df41e8e7916199e57667b4e4acf7b9e42d269be2b4cef0
  | 8, 0 => 0x138bc72e1357233a133bd65512389ef51227f09d1082e40b108123f4107d91ad0eeac9300edc56340ec4c6030e5684bd0dde9b520cced85a0c6c3ce40c6723c20c521a4a0bd7d4d50b6bc4e90b418aaa0b19a13f0ae4e73e0ac94d620a5e54d50a5133e1097f42550971ad0408c716c60895d51907a6b24806a08a8a0678d12206284f640588bb80053be41f0533fba6052c7938051cee740506de6004fa6d9d04d41755043d33b9043ad22503f4149303afd0810347f7a402c84456021f224601dd076b0168b457015f4010014b45430144296b01236dfe00e24e8900bcc88900a3523d009d4512009978f5006a567d0069d2ec00367b91000bcaaf00030e7b
  | 8, 1 => 0x2a79b92029dafaa2298d1a5328bd4025283f893128323c3f282ec36b27d81e5026ed85b326ce1eca2656087225fddc0b25600d7d2552aa6825032e7823efb98523e02d06234f6a0722f2275b22c6e83a2164852820d55c9c20b07adf207c46722070398a2059c65c20510fd02014b8841ebf0d531de8e6291de8a87b1ddf06e41dcc33511d7bc1751cf41b451c6ef0421c6686f61c64dbdc1bebea701bd87e381b2486421b088ad5196c97d419653e701929eff6190a4c041907eea1181b6ec8181aeb3717ea9bad17e0543f17a5f85e16f6a8d2166e5f3f1639a28315cd944a15613a26154bf00f1515e261149a4ea114870aa7145c09de144ddb3d13deb8c6
  | 8, 2 => 0x3e73f3e83e64450d3e435d163dee44c63de330c73daef4563d5cfcfd3d03c2b33cb482343bc75aa43baf44b83b8a77963b27d3a139e2e71839af8f87397ac282396422f6394b5a233904ddca38f9c63438bf45cb388674e738617bf0384a6e34378b13e436c90eb0363855e535c4291e355a85df354c0f9d353f1ede34e12b9334cef71b34bcbea234553bf9340e40b133f8b6f933b3dc6c3292f62f31f329e5311656bb30fab3023050cf0f304c4ac62fd1b1562fcef3112f8670182ef858f12eee210f2e80ed852e5ed7032e1f778a2e19b6e22d9a4a462d8920132d81375d2d7eac952cfd4cb22cd1d9d32c002f4b2b8962062b4a1b3d2b0758852a9c20f2
  | 8, 3 => 0x54d626f654acc0f05478803b5470ad395469ccd2542a9fec53eb8e59538524dd5337ede4529459da527e3689525eb3955203579151ccfdab5150cb6451268e2950fc017750f4e59f50edc22b502eaa455012943b4ff030014f2d03c94f09552f4ebbff1c4ea5cb794e0e771d4e0808514dddbc0c4dc1c3f64dbbdc9f4cc3be474c821a0d4c772cbf4c5ef74b4c0849144bf1bf454be543dd4aee95694ac4958449fd5de14904ab3748aad7134887d501486633ac481bd5564819470e47bce868472831f246a5aa9344c6b10b43e3fd0e43a5743a4322ca1142ce932442b870d042735186426a0727423d3c4e422c7f4c420a7aed41c4c0b1414421c73efb51dd
  | 8, 4 => 0x65f6b0f865c89bbc6582ec456555e60364c52ea16460150b643e73fb63ccff8763965c2863611bfa635ccb64632c34926309aeb762e9c1c96245d47962088d0a61f5506461c2718960f8d64660e956f65fd376d25fcd862a5f00ef5e5ef4dd195ef22cfa5ededfb15ea2b99d5e6c6f8a5deb1e615de957a15da2066e5d97f1e35d4a536c5d4a0ee85ce79aaf5cddf9485ccfb9fc5cc425955cc1f21a5ca3e1ea5c90af7e5c28fdc05bd407345bb9c0fe5ba9d67e5b212d615b016a785ad3e25c5aca5d735ab8a9c859f3cdde59d2e09259b660425975d8fc5967199a59166efa58cb06ce58752a80582cc6c157be45a85787330456dc01615596ee2d5539a68b
  | 8, 5 => 0x7e5eb0787d54e30d7cc2c9797c99a6387acc2fde7a854acb7a5716df7a25b6d17a1a33907a0fb55179706c98795984b5786dfc5977848f1d777e9e757772087b77300fd376effc8476714445759c36ac74fb6bb774730a657438a398742f6dea73cdc65f73944620738ea2f5734eeb5a734e17aa7334636773207d4371cee00e71c5b78b7199924471541dde710533a270fb5ff970eee483708678d36fab828d6eec8df16e3d60666e2c60d86dc3b3946ccb00b26c873f416c5259526be1a7606b9ca6a46b7aa4ea6acc29296a8a15db6a6356dd6a1c90df69ead2e969d3f96a69a9b17368aaa5c2689eda7667a476bc67a1484c675223ec6716529566ad982d
  | 8, 6 => 0x9826635197b291b39733cda797004a8796d1065c966cf0ff9648123d95d726ce946f24369376a3c192a383f7926b548b92646ea3923e240b920af66f91c3374791b3d82e91876f7a915ccdcb9156dd239016ece18f74755a8f70e3568f55f01c8ed3aa658ea7bad68e4b49138db72a9c8d1f607c8c3afb6889c8166c89274b77888b0dc68889a72287fea7cd87e29fff87b6b26e8759260286857710865f7def8574e552852508b6852257ac84c6c16f84bc4e4e84723c8c8463352c844ff42a842a954e839308c88372fa1282d22f1d827719248232e66481cda92a817986fa8167be3480c574588004283a7fcee1ad7fac2bf07f82b55c7f6da98f7e9f37be
  | 8, 7 => 0xba22efffba0e68efb9a8cac8b7a6ed8db7228340b657f013b55741a2b4d9591db47473acb3837fb6b30d13e0b2f7640cb2a00218b29c2d66b1b5df61b10c0c55b1067008b09a7092afe727e5afa29385aedc272bae735d58adcd7a96ad883f19ad543ce7ac203c81ab5a89acab10a350ab0afd21aaf7e2b6aac2c301aa0b2f28a9c0d21fa8d3910ba8a83ea4a7352dc1a721479da7070867a6730dfea4b7b929a4b0afc1a3b5278da29dec83a296d0aba23568eaa08ed4ac9f67cab99f156c069e887bee9e58c0839daa7bcd9cb3018a9c926e6c9c89ec5b9c6d66999c0a015a9bf53f5d9beb40609b6f9ad19b2dce579aa89abd9a3d974f98a206619836ef26
  | 8, 8 => 0xda5ce804da44f1fdda40191ed825c4b2d7f5eb5cd782d7f0d73f81d2d73f0427d69eb6ddd5fe0fffd56588e2d51552b6d4aae374d466f399d40806fed3eac63ed3e147cad37116a4d36c4dd7d2b65212d24558f5d0b3710cd0436128d03c695fcf337190ce60f446ce361821cdc18071cb349801cabe2c2bc9f3d846c9cbc5c6c8f6461cc7dae6dac7ce1e61c79ba239c780e75cc7607dc7c7502c4bc458df42c3e6b428c3a85e1ec17c6561c171ea6ac16ab1b6c15e0a7bc0df4715c084a956c074ac67bfad74c4bf52f044be9d1d46be67a0febdd878eabdbad015bdb005c2bd663047bd0f3acdbcb89c18bbb9ddd8bbb4f983bb7ed986ba9440aaba905ada
  | 8, 9 => 0xffe7d9c1ff48690dff46578cfe3dca01fcbedbcdfb50f6a5f9643dd3f8ffd0fff8d39dbaf854a1c2f626349af4bb4d41f34b22e2f27b688ef24b0807f1fe0360f0fd814af0e4bcceefa703a7eef5e14aeec7b8d7ee60f2f9ed25ffc0ec6735caec4f9eb4ec1d97a3eb222eefe9de011be9a37503e9705699e941332de8e13f4fe8cf8ba4e75621b1e6e489dbe6ddb207e61c5f1fe577c119e54e0729e50cd6afe4966ad9e2ec59f3e29557f5e21a7e4be1961611e01ec583dfb3ae48dfac9270df8bff25df0bc77bdd53c735dd4c907edc766894db3dab48da9e5e86da8ef39f
  | 9, 0 => 0x56c7b29455da718053fb90b34f85907a4bba97004a258bc547f7376144aae86242de0743417604ab410be4d8409f8ab43f643da43eca17bc3ce83b323c5cd0913a2919be3a1aa6c236aa157734bd92e331c32ec330452eee2f21b87a2c9d909e2c8995d12aa950482900b4f72781934226c74c06268e2ccc2595651924f1d90e23937e8522f2b3901c3bd1d81c1a73291b9b06e31ae55435180f157b1723715416ed244d15303b88141f8fdd140ddc3213b478a210dfc44d0f1633bb0de1f81f0d40c0c30cda57470cd4669f0c11c00d0af2840f0af1fed60a5133e10a4a180909d69a7109c8d28f075d3abb05c078cc03343bea01dd076b01737d8800f26ece
  | 9, 1 => 0xe5685c65d80e38fad6494dafd6363344d2598addcff609b7cddc3d11c66c1ee5c3753fb4c2d474bfc169a7a0bd4946fdbb553d6fbab4727aba11faf3b7794bf6b4659c05af8e44b8ae107fabad7136f2ad70b361a99d0106a8fc3611a77db8c7a558841ea039bc459eccf3839deb9d439bce994c95cb9afe94ea215094dbd1b491ebe8bb914b1dc6909436918f0950aa8e6a85208d8425078c27a7848888a3fa8646d6de84fccbd184135e9582fc963680b185228077f7197c3a52057ac3e1087596bf2d74e1c74f73e927a173a4843a700149d46d7b8cdc6cb455396c62464a679b211f64ede01564d6e24c644d1520608a602b6013f4555b8a9b5458bcfd23
  | 9, 2 => 0xfdf4a2a0fcf71076f6b22f67eecba126e84d8b5be6f82e66e6527f1c
  | 10, 0 => 0xee12c54de5f2c308d43a869fc02871debc896e54b03b1c5f8f8b65ae5d017f514e31041e46d957713ef2c9303e51fe3b358f846f242a74e0196926bf
  | 11, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf5f5f4f4f5f5f4f4cccccccccccccccc5555444455554444ff00ff00ff00ff00f0f0f0f0f0f0f0f0aaaaaaaa5555555533333333333333330000ffff0000ffff
  | 0, 1 => 0xeeeeeeeeddddddddfffffff0ffccffc05555555555555555f0f0f0f0f0f0f5f5aaaaaaaaaaaaaaaaffffffff00000000ffff0000ffff0000fff0fff0fff0fff0
  | 0, 2 => 0xaaaabbbbaaaabbbb0a0a0b0b0a0a0b0baaaabbbbaaaa8888ffffffff05050707aaaa8888aaaa8888cccccccccccceeeefffffcfc000000005555545455555454
  | 0, 3 => 0x5555777755557777ffffffff0000030355554444fffffffffffafff800000000ffffffff05050505000f000f000f000fff55ff44ff55ff440f0f0f0f0f0f0f0f
  | 0, 4 => 0xaaaabbbb00000000aaaaababaaaaababaaaaa8a8aaaaa8a8fffffafa00000000f0f0f0f3f0f0f0f3fff5fff4fff5fff4ffffffff0000050500000000ffffffff
  | 0, 5 => 0xaaaaa5a5aaaaa5a5fbfbfbfb01010101ffffffff00000101fafafafa00000000f0f0f0f0fffafffa00000000fffafffaff55ff54ff55ff54aaaaaaaaaaaabbbb
  | 0, 6 => 0xaaaaaaaa00000000f0f0f0f0f5f5f5f5f0f0f0f0f0f0ffff555577775555444400aa00bb00aa00bbffff0000ffff5555f0f5f0f5f0f5f0f55555555555554444
  | 0, 7 => 0xaaaaaaaa99999999ffff0000ffff3232ffffffff01010101a8a8a8a8a8a8a8a8555557575555575700000000fafafafa00000000fefefefe00000000fffffcfc
  | 0, 8 => 0xaaaa8b8baaaa8b8b5555555500000000fffffffa00000000f0f0f0f0f0f0f3f355557474555574740000000055555555ffffffff55554444ffffffff00050005
  | 0, 9 => 0xfafaf8f8aaaab8b8aaaab8b8fffafffa00000000f0f0f0faf0f0f0fafafafafac8c8c8c8aaaaaaaaaaaa0000aaa0bbb0aaa0bbb000000000fffefffe
  | 0, 10 => 0xf0f0f3f3f0f0f3f3ffffffffaaaaaaaaaaaaaaaa11111111ffff0505ffff0505ffffccccffffccccf0f0f0f0f0faf0faf0f0f0f0f2f2f2f2aaaaafafaaaaafaf
  | 0, 11 => 0xaaaaaaabaaaaaaabff54ff54ff54ff54ffffffffeeeeeeeef0f0f0f0f0f5f0f5ffffffff00010001fffffffc0000000000000000aaaabbbbffff0303ffff0303
  | 0, 12 => 0xaaaaaaaaaaaa8888ffff0000ffff000affff5555ffff0000fffffefe000000005555555455555554aaaaaaa8aaaaaaa8aaaaaaaaaaaaffff00ab00ab00ab00ab
  | 0, 13 => 0x55555555555577775555555555555454fefefefe00000000aaaa8888aaaabbbbffff0000cdcd0000a0a0b0b0a0a0b0b0ffffffff00003333ccccccccccccffff
  | 0, 14 => 0xfffffefeffffffff00000003aaaaaaaaaaaaaaa85555555755555557ffffcccc00003333ffff0000ffff3333cccccfcfcccccfcfaaaaaaaaaaaaabab
  | 0, 15 => 0xffffccccffffeeeefffafffafffafffa5555555555550000ffffaaaaffff8888fffffefefffffefe0101010101010101cccccccceeeeeeee00000000fffffffc
  | 1, 0 => 0xfffffffffff0fff0ffffccccaaaa88880000000a0000000afcfcfcfcfcfcfcfcf0f0f0f0f3f3f3f3fffff0f0fffff0f000000000fffffafa0303030302020202
  | 1, 1 => 0xfffffcfcfffffcfc00000003000000030000050500000505000011110000111100000000ddddddddffffeeeeffffeeeefffffffffafaf8f8fff5fff5fff5fff5
  | 1, 2 => 0xffffffffffffaaaa00000303000003030303030303030303ccccffffcccccccccdcdcdcdcdcdcdcd0000000033333333fffcfffcfffcfffc0000000f0000000f
  | 1, 3 => 0xffffffffffffccccddddddddccccccccfefefefefefeaaaaffffffffffffeeeeffffffffccccccccfafafafafafa000000000f0f00000f0ffefefefefefefefe
  | 1, 4 => 0xaaaaaaaaaaa0aaa0fafaf8f800000000ffffffff55555555fffafff8fffafff8fffffcfcfafaf8f8eeeeeeeeeeeeccccfffffff0fffffff0ddddddddddddcccc
  | 1, 5 => 0x50005000500050000000000005555ffffffffffff000002020202020202025555555555505550eeeeeeeeeeeeeeeefafac8c8fafac8c8ffff5454ffff5454
  | 1, 6 => 0xffff5555fffefffe00000000ffffddddffffccccf5f5f5f5f5f5f5f50505050505050505ffff5555ffff5555fafafafafafafafa0000000001010101
  | 1, 7 => 0x3000300030003aaaaa0a0aaaaa0a0fffffffafffffffafffffffcfffffffc000000000000ffff0000000000003333ffffaaaaffff0000aaaaaaa0aaaaaaa0
  | 1, 8 => 0xfffffffffafafafa00000000aaaaaaaa5555555055555550aaaaaaaaffffeeeeccccccccdddddddd00000000eeeeeeee00000000ffffeeee0000aaaa0000ffff
  | 1, 9 => 0x50005ffffaaaaffffaaaa0000333300000000fffffffffefefefeaaaaaaaa888888880505070705050707ffff0000ffffaaaa000000000000aaaa
  | 1, 10 => 0xfffefffefffefffe00003333000033335555555554545454000000000000fafafffffffff0f0f0f00000555500005555ffff0000fffffafaffffffccff00ff00
  | 1, 11 => 0x1111111111111111ffffaaa8ffffaaa8ffffffff00000f0f0000000003030303aaaaaaaaaaaaa8a8ffffaaaafff0aaa0fffff0f0aaaaa0a0ffffffff55555050
  | 1, 12 => 0xffffffffaaaa8888cccccccccdcdcdcdffff0000ffffeeeef5f5f5f5f4f4f4f400000000ffffccccfffffffffffcfffcfafaf8f8fafaf8f8fffffffffff5fff5
  | 1, 13 => 0xfffffffffffafffa00000000000a000a0000000000030003fffffcfcffffa8a80000000055557777fff0fff3fff0fff3fcfcfcfca8a8a8a80000000500000005
  | 1, 14 => 0xfffffffffffffafafffffafaffffc8c80000333300002222cccdcccdcccdcccd00000000000f000fffffa8a8ffffa8a8aaaaaaaaaaa8aaa80000000005050505
  | 1, 15 => 0xccccccccccccddddff55ff50ff55ff505555505055555050fffffffffffffcfc55555555444444440000000000000303ffffffff22222222fffffffffcfcfcfc
  | 2, 0 => 0xeeeeeeeeeeeceeecfffffcfcaaaaa8a80000010100000101ffffccccffffddddffffffffaaaaaaa0ffffffff03030303ffffffffffff0505fffffafafffffafa
  | 2, 1 => 0x323200003232f0f0fafaf0f0fafaaaaaaaaaaaafaaafaaaabbbbaaaaaaaafffafffafffafff0ffff0000ffff000ffffffffffafac8c8dddddcdcdddddcdc
  | 2, 2 => 0xfafafafafafac8c80000000000001111ffffccccfff0ccc00000222200002222ffff0a0affff0a0affffcdcdffffcdcdcccccdcdcccccdcdfcfcfcfcfdfdfdfd
  | 2, 3 => 0xfffffffffffefffefffffffffffffffcffffcccc00000000fff0fff0fff5fff5fffffffefffffffefcfcfcfcfcfc0000ffff0000ffff2222fffffffffffffefe
  | 2, 4 => 0xffffaaaa00000000fffff0f0ccccc0c0ababababababababfffffffffffff0f0dddddddddddddddd545454545454545455555555555f555ffffaccc8fffaccc8
  | 2, 5 => 0xa0a00000a0affffffffaaaaa0a0eeeeeeeecccccccc00000000ffffaaaa0000000011111111eeeeececeeeeececffffeeeeffffccccffff555500000000
  | 2, 6 => 0xfafafafaf8f8f8f8
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x40180802005
  | 6, 0, 0 => 0x502410030307d83c090200c0c0d60481006060e8158121c0400c0c1360d8100606058018140306804340060502432060586181409020182e16605024080303055828090200c0c1360502410030902d822090200c0c10604810060f030098140e0480c0c0d605024100c0302d814090401c0c056
  | 6, 0, 1 => 0x50240803030bd812041700c0c0b61682408030302d812041600c0c176050240812058618120815818162a60502452030302d814090201850186048100c171386181204018184c2060f024080303095848090200c1a0160502410230302d814091101c0c05610824080305805812040301430206
  | 6, 0, 2 => 0x48100e0602881814091101c0c0d60882408030305d81409018182e1a60481006061408181409040d40c0d6050240803030d181409020180a166048100606068758140901818163361902408030300981409020183e18604820620605881814090200c0c30604864060605881814090401c0c0d6
  | 6, 0, 3 => 0x20824100303015812041600c0c05620020060605801814090200c0c3f6050f808030302d8060606868002060481006060f88187a090200c0c3c6088240803030ed814091a818161a60200c0c0d000e983c090200c0c0b6048100606068e5812040181826386048100606140dd814081b01816006
  | 6, 0, 4 => 0x4810060608081822090200c0c0560502406060286981204038181a2060481096030312981409018182e49604820060605921814090200c0c4762082408030311981409020181a16622824100303035814090401c0c0b60502410030305d81409041100c0b60502408030310d808031b80400426
  | 6, 0, 5 => 0x502408060b86181409041440c0b6048100606058e5842090200c0c5060502408070304183c090200c0c2662082408060286181208018181a2a60481006060993d814091101c0c0b605024080303139836040182c0200626820060b00801836090200c0c1360493410030304d81409041300c0b6
  | 6, 0, 6 => 0x20824080606861814091480c0c1060516008570302d8080303008004260502408060585981204018181a386050241003030c18ac090200c0c5560a02408030302d814090400c0c0561e824080303035814540200c0c5062982408030300981409041480c0b60200c0c0b000e9882090400c0c0d6
  | 6, 0, 7 => 0x2e824080303009882090400c0c0b60502408030309981409041700c0b6050240806180618120401818762060d82408030312981409020180a186048200606058a98b6090400c0c0b6050244403030158120403818162060481006060b8818b4090400c0c1360481006060b96581204018184a386
  | 6, 0, 8 => 0x4810060618081882090201816186050241035058058124d040c40c0b60502410030318d8b4090400c0c626050c808030318581409018181a6060481006060288181204018181638604810060602965814091100c0c0d60502410030317d87a090200c0c0b60517806060680181208018183e206
  | 6, 0, 9 => 0x480c0c130d081814090200c0c6c60d9ac08030302d8080305804003a6048100c17350818120401818263a63482408033402d8140901818ce1a60519810030302d814650200c0c0562b010060601001810030680400206050240803030a18c8090200c0c136048100c1f0c081808030302c00396
  | 6, 0, 10 => 0x482006060b881814090200c0c7060400c0c0b000a983c090200c0c1360502444030302d814090400c0c6f60481006060593d814090200c0c6e6088240803030998145e01818160060203402180008181204018181a5962d024100303035814090c8180a1860182c021a00081812043680c0c256
  | 6, 0, 11 => 0x5024520303035812040305c302060481006060b87580004018180400505024080637861814090200cd02863982408030302d89a08018181a0062002410310302d81409018180a33605024320606861814720200cd00b6048640606028818125e018181a2060516008033882d814091b018161a6
  | 6, 0, 12 => 0x482006060b89d8ec090400c0c0b62002410030302d814090400c0c756048100606378818082c0183402006208240803030c181219018181a2060d82408360302d81208018180a206050241003031d18c8090200c0c2560882408030307d81409018183e1a6048100606059658c8090200c0c0d6
  | 6, 0, 13 => 0x12080181816786050240606068cd81204018181677604820060631081814090400c0c286
  | 7, 0, 0 => 0x502410030302d0ae1104811080303035c14044180c0c0b003a08120401818168172982408060686040e0a04810060605a01cfe090200c0c0b103824fc4d0400c1601705024100303034fae0a0481006060b89dcf8090200c0c0b103828100305834020073d99012040181816e0a048100606059e9c00090200c6e0121301006790302c00207
  | 7, 0, 1 => 0x502408060686124e0a04a44060605a41c220902210060612ba3c120401818163870502410030302d1ce09020b0060605a35c225304810060609b828a60901818261a7049f810030303440e090200c0c0b46081c14090200c0c0d45b8291409020181a1874482812040181826e0a049f910030302dd0e0a0400c0c0d0038290c090400c0c0b7
  | 7, 0, 2 => 0x882408030302c26e0a0480c0c0b09869c120401818160221380014090400c0c1f64e028120401818cee9b0481134030302dc12040182c0299103824089801818163974b82812080182c02e0a04810060613259c001b0200c0c0b0030281204018188c05741024080605a5440e0a2982408034a02dc004d0400c0c0b00306c120401a4c0c0b7
  | 7, 0, 3 => 0x2982408a60181816e5d050100c0b0c001d4a0902018161821382812a40400c0c0b7001041204018181ac090200c0c0b25249c14a304810060605b82812045101816187052841291018181ae0a0481006a003035d3e0a0481006060bb82808034f0181a00705024089d0181816e9b048100c0b25061c12044c0b0060606b878a6090200c0c0b7
  | 7, 0, 4 => 0x50240807018180ae9b050240803030c1d5a090400c0c0b493a7c120401818ce2075686c12040181816e214102408030302dc36090200d540605b8281204018184a9972982408030307c40e9f0502408030304dc12040181816ac1038281208018181aab70493410035501816e09020b152030302dc14a804810060605b82812910181816a77
  | 7, 0, 5 => 0x48100606068816ee0a43024080605861c488204810060606b8256c910400c0c0b7052d41204018181ae0a048100c0d3e861c3609022d00c0b59bac81208018181a2070481162030303474e0a0202c1a010c001c14090200c0c0b58388414090200c0c0b70502410310302d5ee0a0481018030302dc14090200c0c4a5738292208018181a007
  | 7, 0, 6 => 0x502408b1018182ee0a04810066803035d04090200c0c2510382812044200c0c2675e8249a080181816e0a2982408034f02dc000a04810060602b21c14bc0480c0c0b70501006060680084e5605020060b00801d36090200c0c0d5db8281204018181aba75c82408030302d24e560502410030304dc22090200c0c0b4b395814090400c0cb87
  | 7, 0, 7 => 0x2e9580803030dc00e0a0481006c303035c00043680c0c0b00300014090200c0c3060200c0c0b0008184e00020b0060b008018120401818162060b8281204018181ac0700024082c0181826c0a2982410030305dc14090400c0c0d02b8291e090200c0c1f704820060605afc40ead0502410030319dd14090200c0c0d1038281204018197c8d7
  | 7, 0, 8 => 0x50240803059f402e690502410030302dc14c90200c0c0b5db8281208018182e0b70502410030302d90e0a04810060606ab9c14090400c1601483810580355018160076382808030303400e0005020060d0080181482048100606083810060b0080040c670002812040307c30c0a4115008030302dc14090400c0c0d62b82408030331016207
  | 7, 0, 9 => 0x50240803030359ae000502408060b9a99980a0200c0c0b003828084b01818160075e16812080181816e095b02006aa0302dc12044201816be10397408030302c002070502408841b01816ead2e82408030332dd1e090200c0c0d103828f6090200c0c0d705020060605a9c00e0a0400d540606801cb40948820060605b82812040181826ca7
  | 7, 0, 10 => 0x481108030302c70ead05024100306805c14090200c0c0b45bac812040303430207050240803058051ae0a04810060630835c36045880c0c0b00382812080181816cf70501130030303400e045880c0c0d00081d1e090200c0c25103ab412040302c30927051ec1204018184ae0a67024060606869c000a07024060605b1594a090400c0c0b7
  | 7, 0, 11 => 0x4f8281204018180ae560501016010c001c140901818161a693828120401940160170481006930302c40e5605024080609861c1204018181a7d10382812044200d860b700028060b0086800c3d048100606059e9da2090200c0c0b1d3810060b06804002070004412040181826c0005024060609869800090200c0c0221300014d00480c0c136
  | 7, 0, 12 => 0x514c12040305c30e0a04810069405b59ca609020b0060606b8281204030340a1870007812040181816cad05024080633861c10030302c1a001038281204018181ad57050240807018181ae0a0480c0c0b0d109c14090200c0c0b6a3b4c14090200c0c1f70500d54060586800e0a04811080606a65c148f048100606083a1812040181816207
  | 7, 0, 13 => 0x502408060586190e0a0481006065f109c64090200c0c37213800140406804300060010412040181816cc70502408360302dd3e0a0481006066db829b4090400c0c0b70502408035001816e0926820060605abdc14d904811080605b82808034f018160074f82812040181860ed805024080303035d1409021b4060605b825aeb60400c0c0b7
  | 7, 0, 14 => 0x5024fc080181826e0a0400c0c0b6f801cac090200c0c0b01382808aa03034300070537812080181816e240481006aa0302dd0409022100c0d103b7414090200c160172b02812030303434e0a04810060606b71d5a0a0480c16010d39a4140902018161870502410030302d56e0a0480c0c0b25069c1409020182e0b0c38001204018183e206
  | 7, 0, 15 => 0x5024080605af92ae090200c0c131038ddc40a04820060606b9594a09020181618704811c2a60181816e0a5a82408030302dc12080181816d61038281204019c4169677002812080181816eb204820060605881c1409022c4060602b82408b40302d66207050240835018181ae8f04810da030302dc143204810060b00b828fc080182c02007
  | 7, 1, 0 => 0x5682812040680430e0a670c808030302dc225304810060606b828a609018181a1a7022c458030580400e0a0200c0c0b00109c14090200ce20606b82812040181816ba704811622c0181826e0a1902410030302dc140902390060606b828a80401818168d71e82408980181816e0a04811340303035c12040181816205bb828a6090400c0c057
  | 7, 1, 1 => 0x6982808030680400e1104810060605835cac040182c0200103828a6090400c0c6270894c1204018184ae9c0502410030302dc14090400c16015db8c81204018181a2072b02408030304c40e0a04820060605815c000a0482006060bb02808360181816007208281204018180ae0436ac4060605801c220902260060605bb3812080182c02207
  | 7, 1, 2 => 0x502410030302cc4e1104810060605895c800a04820060605b82812080181826d6704810060b5f00440e530481006060b881c1204018181a05103b9c14090400c0c1370502408037301816ead04810060633881c14090200c0c0b57380014090c80c0c05600028125e018181ac0a0482006060bb59c0806058343000103b9412040181816207
  | 7, 1, 3 => 0x5902408060586040e0a04a44060605ae1d3e0a04810060612b824085701818162070200d54060680040e6904810060605ae9c14090200c0c675d38001409040d40c0b63482408030302c40e540481058030302dc14040302dbe1800382812080181816e870481006060b82c40e000200c1a0100081812910400c0c0d103828120401aa9260b7
  | 7, 1, 4 => 0x5682410030302d96e0a6b820060605801c14090200c0c1375b82812ea0400c0c0b74382922030302c00e0a19024080605861c14ce39010060605b8291e090200c0c1770502408440181816e0a04811d20303035c1453048100c050c382408b1162d00c0b7048100c0b0c35840e0a04810060d00a65c0008018181a0010302408983680c0c0d7
  | 7, 1, 5 => 0x15812040181804c0a04820060605bb9c00040181816001d331c36090200c0c0b70514c1204018184ce0a298c808030302dc14090201816050c38001409020182e1860502410030302ddaead04810060d00881c360a0200c0c0b003829d8090200c0c0b70502408070181816e0a6c824080305805c00090200c0c0b1cb33812040580430207
  | 7, 1, 6 => 0x7382812040304c30e45049f810030302dc14090200c0c61573890120401818168d70502408360302de0e0a048100c170c359dde0a04820060606b82408030302d1a2074102408030680440e9b05024060606869d9c090200c0c0b40ba7c14090400c0c1373202408035501816e090400d540606881d380a048100c0b0c382812040580430bb7
  | 7, 1, 7 => 0x502410037a01816e1b04810060605acdc000a04820060602b0281208018181af37050241003030357ee090200d5406058e9c360902260060605bbc8120401818162070523c12040181876e0902260060606881c14090400c0c0b78b82812040304c30d6704810060605a5840e4105024080303035c14090200c0c2605b80006060586800206
  | 7, 1, 8 => 0x441204018181ac4004820060605abdc14093f020060625380014d00480c0c0d63222812040181816e09022a4060605881df00a0481006066db8249a0801818160d70200c0c0b6f80040ef705024080303035c14f604810060605b80014090c80c0c0d65282812030303434e56190240803030ddd120a04810060605b82812040181816f57
  | 7, 1, 9 => 0x441204018184ac0a04820060b5c005d38560481006061bb94c1204018180a207049f810030302c54e53048100606058e1c14320200c0c0b5738296409018181a1a72e82808030332c00e0a04810060605be9da60a0481006060bb800120401818160267c82408030302d24e043680d540605801c000403034300010302406aa0302c34207
  | 7, 1, 10 => 0x4382810030580400e644782408030302dc000a04978060605b1741404018181a0074382812080181826e0a0400c0c0b57801df80a04810060609b800ac04018dc0200604a2010030303440e0a0200c0c0d7d801c42ce04810060605b828120401818269671902408030302c40e7e0400c0c0b00081cf609020b0060605b80014090400c0c626
  | 7, 1, 11 => 0x5400a8040181816e0a800240884032f9d38090200c0c0b103811302c01818160070502408037f81816e090400c0c0b6f881c145304810060614382812fe018181afd70502408030303420e9f05024080609861d5a9b04820060606b82408aa03034302070481006060581440e0a0200c0c0b003c1c00090200c0c171030281204019a016ba7
  | 7, 1, 12 => 0x298240803030dc84e090200c0c0d1038dc12045880c0c0b1cb8240803058dc02bb70502410360302c84e00048200606058a9812040181826d6103828120401818500b75e02410030302c40e0a04810060628235c148f04810060602bb9c12040181826207020b0060605acc00f010502408030302dc145404810060b00b82408030305dac207
  | 7, 1, 13 => 0x502408030302e0ae0a8202408030302dd5a9b0480c0c0b0d3a7c14090200c0c6f78182812080181816e0a04a20060605abdc148f0481006066dbc0814090200c0c0d7022c406060580074e09021b4060605acdc12047080c0c131039ec22090200c0c0b7049f89a08018181ae00050240806028618ba0a04820060606b82812040181850ba7
  | 7, 1, 14 => 0x4810060606a6440e0a5e02410030304dc14090400e0e0605b824082c0181816d670d82408b15a01816ef805024080303095c14093f020620605b87814090200c0c0b70d82408030302de0e0a8302408030302de0009021b4060605ba5c14320200c0c0b72b06c12040181816e000502408030309983c8204810060605ba7014090200c0c137
  | 7, 1, 15 => 0x4f82408030304c40e530493410030302dc000926820060606b0281204018183e2074d828120401b0c16e090201816df0c081c14040182c0200213ab53609020181a1872e82812030302c34e410502408030302dc14030302c1a1a0038281204018182642705024100303035ace0a04810060605b29c14090200e100606b89104090200c16017
  | 7, 2, 0 => 0x4502410030302c40ec70502408030304dca6090200c0c25103c2414090200c0c0b74d82812040181850e000502432030302d94a0a0480c0c0b0d3af412080181816207000f412040181816c0a0400c0c0b00109c14090400c0c0b5d3b4c14090200c0c0570000012040181804a0a04810060d7e805c365304810060605ba3c22090200c0c137
  | 7, 2, 1 => 0x514c120801818cee0a2995008030302dc22090200c0c0b6b3bf014090200c0cdb705024060605869ace0004810060602881800090200c0c0b1c3029640901818161a70200c0c0d0008084e5d05024080606861c000a04820620605b02812040182c02ae70542812080181816e5605010060d00801d8e0a0200c16010038791e090200c0c0b7
  | 7, 2, 2 => 0x514c12040181a18e000481006060b89d814090400c0c0b33b811620305804002074f8281208018181ae0a04c2c10030302dc12045880c0c1310382a00090200d7c0172982408a60181826e0944020060605881c140952020060609b82812080181816ae70514cca04018181ae0a29824080303041cac0a0400c0c0d00382408030302c4a207
  | 7, 2, 3 => 0x482006060584c40e090400c0c0b5c081c000a048100e0602b02812040303430d6705024090e0302d32e0a4502410030304dc14090400c0d0d05b828080305805660070502410030592802e0a04810060609acdc14090200c0c0b083800082c018181a0062982410030304c40e5d0481006061b909c000a04810060614302812040198416017
  | 7, 2, 4 => 0xd810060605acc00ee205020060605801c14090200c0c0d46b8281208018194e0d70502408030302e1ee9f05024060605869d140902018161810382408030302d24bb70f02408030302d2ce0a02018161800109c14090201816185d380012043680c0c0d62b02806060586800ee20528412030302dc14040181816006e382808030680400207
  | 7, 2, 5 => 0x52f0120801818c4e0a89810060605a65df80a04810060606b958140403034300070544812040181816e0a04810060628035c14090200c0c0d4b3828a60902018ce1872b02812081b01816e000500c0c0d0d0018ba090200c0c0d103a1c14090181816bf704820060605abc40e0a0481007110302dc140902440060605b82812910400c0c627
  | 7, 2, 6 => 0x7e0281204018184ae0a0481162360302dc151504820060605b99012044c00c0c0b70502408060599c30e9f050240803030a1d42094880c0c0b1038281204018184a9674f82812040303430e0a0200c1a4600801dce0a04820060605b968a6090400c0c0b70502408030319d76e0a04820060605c51c140902018161857382408b15a01816207
  | 7, 2, 7 => 0x520812fe018181ae7b04810da030302dc12040302c261810382812048b80c0c0b70502408030312884e090200c0c0d6b081d22080181816001039580803030dc0042705024080305bf402e560502408030305dc148a048100c130c380036090200c0c0b60502408030302e2ce0a04810164a00861c7a09022c4060605b94c12040304c30207
  | 7, 2, 8 => 0x2812040181820c560481006061bab9c000a048100e0606b011306d018181600700028120801818cec090200c0c0b068e9c08030302c002021382812040181816eb70502522030302de6e090200c0c0b102e9e300a04810060605b82408030302d663a7051f810030303400ef80502408030319dc12044c00c0c0b1d38001204018184a206
  | 7, 2, 9 => 0x502410030302d18e090200c0c0b1bae9c151b04820060605b824060605834342070502408030303460ef805010060606801c140902468060606ba7c14090200c0c1f70d82408030302c74e00048114c030304d81204018181afd10382a320401818169274e0281204018181ae0a3e02410030302dc14090200c1a015db811622c018181a007
  | 7, 2, 10 => 0x4f82408030303440eef05020060605801c120470a98060609b9ec1204018181620705024080303431ace09021b5620303035dce0a048100c0b0c382812040302c31147048100606058815ce0a0481006060b881cac04018181a00103800100305804002060502410030303576e0a5e024100303035ca6090200c0c6710380012080181826206
  | 7, 2, 11 => 0x502406060586976e0a2982410030307dc08030302d66001038291e090200c0c6778e82408030302d74e8f08824080303095c0898018181600103a28120401818262070502638080181816eef0502410030329de021b04810060605b82812040181894b3704810060b2500440e0a04810060609ae9c1204018181667103a3c22090200c0c0d7
  | 7, 2, 12 => 0x502408060586118e642982408030302dd1409020b0060605b94c1208018181a20705010060b2300400e5605024080303015c14090215c0c0b4b386c12045880c0c0b78f02812080181816e0a0481006060bb35d1e090200c0c13103828f6090200c0c1370002812040319c30c9f0502410030319dc1204162d00c0b59b82810030302c00f37
  | 7, 2, 13 => 0x523c1204018184ce53048100606058e9c00090200c0c0d1d300082090200c0c0567382408030302c40e090200c0c0b8a081c140990020060605bc7c14090400c0c0b70002812081b01816c0a45024100303035d0e0a04a44060606b800080b0086000206052f41208018181ae40049f810030302dc14090200c0c1366b80012040304c30206
  | 7, 2, 14 => 0x8a2812040181816e0a45024060605869c14090200c0c0510380080090400c0c0b60514c12040307c30ea504820060605909c14090400c0c0b90b80014090201c0c0b6000281204018182ec530480c0c0b0d081c14045880c1a01003828a6090200c0c3077e028120401818cee000480c0c0d0d0818a609020b0060609b82408e10181816207
  | 7, 2, 15 => 0x2812040302d2a9970002408030319c40c0a048100606058c1cac090200c0c02213a7c140902018ce187
  | 8, 0, 0 => 0x2812040181816427568281204018181a7d80034c1404018181a0072e95814090200c0c0d86397414090200c0c0b856a6c12040181816cb80002812040181826d670015808030302c002070523d04090200c0c25856828127e0400c0c0b800028120401818167a70002812080181816bb70514c12080181816138050240884018181b2280514c1204018181a4680002978090400c0c0b7
  | 8, 0, 1 => 0x2b0281204018181699845338120401818162080023c22090200c0c0b70002408030302d7c2070002812047080c0c13704811622c01aa80c0b86382812045880c0c0d80027c120401818162070015814090200c0ccb70002812041b00c0c0b72e828120801aa80c0b84d82808030302c00928000240803918181a2074b828120401818164282b02812040181816f080002408b11600c16017
  | 8, 0, 2 => 0x27c120401818163772b0280884018181600869828120401aa80c0d84bab414090200c160182e82812044c00c0c0b800028e4090200c0c0b72b024080355018162084d82812040181816b380015814090200c0c0d70000008030303400206052f4127e0400c0c0b80502408b101818168d80002408060583430207051ee00090200c0c0b856a6c120401818160d805228a6090201816188
  | 8, 0, 3 => 0x240803550181a2070033812040302c302070049014090200c160174e27c14090200c0c0b80002812040302dbe1870002808030302c009274bab414090400c0c0b84d82a00090200c0c0b8000281204018181a9970502408985880c0c0d8051ed9c090200c0c0b80026c14040302c300074382812080181816a786602812045880c0c0b80502408b12580c0c0b80533812040181816ae8
  | 8, 0, 4 => 0x514c12040302c26188000297a090400c0c0b70027e3a090200c0c0b70502408030302d76c8804811306d4200c0c0b80014c1208018181620792028120401aa80c0b8000001208018181a206002b41204018181a20705208120442018169580002812049181816187000280884018181a0072b02808030302c004280502408b15480c0c0b800029b2090200c0c0b70027c14090200c0c137
  | 8, 0, 5 => 0x2b02812040181816ae80514c12040181816ba863958140401818160080006c14090200c0c0b70002408030302d2a20756828120401818169282e828120455018161887c02812044200c0c0d82e8299c090200c0c0b82b028120401b0c0c0b8002081204018181a2070002914090400c0c0b70002812040181a4a0b70021c14094880c0c0b700028a6090200c0c2570002812040302c30bb7
  | 8, 0, 6 => 0x6982812040181816df80000012030302c342060002812045880c0c13756a6cac090200c0c0b80002812880400c0c0b72b028120801818164284f828120401818164a85682812044200c0c0d805208120401818169280002a4c090200c0c0b74514c12040181816208000014a090200c0c466052c81204018181a20800000120401818163a60000014090200c0c0567c0291e090200c0c0b8
  | 8, 0, 7 => 0x2812080181816b874794c12040181816208051eca6090200c0c0b82ea6c14090200c0c0d804811308401818162084bab4140902018161880026c08030302c002070502408b10181816428050116203550181600869828120401c8c0c0b805024fc080181816af84fab414090400c0c0b8054019c090200c1601800028a6090400c0c1370520812040182d7c0180002808b10182c02007
  | 8, 0, 8 => 0x24080391818162070002a3a090200c0c0d70514c12040181816cd80014c12040302c302070002812040181816e374d828120401818169980481108030302c1a20800024086d01aa80c0b7000001204030343020600000ac04018186e0060523d14090200c0c0b80002408030302dbe207002b536090200c0c0d70514c1204018181646800028120801818161374f828a6090200c0c0d8
  | 8, 0, 9 => 0x2812080181816af7663e014090200c0c0b80523c12044200c0c0d80002a50090200c0c0d700028a8090200c0c0b7000281204018181afb700024fc0801818162072982408030302c2620800029140902018161870002a4e090200c160174f828120401818160d82b02812045880c0c0d85682812045880c160180017414090200c0ccb70026c08030302c6e0070021c14080181816007
  | 8, 0, 10 => 0x5208120401818168d80002408030302c6ebb743828120801aa80c0b80002408981600c0c0b70523ca6090200c0c1382b02812040302c304282b028120801818160d8670240884018181620866028120401aa80c0b80002812040181816f0704810060605834404282e8240803550181620800028ca090200c0c0d70017414090200c0c0d77e3e014090200c0c0b87c0290409022100c0b8
  | 8, 0, 11 => 0x523c120401818161387bb1c14090200c0c0b800024082c01818160d77e02904090200c0c0b82b0299c090200c160184fab414090201816188050100606058340020800028a6090201826187052081204018181696800024082c0181816b370002942094880c0c0b74d82812040181816ba80002a52090200c0c0b77e2b414090200c0c0b80514c12045880c0c0d82b02812040181816d68
  | 8, 0, 12 => 0x514c12047080c0c0b8000299c090200c1a01705208120401ca80c0b80002408b101818163a70000014090200c0c2562b0299c090400c0c0b86982914090200c0c0b80002812040302c2618705024089801818169580d82812045880c0c0b8000281204018181ad6700029220801818160074bab4120401818162080514c120801818160d873828a6090200c0c0b8052f012910400c0c0b8
  | 8, 0, 13 => 0x523c120401818169684f95814090200c0c0b80523c120401818163c84e028120401aa80c0b8000281204018181afd7000299c090400c0c0d700228120401818162070502408030302dac208052c8120401818162080033812041600c0c0b74fa6c14090200c0c0d80002808030302c004270540104090200c0c0d80026c12040181816bb70002812040181816ba70502408030302c1a958
  | 8, 0, 14 => 0x1581404018181a0070031c140401818160070000014080182c0200600028a6090200c0c6772b02812040302c1a1880000014090400c0c1360533812040182c0220800028120401b0c0c0b769828a6090200c0c1380002812030302c1a1a75682812910400c0c0b84d82808030302d960084e2b414090200c0c0b85697536090200c0c0b87e0291e090200c0c0b80002812040182c02d27
  | 8, 0, 15 => 0x28120801818164270002812045880c0c4a70023c120401818162076982812040181816138568281204018181642800028f6090200c0c0b700028100355018160074d82808030302c1a0084b82812040181816ae8050240803550181642805338120401818169582b02408030302c404280002812080181816d270002812040181816ae705024080355018167a87b82a00090200c0c0b8
  | 8, 1, 0 => 0x28089801818160070001162030302c002070515012045880c0c0b80002914090200c0c1372b02408030302c6e4280514c12040302c1a188000299c0901818161a70002a00090200c0cbe705025ae910400c0c0b805208120401818164284e02914090200c0c0b84d82812045880c0c0d84fab4120401818162080014c120401818262072b02812047480c0c0b80027c14090200c0c0d7
  | 8, 1, 1 => 0x15814090400c0c0d70502408030302c1abb80502408030302daccd85695814090200c0c0d8002b414090400c160170502408b10181816f0800028120801818164a70502408034981816b380002408030302c2620780338120401818162084784504090200c0c0b800028120401818c20b705284120801aa80c0b8000240803030344042763828120401aa80c0b82b0299c090201816188
  | 8, 1, 2 => 0x4b97414090200c0c0b804811622c0181816b3800028120442018169972b02904090200c0c0d84d828120801818160d856828120801aa80c0b84f82812040181816ba80481130b11600c0c0b80002812040181816fb74fab4120401818163787795814090400c0c0b84ba6c14090200c0c0b82b028a6090400c0c0b805024fc0801818160d8800919c090200c0c0b80002808030302d66007
  | 8, 1, 3 => 0x2982408030302c40c68922b414090200c16018052081204018181a9980002408030303440c6704811620355018162087126c14090400c0c0b804811622c01818160d80014c12041600c0c0b7000299c09020181a18705208120442018163c8000291e090200c0c1370000012041600c0c0d64d828120401818172b80002972090200c1601700028080303034002077c02812044c00c0c0b8
  | 8, 1, 4 => 0x2808aa0302c30007002081204420181620700158140901818161a705025ae0801aa80c0b80002812040181816dc705228120801aa80c0b82b02408030302c1a2089202904090200c160187b95814090200c0c0b805338127e0400c0c0b800000140405804300060502408035501816b3800000140902018261867c028120401818160d84f828a6090200c0c67800028a6090400c0c0d7
  | 8, 1, 5 => 0x2812047080c0c0b70015814090200c0cbe7000280803030348c0070006c12040181816b370522812044c00c0c0b80038814090400c0c0b74d828f8090200c0c0b84d958140401818160080002812041a80c0c0b70026c14090200c0c6770501108030302d2a00805400120401aa80c0b84f828120401818166780002812040302c30427050240803550181a2080039c14090200c0c0b7
  | 8, 1, 6 => 0x2812040181816fd76382808b101818160086602812044200c0c0b82b028a6090201816188001581409020181a1870002812040302c9418700044a6090200c0c0b700028a60901818161a700029a0530480c0c0b7000281204019c40c0b7000001409018181a1a64b8299c090200c160182982408030302c1a2082e958140401818160082b294120401818164280002812044d00c0c0b7
  | 8, 1, 7 => 0x28a609020181a187698280803550181600856a6c12045880c0c0b82b0290c090200c0c0b80000014090200c0c6760523c12044c00c0c0b80034c14040182c02007051ec12045880c0c0b80523ca6090200c0c0d82b028127e0400c0c0b82b02812040181816bb80034c14090200c0c1370026c1404018181a0074d82812040302c1a18856828120455018161884f97414090200c0c0b8
  | 8, 1, 8 => 0x77828127e0400c0c0b80501162030302d660080514c127e0400c0c0b800028127e0400c0c0d70000008030580400206000281204018181abb70522812045501816188000001204018182620600028120401818168c70501130b1018181600800025220801818162070523c120401818160d87c26c14090200c0c0d82e95814090400c0c0b80523ca6090200c0c258001581204018186e427
  | 8, 1, 9 => 0x2408030302c412c70533812044200c0c0d82982408030302c40e380002812040182c029970000010030302c002060002408983680c0c0b72e82812045880c0c0b80002408030302c404270001006aa0302c002074fa6c14090200c0c6780523c120401818162580502408030302dbe2080026c14090400c0c0d705338120401818169284f82812040181816d6856a6c14090200c0c0d8
  | 8, 1, 10 => 0x27c14090200c0c6770520812044c2100c0b84d82408030302c1a208568240803550181620869828a6090200c0c0d82b14c1204018181620800028a6090200c0c1f70029414090400c0c0d7001581204018181a2070502408840181816d280002408030302c942070002408030302c6e427050c812040181816428003e014090200c0c0d72982408b11600c0c0b80002408b11600c0c0d7
  | 8, 1, 11 => 0x43828120801818160d8004b814090200c0c0b72e958140902018161880d82408b10181816b3805208120442018160d8002b4120401cb40c0b705400120401818168d80514c12080181816d680002964090400c0c0d70502408b10181816d68003bc14090400c0c0b72b02914090200c0c0b80020812040182c022070026c140901818161a74d8281204018181a9280002410035501816207
  | 8, 1, 12 => 0x502408030302d332f82b028a6090200c0c138003dc14090200c0c0b77121c14090400c0c0b80002808030302c8c00705024083601818164280026c1409020181a1870002812080181816f372b0291e090200c0c0b80002812080181816bf70002408030302d662070002914090200c0c0d756a6c12040181816bb80002904090200c0c25700024089801818162070014c1204018181a207
  | 8, 1, 13 => 0x2b536090400c0c0b74f828a6090400c0c0b80002812049800c0c0b700174140401818160070029412040181816427002941409020181a1874f82812045880c0c0b8000291e090200c0c0d756be136090200c0c0b805228120401818162082b0281204018181a42863828120401818164282b02808b101818160080523c1204018181699800000080605860002067ba5c14090200c0c0b8
  | 8, 1, 14 => 0x51ed14090200c0c0b8000290c090200c0c0b77102812910400c0c0b80514c120401818262084b82812040181816bb87c17414090200c0c0b800028080305834020070514c12040302c30d6804811306d5880c0c0b8000296409020181a18705025220801818160d847a08120401818162086395814090200c0c0d80002808b1018181a007051ed04090200c0c0b8000291e090200c0c257
  | 8, 1, 15 => 0x63828120401818160d80000014090200c0c1f60002408033c818162076382812040181816b382e82904090200c0c0b80040814090200c0c0b70502408030302c262086382812044c00c0c0b800024fc4d0400c0c0b70017414090400c0c0b70002810030302c1a0072b0290409022100c0b8000001204018186e4260002408030302c40e370502408030302c1a4282e95812040181816208
  | 8, 2, 0 => 0x2812080181816d670002964090400c0c0b70002812045a01816b370481130b1018181620877a1c14090400c0c0b86982964090200c0c0d80520812040182c1a01843828a6090400c0c0b82e82914090200c0c0b80021c14090400c0c0d77e028a6090200c0c0b8000290409022100c0d700158a6090200c0c3770514c120401818169680029414090400c0c0b7051ed1e090200c0c0b8
  | 8, 2, 1 => 0x15814090200c0c13705338120801aa80c0b84382812080181816f380540012044c00c0c0b82b02812910400c0c0b82982408030302dac2084e15814090200c0c0b84f82812040181816bb80481162030302c1a2080000036090200c0c0b60502408980181816b38002b5360902018161870481162030302d662080540104090200c16018002941204018181a2074f828a6090201816188
  | 8, 2, 2 => 0x523c12040181816d680027c14090400c0c0b70502408b10181816bb8000001404018340200600294140902018161874e028a6090200c0c0b80002812910400c0c0d72b02812041b00c0c0b800158140801818160074fbe014090200c0c0b800028a6090200c0c177000281204018181a057001741409020181618700028080605834300070015814040182c020070d82812040181816b38
  | 8, 2, 3 => 0x4f94c120401818162086626c14090200c0c0b800028120401818262070002812040302c30d67000001408018181a0066382812040181816f080514c120401818164280001006060580040c67000281204018181a4270002812042b80c0c0b7052f0a6090400c0c0b800000082c018181600673828a6090200c0c138001a414090200c0c0b70002408b4018181a207000281204018182e0b7
  | 8, 2, 4 => 0x10060605834002072b02812040181816b38000280803058dc020070002812080181816a7756828120401aa80c0d82b02812044c00c0c0b82b028a6090200c0c0d863828a6090200c0c0b805338120455018161880031c14090200c0c0d74f82914090200c0c0b800174ac090200c0c3776982808030302c1a008000280803058040020747844a6090200c0c0b80514c12047080c0c138
  | 8, 2, 5 => 0x514c12040181816b3800294120401818162070027c140902018161876982812040181816d680006c12045880c0c0b72982408b101818162084f828a6090200c0c1380002812044c00c0c0d70002408b1018181a207003f014090200c0c0b70015814040302c300074f8291e090200c0c0b800028120401818169670000014030302c340060502408b15a01816b380017412040181816207
  | 8, 2, 6 => 0x14090200c0c1760514c12045880c0c1380002812880400c0c0d700028fc08018181600700028a6090200c0c0574d82812040181816d284e17414090200c0c0b80002408030302dac2070514c1204018181a2080002410030302c1a20700000140403034300064f8281204018181613805228a6090400c0c0b80002812045480c0c0b70002a3a090200c0c1370522812045880c0c0b8
  | 8, 2, 7 => 0x52828120401818164280039c14090200c0c1370002408b401818162077e27c14090200c0c0b8000281204018182ed670027014090200c0c0b767024080355018162080002812040181816057
  | 9, 0, 0 => 0x28120801aa80c0b74d828120401818160d856828120401aa80c0b80002812040181816c670002942090400c0c0b72b028a6090200c0c0b80015814090200c0c0d70031c14090200c0c0b7002b414090200c1601700028120401818164a74d82812040181816cb80502408030302c1a4680000014080181816006000281204018181642705338120401818162080002808035501816007
  | 9, 0, 1 => 0x514c12040181816378000281204018186e0d70514c120401818162089202904090200c0c0b8000281204018181a2070000014040302c30006922b414090200c0c0b805228120401aa80c0b80002812040181816b370002972090200c0c0b70002812044c00c0c0b70002408b1018181620700028a6090200c0c0d705208120401aa80c0b8002b414090400c0c0b70002904090200c16017
  | 9, 0, 2 => 0x28120401818169970502408985880c0c0b869828120401aa80c0b80000008030302c002060026c14090200c0c0d76382812045880c0c0b80514e3a090200c0c0b80034c140401818160072e95814090200c0c0b8000281204018181a4674d95814090200c0c0b80502408840181816958002b4140902018161870523d04090200c0c0b84b8299c090200c0c0b80002812045501816187
  | 9, 0, 3 => 0x2b536090200c0c0b74f828a6090200c0c0b82ea6c14090200c0c0b80002812045a00c0c0d75682812044200c0c0b80533812045880c0c0b8002b41204018181637700208120401818162070514c12040181816d680002964090200c0c0d70000012080181816206002b4120401818162070502408b101818160d800024080355018162070502408b10181816b380029414090200c0c0d7
  | 9, 0, 4 => 0x5024088401818163c805338120401aa80c0b84fa6c14090200c0c0b80540104090200c0c0b805208120401818160d80002812040181816d670002964090200c0c0b700028120801818160d70029414090200c0c0b70514c12045880c0c0b805024089801aa80c0b80002812045880c0c0d70017414090200c0c0b70002808030302c1a0072b02812045880c0c0b80000012040302c30206
  | 9, 0, 5 => 0x28a6090400c0c0b70000014090400c0c0d60002408030302c40c6700028120401aa80c0d70000012041600c0c0b60002808030302c002072b02904090200c0c0b80015814090400c0c0b72b028120401aa80c0b8000001404018181a0060002812040302c1a1874d82812045880c0c0b80002812040181816be70027c14090200c0c0b700158140401818160070002812045a00c0c0b7
  | 9, 0, 6 => 0x2408b11600c0c0b756a6c14090200c0c0b800028127e0400c0c0b70002812040181816bb70514c1204018181613800028a6090201816187000001409020181a1860002812040181816df70523ca6090200c0c0b8001581409020181618700000140901818161a60002408030302c1a20705228a6090200c0c0b869828120401818160d80002904090200c0c0d70002808030302c6e007
  | 9, 0, 7 => 0x2b028120401818160d800028120401818161376395814090200c0c0b80002808b1018181600700028a6090200c0c137000291e090200c0c0b72b028120401818164280002914090200c0c0b70014c12040181816207000001204018181a20600158120401818163774d8281204018181692869828a6090200c0c0b80034c14090200c0c0d70015812040181816207003e014090200c0c0b7
  | 9, 0, 8 => 0x14040182c020060000014090200c0c1360502408030302c1a2080514c120401818160d80021c14090400c0c0b7000290409022100c0b700000ac090200c0c376
  | 10, 0, 0 => 0x48100606058819a60a04810060605b800140902018161860520812040181816e000502410030302d8000a0200c0c0b00302812045880c0c0b74d82812040181816e0a048100606058ddc14090200c0c0b103828a6090200c0c0b7000281204018181ac560502408030302dc14ce04810060605b828120401818160d7
  | 11, 0, 0 => 0x14090200c0c0b6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 76
  | 9 => 76
  | 10 => 67
  | 11 => 58
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xe738705f79fbcdba52e5c9948673c1e73870594880049f83f812f827c124c638700e717bc9218c70f894c8864f5ad1a366b798c3e002fddb0007fff7
  | 0, 1 => 0xbdef5f994cef7cffffff36fce7f1a4e738f079488844fc638700e717bcd718c70f86b777bb0fffffff00400200ffd0224fff80008fe3ff12ff37fdb6
  | 0, 2 => 0x18c78fa6b77ffb618c78fa0860432418c78fa6b767380fffffff10c8026d18c60e86b767380a52e5c994877bf1fffe7ed00400200e7387059488844b
  | 0, 3 => 0xe739f1794898c7ffffffff00400224e738705ffbffdfffeffffa00400200fffffff10c8024d01c00ed00c80249ff3ff17fcafc16d39c78ff18e8436d
  | 0, 4 => 0x18c78fa0040020018c78fa6b777bb418c60e86b777b90ffff7fc00400200c638700e717bc92ff3ff17ffbffdfffffffff004002450000000ffbffdff
  | 0, 5 => 0x18c08236b7738d5deffffe0048020cfffffff00400204deff7f800400200c638700ff37fdb60000000ff37fdb6ff3ff17fcafc56f18c70f86b77ffb6
  | 0, 6 => 0x18c70f800400200c638700f79fbcdfc638700e717fdf7e739f179488004900c00e803503e92ffd0224fff8844fc738705e79fbcdbe738f0794880049
  | 0, 7 => 0x18c70f8004ef78effd0224fff98c3afffffff0048020c00060c863177b90e739f179488846f0000000ef37fdb20000000ffb7fdf30000000ffbffddb
  | 0, 8 => 0x18c78fa6b7673a4e738f0700000000ffffffe00400200c638700e717bcb6e73870594898c5b00000009488844ffffffff94c80249fffffff00c80249
  | 0, 9 => 0xef37fd9218c60e86b77ff92feffffa00400200c6387c8e717be92deff7f88446738018c70f86b70020018078126b37fdb60000000ffb7fdf7
  | 0, 10 => 0xc639f12e717bcb6fffffff6b777bb018c70f80048860effd0a27fff8004dfffe7edfffe73c9c638700e717bc92c638700ef37bcb218c78fb6b777bf5
  | 0, 11 => 0x18c70f86b777bb0ff3ff13fca7c567ffffffffff77bf1c638700e79fbcdbfffffff00480208fffffff0040020000000006b37fdb6ffd1a36fff8002c
  | 0, 12 => 0x18c70f86b767380ffd0224fff80008fff8f27fff80008ffff7fd00400200e738f079488844f18c70f86b777bb018c70f86b77fff700c00ec03583a98
  | 0, 13 => 0xe738f0794898c7fe738f079488844bffff7f90040020018c60e86b77ffb6ffd022494c8000800000006317bc92fffffff00418e36a52e5c99487fff7
  | 0, 14 => 0xffbffdfbfffffff0040020018c70f86b777bb0e738f079488844ffffe7ed00418e36ffd0224fff98c3ea52fddb948673e518c70f86b777bb4
  | 0, 15 => 0xfffe7edffff7bf9feffffaff77ffb6e738f0794880008ffd72fcfffe7388ffff7fdfffffffb00008060008000ca52e5c9ffb77bf10000000ffbffdff
  | 1, 0 => 0xfffffffff77ffb6fffe7ed6b76738000000c800000200e73e7c9f797ffd3c638700ef3fbcbefff8724ffffbc9a0000000ffbffdba18c183608600020
  | 1, 1 => 0xfffe7edffffffdb0000000000000000000803000000450000802000084060000000948ef5cfffff7fdffff7bf9fffffffef77ff92ff3ff17ffbffdff
  | 1, 2 => 0xfffffffffff7bb800018120000002418c18360868002ca52fddb948673c1a52edcf948e73cd00000006b398c3eff3ffdbffb7fff700000c900000241
  | 1, 3 => 0xffffffffffe73c9e73efcf948673c1ffff7f9fff77bb0fffffffffff7bf9fffffff94c673c1deff7f8ef70020000078db00004365ffff7f9fff7fff3
  | 1, 4 => 0x18c70f86b777bb0defe7e800400200fffffff94c8864ffeffffaff77ffb6fffe7edef77ff92bdef5f9fff673c1fffff36fffffdbee73efcf948e73c9
  | 1, 5 => 0x10000500880049000000000008447ffffffffff8020818c103008600020e738f0794008406bdef5f9fff77bf1defe7e8ef767380fff8725fff8844b
  | 1, 6 => 0xffb8844fffffffb00400200fffefeffffe73c9e738f07f79fbcdf21008071088004dfff8f27fff8844fdeff7f8ef77ffb200000000008000c
  | 1, 7 => 0xc00240048000818c00206b773890ffffffeffffffbefffffffffffffff00000000007fdf7000000000018c36ffd72fcfff8020818c70306b7779b0
  | 1, 8 => 0xfffffffef77ffb200000006b3779b0e738f069488840e18c70f8ffff7bf9a52e5c9948ef7cf0000000ffb779f10000000ffbf79f900070d80007fff7
  | 1, 9 => 0x880049ffd72fcffff7bb8000181200000000ffffffffff7fff318c70f80046738021018171088006dffd0224ffff79b80000000000779b0
  | 1, 10 => 0xffffffbfff7fff7000181200018c36e738f079480844300000000007fdb2fffffffe757be920028d0300008447ffd0224fffffdbaffffffff867c324
  | 1, 11 => 0x4210a060008840effd72fcffff7bb8fffffff0040436500000000828002c18c70f86b777b90ffd72fcff777bb0fff87246b773890fffffff94c8860a
  | 1, 12 => 0xfffffff6b767380a52e5c9948e73cdffd0224ffff79f9e738f07f797bcd30000000ffbe71c9ffffffffff7fff7defe7e8ef77ff92fffffffffffffff
  | 1, 13 => 0xfffffffff77ffb6000000000000000000000000080008fffe7edffff7b98000000094898c7ffe3ff12ff37fdb6e73e7c963177b90000000100000041
  | 1, 14 => 0xfffffffffffffbaffff7fcfffe7388000181200010830a52e5cd948e73c9000000000880049ffd62ecffff7b9818c70f86b777bb000000001088004d
  | 1, 15 => 0xa52e5c99486f7c7ff3ff16fcafc52ee7387049488840afffffffffffffdbe738f0794800041000000000000024fffffff6b710a30ffffffff7d7ffd3
  | 2, 0 => 0xbdef5f9fff77bf1fffe7ed6b777b90000080200000004fffe7edfffef7cffffffff6b777bb0fffffff0868022cffffffffff8024dffff7fcffffffba
  | 2, 1 => 0x101000018c32c63f7d8e717ffb218c70f86bff7bf918c78fa6b777bb0feffffaff77ffb6ffd0224fff80049fffffffef767380e73e7cd948ef7cb
  | 2, 2 => 0xdeff7f8ef767380000000000008406fffe7edff767380000101000010830ffd72fcfff84328fffefeffffe73cda52edcb948673c5e73e7c9f79fffdf
  | 2, 3 => 0xffffffffff7fff7ffffffffffffffffffe7ed00400200fe3ff12ffbffdfffffffffffffffffe73e7c9f7900200ffd0224fff90838ffffffffffffffb
  | 2, 4 => 0xffd72fc00400200fff872494c6308018c78fe6b7f7bbcfffffffffffbe9ae73efcf948ef7cfe73870194808443e738f079488844ffefe7e8ff767380
  | 2, 5 => 0x70d800004320fffffff6b773a90bdef5f994c673c10000000ffbf79b800000000008840ebdee5e9fff77bd1ffff7fdfffe73c9fff8f2700400000
  | 2, 6 => 0xdeff7f8e757ff92
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xd6bbf40e707bc00ad664c0bd8673c0000000000000000f83f800f807c000d6bbf40e707bc00ffe74f84205280f5299b3f42798c3f003bf7f0005afff
  | 0, 1 => 0xffe74f8ff877bcffffffc0ff87fc000018b070000840fd6bbf40e707bc0fffe74f8ffff7bf0fffffff4205ac00ffc4080fffa5000febff40ff07fc00
  | 0, 2 => 0xfffffffffffffff29440bf18f843fffffffffffffffc0fffffff4205ac3fffe64c0fffe73c0ad664c0bd8673f0fffffc04205ac000018b0000008400
  | 0, 3 => 0x19b3f00018c3ffffffff4205ac3f0000000bdfa53fffffffc04205ac00fffffff4205ac0f01400bf00f803fff83f800f807c00029440bf18f843ff
  | 0, 4 => 0xfffffff4205ac00ffe74ffffff7bffffe74c0ffff7bc0ffffff84205ac00d6bbf7fe707bc3ffebff40ff07fc00fffffff4205ac0f0000000bdfa53ff
  | 0, 5 => 0xffe74c7ffff780ffffffff4205ac0ffffffff4205ac0fffffff84205ac00d6bbf40fffffff00000000bdfa53f0f83fb00f807c400ffe74f8ffff7bff
  | 0, 6 => 0xffe74f842052800d6bbf40e707bc0fd6bbf40e707bfff0019b3f00018c0007c07ff07f83fffffc4080fffa500fd6bbf47e707bc0f0018b0700008400
  | 0, 7 => 0xffe74f8ff877bcfffc4080fffa5030fffffff4205ac0fffe74c0ff877bc00018b3f0000843f0000000bdfa53f00000000bdfa53f00000000bdfa53c0
  | 0, 8 => 0xffe64fffffe73ff0018b0700008400ffffff84205ac00d6bbf40e707bc3f0019b0000018c0000000000000000ffffffff4205ac00fffffff4205ac0f
  | 0, 9 => 0xbdfa53c0fffffc0ffffffc0ffffff84205ac00d6bbf78e707bff0ffffff8ff87ffc0ffe74f8ffff7800febff40ff07fc000000000bdfa53f0
  | 0, 10 => 0xd6bbf7fe707bc3fffffffffffffff0ffe74f84205280fffc4087fffa500fffe64c0fffe73c0d6bbf40e7ffbff0d6bbf40e77fbc30ffe74ffffff7bff
  | 0, 11 => 0xffe74ffffff7bfff83fb00f807c400ffffffffffffff0d6bbf40e707bc0ffffffff4205ac0ffffffc04205ac000000000bdfa53ffffc40bffffa503f
  | 0, 12 => 0xffe74f8ffff7bc0ffc4080fffa53f0ffdcb87fffad400ffffff84205ac000018b0000008400ffe74c0ffff7bc0ffe74f8ffff7bff07c04ff07f83bff
  | 0, 13 => 0x18b070000843f0018b0700008400ffffff84205ac00ffe64c0fffe73ffffc4080ff825000d6bbf40e707bc00fffffff4205ac3fad664c0bd8673ff
  | 0, 14 => 0xbdfa53f0fffffff4205ac3fffe74f8ffff7bc00018b3f0000843fffe64c04204203fffc4080fffa503fad664ffbd8673ffffe74f8ffff7bff
  | 0, 15 => 0xffe64c0fffe73f0ffffff8fffffff00018b0700008400ffe74f8ffff7bc0ffffff8fffffff000000070000000fad664c0bdfe73f00000000bdfa53c0
  | 1, 0 => 0xfffffffff07fc00ffe64c0fffe73c00000038000003f0fffffc0ff87ffc0d6bbf40e77fbc3ffffffc0fffffc000000000bdfa53f0000003f00780030
  | 1, 1 => 0xfffffc0ffffffc0000003f0000003f00000070000000f0018b070000840f0000000bd8253cfffe74f8ffff7bf0fffffffffffffc0febff47ff07fc0f
  | 1, 2 => 0xffffffffffffff0000003f0000003f000003f0078003fad7ffffbd87ffc0ad664c7bd8673cf00000000078003ffffffc0ff87ffc0000003f000003ff
  | 1, 3 => 0xfffffffffffffc0ad7efc7bd86f7c0ffffff8fffffff0ffffffffffffff0fffffffff87ffc0ffffff8fffffc00000003f000003ffffffff8fffffff0
  | 1, 4 => 0xffe74f8ff077800fffffc04205ac00fffffff4205ac0ffffffc0ffffffc0fffffc0ffffffc0ffe74f8ffff7bc0fffffc0fffffc00ad7efc7bd86f7c0
  | 1, 5 => 0x70000000f00000000000000fffffffffffffc000000038007800300018b0700008400ffe74f8ffff7bf0ffe64c0fffe73c0ffdcb80fffad400
  | 1, 6 => 0xbdfa500fffffff84205ac00fffefc7fffef7c0d6bbf47e707bc0f00000070000000fffdcb87fffad40fffffff8fffffff000000000000000f
  | 1, 7 => 0x3f0078003fffe74c0ffff7800ffffff8fffffff0fffffc0ffffffc00000000000003ff00000000000003fffe74f8ffff7800ffe74c0ffff7800
  | 1, 8 => 0xffffffffffffff00000000bdfa53f00018b0000008400ffe74f8ffff7bf0ad664c0bd8673cf0000000bdfa53f00000000bdfa53f0002347800052bff
  | 1, 9 => 0xfffe74f8ffff7bf00019b3f00018c00ffffffffffffff0ffe74f8ff877bc0000003f0000003fffc4080fffa53f00000000000003f0
  | 1, 10 => 0xffffff8fffffff00019b3f00018c3f0018b07000084000000000000003f0fffffffe707bc000018b070000840fffc4080fffa53f0ffffcc0fa07e000
  | 1, 11 => 0x18b070000840fffe74c0ffff7bc0fffffff4205afff00000000078003fffe74f8ffff7bc0ffe74f8ff077800fffffc0fffffc00fffffff4205ac00
  | 1, 12 => 0xfffffffffffffc0ad664c0bd8673cfffc4080fffa53f0d6bbf47e707bc000000000bdfa53c0fffffffff87ffc0fffffc0ffffffc0fffffffff07fc0f
  | 1, 13 => 0xffffffffffffff0000000000f803f000000000078003ffffffc0ffffffc000000000000003ffebff7fff07fc3ffffffc0ff87ffc000000070000000f
  | 1, 14 => 0xffffffffffffff0ffffff8ffffffc00019b3f00018c30ad664c7bd8673cf000000000f803ffffe74c0ffff7bc0ffe74f8ff877bc000000000000000f
  | 1, 15 => 0xad664c0bd8673cff83fb00f807c4000018b0000008400fffffffffffffc00018b070000840000000000000003ffffffff427dac30fffffffff87ffc0
  | 2, 0 => 0xffe74f8ff877bc0fffffc0ffffffc000000070000000fffe64c0fffe73cfffffffffffffc00fffffff427dac3fffffffffffffc0fffffff8fffffff0
  | 2, 1 => 0x19b3800018c30d6bbf78e707bff0ffe74f8ffff7bffffffffffffffff0ffffff8fffffc00ffc4080fffa53fffffffffffffffc0ad7efc0bd86f7c0
  | 2, 2 => 0xffffff8ffffffc000000000000000fffe64c0ff067000000103800010830ffc40b8fffa53f0ffe64c7fffe73cfad664c7bd8673cffffffc0ff87ffcf
  | 2, 3 => 0xffffffffffffff0fffffffffffffc0ffe64c042042000febff40ff07fc0fffffff8fffffff0fffffc0ff87fc00ffc4080fffa5030ffffffffffffff0
  | 2, 4 => 0xffe74f842052800fffffc0ff87fc00ffe74ffffff7bffffffffffffffc00ad7efc7bd86f7cf0018b00000084000018b0700f887ffffe64c0fffe73c0
  | 2, 5 => 0x38000003f0ffffffffffffc00ffe74f8ff877bc00000000bdfa53f000000000000000fffe74c0ffff7bc0ffe74f8ffff7bc0ffdcb8742008400
  | 2, 6 => 0xffffff8ff87ffc0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 60 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 60 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 305 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 305 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 305 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 305 then wireAt i else 0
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
  | 6 => 847
  | 7 => 5099
  | 8 => 4511
  | 9 => 477
  | 10 => 19
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xed42138ed15110e0ac3c061f9ebb61ff99bd0b2a8e5c41ff8a156f1b747518d56cedd3d85ca1ee784da254604b121096344657883360f84b
  | 6, 0 => 0xcc4148c0c5163690c14cd5c0c1373f70bda7f140bc1dcaf0b7148240b1094670af84b030a998af609e350ab09dc0f56097f425508ac99d0087f63d7085be6280804ae4c07d0928207aae05307878fba073cce0b071d9a73071bcfcd06f786ca06f6479306eada4606c44dac06b5d51f0682b67c0669bc98065e58db06250a7c06113b38060c937605e055ae05b5e07c059921a3057149ba053d63b104b84e520484b3eb0467430003deda5e03ab5e3c038abe930387530a0373f3f203467809033753be02bb8b8a02981315027d1ee00270f1660259499d01f4be8a01dea817015a2ec60111aaad0110297b00af7543008cdfaf0084050300598859001dd3bb
  | 6, 1 => 0x1de8a87b1da7b3091d7bda6e1d4a39ee1c35cc361c2e7d4c1bfa4fd01bacf3221b6f2d3d1b210a491b1d741b1ae868291ae0fc95198bdd6c196314a918b432f218706f3817d35d43178028051753e6db1743042617402721173c90f3172d66821725f12317101aa01703e72216ce1bc616a8f5c116a17da91695ccd716726ab916440fea1643ab5315cd944a15c0cb0a156cc3b715552129155000781518db691509bcf814a0bc12148139fe14701cff1358e9d6125f8d2d11a922fc115cb7dc113023ad110e9c3610fff17f10d13dc9108dda4e107851300ff148690f2df0c30f1de5f00ef18f020ed2b8540eccb7400ec8862d0e9ba9660e3fd3450df35a85
  | 6, 2 => 0x28cf5f9528a010ee289b8531288252a72873e814286fdc462856c14627f7aee9278b175d2785846c2759678827549a5c27521e492736b311270db32926de304b26db27de26525a732643064225e6d8ac259fd4f5259247e925161d5d24f7fe9d24f6bc8624e3a86124bec12d24a242cb249242a4243d2c342416cbc12394d0f7238ae2e823825853234f6a0722c53deb229c74ae228b39ce228932ab2269a4bb225e144a224df0d42246fe8521ede83621d146cd21bb15ac21b5a7732187b1df2158381e214a57cd212cbeff210460b420e3f54120dabf9320871e202050cdef1f478d781f3e44461f142f801efd986b1ef83c861eb3d9f01e0f71261de8e629
  | 6, 3 => 0x394b9ea739408e1b392c04db3921ecbc38fb701838dfaa64386f873f3803fee237e7afd437d61d2a379e2fb23778404b36d75c5e36c547cb36a459cc365cfd40361e50bc360f6d9735d1358c357ac7dd34ec9ba134d0a49c3469f01a3461272333fe62b733278d1732d2229432ce8c66329b7b65325beb01324096ea323ceade3209c3cc31ba841a31ab4d55313f7389313cf5b73031a1702f9b0c672f8bc7e32f7c26202f508ed62f04ff262ef11a172e9fd7ce2e5295f42dee3d3d2d8616582d7eac952d3fc1122cfd4cb22cf31ae52cafff0b2c2242792c21354a2c1d67d22b3550182b2988c62b0a02212aee8e1a2a4423842a255174298203d2295a8dfa
  | 6, 4 => 0x502e5936502452af5009b5f24ff030014f26c0854e97b0734d9c64d84d66ab904d475d794cd97c034c81bce74c43ef394c42b1424be085ab4b56d4254b3ac3694a6b479249e660364995e320492cde3f48dd3dd448a8857647d14201472ebd5f46ab787e4624953b45f973f845a3b526450be8c844e240cf44a43330443e244943cd39bc43a5743a429fa66542923769428cb9db41a0ca94418f3c6741567e4d4126d5164091fd0840480d8640348f23401a70853fa8c7343f7e6b503f1cde5b3ee064243e9e695b3e118f783d058cdf3ce7485c3ce6b74d3cd90b613c9b086a3c6fd9783bbe00823b91a6103b3bfb333a7b94ba3a76d46a39b8bbb3396c2df7
  | 6, 5 => 0x64221f9a63f50784632c349262ce657462bb514f6239f16c61a03205611b7223608c90de604f941d60308157602693d75f6a4cfb5f16df6a5eb0e2be5e6cbad15da432315d54cd715d4c4b3f5d17be755c77e5135c68c5385bb052a75b47f1395b4508e45b3ad3245b2459f85ae4ea7a5a8d4f135a4988885a434fb45a3dd9055a21e4ac59e8d94359b9fe4159a0e55e581b721a5807857257e5a76e57c70ba956c63c0256917c6f560e481855ed827955515d3e5500cdd254ade5d654573141540db02353c0a33553b2561053070e1352d3aec652c967eb529b21195247c5ed51e8773e5190ab015132729350fcb6f250edc22b50c33df150c232b050a0b181
  | 6, 6 => 0x74c21ba874b814a3747852067467d162744267c17430e3ee73a0f175738ea2f572eb038071fc62cc71e8337371bde61c719bc853716dee8d71518ca57150a2ab712e38c570e89279704a39567000508b6fca123e6f9dc1986f00bfa56e92a7eb6e12476a6e033cf16e032d7b6dbd90376d7fbfd56d5646de6d3509486caa9d5f6c496b806bf9a3966bd10fc16b636e5b6b2abd4f6b01fdd36aad2df569f8de3869f4218969ae4dfa6990ed9a69904ec9695fc5c369529cae69340041691e0cfd68e4c695689eda766899808f687c14636878eb376851c9cc6829cacc67a1484c674614906662398a65ca99bd65bc40d0654999e46529c73764d36e3764937611
  | 6, 7 => 0x845bb5aa835e6ac88345d60082771924823172d881e9a71f817986fa8103b4f981005343809fd2d8807f35e3806e392a801571427f5e56627f3090b37f17df187ee545677e5dc07f7e4c5c1f7dadf2d57d795d347cfab22f7c9df7527c1864337c018e7f7b9aff657b870ab17b813fb17acc2fde7aa551ea7a835c727a6cbdd17a51bb2d7a45044c79f296f679d6627e79d4874a79a74c1278f74df578f42f4278e7b87478de82c678a9b9e8787cdb3b78707c6f783da9297805c2e677b76aac77b1c0507773e038773a743a7727c21876d4726b76ce5c57766dd20f764d3db57647896675c7f88275a9982075564f31751c6b5774fd638a74e30ca874ca6658
  | 6, 8 => 0x9a3fdf6a9a2baf38995ee38f992828be98a187e5987fccd69877bc46986a0d9097dd40299704f24f96d926cc96d2f0dd95f8eb4095a6bbf094c83672940fa34192778adb923839879215e7d79213502b91a1a06f919788e6917e265790b00a14909af6ac909400bc9059a973903adaf5902d5b0c8f3408108f0ac9998ea9179c8e6a85208e1eea5a8da91bd68d7aef608d7910cd8d2f39068d034c338ce64e2b8cbe09ad8c7b7ea38bd4a17a8bbf80358b33975c8ab429908ab3876d8ab07dc08a4ea13a88e08ee1887cedf187b6b26e87a9e92e874ed9e386fc029e86648f3d86233b0885d0cac685c1f34285b8bd94855998d2853bad0985360a698502e357
  | 6, 9 => 0xb2a00218b24ffaf4b21a9b9db20793b4b13e9bddb08fdee7b0120a46affaad9cafcf4f0baf6d352faf61117daf54d40faf237724aeffd446aea36b42ae9dfffcae5741e5adf599a2ad57d43baca7fe26aa6ea393aa28a326a8f4ccc5a8d704c2a7f88de3a7dc47e0a6f79adaa5305396a4ea4184a2e4afa7a2a9ee56a29b2742a185d9f4a04c712ba03935809fc2b4ca9f67cab99f51c5a99f4edf019f443f6c9ee81fa59ed629319e7cc4329e71d93f9e6b4bf89e2dbe589dee93559de2b2f49ddb7f309d5c9ea39d36a9769d1acda79cf1012b9ce722b49cdded069cda18e19cb3fba29c7c457b9c7a2f229bfa69f49b7c9cf89b27740c9b0620299ab87db9
  | 6, 10 => 0xc90129cac8dc406ec8d561fdc88d9425c88bd27ec827eabec7f40a9ec7cd5339c73012e9c72299b6c71ce107c713ab59c690f82ec581921cc5088e15c4c072e9c466d06ac463d1fdc400e1d4c3e81768c3c4044fc3a85e1ec34ef17bc32a3c6ec3254ea0c319b0e8c2ed6255c13e6ef3c0de46a4bfd7685fbfb8220fbfa21b8bbf961c38bf31f1eabec2e5f6be8fbee4bd70ea1dbd15572dbc896e54bc5465b6bb7f0144bb6d75c7bb484dadba42a639ba170c41ba0e68efba0c1170b9d7c900b8b5605bb85b0560b84695e9b78cd34ab78c959cb752efc3b702ddf4b6b13cf6b676f51bb6548429b627426db4790c5bb43f6d90b379e5d0b32f7037b31b4951
  | 6, 11 => 0xdf7e6b84df35140fdf14db26dee89f46de421079de34f2adde3289a4ddd73340dda74563dd63e716dd5be6a5dd0a0616dcdfb3c9dcc9e4eedc4cc544dc17e8b5dbfd4427db8bffdcdb35556adacac933d9285826d82df004d7f5eb5cd7e3c0f6d72c7be0d6f77a23d62597cbd593ffbbd51552b6d4b78398d4a46f73d43a869fd4007c08d37e64ded32adbb6d2f6bc70d2b65212d1fdfc11d0db1ca2d091c35dd06678a6d0654d0ad0267ec2cfe21159cf3deb95cf3dade7ced5dd25cec1f621ce5eef62ce09d786cdda8955cdc54f69cdaff27ecd3b4f3fccb989e5cc7c5659cc705706cbe46e2dcbde575bcb845308cb16da8bc9e68500c9bb14c0c9210382
  | 6, 12 => 0xf6b78c31f608e8d6f5f02763f59ee51af512fc41f4a06738f41b1bd7f3758962f2f92c3af2423be8f1ec0611f13be6f2f119aed7f0fe1c46f0f3621cf0df9ddef08baa19f0344015f003d0a8efa703a7ef9f9a5beee9661eee4d2d1aee12c54dedff4ae2ecb62ab5ecac36b2ebdbb51aebb11d6beb9e1ad9ea7fa714e9af145ce9674cf9e926b5c8e915ec95e8c4aa4ce8c273f5e8a92fe6e8771ff2e7dca6d2e70b44b4e672762ce6527f1ce650ef86e649b271e5a27fcee58ba1a0e577c119e577567de57667b4e5610ac9e4d29e37e46a3054e44106b2e3bec3aee3a185cbe3958678e384e677e26e3a89e20eaf4ee1e251b0e1856970e13f63bae0a750b3
  | 6, 13 => 0xff63e04eff4ea662fd539819fd286ec8fd0e7ae3fcf71076fce5bb5afad286a1facfb439f9fe550af99d3ff0f99369fbf8d39dbaf8a904f6f7af71ee
  | 7, 0 => 0x1cbb12301b40d2701b19fba01b13dc601a71d9c019d6fa9019b7c8d0195880f018e690b018166cf01787e570165b9650162903e016271690150ca89014ad261014227d9013f0e40013dab5a013d05f7012daaa40129179e01229e660121f500011728d5010b4a890106cd5f00fb89f700f9057d00f26ece00ed938300e73e0300db80f000d99a5f00d58ee800d558ba00c26cef00c1debd00be9eb000b9368500b5231700a8eff100a1c50400a13668008b3ad600850ae4008081010076c2da00754ad0006f7b34006e0733005af5780056975c0055b3a7005582560052efde00351a00002ec39e001a413800161144000f2721000f234d0006c5ea00024b44
  | 7, 1 => 0x383d2510361e5ad0358cc4d035754870354b8ad03539b9d034c3e37034af5a0034a048603438c4a03343bea03331f2a032c25c5032adb2e0320f7a20318b88d030ff8ce030844fd02ee61bd02e890bf02db665402d3f97702d331bf02cffd0d02ce9da702c6630a02c19f3202a431cc029d944c029d7865029cb22f02979383028e939e028d278e02895dd00285c329027b2fdc0277b3d002777bb8026acc6e026859770264ab6e025fc719025cc989025b253b0253e468024a43e70245bf830242e6cf02402bf102271d6a02210919021f2246021a792802069c9b01fd262901f7725301f4920f01f0cfdb01dd076b01dc253b01d6c73501cea91901ccb821
  | 7, 2 => 0x5740bd3056ee171056dc03405627d3005565dd8053e06b3053be41f0532ae71052cc77f052c79380524d98e0517dc9b050c40fa0501262c04ffbaec04f952f204f3f77104ee375c04e8d1a104e8b81304e7cf2504d106e604c8050004c1d58a04b54e9604ab0afb049b7d6504856314047427f604699f1e046677ed0462837b04606a38045c0d71045aedb6044a6e14044a2ba104481f8a044188ba043d33b904341c91042ef0fd0426d793041176540408974203ff2b8803f5a31803ed64c703e5fdd203e48d6503d33f2503ca01c203c102d403c0db2703bf980703b60aeb03afd08103abd0e003a80a5703a78ee003a03622038e1382038dfedf038704ca
  | 7, 3 => 0x7b1884d07a75b60079ccb33079718ba078a14ab076e3df3076b53ea0765ce500762510907522af60750f592074c5c42073ecfcd073ca6420734f7f60734880c0729cb66071f79fd071bcfcd07108daf070f2073070d406706faa14006f416d906f3aa5606dd11f706cad23406c80c8f06be8b4106be4b1006b55ce806b4393006a947f1069f7855069578360694d68e0690209f068181250659e8da0658425a06536bde064c9c32063b2d360633f646062febf9062135ca0619d2a705fdbdda05f1bb8c05df7fcd05cea05d05be2f3f05bd03f005bcfd9905bc627405b32dc405ab6a7705a06d91059e20ce059c20df059921a305954cf105935d690585eba2
  | 7, 4 => 0x9b8d82309b6225309ad89b209a8a53509a6207e09a4431309a06ddc099e4547099a95c10990a68d098a34cd09758d1909510f9e094be2ec093ec4d20939f3f1093945ac0938252d0937af82092233a3091df80b091968b409129c600909ce4908dd3ab108d7f62e08c36b9b08bff67108bf884308ba666b08a538b208a4f173089d3edc0895d51908956ede0879b60e0873e838086a747808627fc4085cacdf0854b3a3084e4a4408480ea2084334cb0835ee6e08359101082b2313081cb800081248e1080a9bf6080a6a870808ec1308019c6107ffd7f907f83b5507f6a1ad07eb94e207eaa46907cf77a007c8d1c207c2033e07bef51807b6e8d107b610f3
  | 7, 5 => 0xbed39220be9822a0be3e0d80bdd8f930bd2046d0bcc11e80bb8f74d0bb864710badf7cc0ba584ad0b96dd090b8fd4ae0b8abe220b87e8420b85389f0b72d7fe0b71402c0b70bc640b66943c0b4b5c560b2532d60b1da6970b0ec05e0afbfbbe0af2840f0ae8828a0ae4e73e0ae4ab900ae24fa20ad6311d0abe3b480abb82fe0ab1918c0a9128860a8a56180a8210d70a6dd24a0a69b2ae0a668a080a5c92f00a5226840a5133e10a4a18090a49174e0a4106920a3da56c0a36a5fa0a35114e0a344f370a30f6610a2dfeea0a267c7a0a16857e0a11fd1809fcb6b309f495ee09dbf16709d69a7109cae8a909c8d28f09c1b13909bde8e109baeccb09b8f4c1
  | 7, 6 => 0xdd54e180dd26e300dcebac60dcd104e0dc98f5b0dbe20ef0db23d760db2182d0daf5dba0dab4d6b0da896b00d99ee800d9703570d9371530d8471770d7243f70d70cdb80d6fc07f0d66fb050d624b360d5817370d5667e10d556e2c0d4b73b40d4631d30d40c0c30d37afb40d2fe9cf0d2163420d19db220d15d59f0d15c4090d13ca5e0d0d163e0d0cbc540d0046180cf016f90cebdcd30ce936290cd8d9df0cd7c3320cbd3e4f0ca348c50ca1ea530c9d3d470c9b2e560c97801c0c933fe60c8c73050c8279980c7751470c74d5c10c706a230c67de580c5d75420c5c407d0c521a4a0c48261d0c41bba40c2277100c18b04e0c0dbc640c05a11f0bf33506
  | 7, 7 => 0xfa4e1470fa4a9e00fa113b20f9c2d200f9a831f0f8dedbf0f809fdc0f7f57400f6ff7800f65b44a0f61f0ff0f617a2d0f5f9ab30f5d8f100f4724280f373c6f0f3214fd0f2834df0f27162b0f25226c0f230ea80f1633bb0f08a61f0efd143c0ef735be0ef5345a0eefb7600ee5e5780ee28e930ee007260ec20d5a0ebf1a0a0ebe161b0eb8e17c0eb86a1f0eb6309f0eae190e0e99f6570e8f73480e7df8000e7a39670e6183940e5999b90e5383ec0e4544c50e3c784e0e3b75d60e397ade0e1f58430e1c43be0e1a2f0b0e1797c50e0eaaa20e0d09950e0cb34f0e0b3cfd0dff8fbb0dff82120df32df40dedb94c0de645290de61ada0de1f81f0de11bb0
  | 7, 8 => 0x11bf3b3211b0c6ba11ac345011a4afcd119931be118bfbe41177733a116d02451169339a1163e2f81159d9031157cff9114e87d111486cf611406b6911405587113e7fa2113bde201138cdd811275b9811251ab711224183111ef458111709ca10eaf17310bd71ec10bbdc8310b5a70b10aebc2d10ab0d2510a72d5e10a68c0410a3bc101096717f1093b62810890a16107967a9105d588c104fbccf1037a7791036a9391026cc091023e5cc101e87ec101e50f4101da3fa101aa1e61012a9a21010e8ce100f54c90ff951750fee2f540feca59a0fe983130fe4a9ab0fd2fbc70fcda6ff0fbdf7150fb881b90fb71aff0fb19ba80fb008ef0fafdfeb0fa880e2
  | 7, 9 => 0x140db9441403fb1d1403c2db1400e3c213feb35413fda56313f9b4cb13eb9a8013df211a13db414d13d866a013d7171313d6ef6313b478a213b2017013b1886413995fb81391c6431384de0f1370e8061352767a133f6786132ac5fe131fba98131d30f4130cf4f312f5bc5712f4c8cc12f3128012ef95f112edc9de12e5790712c81db512b7503e12b4e72d12ac4e5b12a9da9f12a64d10129483de1289d8e01285a545127eb68e127e3dee1263da7e1261019f1257fe77125092ea12507a59124602c71243aa4f123468571233accb123383cf122fef11121d84bd121a784112149bf4121271bd120c8134120bd1921207484811fe7d1311fae06a11dda1b9
  | 7, 10 => 0x165180c6164fedd4164106a11630acd516202697161db39f161ab4da160be536160965ed16057eae1603a0771603466915bdf7a215b57f2315ad468f15a21a8c159da156159b56a61593d53f157a27bc157a14071571dbb8154f750c15303b88152442f51515e2611512863c151108de150b8bdb1504a82d14fc525e14f9c35614f6b44914e0e5b714dc6d0b14d67b5e14d4e6a614d4ce8814d02be814ce7fe114cba54614bc3a5f14b566fe14a640c5149bfdf31499192f1498e36e148fb5a014889fee1482ff5a146f9645146c4e07146c13de146b09f5146a746114689b171467ce29145a4a62144af81a144509ba1441cbd2141f8fdd141dc995140ddc32
  | 7, 11 => 0x186b8f5c18692f251860671d184437bf184140ed183ec88218398322182be1881824decd180dea661802c9cf17f4dacd17ea9bad17e719e817d58bc317d1e1b017cdea9417cc255417c3dc8f17bac50e178e4e9e1786efcc1781779a177de50d177a2042176801941767776f175d65e21754353e17471da11734dff01733b0a0172a7af21725fa7b171d7258171d402817127c4a1708e9f6170137571700f9a916ed244d16ea390b16e2299016dc0ecf16d48dff16c95e4816c8d36716c17c5916c09a8f16ba645116ba637116b702c816b1c4df16aa792116a17da916985e101693895d168aded316835363168052e316725f0716689959165c684c16597d23
  | 7, 12 => 0x1a7eb0581a6cac201a5f9cc51a58bfaf1a4f01881a49b9bf1a4081331a3fabe91a3e90741a3d25b41a2894031a1ff99f1a1be43a1a03fb0819f3e72a19f1443c19edc4a019e719be19e38b4e19d8a1eb19cfe47a19ba7c4619b591df19b17dd419b1058119a807f719a4c6871994af3019750ac3196d14fa19653e7019600b89195708111951b0c2194a9f68193beb691937154c1935bf63192d09b21929eff61922993819153371190a7dbc1907eea118fec4b818fd068618f186a818f0268b18eec3a518ee1e4218d493ec18d1471e18c0f68018bc18ae18bb168618b98c2018b5c0a218b432f218ace6fe18a67068189eabce18867105187f81b9187dd17b
  | 7, 13 => 0x1ca35dfe1c9f71051c9bfc191c91aa531c9075301c7b4e801c6ef0421c6bbec61c67bb351c611bbc1c5ffce21c3b42791c3508371c283fd81c21c2da1c18dde81bfb865f1bf9fd9b1bf6de6e1bf66ac61bf37ad11bf318101bda7dbc1bd7efde1bccd0bd1bc9faa71bbd4b931bb5a1481ba9373a1b9bc52f1b9b06e31b8f23d61b8c4bd51b8a87391b7f5c4a1b7568201b7248a21b6b92671b59a57d1b3f16c51b127b861b11c12f1b04b3a41b01564c1aff02b21aef6f851ae8484d1ae554351adf0c0d1addc2a21ad1442b1ad0ea2b1acc687d1ac150c71ab74eec1ab2d4941ab024431aafd2ef1aabf60b1a998fcd1a9593d41a8f283b1a8cf50f1a812e9f
  | 7, 14 => 0x1f20847e1f1eab821f0d455a1f04d4671eea69bb1ed964da1ed593121ed591ba1ed092481ec7c6d51ebc9cbe1ebc62b81eb4212a1ea07db31e9a33da1e7720521e5ab8101e5811ee1e53cfba1e487dfe1e39d3461e3574af1e3091ea1e2db78c1e18473c1e095aa51dfce7691de8e6291de223751dd7157b1dc951001dc65aa91dc4c4e91db74bb61db23c8b1d9ebe2f1d92be8b1d8ffc471d8dfb5f1d8d86211d8c17151d6ffa981d62794c1d4f39191d4a39ee1d46653c1d4562831d2d4c371d1ff9bc1d1caf3e1d02ca4f1cf20e051ce4985f1ce1b7431cdf900d1cddb0fc1ccc7bcc1cc8f9e51cc6a06b1cc1a05d1cb552731ca8dd951ca4e0151ca4a20d
  | 7, 15 => 0x21473964212a649b212934402125e18f2120e4fb2114e4f0210d36a4210caeeb210227e920fc7d4b20f452e220efdd1d20ee7ce220eae6b420e8c7cd20d921aa20ca208320c50d1420a2df25209c6380208e38bc208c77de208bbc2420883090207d1049207483e62070a08e206e7d3a206d153c2060eda42059bfd3205995fd204848ec203a60df2038bb62202fa022202e649120219bcf201c0129201bd589201b8cc320062fc9200013ab1ff44d161fe8557c1fe2def91fdfffc91fcb44171fcab45d1fb8492b1fb25f721f9eb73f1f99aad21f978afb1f94477a1f8f83a31f8930951f8451e11f70f26e1f6ded351f5950051f48e9251f3cb9e71f2bc3aa
  | 7, 16 => 0x23e4c86e23e46e5d23d3d3b923b3a8c823b0624b23aa133923a5faff23a44d51238cb4e4237a648d236da4812368c93623682e1f23555c3d234b5a64234516a1233932a62339008d22ff091522f9de8222f6f5c422f2ec1722f2275b22f1a76222e6b00522de721322dac27c22ca7d3122c7533f22ad140922aaf80522a618b222944313228932ab228749682281300f225f3a3b223ecb7f223b6e632236b8ba222e7299222cf2512226991e221e7d4b2213db392200fcef21f5914321ee02e821e20fbc21d3e68e21c06e8b21bc91bc219a41ec2190bec8218d09b221856db9217e9676217e92372176ba7c2169f06e21677a512164852821626738215eb79f
  | 7, 17 => 0x2667b5e426654ab1265f3159265661db2644a43a264034b7263c16952636bf8c262a77632616141426159de025fd7cc625fb5ca025e80ee925dd402925bc374b25b0a80625adb74525a7444925a0d1bf2598459f2592f77b2587eb84257e28992552aa68254d5d9625431779253e78802535cbef252801792518135025097dfb25029ba324fe2ddf24f7fe9d24f1d90e24ee160a24e1a21924ce7bad24cdd3ae24c4e2a924c125cf24c1252324bcea3e24a12f4424a0a8c3249acfc02481e1de24770ce12474f76b24724ff02470047b2465c0492462edb1245a76fc24591c692453029e24388ccb2413263d240e8d8d240ca23a24099ebe23faf83e23f38b55
  | 7, 18 => 0x28aaeb1228a6f431289e252f289d5e47289c0f8b288c5320287a13ae286fdc46286c919d2866bf56285fd478284789ca284720c82839c242283358f328268be82822aaf128156f5d280e72412800d51a27fc8a2a27f595e927ea172427e320b627dfea2527d6774d27c06d1427be598827ba9d3227b972a327b3c96f27b3c8a927af8b9327abf27827a5b89b279e5d6f279e2a96277e3d152777269627687990273782f12732fcd12731b8272716b42b271539ac2701268926f83c7326f61f0826f5811f26ee02b726e2f54326da704826c74c0626c5070326c3926726b73dc226afddf326a5e48626a36a0926980bb42696fdc32694ecfa26911f712682010f
  | 7, 19 => 0x2b4f902e2b1ee43d2b1a43cc2b1615102b0616bf2af618e52aeb397a2ae61ca02ad2affe2ac0e6452ab2e21b2aa950482aa663e32aa5d5152aa507d42aa3f8ff2a92e9262a8f8bb02a8f35402a8c33c62a82b0c32a63a7732a5d9a152a5af2ea2a57ac9a2a4407752a419ae92a3823b22a3367452a3076e52a2a46f72a2702ba2a1f044d2a1316de2a100f8b2a008e8029f65b8529e7d87b29dbd81629da690a29d4018829d1482d29ba3d2a29b8bfa7299dcfb72997d6682976cd7729663985295855812955c818294e7527292d35f6292bdf2e292ad999291f44a8291c3554291869842902ef9228f72f8a28f361b128e13c0c28e066b528ddee9f28bb2d7d
  | 7, 20 => 0x2dea09f92ddcf7912dd5e4112dd473f42dced1802dcb41282dc521822dc50c712db37ffb2da6eb422d9845b12d6e7e092d6b31b02d5ca0e52d44ed8a2d3938a92d2ab5282d22de632d135f092cfe6cac2cf361f32cde2b812cdb5dd02cd946082cd65d9f2cd60ff32ccd077a2cc72cb52cc58c6a2cbb319d2ca7cc942ca611492ca35c1e2c9d909e2c95c2382c958e792c6c0fe12c5b1a592c5481be2c5319662c499b172c4864492c4408422c3c141c2c36a7712c2e455f2c2468e22c242b342c0beb792bedc5d12bebb2bc2be663582bdf86f62bcee1e02bc28ad02bbed18f2bb6cba82bb513682baacd162b97b61b2b897eeb2b7391092b6da8332b53be3d
  | 7, 21 => 0x30aa5f2c30980c86309638bb308dd91030825f69307e8d15305f02f33054c78d3053cfdd304da24c3045b009302ed8ef3024d686302314cc30071cb63002eee62fe4ec8a2fcef3112fbbf6762fb0d3192f93d3f12f916eef2f8fa57f2f8dbdd12f8752822f8670182f75e0042f65b6fd2f56aa552f4fa8d52f4b53aa2f4513272f2b6a382f1d08ea2f1c3aba2f0856102f06f3332f054d892eee210f2ee5f83b2ee471112ed202042ec3cc562eb31fe52eb0d0c82e9b36212e7ecfa32e7ec06f2e6f5e982e6ccf402e68b0bb2e67f44e2e6763172e5295f42e503b3d2e48889e2e4445c22e3e9bec2e36cad32e1cacc52e19b6e22e01061f2e00ef472df08b19
  | 7, 22 => 0x338d037f337c59c6336bb7af33669521335c14f13326806b33190435330f50f232f4367b32f430a932de342d32dca26b32cb7ed232c8653932c65cf032c1f43d32c08d7e32bc2e76328e8acd32802e6b3276ea7c326bf05e325eafb3325beb013259a155324fa96b321af71a320fd3bd320ca0c43204e70631f4567e31e5fba131cef68d31ccfc8531c32ec3319cb857318f9052318d176e318c6574318aecc03189d0a93187fd933183a18c3171546b316b949131525ef03148b3b931471e5231404042313db4413138e3ec312fd3d8311656bb31113b48310f30be310b11933107d3ae3107c75430fc7fcd30fab30230f5617330ee402430ea9ef330acccad
  | 7, 23 => 0x356d46ab356bece1355f2fd0355daae5355d5682355a85df35514187354c0f9d354a87503542cd5335403929353ca058352e39bc352afde935265444351a41f53511743a3510d915350bc08f3502d30835017f8434f9a67234f5cf4b34e4c05d34debe6a34d143a234c086fb34bd92e334a32650349ad9e23494d8003490e556348ee9a3348d47b634856949347b600c34680f21346059cc344849423433a6b5342d6bbf342aac40342895b63427fdfc342609283411152d340e40b133f8b6f933eccb5233e033d933d88edc33d4638433d18fa433d0cd5633cc8f0a33c3f38333bb28d933b3dc6c33ab15e633a742b533a6fc6133a6ed97339eb81633938739
  | 7, 24 => 0x37dfd00137d1a6f537cd667c37c81a2937bb818237ab713b37aad03437a28aa237911814378fa231377dddce376f61ed376961763764f5cc375b4b36375b0d88374fbce1374e22e0374bf4fe3743f1ad372777c7371ff04e3716a4c237002d3d36f9d13d36f7172d36eebd7b36ecaf9836ebd44d36e91ac836dcdbf536d43ce336cf7cfd36c2985636ba325f36ac76f436abef2a36a432b036a2a4b1369ac590369a029536912a40366d0f4936610105364f2538364d7479364aaadd3647c4a135fcc0eb35fa4aaa35d71a2c35d3c50d35c51f6c35b1f69835a7670635a4da9635a12634359e1ce1359cc71c35987107358f846f358e7780358c21d03578c84e
  | 7, 25 => 0x3a9e17353a97c8503a89cb6a3a8452353a7c18a53a77fb8d3a758cfd3a5375ae3a4f413c3a4cc2943a48df3c3a2919be3a27b4f53a2436063a1e57b43a1dfdcc3a133a063a129f8d3a0fb5ed39fb5db839f5f07839f3cb7139dda96639d7878039d6577b39d3a8d039cce10039cc8bc439b6aab839b54ce339b015a339a167833988d6fc396a458a396872f1394dbe1f3944bdf93937a56b393313523929bb1a392461e839157eaa39125862390ee1f13909105e38f9f1d038f9c63438e99df938d7a9d438d14bd538b0514138ad3db038a8d0f638a637993894a1663893beba386831b4383b5e823805f63a3805db103804868037f8a1e337f131a537e19953
  | 7, 26 => 0x3d237cc33d206baa3d1a41b03d113f3b3d03c2b33cf929e63cecb0e73cd102303cd0b15e3cc8fe863cc6c52c3cbdc5683cba738d3c9f2e553c9c948e3c8c88a03c8552b73c84321b3c81f03a3c7eebf93c686fda3c5cd0913c57341f3c44efad3c36b0773c13ad113c06fc1b3bfb96833bebc3553be20c9e3bda5eda3bd293bf3bcd077e3bc8ab2f3bc75aa43bc2b07b3bb3d86d3ba6364a3b9b22303b7d75703b6e23543b6548603b63f5c83b61ea083b58f2743b422f1c3b38cf6b3b325a5a3b31fc2e3b2c7fe23b27d3a13b19e1813b07b66f3b0096c23aed98fe3ae6c50f3adb2a153ada7dae3ada66973ad80a513ad5b8b23ac1067b3ab2df0d3aaaf6cd
  | 7, 27 => 0x3f5667473f4ff09c3f41bddc3f3d62533f25fd303f22287e3f19d0c73f1991db3f1911403f16b72e3f11393b3f0e560c3f02bff63efb7bce3efac0bf3ef051fe3ee956123eca17bc3eb23ed43ea737533e9e695b3e9d21573e9cf9b03e9a15dd3e973a643e8f56ad3e8b94bf3e862f013e761f4e3e69168c3e55664f3e435d163e406a8f3e398b1a3e390e4d3e33195a3e273e0b3e2673793e1cbf193e1b4e7a3e1395583e077a263df091483de6cc3b3dde6ed83dd6e3a83dbd071c3da823d63da7612f3da4133d3da22b0c3da0abac3d9f79d53d8a30903d5c2d243d5910e23d5625a33d4ad1c23d44debb3d3dcc333d37c2e93d2b71ba3d2b01b03d26512f
  | 7, 28 => 0x418cf061418b8155418260784181fbe1417a81cf41766eb7417604ab416ef7f9416cca13416711d34164f0794161ad29415bad47415b35a5415a1284415905684157a398414926994148eeb34124387141145914410be4d84109f6d54101845440ff1b9840fdd0bf40fbfef940e9a1f340dbf1e440d07b2140b5a5e540b414fc40a847d540a356d2409f8ab4409bfc00409298e340745b1d4070b09d406f37e940695e1f4049dc694049bf68401f1f4b4019f3e2400be836400ad25d3fffeed83ff934883fefb8293fcc3afd3fbf8a8c3fba0b9c3fb9c1a73fb191173faa9e953f9ba99a3f9b2f6f3f9b133a3f88e6b43f86bcc33f81f88c3f7e6b503f5da2e7
  | 7, 29 => 0x44095bfa44059a094401323f43e3fd0e43d5e13943c5e5ff43afc96943aebfc643a96d6843a5743a43a4a4f943a1836c4395d82d4385fd9c436e78254369a9634365b9f14363ed584361eb6b43618a6043616089434a97df432e4f38431e9cd94300a37942e940b842e3535d42ddeb2b42cba05f42bfc82842ad9c6542a02332429c51c5429bc66e4289478b42856e2f428154b4427f32df4270e5fb426c8a234264fac042577c2e4250d885425047284246752d4241480c423785484233c90e42321344422cb6604228d21c4219a79a4207aed641fbc43b41f7500541e93bfd41dcbc6741d913c841d58ac941c8bb4041c42f2941b1d32241b1a6cb4191b151
  | 7, 30 => 0x465425de462f6871462ec5e04622b800461de78b46133c1745f336a345f1252245ec730145e7e31e45e42abb45d490ef45c8c8b545c6e31445b8ae0745b6b520459e4411459d5ad04597103d458f0a56458e73cf458e0fdc458d5216458c2bcb45880a4d45830bc4457df5e4457dc35c457624bc456ad56a4545e6e1454351a5453f7b2a453e78e84521dbdc4504eb5944f04b4944efaef644ea50f444e1b68644cc4f8944ca2dfa44c4775444b51c6844b3472f44add6bd44aae86244a16537449ae3e144967c23448b5842447eb346447163c44469c18c445ef2b34459c9ea445202564451c4a84447d07e443331984432a4354423a14e441b77e3440ed544
  | 7, 31 => 0x48f4d47248f1ae0448f08d1948e6039748e0806448ceb91248cbd6af48c10c0e48be36e948b8cf0948a98b88488facfc488f75d1488f6f4e48844990486a65f24869a69c4859e00e483fd8f0483af49b4833d8c248332d4248305e934823ef2c481979064812aabb480e4ee848081ba147f7376147f6c85447cce9e747bbb64347b39921479d43744790b24d478d1c1f477dd156476d0ec1476ba2484731eb60472982e44725611a471d2c38471524134706a1134700c12046f5e80846f5529446f111a246e51bcc46cfadf846cb658446c840b946bff65046b4070c46addc1146ad99ee46a7479346a0ae1d46946407468766fd468645f4467dd4b14666daab
  | 7, 32 => 0x4bd5a7354bc138e64bbb60d74ba53b334b97e68b4b9779ef4b9271554b8ade454b8706a84b7da7554b6063214b5814ac4b43d33f4b415ce04b318b5a4b20f2674b1c20ac4b1ac1484b13c5e84b004c024affdba14aee95694ae66fdb4ae00da34ad7fb604ac1c78f4abd5ca64ab9eed84ab711834aa007ea4a93314b4a92f1294a928a5e4a6a90f24a650b644a5cf6254a5826654a45870f4a44289449ed700749d3619749cc0f6549c137dd49c12b1849bdb90f49bba08a49b8863449b5ff5149b23fa1498af029497deb254973f2a64968d0ef495c349749596c9e494a80ec4947be2349437c98493915de4934b9d74932268d492ec22f490d7b694908812f
  | 7, 33 => 0x4e664ec34e62c8ec4e4c2f234e442dfc4e3ab2704e31041e4e2765bd4e23e7bb4e12bb1f4e0989264e06964e4dfbc3284df7e5824df630da4df178984dd293a14dc98a5c4dc628c24dc30fba4dab19d34da9ff3c4d9d8ac94d8565214d8354944d7637b74d65422d4d602a7e4d5a09cb4d4ddf674d4ce7084d3f8fcb4d1f8a844d1d85204d0259d24cfebf194ce5cc0f4cdb03554ccbf8324ccb5a404cc4b6214cbb516e4cbacb664cb83a0a4caca80b4cac2ec34ca1ce204c7196384c671c364c63b4b64c6333364c58a61e4c4e40cd4c4a8d014c4866ce4c41fda14bf1bf454be6b1b54bdec93c4bdd9fcd4bdb767f4bdadcfc4bd8eb5c4bd8be2f4bd746ce
  | 7, 34 => 0x511b5dd551028e7750fc017750f7b99350f4e59f50e40cef50d7ab9d50d57a3350c7568a50c696f550bcd76d50b5475350b51aa350ad186a50ac7b91508a0d905080f62a5070d58d503bc1bb50350d14502eaa45502e5936502444d05021f8ef501f72a35017ea075011dd49500691895005e67e5000058f4ffd11bb4fec90634fec76cd4fda3a1c4fb70e854fb4b9554f9886ca4f94f9ab4f90b7974f85907a4f81abc64f7eb0e54f6bc0cf4f59fb5c4f1c75a54f160e174f1534d84f09552f4f06ca754efdc7524efbee5a4eee03224edf1fc24ed5ff094ed5f5db4ecdbc874ec0a8e14eb5f72a4ea5cb794e89ac6e4e83672f4e821b034e7b64fe4e6b5f16
  | 7, 35 => 0x538b7725538816df537f0f56537a49555379c37a5375cbeb536d56c65364f0b8535daead535b9b235359cb58534ce822534c3a7b533e4520533269b253177cc15309b82152fce7e052f8639752eddc2152dfc42352cd717152bc8da352b69d1152b5772452ad9f6952a79265529af1e45292eaea5289eb125289229c527e76475275039f52729a1e5253777c523f7717522ae45752291222522145d15218d61b521161d252083abf520632a75203d5c75200598751e8441751e0f6f351d65c4251cf6fff51cd526651c21d8351b4732951b106d551a06da1519b178e519a46095199d118518fb4d4518bb00951612dee515179fa5147a09b512d4fbd511d3917
  | 7, 36 => 0x55e3586255ce1ec155cdfb7755cddc3e55c7395755c19a2355b591d3559596c65586d928557fcaa6557c4134556d920355620fcf55521fba5551c3f7554a85c9553edf0e5539e1475539a68b55221523551a28a455073dee54f46b5454f34bef54f2202f54f1851854ecac2154e84ef554d9003e54d626f654b345e954acc0f054a1d742548b1dbb548aba3b548822ca5487fdc35483357b5482387c547df971547ac1be546f74ab54585f9b54566bc6544dacd9543d6f2e542d15ed542a9fec54202f2254112fe8540c130153fdcb4e53f63c7a53f607f853ef19f753eb09ce53e544bf53e0b3bd53df6f1053ca498653b5e814539511d453917991538d8b91
  | 7, 37 => 0x587bdd90587b9fe25874c9ef585701e65848feeb583503aa5834d1655833f41a582f584a582d1b31582598c3581d1afa581c7c0f58153886580b580857f79ee457f655b757f38d2857dfb8d457d5e39457d2fe0357d0379657c70ba957c4299057ba931957acd85d578258d057725ece576a7da15769cabd575e44b55744274357405e26573653445732e344572959b0570ebb325704853356fc166256dc016156cc59ef56c7cf7956c7b29456b3ed3256b2bec1569d651a568a1d0b5679d35e56776d03566e241a56572aa7564c2497564852af56485016562c1268562b900b56296da65611a5a656071bcf5603963a55ef174255ef090d55eaa36555e7a0d6
  | 7, 38 => 0x5b156a0b5b13d56f5b1278d45b0d94c15afd18f25af8a8d35af1bfa35ad3a6685aca5d735ac6aa935abc13395ab430925aa7afeb5a9cc3fc5a910ab55a89865c5a81d6de5a812e035a7b06ec5a656b815a5b59785a50e8af5a4caeda5a477b895a46a69e5a4191ed5a3ff6635a39d47f5a3228985a31c48b5a2e7dc85a22c19f5a01f0d059def05d59cd7efa59bf3e1359a2047c59a1da3e5989bacd598611d759787e9a5974e9035970d775594acc1c59331876590b2acf58fc5c9c58f1d08958e1f54b58cd2dba58c0ec8358bfe82d58bcfd2358b1819c58af2a0758ad5933589ed153589e6d7f5896b7bc58962bd758959ba558932f9558878f92587f7601
  | 7, 39 => 0x5dce71985db3f2e25db31fb05db1d48b5d856ac15d8159af5d7efb055d700d295d6fba515d4cbd385d4af1525d4a536c5d489b5c5d3ab6c45d3a2a195d30baf25d2b433d5d2305335d1d75e95d192cd55d1812cd5cfc2b9a5ce09c6c5cd8e7275cc62e0c5cbd47435cb7086c5cb6eabe5ca5d30f5c9f6fc35c8354585c7b46455c7490735c529efa5c2fbadc5c227c0f5c1704e55c1697da5c113d5b5c100afe5c0c35e75c03f0c05be91be05be7e2d45be30a425be2836e5bbfdc285bb9c0fe5baa3a745ba345075ba1002a5ba0f9ee5b9c6dd75b95abb15b8ef4a45b791fcb5b63c0035b6292535b55fbf65b529bb75b5077165b315e925b2eb08c5b212d61
  | 7, 40 => 0x608a602b6070c156605b802d604ccd44604c1d436017656a6013f4556013bba560100c065ff626395fe5f5025fe41a355fe176de5fdfe6355fcdabe75fc5bb1e5fc21abb5fbe902e5fb2bc375faa2c4f5fa6dee25f9ee2cd5f8e6f6c5f6ce5335f6cce8e5f6585175f5d3bb85f4e636a5f4e5bbf5f4c913f5f4b5cb25f4b39d55f44c29a5f3d65ae5f3c4d2a5f1e84675f0adf985f07bf1b5ef22cfa5ee3fb9a5ed1d7c75ecb540d5ec63c5e5ec050295eb0068b5ea895e95ea050485e9cb6025e975c6b5e9569435e8c4d3a5e8b21d55e6466035e5fb3c75e3feed75e1487065e1209cd5df50b465df19b9b5de17a2d5dde06c95dddd8b75dd63c455dcf206d
  | 7, 41 => 0x6389605e6384a180637e6eb0636744976362bbae635ccb64635beab46341047a633e11466324b1f5631c39466316129b630cf88563066ab762ff12c162e9c1c962d89dfc62cbd99362cbd70f62c8639962c4de3362bd89ef62b1bbe7629978fc62840b176278da0e626e74f1625ec20f6247ad696245d479623a1958621ba93d6218dbd362128d7161e3e8bb61da355861d8532361b5438b619e8852619b4dce618533e56178d6cc61788ef4615a36e5614fa448614599d361454d6f613706e861361641612b7ae2612185a96116b335610a39e26107fcbc60eceeb160e78ed860e5b79460dfda7a60d3573560d06c7060c626016098d66d609834fe608e0216
  | 7, 42 => 0x66f7c93266d60e4866c6143666c3d24566bf861a66ad06a566a398ee66a03a96669dfb85669cf4cf6690b9b46679c35c666e306c665042c566503b02661a3c4f661970cc66177a5565fd309065f462af65d87e0865d87c1e65c484cd65bc6c5365baa17165b1446f65b106c1659f0d3e65927ac565843989655cbe37655b17876555e603654b0c466546229665415ef06530535a652110286515e1b76515b44c64f4fb4664b507de64abbfca64a0928e6493761164933fe2647d8d7464714b9f646b761b644d327f644d152064366ae3641ad2a76414edf864084162640806cd63ff591863e4882763d5b72f63c4ff3f63ba5eb963b37a5463aa428a638e3dff
  | 7, 43 => 0x69cc2c8b69b57d00699cf4f169904ec9697b73166964d1ac695bc0f56945318c693cabf369142e0f690d14b368f0d52a68e5b1bd68ce516268a0757668973fc86895253a68752b46686b3c216867349e685fae49685fa2a0685e30b568543d30684d2354684b9e07683b25db6835983d683308ed68320e75682dcb5268295b136826ef54681c946468181cf56811a3fc680f52be680393a968008f1867f80c1b67e8e8db67e84a5967dd16ca67d401d667cdb54667c3a66067c282a967bd1dfb679b211f6799fe7f6792e496678ec67167874c5f676791436763c12a6756c953675187eb6746fac86730a977672e59816717ce79671339d267108e5266fcd643
  | 7, 44 => 0x6c62464a6c4c9d8a6c4a03e66c257c276c2333f86c1e75426c12d5996c0c09ab6c0977e66c010e2c6bfd77fe6bee00956be42fb36be1a7606bd898356bcedfe36bc248336ba7d2a76ba58db06ba4f0506b98d6ce6b91c2936b8e9a026b6fe6786b67005f6b396c9c6b3892b66b30af156b2ea0716b2116636b148e536b0c6f486afce09d6afb1f286af39c836ae1e1866ae0bde66adc42066ad973ca6ad963c86ad5748f6ad55ed76ad220596ac1274a6abeb88b6aadb8e16aad46516aab1d2a6aa680f36a813f2f6a722cb16a6c21046a66500d6a59f0a76a54e0cf6a3694a96a2cf3fe6a2ba44b6a1c1e9f6a1050f669f08f6269e740e569d5223769d28b96
  | 7, 45 => 0x6f6ef4266f68f28c6f680fcd6f5996a76f51faf96f4d25d26f48c99c6f43f9316f29a2a96f200f476f1f7e7a6f1b530d6f1506906f1191fd6eec8df16ee76b8f6edf7c9c6ed428bb6ed2775a6eb653516e9ffaea6e9efcc46e94266e6e8f62336e884ffd6e8492cb6e6ad13f6e6584ed6e4c3b0d6e451e426e3d60666e3433cd6e2cebe66e21a3eb6dd7b6266dd1aadd6dc232f16dc088c76dbd836d6da36f2d6d955f766d7b8cdc6d7b39a66d75d5d66d57f8286d49d1a86d474f176d3aecc76d2479296d20f0316d143b9c6cfcb7456ceff7596cea46d46cd85d536cb455396cac151a6ca4084b6c9b89976c8a18896c873f416c7441256c6731a26c65b75f
  | 7, 46 => 0x720f2a9072003ea471dd5db671c7d29771c6414071c5b78b71c1080271b2261b71afb55271ae2d8071ade91571a876447199924471954b3e7192d1c7718b2ba1718550947184c70b717c06da717bfa4b717bcf5071753435716db0df7167b74b71541dde71488bd47131252971294a30712486b671200cf1711c65f170f0ad2370e205b47096cb727089ee73707b97b9707905e67071b046707100787040cd3370314a4370278e6a702575077020915d70208ec4700095ae6ff68b696ff268eb6fee7a836fe9e4546fe61bf56fde337c6fddf02d6fd7866a6fd6c3e96fd6b10e6fd1c8486fc2e2136fb58b8c6faf17846fa4a5736f94b8236f8e79056f7c74d7
  | 7, 47 => 0x755da781755586bc75470adb752bbb1b750c7b907501d8d275019b2474fb6bb774eab78274e7092674e30ca874ca452074c5aaf874c4847874b98e1674abe5d1749d0a9b7489af9b7481093e7480cb90746820b7745fc6d17456eb5a7455b5fa744098f474183511740bbaca74093d5973f750a373f6abfc73dc1cc973d7111173c42c1573c0dc4173b803d973b792d273b5d64573b2b6f473944620738136147380700f737f57d4736f1766736c3eab736a84f37350ee7a73507a907329918e73230aca730dd80f72fae8f172f7211772ef6dca72ec8c8b72d4280372c6825672bead0c72b13d7572a2d7ee72a25a37728daa1a72780ff8724b493072342f9c
  | 7, 48 => 0x790b4f3078b8238778a392bb789457c578941a177876472a78702a8c7865430e785bd5ae7843e2097835ba567835b030782718a177fd927677fd358e77f5b63a77c1245177a82a07778b5e5e77853f03777f010a77413ac4773d606f77300fd3772dab2d7719a93677084f1476ff155776fc522076e8d91076e8545b76e2711676d8175a76d0c1e376c767da76c2247176bc33fc76bbf7e376af784d76acdb99769e6cba769c40c4769a01627683dd2876772fbf763f608e7630bce27629701b7610cc12760329bf75fababd75f5621175eb46e675e849ac75e7910b75cf901275cf1bf675ae4b4275a33707758f1f14758279227579c2fa756b343175673a67
  | 7, 49 => 0x7beacc1f7be50a6d7be2f70f7bd99aac7bd6b2ce7baacf5d7b956b1b7b9488fe7b9021b27b8e33517b8572ab7b7e0de37b729bbb7b612f587b597cba7b4e88747b3abd9e7b3a54077b39b7397b2c41d97b27e2f67af6ad067af309e37ae6ee117ae367307ae329827ae169ca7aded11a7acc2fde7ac478977ac3e1087ab90e477aae81757aaba8e27aa3848f7a97d8f17a96f6d47a8b016f7a80d3d77a7e8d027a5fd7ff7a5ac6337a39ab247a387bc87a378d7d7a37686879f89c3579f15f8f79e78d1c79dc086079db56b579d45cc379b9b58c79abfad8799fb3ce799547b979950106798a7fb17986f747796fd65279450d3c79357a667935206579269a6d
  | 7, 50 => 0x7f04dc867f00b2507efddc977ef813137eb76df17e9f37be7e9bff3b7e8c60e97e8bcefa7e8bbdea7e83fe787e5fb8327e5dc07f7e57472c7e53b48f7e52f94d7e4d86897e4808af7e386ba17e35dd827e2ec58f7e2e58ac7e2a309e7e1e14b17dfadba37de94c5c7dd797c67dcaccc77dc2228e7dbcc6d57db49f217daa33537da917f67da26fd37d83ae2e7d69ee167d3ff6597d32497f7d26c7cc7d246c8f7d1d9b537d1d88757d0f398b7ceb65357cac39177ca423e57c9e999f7c9d1ce17c75e05f7c5ae49f7c46e6277c46b39f7c42f11c7c3bec6d7c3b44a87c3a52057c370c717c304b0a7c2cfebf7c2935a27c15fc2b7c04b8207bfafe417beb68f8
  | 7, 51 => 0x8297da518294d383828bb77a828a8c15828338a482813be8827f8fa382728ccf826d63e8825a124e8248dc53823b63d382366f63823172d8822d13928215ceda82113f83820d88b3820a4d2382064d6581e5d6cc81d2a13781cb9e6281ca25ae81c7c6f281c7b4a681ad7575817a43a2817a0d10816d62ad8158a2f2815578b28133e40c811897158113ad598112d66d810f2c97810e4090810aa1d880ff640c80f2065280bbcbe080bb902f80b1852280accb0b80854553808490cd807a56e88077f7198077cc20806614c28051f38a802493fa8007fb6d7ff66c3d7ff627b97fd11dfa7fad33b77f9f71497f6882987f62e55e7f5d02fb7f3356357f27c2c8
  | 7, 52 => 0x85649682855c2004855998d28553737c854825268539ee768508844984fccbd184f2006d84ee2aac84eccd0184eca2d984d9cf2784d5666284c2353484be280884bd86ff84b406af84acb1a6849b5f1f84979f3e849199d184891caa8484c1c884675c1284591a5f84411c9b841ccaef8416cfaa84163f5b84135e95840f7646840bf5498400f33983fb8fe183e56e4d83d7d43883c6bfdd83b483da83b377ea83b2267783ae904983aaf09d83a51732839f18e08387cce583661cbd835a573c83581409834d011c830595de82fc803a82f6754682eeb0c382cd7eb482c9e5be82c8129c82c0e40382b6236a82b54c0582a69010829db79c829d1be48299f394
  | 7, 53 => 0x88f740f188e809e488d6fc2688c3bb4f88bfaa3d88a972778898966288931dff888b0dc68888a3fa88431ff08829586588264bc58825868587e1c39087d6f1bd87d58de487d09e2487b5741c87b0b84b87ae7c5687acfd32879664b38788092e8778f3be8766b0b58766a3d7875b190f87592602874168cd8736dac9872be886872b19d687263362871f1461871928188707603c86f2909786d8f27f86b34c7586b1009886a3243a869ca762868b02e286625737865f7def865532028653ba9986453eb9863cd21186398398861800368612fdfb860fb9a4860d9e9585ef677a85e1b69485c5d73f85b1d8b385a3bc0f859a86e18585cc1785707926856acbf7
  | 7, 54 => 0x8bf2e5bf8bde26bd8bd037e28bce64258bcc52a48bbff4848bafc2a08b8de4ab8b82b5b78b7544608b6ed1e58b6dd2808b5b82d48b56f8f38b50e4e38b33bd8c8b2445908b0973888b0699068b037d028b003f698afe51958aea21638ac2625a8abef05a8aab7a3f8aaa14a48aa428728a89ad408a7543c48a6c05b98a51d87b8a5041d08a493f268a460fa98a38a4dc8a382c568a14ffac8a0dd1b78a0bc4b28a02f11689fe13d689f7cdb989f7b61c89f3be1789e6ae5789dea0d689c22e3b89bbbd2689b483af8983590d8970e40189633e668961f9d0895d227c894684068944d6e5893f65e2892d1f2589274b77891278b5890cc2268907b29788faf7bb
  | 7, 55 => 0x8fb509b38faf9c2d8f8b65ae8f70e3568f6f7fe28f675dc28f55f01c8f533e868f4f16668f0950aa8f05187b8efbe2cd8eec97fb8ee873638ed94ecb8ed3aa658eca19e18ec414a48ec07a2f8e9a3b428e99f15b8e8b5d858e6a85208e6a7a3a8e6302838e5129608e405f658e20f32c8e1c6e5f8e0cb6028e0cab518e06b4278dff62458dfc400a8df9a1dd8de90bc18de53b288dda69a38dd7c98a8dd2fb658db72a9c8d9c5f318d89f3d28d86670d8d84c4698d8425078d7a7b8e8d6bb12a8d6849a18d42c3a18d34e6058cf1ada28cd166718cbcaaa48c9ec1048c7b169c8c7557768c6aa6618c48bae98c4479ae8c3e121f8c23d8118c0ebcfe8bf3115b
  | 7, 56 => 0x93368af693365ca9930a7af292ff528d92eb6c5292e69dce92d8fb4192c08da292a9604392a383f7929c8cdb9296efa9928f4630928809c59281b4d3927e36f292711da5924247859230eb2b92184cb69217f37a92170eea920f29379209923591f932c391eca27991ebe8bb91da147b91cf0a4291c1df3791b9f6be91b3d82e91b2ed5591b27450919c96ab919962ff91984b45918e8b90918068b5916d4701914e2e6d914b1dc6914aec67914a010691470b46913c7ca1913917bc9135579b9122793f91159f1d90e1c03090c32ed190b29bdd909b4a979094369190895cd49081ae4a903b859290384320901de31b900b73eb8ffce23e8ff369278fe6058d
  | 7, 57 => 0x96bc1a8e96b7f8db96b2659596b0c63396b0aa13969e93c5969afd979684f2bb966ad8839653dca0964c72dd96462fea96405e7f963d79349625a5d9961c96db96053d6d9602e23c95f2bce295f193d495e6597c95cdd5a695cdcaad95c7433b95bc62b595b1905b956dc91c955c7e52955b7e159553881e954f5a019531a87a9523f0f6951bd031951aced495164a7894ea215094dbd1b494d4029694a3aff794a25737949f3e0b9490ed3c94726a86946f24369437159c941f7410941614ee94149fb694051eed93d3e5cc93cb2de093bf91ca93af54a093a7fb1293a6f95b93a5852c939c8143938d5b4793739b5d9371597b936c1be09366ab329340ec70
  | 7, 58 => 0x9aebec079ad56d829abe66e39abd812f9aa764929a8d7d6a9a792ae79a75c6029a4b0bdf9a48f29c9a3d974f9a23b9a59a16e80c9a0faa0c99e4f6f799de2bdd99c8cd8399b32b9499aa549e99a921cd99a290c79989b9da99876abb9974e718996bd9d9994a209e992b255b991bba02990df2ef990777f898e6fcf898d8156298cd83be98c3eeb898be390e98bbba2398bba70498a20661987961909877cb41987079e8986a0d9098694ecc97da78ef97b291b397b2375997aa166797a78488978bf0c6978854749787bc0e9772ba37976ae256972a7c9e97205c3c971007ed970c20b397052eca96f5680596e340de96dd1c9996d977db96d72ef996bf0a6f
  | 7, 59 => 0x9e68c5949e669eab9e4d4f209e42c7679e3d9fe29e3d577f9e3ac7a89e3569c89e33dfdf9e33618f9e0ef8839e04d2e49deb9d439dcbfaa89dbf2bf99daa7bcd9d8d3cdd9d8cc2889d8be0f59d86cef79d56c6579d3df8079d3d2e059d28678d9d27ea249d0a81d89d03d92b9cf0f67a9cee05e09cc7fbee9cc3a1229cb882709ca655249c9de54c9c926e6c9c83e3b89c69df519c63f6289c5b77529c2cc9d99bedf33c9bec2ff49be97e319be474219b9e4f729b9717629b9686989b89f5619b888b789b8606059b70c4489b6fe1769b59fa369b578e869b48cd939b4091de9b3db2619b38e5309b234dd19b16d65b9b15b79f9b1514779b0407889b004e35
  | 7, 60 => 0xa1b44908a1a9e665a1734686a1693c21a12bb54ca12a23a9a11dfb17a114885ca0fc105ba0f166c6a0ec9bd0a0d61bf2a0cc3a12a0c746c3a0a33e12a09ff541a09869d4a093a6d9a08d5f1ca0814456a07dae28a07613e4a0758e94a068738ba064b3dea05eef61a052d83ba03f3e7da03de894a039bc45a01b273ea01a10f0a017f8e7a00f13f1a00f04de9feaa47d9fea365f9fc7a8969fbe9bf29fb8dbf79fb2de4d9f9e175f9f98ae919f792ef19f7881ba9f695d769f5e157d9f579c2d9f52bffc9f50f9c69f3921799f34fc8a9f0bfc879f07be4b9ef2544f9eeaded09eda1dc99eccf3839eb878879eb7c1969eadebb59eab00239e860e3e9e739dcd
  | 7, 61 => 0xa6901c80a6885316a67807c7a671927aa6597c8ea62e5030a5f292eca5e3a278a5d5e16ca5d20b77a5c951fda5c3a620a5c20b0ea5c1ad00a59a240ca596b0bea5928cf2a5928a56a58de9b9a55ef54da5522d70a54d830ea533c182a500e204a4dada22a4ca56a9a4ab1261a4a5006ca4a169e0a47ca81ca4664f57a442abcaa43df04ba4327fd0a3f591f9a3ee052aa3b2548ea3a429a6a3a3fe0aa38512a0a3753865a36cbfb0a33f2d43a33cd432a33b7d14a319d440a31233cda3055dd3a2eacc6fa2d75e48a2d223d8a29a2021a292b06aa2664731a2648e94a2568a0ba2343fb3a21c279ba20f8b1ea1f27b95a1e53f60a1cc693ca1c7d907a1ba4747
  | 7, 62 => 0xaa676ab9aa596dceaa484817aa453f4baa3d5839aa0b2f28aa0798faaa0272c8a9ff9e23a9ebd0c7a9e3b299a9cce1e0a9c3ead9a9aaf02aa99d0106a96ca93aa928a30ba8fc3611a8f4eb5aa8ed94eca8e0c061a8dbcff3a8c91a94a8beaeefa8ac75b0a8a83ea4a8a60a17a88d50d4a886bfa7a883e3b4a87b778ea870a461a84c62e2a8491373a83e3d68a82c89bda8085814a80442e8a7fd889fa7f86c30a7f55faaa7f2aec2a7d657f2a7afa850a7a5e07ba7a3abfba7a3a3dca7873b05a786518aa77db8c7a7719fc6a74674a6a7352dc1a729574da723bf77a7235afba721479da7196fe2a7070867a6faecd8a6df274ea6b6a5f1a6a9a51fa69daf5f
  | 7, 63 => 0xae8e34e4ae874a1cae75a6c4ae5142bbae4fac10ae4c15e2ae45eeb5ae1a4cecae107fabadff3758adf95653adf0f6c9ade4b4a7adcd7a96adc37cfeadb1c953adaef33fadadded1adada123ad796307ad74bff1ad7136f2ad5865c3ad4c798ead279032ad1ddff7ad0ec9a4acf0d493acec6bcbace9b4e6ace00ad8acdc9b8cacd6b722acacf557ac9ab39cac816500ac420587ac22da5bac204dcdac203c81ac00b399abf6245aabf57c27abeecd01abe87468abd25109abb74596ab9d80beab99d814ab904418ab7c758eab6de97aab4715ecaaf8991faaf492d8aaf467d0aadbfceaaac3bdf5aabfbf71aab06ad8aaa88c2faa77cd1daa6ee141aa6ea393
  | 7, 64 => 0xb3036409b3018119b2ef7464b2ef6f59b2d807abb2c659bcb2a00218b29c45dcb29c2d66b293f8d1b28c74f6b286e657b25d7941b245b0cab2257280b2235e6bb2184271b1b3c9dfb184315eb179e5ceb15e4921b1574ad0b120c42db0dace8eb0c0e8d8b0b4b636b0aad46eb09a7092b09811ebb091116eb08d9dcdb075b49db06738bcb049d007b046d4d7b02eec86b015b7e2b00e0024b0017faeb00085c2affee635affcb37cafe8dc11afe617d0afd9b12cafb564efaf976aedaf969ba2af957413af868080af782273af6ebed4af69a692af5e1b40af2bc6ccaf265e6caf207314af0b34beaef30d82aee1025faecf2992aeb2e089aeb25c87aea56649
  | 7, 65 => 0xb80f5d1eb80ba03db7fc5a3bb7eeb341b7ea03f4b7e82a09b7dd1192b7d21d84b79e1847b79d507fb7960241b77c62adb7794bf6b762289fb7570767b7401fceb73161e9b72f0505b6e1d3c8b6da135eb6c61f12b69bf71bb699d362b69750a4b657f013b656b343b655eaefb647c416b625541db617b6f6b5bdd181b5a58d2cb599be7ab58e6b42b58cf1c8b56ec546b55f2745b552f448b54a069cb53ef404b52f6f75b51123deb4dc7e45b4b698e2b477c419b4659c05b45b8616b4516995b4477a50b4234a8db3e91717b3cfe120b3b66a8bb38b3f03b3837fb6b37acf75b3760bf8b3653950b35f45bbb315d49bb31462afb30d13e0b30bdf17b30b1281
  | 7, 66 => 0xbbc0f54abbbe7937bba91642bba4a7eabb9f1d75bb97fa01bb8ef5bdbb4b8534bb336831bb2650b0bb1dd7fbbb06e89dbb03f3fabaeba987bae3712ebadf55bebada3b80bad8314cbac99e88bab4727abaa572a2ba9fb1faba9a67d7ba9440aaba7893f5ba6ddb7aba4e4cb7ba2e25deba23fd63ba170c41ba11faf3ba0e68efba04a7adba03b87db9f76d0cb9e7438cb9c457a7b9baac04b9b6080bb9ae318bb9a8cac8b99d3d11b99d27a8b99af04fb98347cab982784bb97f0a62b9696c47b9631774b950034fb94a44a9b93a9098b93125a8b8efbf37b8db3bf4b8da2fc6b8d8bb8cb8ad8c6db890b735b8708521b850e471b84f058eb84b7861b81cdd1e
  | 7, 67 => 0xc05fc7b2c02c8fd9c026b599c021bcacc007e879c004524bbff4c47abfe74eaebfca87d6bfad74c4bfaa4a25bf86183ebf805eccbf693b93bf66afc4bf5cf432bf56f8c6bf248755bf22b811bf0f2be3bee422fabedc8998bed4d7c2bea86ac4bea3e98abea1a6e7be9f70fabe902c35be652475be03a66ebdf9a702bddadd69bdd28353bd9c51d3bd5c7668bd59c2c5bd51bc68bd507498bd43a53dbd378351bd2d4446bd1f87f7bd142bd4bce96a26bce8f9c5bcdff0fdbcdaa26cbc96a0b1bc893cf5bc855bd4bc7fb918bc7b517abc62d81cbc5fc186bc54ee29bc4e2a99bc481dc2bc33271abc298cc4bc02fba9bbe4cb95bbded148bbd2514abbce6b82
  | 7, 68 => 0xc5097e0ec5039174c4fc9e63c4fbcca7c4bed716c48b5772c45e037ac45a0a90c4576dffc44d3d69c41dcd7bc41d89bec41d408cc3fe532dc3f50f33c3d922c8c3c86cccc3a69472c3a65517c3753fb4c359eadac34f09c8c34bd915c33e0831c322a26bc30795b6c2ddf6c8c2d474bfc2c0c9c1c2aa1670c29de9ffc29ab5b4c29629c8c2948e24c28e5596c25daa37c253846cc248c99cc243d1b1c224a190c213fe34c1d263cbc1d20ab5c1bb3339c1bb083ec180788fc176fd74c16eae9ec169a7a0c15f75d3c15555dac11397d2c10d53d7c0df4715c0db84d1c0c3705dc0c25197c0a829d7c094d1f1c0943bc9c091d8acc072ccddc06a576dc05fca4b
  | 7, 69 => 0xc9332bc2c91c0168c90b667ac8fa2613c8f6461cc8e7ae2ec8e72381c8df4e63c8ddb3fac8cb8eb5c8a3a621c898f44fc87c4895c874f344c85fbe9fc84db770c84d55bcc849eba8c84306fbc84229b9c8298169c8245490c821ee74c8128bcac7f4a787c7f48b42c7adceb9c7ac0892c76c29f0c7694a89c73c81c1c731c323c714e4aac7141167c69c640dc66f5291c66c1ee5c6658057c66519b2c663f8d4c66009d1c658014dc655dc83c6303997c6176153c5f53125c5d1553bc5d0db4bc5cb6537c5c1b210c5a6840dc57fc14cc57c9a58c5749549c56a1353c569ffc6c5669ebdc562e19ec54abfefc5432a03c536d22ac535b83ac519cf29c510b319
  | 7, 70 => 0xcdd66c68cdd23a04cdc18071cdbdae7bcdb715f2cd8274fbcd769a37cd50366acd3d1c1fccf00c4fccee1349ccde8d19ccd76785cc861f15cc6b1d79cc6a05dacc5e6ac7cc5ca649cc58075fcc53e2c6cc52a440cc4b9bd8cc2be02acc237d25cc126725cc0a8aa0cbf0811fcbd46a33cbb5429ecb979a97cb9629e1cb80f96bcb52247ccb468ef9cb349801caf23b7fcae7a251cac9582ecac95690cabe2c2bcaa90f5fca9950afca88f313ca777207ca76a156ca4c5e03ca3f776aca32d639ca292f5eca18766eca0dd403c9f6c915c9c9e16ec9b17cf8c9ae31fac9ad1b00c9a00e5dc989bdcbc984462ac9762ae7c974b354c95b1a9dc941e540c939396d
  | 7, 71 => 0xd3a555abd39eec29d3997ff6d39604a5d390ac3ad38fe993d37d6517d36a6ce2d3299048d3290dd1d31176bbd30a0c5dd3028b6dd2dc2eadd2b37aa2d2ac9cd6d275577bd2598addd24b6d49d24558f5d22e620ad203ce62d1f4f67fd1e9c862d1e3e0d7d1b1e0c6d1985749d197a0a9d18e0737d18bc4f2d16ca0bed157d003d14d797ed108ecb9d0c12468d0721210d06f0e94d06a359dd069f826d0654d0ad051053dd035e6b1d0322ea0d02b6f52d0001dd9cffc90accff609b7cff39e43cfeff5a4cf994254cf76a81acf6ca373cf6b734bcf48a45fcf3e6be8cf25d727cecaf6d8cec770f4cec33766ce77375dce513842ce42b6ffce361821ce07033a
  | 7, 72 => 0xd8ac4023d8aaf83ed89b18fdd877ba5dd86f0841d869b9c9d85ea5c4d84a3b1fd844b6bbd81aec1ad80e38fad7f56e8fd7e64eb4d7c6b0e5d7c3a15ed7b9cd23d7b826f8d7a7fffad799f345d79866f9d77ba021d7749081d73f0427d7396342d70c5dd5d6fed270d6ba94ced6a19025d69eb6ddd69e2602d69661b9d6879c3dd6363344d6298c97d61bb0ecd60ecbabd600bdb2d5fe0fffd5fa2bd0d59c9878d597be5cd5897524d5775c23d57660ffd5684274d541b462d512ac43d50e6999d50dd019d509142ad4fe8f5ed4f6c972d4f616a9d4dbf05dd4d1b38dd4ad8beed49f4226d466f399d461f832d447b8fcd40806fed3f69620d3eac63ed3c3f650
  | 7, 73 => 0xde2d49a6de1ec1d8de16e76bddd3f798dda720dcdd81fc8fdd81a5e3dd7ed320dd7ae0b7dd7855b2dd74530fdd46c8ebdd1ac32bdd17be95dcf74073dcd78abddcb4a55ddc87f3d7dc807655dc7e4a34dc6fef61dc206b02dc0dac5edbff6fcddbfe55b4dbf4d552dbf2d4fadbd5aa4adbcee5c6dbaf6b78db991c59db9346ecdb786179db7792badb631d51db46ec14db3dab48db0a28acdaf3b57ddae18b3ddadb8219dad3c4a1da904fcfda6a175ada52458dda40191eda04ce87da006c77d9fe2073d9f481a9d9dc508ad971c338d9589d7ad95280e3d94bd777d942453dd92f3774d9006ff5d8fee32bd8fb62b2d8e5dde9d8d6a2f1d8c624d8d8bcfe61
  | 7, 74 => 0xe22dbc67e1fcafc0e1ef8d84e1edd638e1d89bede1d241a2e1ccc9f0e1c70e51e1c39079e1bfa1a3e1bc70cce18aa968e16312f0e156059ae1510ecfe14a97bbe144689ee13682dae132bc08e113c9bce0fe7b53e0f1d4cbe0d36f7fe0b09b04e0b04a27e0ad794de0a9ccc6e0a750b3e07d4492e06a5958e06580c6e046e811e01f1c9be01bdccce0097fd4dfefa001dfee5760dfe8ff97dfbc8557dfb528a9dfb307ffdf8e4f54df719a2bdf62f3e4df461981df341af3df0bc77bdef20dd7deecb9e5dee2db6edee1bcbcded9a5c0dea868e3de7c9c3dde77fe35de740801de6b4fc7de65f285de52f8c3de4beef0de4be43fde498400de38dacbde2ff0ee
  | 7, 75 => 0xe81eb0fee7e4bb1ee7d93194e7a72879e79b941be7966e51e7772d12e76b9168e75621b1e750588be73ea4e0e7311744e7303527e73028ffe7231c23e6f82e66e6f19e83e6cd464be6c981ace6a2ac3ae66de3c2e65cdddbe65bcfc9e65b8ca2e658dbaae6527f1ce6424488e629fa15e618c700e5f48e14e5cbef82e5c8ba10e58c9d45e5419833e538e092e51e1d94e51b34d6e50cd6afe5014eb5e4f6fbeae4d0262ae49f4b41e496fc03e4966ad9e4718f5de44176ece4267740e4249cb1e4193ef5e403bc8be3e9e451e3e8c59de3e4be1ae3cf07c3e3b79e65e385827ee380c97ce361fc79e350d56fe33d20d8e322c6cce25397c4e24fc958e24693aa
  | 7, 76 => 0xedf00c4cedde3779edcc1533edb1d5fded7c66f3ed741d94ed68eae8ed550a33ed49bac6ed1470d3ecbf265eecb9f0f8ecb5f0b0ecadb208eca6d280eca32f16eca203b1ec7cbf81ec3acd0eec28b71fec1d97a3ebd42bbcebc19d8eebb11d6beba78bc6eb9b25eceb912d01eb6ff267eb6286bfeb4f51c4eb44c916eb4402fdeb130d76eaff3920eaae6010ea94cd85ea5edef2ea5bdde3ea51b237ea3ee772ea3dbd2fea1decfbea1de709ea18eaebe9f9654ae9efb801e9dffeade9cbb279e98eee84e9623ff8e94e6283e94a1a0fe9496f94e948406ee9459268e9297d9be924769de916aa96e9028d04e8ff8273e8c062c6e8a36cdae8981353e84d8b5b
  | 7, 77 => 0xf3bec4a9f3b343d2f38cb6a2f37e4c30f353c15ff34b22e2f329b74df3225172f314570af2f12d3af27eb12af260ea44f25b3195f251fbe7f231b483f2216c01f2131221f2071c74f1f0545cf1dbe11bf18c0397f170a5a7f160e447f160a699f1582262f153decff1309fb4f11e001bf109b5c5f100029ef0e4bccef0b5fcbef0a08232f075a3ebf06e16acf06b9fb5f064b9c2f05c1089f052fa9ff04b34c7f02ee2e4effceac0effcad12eff11734efe2c67cefb22faaef92999def8b8df7ef7bb3f7ef5bda4cef530c3aef4e9fadef42bf9eeee2d36ceecbcf91ee87b7c3ee7e21cdee68ba5cee60f2f9ee4f24f1ee34b54eee1ff7aaee16ad59ee0296c1
  | 7, 78 => 0xfa3ed711fa2e20dcfa0027f2f9d70e69f9a7ba1af97de23bf9668e02f9554771f94f7492f90d3a59f8ffd0fff8f32ff6f8e79b25f88a671ef867a278f8616272f8503ce3f83cc18df833007bf82e5cddf829c355f800a002f7bbca91f7b0d8b4f7a96e07f7a149c7f76640f4f7453e28f72ea41df72c37ccf717e99bf6d47a6ff6c76825f6b740b5f6b386f9f6a6a523f6a64c5af661c4e5f64041a9f626349af623077af5e39101f5d7a13df5d69462f5ac2046f5a72474f5a176cbf57732ebf524d58ef509baccf500423cf4eeb402f4d0400ef4ba3380f4b69cd8f4717c50f4515389f4274364f4165457f3f121d8f3e66821f3d1834df3cb5b76f3c4f469
  | 7, 79 => 0xfff43f92ffcfc949ffc907f7ffc4caf1ffaa1c45ff92b12cff555db4ff48690dff46578cff450b1afee0b3bffedd3cb7fed98d63fe971ab2fe4bb2a3fe270ac7fdf4a2a0fddbfb39fdaefc54fda791f6fda05b2ffd90378cfd8b2ebafd86c575fd5d18e5fd4dbbcdfd3a276cfd2431e3fd044eb3fcf71076fce86f51fcbedbcdfc813e75fc4d3611fbff74f6fbc34138fb50f6a5fb471c14fb1de1e5faa54c44fa7de6bdfa68605efa5a7904
  | 8, 0 => 0x21cba4502094bb50201783f02000b0501f5c96901f2a8b301f0461b01e1abb601dfe0b301da593901d5768d01c2557f01bb212201b19fba01ad167a019be8840196e9b5018d4b1f01849d3401817df10177fdf4017777ea01737d88016912330167dd250167c2670153490b015328a7013d3e2f01294f410124d3c4011f7f430118105d0103cda000ff164c00f562e600e8b99200dcfa1700d64fc300c5aea200b7c3a000b5f3af00b1f14b00a6cdee00a1ff93009a8e140094fbb30075d2d40075283f006f22b9006c13b8006a9373005221be00514b68003bbc38002bdb6f002a7f52001b4e8800158ebc0015477b001528ba0010041b00020aeb0001944d
  | 8, 1 => 0x46268ba045988e3045120c3044872a20432d1ff042aef13041054ae040ad53d04095a070408974203f53a5403e863b503e367ec03e0152903d7335a03ba7d6f03b61fe803ae081c03ad58cf03a7a7ad03a37ba403a212050391a33d037c31490369850f036514f10362693703585d00034a4d6c033cae090337b3c203328cb0032a86ae03261c6a02ec863602ea224602e85e8902e42d5302e123bd02d72c2d02c4fbd302c2793e02b4ffcd02915d78028e484802876443028258c5027cd0c0026a97cd0265ec620263b404025fe3ce025e2f94024e078f02463e470245bf83023eae8e023e05cb023ae1b60231cf82022e3e76022cbbd002292a6302210919
  | 8, 2 => 0x6d1977a06d133fa06c1173b069d20e7069c12c006984ee5069646980694c2350692c1f1068e6bdc068822fa0683e8ed06819e7f067dbb270674bcee065911f106462c53064471a20630021d062e4770062572410620bd3c06130e2d0608b07505f1ab8205e18f2305dba0bf05d7f35005d69d7305c6c8a205c078cc05c04de005ba7cd205b2eac505ab6a7705a76c6b05a6a13405a459c10594ed890587bf820584bedf05528703054fc44f0540b9d7053b2ce1053750000532d237052b6c9f052a113b051e1c3e05171c2705034e7004f63fa404eb183904e0789504dbe96b04d064d104a8a2c004a0596104966e6e048a299b047839ce04715e16046b0ddc
  | 8, 3 => 0x8eba42008cb9ce108c04d1d08bbf14708b0b6f308aa365408a16c10089d6fa7088ec9d508896a0408858aae08827872087435a4086dc1dd085c06370857f1fe0844ee510835910108309e65082e84e9081ca88e081c5774081c4a80081644b70815db4b0814753607fcf0cb07f9ac4007f8a01807f258f007ed120207e8ed1d07e4b85007e4316807c6446507bcd57e07a1618d0798e53007989a1707983db60790c065078b5b9f077f0cba076e1d4007662b92075ebb90075de45e075d3abb0755ab1a0750f5920749dc2007474283073adddd073325e00727a70b0725a92a071587e3070b6e27070b1df306f8351a06f2616c06ef21dc06eac70a06e88d13
  | 8, 4 => 0xae9bdcf0ae61b950acc9fe20ac7476f0aac939e0aa610780a9cd3050a89011e0a88d9b00a75aa570a726b810a6f545e0a6bb7f90a6163d80a58f8360a51d1c70a4a18090a49702a0a3a77c00a3643350a337cee0a2632930a200d4a0a1fb6910a1c92630a1c88f40a0eeb570a065f9c0a06115d0a01adfb09f8490309f44a2c09efeca509e6994609c8d28f09c7715e09c75f1409bde8e109bb585509baeccb09b8373309b69bbc09acb38409aac3a909998ac60998160909980d660993718c09928e63098a3f7e098a34cd097a53e009772b59096b9a34096465950963383d095b18e8095537f9093c43a6093490ca093205e6090c872e0907828d08efcf51
  | 8, 5 => 0xd2b47560d262d600d24a1b80d228ef00d1a20270d16ec7b0d0b1a7e0d045b610cff53ec0cfdf2310cec82440ce7c46d0ce3c3a10cda57470cccc9d00cbe383c0cbb9b490cb847940cb777fc0cb2e1170c9ec05a0c9d7da80c9328990c84abcd0c62588a0c4e99400c4d96010c400fa10c3d1e550c3025590c2e5bf60c2d49360c2abca80c2a60540c1efc320c11c00d0c0377460c0116e80bfe8c500bf453420be81d540bd00f4f0bc626220bb355150ba99a120ba8a9e60b8b43320b7e8eae0b68015b0b66943c0b62bf8a0b5d6d290b52b02c0b3d9dfa0b39b2ba0b3720f50b32932f0b2284d00b1a12800b02cd3e0afdbf1a0af9246a0af1588d0af03816
  | 8, 6 => 0xf5f71c60f5e8c8c0f5537790f5308c70f4a059d0f44beaf0f2df1870f27162b0f230ea80f110da10f0da4110f0c376b0ef75c5d0ef2837c0ef252a50eef04150eee4d190edb91060ed6b9670ecb04f00ecadccd0eb8d46c0eb6a7880ea816720ea73fa40ea3ea0b0ea0523d0e9e97020e923e9f0e68f5ce0e674a830e6251460e61175a0e4e5cfa0e499dbe0e48a2400e488cb60e4468b30e347d2b0e2752e00e116f0b0dec39d90ddf8d640ddd55340dcd87ad0db23d760dad92050da490920da117dc0d93978b0d8c40140d876c100d78cd7f0d7572e00d7540c50d753a510d52fdb80d4b6ee40d4aae5a0d45babf0d4137e10d3b05d00d37e10b0d37803a
  | 8, 7 => 0x1182c6e91168ceb311685c2d1166f5801161d8ab11601d0c114c958f11411dee113faab9113e45f3113b8274113a2c5811305f01112aed9c11249ff21113f65a10f945ef10e3190a10de1c5310d45c4e10c7913810c3a54210be85d610aa1e0810a3a3b610a00330109959ad108a4e0810767dca1071ae6310680d831063382110581cfd1052b9a510511973104f07f2104dd56b10494ce710426688103cefc11032673e102d4215101d6ca1101cf310101c7e1a10188a24101579e9100e76b81005757b1002bbf40ff89e210fdef6a90fd907f30fd4ceaf0fcaacf10fc5d7a80fbd07ed0fbc02d30fb89c5c0fa612270f8e768b0f8b94250f82914e0f74156d
  | 8, 8 => 0x141f8fdd141788d21413ce6814111a5413fda56313f66d0713f5deeb13eb65cf13eb233113d8573d13d4a95c13caf6e413c771a413b0e16513a83c361387e635138269551378df05136fa9de13648add13509d4d13151db11304a5731300569312f4522e12e68d8012d88d1712cff07412ccd1f612bd899212b38f4b12a130611288b046128177ed126ac74e12694d841267c0bc12614bf71245fb45124215da123d807b123727b51231c29f1224bd921222b14c1220fa0f120b64621202b50d11fcd7d011eca3c611e861ff11d2c93e11d1234711cd652311c9fc5911bf4af811b827fc11ac345011ac190511a9eaa411a074bb119a20571194d57e1189a683
  | 8, 9 => 0x16beecf916a0d74d168319a41682538b167b9a00166c2970166975831663e41816515e04164eac921624b25316225f78161b60761619d063160f3fdc1602051b15ffc31f15dcc76215c06d8315b8510b15b7df5115b1863715af57f6159b4cde159a32591594b454158879eb157ec302156cde1315653d68155fe4161543b35715413edf1537b5d81536e3d715303b88152ce0e9152b30cc15242337151cba4714f1d2d314ee02c914bd6c8f14b7c4bd14b3581114ad80cc14a244ee149c69bc1498a73014898e7314882b8d148690fc1483e2f6147bc008147b8ba71473ccfd146907d91462c72b144f109a144cfe06144684b114393080143425e6142c9223
  | 8, 10 => 0x18f4153718e8a10118d259ed18bab78118b64d8818b26e2218ada29c188cb69a18880b5418859ac218829a49187c9d131873cc2b186d4e27186715cb18667b3018643b4918630996185ae160184d9ca2184cfa10184bb087182cf957182626ca1822e6801815829318121d2a180f157b180a8465180455481801cab517fb506317ec8ed517e9ac5617e17fa417de0c0117d900ce17d7e35617be67fd17be144d17bc30be17aef381179fb6b517919cb61790f6501783d36c177712ae1773f915177222661769b970176707ad1761da671731d50b1723e1991723715417207b5f1714a0de170c7bfa170706f516e9664816e119ae16d87f1216c885cc16c3b632
  | 8, 11 => 0x1b3468081b2f67c21b2346a61b223db61b1bab4b1af080381ae1d92a1adb9ef91ad3e37a1ad3a8a81ac426e21ac1f84a1aa4d6b21a9a638c1a939d131a8f68e41a8e325d1a8725c91a7cb64b1a76b50e1a6d03dc1a69fa301a64d3db1a4e11821a4d42c61a387c8e1a2977e91a28899f1a21e9231a1a9d8a1a0d62c91a0cf00c1a0b3bf81a0a201f1a0397ba19fd36f719f1274919edd2a919ed676819eb3c2e19dee4d419bfcef819af8a1619aebf8e19a5d93919a2c28d1995abff19729319196ba5f4196926bf1968ee0f195e48381950b39e19353b5719339b04191c8807190f75d9190931fb190801dd190458731903c5b218fdf4bf18f8e44c18f4e10a
  | 8, 12 => 0x1d7fe65b1d74a1c81d7005111d6994791d64beba1d639bdf1d59b1c81d5464d21d4a75291d4737eb1d42c60e1d4246241d21a7d71d1dea9b1d1a31a91d0441fa1cf457251cd564d81cd085021ccf47fd1cbc6c011cb8e6d31c9ec2491c9b42bd1c9476741c8d2d2f1c87d60a1c84dc4b1c7b0e811c6b45051c4af4a41c3bd1d81c28ff921c1d7ad81c1a73291c16ed3c1c15193c1c0b59e21c0b04be1c06ee511c0377111bf318101bf211751bedda661bcd0d511bc773fd1bb8628c1bb3f4791bb008c91ba9074c1ba489871b9b06e31b9a942d1b9843741b8fc3b31b8f4bc21b899f371b84c6201b7d389d1b6f357f1b67bfdb1b5aa7ce1b4f6c781b37ff5c
  | 8, 13 => 0x20ad5c2620ad2d6920a3bc4a206fc0bb205e4a9120592f39204cfb9c2031b961202dc1b020213237200ec126200a488f1ff831f81fdf9d341fd697401fcef5c61fc888f61fc7ddc21fc1b3651fa5f1db1f9ec4271f9242a21f904b671f72ec041f55407f1f0fd3db1f0f8eae1ef0c1561ee73b371ed268751ece49521ec9cf131ec4a9d01ebf69861ebe33691ebc9cbe1eb906901eb1f0a11ea6d37a1e9a33da1e99a55e1e82e74f1e79df6f1e722f861e67dfb21e64637b1e6428a71e5154d21e4967321e43da3c1e2f7dc81e20b1501e1a80d01e0a2a3c1e0807f01dfe918a1df954211df5c4f81df475cd1df074b11dcaaf271db3a8cf1d8f6fe31d85118e
  | 8, 14 => 0x22f0980f22ef294222b12ef022b0f35f22ab2e67228af0f02285331f2282cf1e2267088322613980225dc95c225b12962251961622495eeb223860cf22354736222d969822272e9b222383cc221bc88a21fcfb2321f5914321effb5b21eacde321e6d67c21c06e8b21bcd31721b7c61321b1d7ec21b0e16321ac538f21aab46921a9111e219d5fd7218b25cd21896b8b21883b57217cc89b21701c68216c8d122167b59a21677a512161cccc215dadb0214d3e85212d05b62129344021179081211073f12110166e20fd85e620f1091e20edc69120e8a09620e5768320dc7ec920db1e8420d073c820cb0c8a20c7e82520be42c120ba470820b14afe20b0c2b0
  | 8, 15 => 0x25548aea2528a70625243e04250f5fa3250873b425054eeb24fe7fd824fd8cfe24f17fbf24ed098024e80ae124e6504424d03e5224bc32c924af19f824ac043d24a4de90248dc5202487a4202485e17f24838811247ef00c24795484246a0b8a24606497244e95f324427dee2440ecaf242b8f72242a74e02416a4f824101c9323e95a4623e4a5c223d4986c23c398ee23c1a17623bc7d1623aa133923898a58237b121b2378032f2377b35423715109236e99e9236bbe41236acd1123669fec23602ca3235e359b2351be54234d11e72348ff7e2343251b23402399233b379c23290ce02328007f2310dd4c230e1b96230d2e4e22fd8e9822fc7e2c22f240da
  | 8, 16 => 0x27e7187a27e4949d27dffca227d5d5d927d440e527d39cdf27c7a83c27bf8f0327bab75727b24e5c27a9091a279dd7492795cb0627819342277e372b277103b52762f40a27545d2c274e7b502745cebd274434fe2726dd472716ed902716b42b271695c6270efc602708e7c926fc6c6126f8a19726f2b4a426ea4db326e2372a26cb8d7f26c6e0a026c65b7f26afe2d72690405b268e2ccc2688c21e2684a7a426815ae42676229b2664a127265d854f265991952651e9af262a5f0c26287889262615ab2616ba0025ff754525f071c825ee6d7c25e58f8b25d9559625c5d19325be73b925b5e1cc259565192584251a257d279f2573543325613c15255eaa50
  | 8, 17 => 0x2abdcfd72abcc0e92aa950482aa17b532a9fa6c72a9eb5712a9cb8fe2a9afe612a94c9a62a8a9a502a72f3ea2a71985b2a7096fe2a42c7c22a3fb0b22a339e292a20277c2a04e3a429ff7a7129f4da5529f0ed3929ef5e8729e29d9d29d6899c29d3ab3129d0dccf29b9a49129b0fed9297f818a297cc0d429727d86296f0604295fe898294c541b29426d3a292f52cf292cb8d42909dd8628f2496d28f1adf228e7ebbd28e07b2128dbb72b28d817df28d5fd9028c58b6928c2f8ab28b4229e28a1aa32289b6973289af2a728992b9b288c53202885da4d287af3cd28549464284623982841347c282e0aca282820752820b68c2815b2f3280c71cc27f37ed3
  | 8, 18 => 0x2d4972222d4190d42d26ddaf2d1ffc442d12e4372d0ddbb92d0b08af2d04fc792cf08abe2ceadc5b2cce99222cbfb75d2ca704e52ca651be2ca5acfa2ca409f32c93db622c9342cf2c8f822d2c8b88b02c8995d12c83ce3e2c6bb6642c657e4d2c60eef42c5d131b2c57969d2c44408c2c36818a2c2a2cfb2c1bc7512c13df762c1329fb2bec35582be878d22bc47ef42b9cb09e2b9935a12b93415e2b8f9bf62b74cc1f2b73ff2a2b6d142c2b6807e82b45d2c92b3fe4db2b3861da2b32ee6b2b32a9b92b3290202b3207362b12a13d2b031b7f2afbe5a92aea02122ae4f0a72ae3339f2adb7ff12ada82fe2ad101ba2aca669f2ac831642ac0f2712abf74ef
  | 8, 19 => 0x2ff39f242ff3851c2ff00c9c2fd90f922fd73f152fd2566c2fd211ba2fce01192fc3e9742fa0d4092f9ebac62f7bf0082f6d418b2f6cf3022f5f7c7a2f5be2d42f540be42f3d7c162f355af92f33f4072f2ed0602f272ba32f244e602f10298d2ef413452ec5bbf92ec08cac2ebe333b2ea7d59d2ea65c0f2ea3657f2ea2a0952ea15e5e2e9326c12e91ec2b2e8c2df02e73ac012e6a76532e24ff192e1d68462e1add622e11824d2e09266c2dffefc02dfc3e5e2de8954b2ddbe4da2ddb02bd2dd5e4112dcd56b82dc19aa32db5cc462db095eb2db004332da2fbfc2d9ff2762d9502332d91f4ea2d8814f02d8214cf2d80413f2d6e90942d66646d2d4f25ed
  | 8, 20 => 0x327adc3a3246de7e323b48443227f8ec3227956c322712c13214841a320cd6f232041a0a31f3ad7631de7f3631da4a5f31ce712d31c2bc0d31bfd8e031bc8b7331ad89a531a7c964318aecc031733c2631703419316f288b316e3c87315d4187315ba03c3158840e3145f5c5312e3649311747683107d3ae3101cbe930f03ea630ec4ec230e763cc30e32de130dd2abe30da716d30ba500e30b3343630b2695f30b123c530ac10c230a400c8309ea07d308ead5a308a5d18307c57413079da8730797d6f30703682305f895a30452eee303fb69e303eb061303d5d1e3037a38030377804303247ff3031eebc3026c643301e66723019c17f3005964b2ffeb4ed
  | 8, 21 => 0x34c23ad034b3dda734aeaf2434ab996b348ee9a3348c4fcc347d6144347d1560347357c0346f9962345c48993457b94234484942343dea97342f6268342d977e342645cf342530be341d24bb3410bb3c3403b3df34025e4933e2398a33e033d933dd0f0433dbc03533da17dd33d3bf6c33ca00a933bd2afa33bc722d33b8069c33b2c29e33aeba2133a9dcf0339d705e339a56c5338e835d338c9ad2338bf273338929b933725b2e335a9b0e3349cfb73346ce2533416aec333bd7a83330b44b3330a97e33241c843315370c330fc3f8330f8d2f3309299432f2692c32dfb21b32d2ea8232b9aa9632ac8e8132a56cb8329e64c2328aacd0328a41c8327e00a7
  | 8, 22 => 0x370846bb36ff0b5836f89ba836f1a5a336eaa6b836dcea5d36d8996e36d4781c36c52b7036c503a936c49faf36b886e036b08ecc36a1b053369528c33688207836817d7636727dff366119b7365b70d2363a4c4c362303d43622fc1e3620a03036193a86361322a235ecda9235ac22d8359ae37e359383b135907712358f846f358ca4a735898d703586bfd735823129357f4fe8357d84c5357c94053577114e35766ebc357521bf3574f6883564cd08355e071f354f7a19353ffe893532e67c35265444351d1b6e35114aa0350d6bf0350939373508ba013504a094350001c734f7fab434f0dedc34ea091634e7353334e6f5c334dae47834cc3d5b34c7ce25
  | 8, 23 => 0x39bddcab39bcfa8e39b7dbe239af25b639a01c70399891be3984f3cd3979c6643977cb6c396c75e43961f9ae394b9ea73933b6a6392e4037391f6c3e39185239390d0b5438f9f1d038f25be838f0f05d38e99df938e4d30138df448338c12eb938b38adf38b318d0389ce87e3899b8e13893beba3888bef2388601c43885f13c3871e40c38583121384f5d42381c18ea380acf4537ff932837f5c88a37f131a537f05d8b37e869b337e7879637e268ea37da135d37c5133e37bea12437af80d537a46220378a07dd37707796376fbfb8376a4f6937577a163745d9213742b16f373e7ec63732472137223166371fff31371be021371b3b97371348f43709d18b
  | 8, 24 => 0x3bf7bdfe3bed0cbb3be9c0583bdce2873bd895893bd863e53bd4c20d3bd2c7233bd23dc43bb1e6e63ba372d43b9957b53b966d8b3b8569a43b80b2973b7ac1603b75d5e83b73c7b23b7354823b6867e93b58f2743b4f395c3b35ec5e3b2b526d3b22fa393b1eb4203b131f3d3b121d303b0efdce3b0d6f793b03c6413b02a7df3af604663aefec363ae491193ada7dae3ada50c23ad913573ad0891e3aa0418d3a9e7ad23a9deb413a8e3d623a8916763a88ac0a3a8574b63a76f85f3a6e9ead3a6372fa3a5526603a4a87f93a46f6ad3a409f3b3a30a3333a2436063a21c9b83a1fbb533a1d94cf3a1aa6c23a092d5b39f7320a39f6ae7939c7801439c38073
  | 8, 25 => 0x3e5ff3683e5b3f753e51fe3b3e48eecb3e398b1a3e26d4a13e1d15c53e11210f3e08d11b3e066e433e03ce203de7a5ba3de6cc3b3dd578533dd368d33dc8296e3dc7adb23dbc8e7c3db3b74d3da22b0c3d964f053d82a3e53d71fd593d6b71c53d56407a3d5625a33d50c24b3d5034583d4fed473d4d12c53d362f9a3d35d18c3d3268653d1d87813d1bf2473d1bd5cb3cfd9b863cfa499c3ceaa2313ce9cb7f3ce8e38d3ce83b323cdcff4f3cc365723cc343e63cb9135a3cb3261f3ca233863c8484b03c836d153c7ebbf73c7ea6153c79d3023c771e663c6ffed23c6680aa3c5fea2a3c5cd0913c4e29063c143fd03c08db7a3c07cd533c01e44b3bfbc27a
  | 8, 26 => 0x40c5460f40b4829840b04b7940a57cea40a4adf940811af0407c02d9406fefa1406d0e8740629383404df2c8404d10fc403de2264039b113402c53574023a0844022c381401f9d7e401cfcdd40195d8e400d9791400633023ffeb17c3ff4952b3ff1a89f3fda44683fd7b3f33fd7025b3fd6f7be3fd6362b3fc6f07c3fbf97843fac754d3faa646c3f9e60df3f98e58c3f9821ac3f96f1e83f8f91733f8f22333f8c10453f80d7013f73c5973f6f77243f6ce78c3f643da43f481e993f36e8fe3f31c00a3ef2fa793ef2c9303ee5ae703eda560f3ec9a6543ec859d03ec83e793ec656b03eb4a3053ead84ac3ea86d683e9b65fe3e8e86523e7e76dc3e643e1b
  | 8, 27 => 0x43174b9442fdd7f242fc64db42fa814c42f9159c42f8fcf742f6c10242f3bd6442de074342d08c1b42bfc82842ab055442a7148942a5c7fd429bb6704299e40042962a98428da62d428d990b42856e2f427802db4250bf12424c735b4243bcdb423d61d54216cfa042142ec94204231041ffcce741f7750c41f3e00d41e4b60441d8b4fd41d88ea441cbbd8141c0597941b3797141b2a20341a684c641a3a00241a26cad41a234a6419b50d5419ab8da4197cdb141961dc84193eb2041814b06417604ab415b92064156ee594151166e412864fa411a0b5b4111d70e410f888f4109870e40fdf0b840f5292d40f38afa40f3858540efc5d540eb971d40e06b1a
  | 8, 28 => 0x460ff5ab45f8474945f6487b45f572e345ee74d145e0461f45d65e5d45d6238945bd00e645bc90da45b5059c459ded53457ce102455bf93f452d43c6452b15804525a3b145256a4c450ed7bd45016ac544e7436044e42b4844e429c744e3171544dd0f7044d8b91544d596c144d0c9c644bf6ebc44b4a9aa44b0b53e44a5ff134499311f448b58424488eff64470b543445bc9f6445996fa445383ff442f7275442a94ad441bb5554402555543ff470e43f9671443f8662a43f7ffb843e12dec43db19c243bdd24743a70ae543a4a4f943a1de0c4391a6dc437f917b43757d524371c33a436e1e45436a321643631e774362f8d9434d0023433b84804321ad44
  | 8, 29 => 0x48daed0948d8f7b348cfa89248bacd1448ba43fb489de1a8488041ea487fc45e487696554874ef86486b9cc548649c774860daab485391264851f9d2481e4b1e4813b5664812f31c47f7376147dd73a047db388747c1a67747c0936847aac9ba47a969a647999e054798997147987e02478a771e477db19f477294e6476e0a9b475d4fc34759c5fa4749554c473e449e473a6d9247321cd6470b5ddf470935a04702792646f3f1d646e85cc246da15bd46d9577146d2964c46cfadf846c316ae46bfafe046a6417f46a4b7744697f60b469151e1467fb0ed46676c87465a9f2f4659fbd94654eeee4646e00c4641cdb6462fd54b462698db4623f1104623659c
  | 8, 30 => 0x4c2e641b4c2e2dab4c26d9e64bffd41a4bef9b8c4bbb60d74bb607d94bb522c44bb143a74bafb81c4b9779ef4b78e9b94b70c8a94b6d7f204b6968f34b5a26174b4480574b3d42ff4b3593d04b2e5ca84b2c28164b05b16e4afcfe734afc07e04aeceff34ada0a974ac781234abaf4934ab7124c4aac3dc34a9b92894a98534a4a97a0934a9391874a796b224a586e9f4a4691e54a42435e4a0dff8149fec13649f6a52049eac77149d6f39b49cf421549b6faac49ab4ef249a565b149a376c14998c1a2498c141f498aeb904981322b496ef605496c67ee4962279a495bcfbd4958d15e495488ea49540dd0493bb4dc493b37f74926b47c49236a2e48edca75
  | 8, 31 => 0x4f5a6fd74f5804754f47ef4c4f2308104f1c75a54f1372764edb0d6d4ec91b644ec1ff8c4eb287444eabf50f4ea719c44ea0d3994e93accb4e8890a84e83672f4e7f019a4e5c92b84e4e569c4e4df31c4e4770094e3e5d194e3bdf264e34de6a4e31041e4e2ff7f04e00a80f4df8e7964defa2b84deb64974dbd69f54db2568b4dae62e54da9bab84d94b0db4d9062d04d8c16544d5de9544d3da5184d2829994d2747fb4d20604a4d059a754cdc9c4e4cd7e59f4cd3f7294cc6ddd64cc262eb4cb0bac84c9d082d4c860ed24c8017df4c7f95b24c718ea94c6d77044c6b46624c6887224c587df64c5401904c4d23f34c4c75584c3ef00d4c3bd6744c390425
  | 8, 32 => 0x52368d01522bdadc522087b8521e9de4521c42315219d4cb521992275212764f520cf9db51fbb40751e1ba9751ce90e951be175651b10e59519ef8b7519ccc6c5196fd6d519130d55187493a5184856a51801bb4517e6d1d516b3eb951550a8e512ea0485102fb9f50fcb6f250e833e150e6b94250d1f71b50a4672d50a37433509f82085098de3250941ce8508bf31550816807507c18da5073a025506bc069505c6e2a5047ce8950368b07502b5a0e50265b6f500d7a31500c243c5000758d4ffb40024ffb3acc4fee91e74fc4320d4fc3ed8e4fc18a754fbd409a4fbb3e634fb250234fb187644f9fca184f9e83f44f9af8a84f9a07364f85907a4f83d5dd
  | 8, 33 => 0x555faa91555a14565550171b552fe3e05521ff15551f65455516c0fc55142074550f9dbf55073dee54ec5d8854c82e0654c2f0f554c1122e54b962bc548e179a548cc5b5546c9d13546c261b545d99f1544d9496543fccb45431b23f542983405410031f53fb90b353fa086653f4d85653f2732c53eff53753dc75bd53da1e5353d6fbbf539e2506539b7ecb538f338b538610c85385da58537f34355364dc76535e303a53527409533a385c532867b2531bd4ba5317d33f530dd69552f7c33152f219fd52ec3faf52e66b1b52c589b952bc8da352bc0d8e52b09f4e52a996ea529a3d5e52996d675298a783528bfbb05270ec6c52461d4e5241291c52407c15
  | 8, 34 => 0x57ded54457db40a857d1935d57a3cedb57a28212579f588c5799b2325792d24c578258d05770afcf575a17df575690bd574a3c075745ae39574457715740e3d3573ad0545735e86857355b7e571fecd65710d06856fe237d56f51c3656ca389b56c3759e56c321db56c1223b56abf8c1568b6e5a5688ba325684b0765679d04356713ef95668f1a75664ab2f56590b95565780295632ba655632ba1a5631178d562dfe4a562d23525627632c562341355613ff895609228355eaa36555e7a0d655e6a55955e3586255da718055d9162255d4267755ca845455c7f46e55c1015155beea8155aa5665559feb6a559449ab5591ef9e55825803557784d655733494
  | 8, 35 => 0x5ac8ce915aba40965a9617665a93dd885a910ab55a8dece05a8cba2a5a8024fe5a78383e5a6f97535a69bac65a656b815a6238295a5fa4465a5f5aee5a5f46385a5b59785a565a465a55be6c5a43ec5c5a353bdc5a3263d35a2451cd5a11efc159f1917d59e8d94359e37c0159bd10fd59b5a9a259996562599470e75987b1b759866b6259835aad5963ba4e5955b1f3590fa84a590ba74658fc5c9c58f5fa1458d6963f58c2ef5958b9985758acce9758ab5196589bdd0b5885c35a587fe162587c0b9d5874c9ef5873a4ac586239885861ada558616a2158612ef15858f244583fe08e583c7cc9582c4af05814ae2d580cf400580ce9b057ee4e5757e858de
  | 8, 36 => 0x5dd487655dce3eea5dc113335dc0ffc15daa7c265d85aaf75d7f49765d4337945d017f515cf899ce5ce14e325cd6dd705cc9127c5cc821375c936c375c88adc95c8879075c8704475c7c04cf5c69f5965c66f9d25c51885d5c4b0dda5c46243c5c4617e25c3978eb5c2c90b25c2a3c0c5c2756425c00a2185bef74535be7ee235be7e2d45bdcf10b5bdb091e5bd757465bd63a785bcc1ebb5bc449c05b9966485b8b8df75b806c555b7cd6e85b791fcb5b7300925b72eace5b6e3bba5b6d297d5b60d0295b58120d5b51b5135b4c85035b4a00965b31d5d65b31d5aa5b0c51a75b0886505b0636765b05e16c5afeecff5afa47045aef23a75ae1b1de5acbc433
  | 8, 37 => 0x605c2bfe605007e4603fd012602bde88602585c1602430a36013f455600a3f195ffed7895ff9b8045ff7d54a5fef18d95fd3b84a5fd216745fcd3a315fcaa05a5fbb025f5fa735ad5fa3a1005fa2262d5f98299e5f66e6445f64965d5f6459b65f558e485f4c913f5f411b3d5f32ed555f1e84675f16df6a5f0fe0325f0e680e5f0adf985ee2fc445edf85f55ed788725ed1d7c75ebd59175ebaaa545eb9e3115eb582935ea28c8c5e9e85745e994a8e5e968a025e88f3ec5e6af5ab5e5cd4b65e55cbd85e504a775e2b72c75e1ec6ab5e1d4d6f5e1c8e225e1bed435e1884d25e0276435e0044cb5dff12ad5dfa8dca5df9eb2f5decefd55de10e425dd738f3
  | 8, 38 => 0x639d7a81639165ea6383ad7363636529632ab2b6631863eb6309c98e62e69f6e62e31b1862cf48c762c8401f62c540bf62bc2e5c62adb27b62a9e32262a83b2862a7e740629fb46e628c736e62814ec862789e87627097af625bb09c6257e776625172c6622d0e09622370e0621e838561fa891461eb51f361e35eba61e2833e61d9161e61d5076061c5d6cb61bfce0461a52957618aa724617701a2616a268a61641e7261630ab2615c673d6154095960ff16c560fc232560ecbd6460e8b14d60e5b79460e23b1e60e1c53860dc6d6f60db17aa60db075a60d6c19560c9013760a8e02d609ba71060982dfe6097f3ff609235eb608a602b607e89b76060f5a4
  | 8, 39 => 0x66b21840667ecc4f667cc29c6678cf9a66704cbc6658320f66465403664606fd6641ba76663ee750662be98c6625159d66198fdc66165adf6612010865d1aca265b9d46c65a57b51659df5ab658d85756564da556563e6d9655c4e5a655258d665523a77653c47af653333e9652ada376518ac6e651428256511f95e650c78006505d0a26503354d64fcd5a064fca57d64f589a564ef0a7e64ee663164dcf79564d6e24c64cfe09164c31be464afff9a64a35ca26494341264820c0d6474442b646bcb116467b94a64392b236438425e6437271d642c8254640c34af63fcb5a963eec96a63e8042763d48dc363d3ebe763cc89f763b895f063a9350a639dc48f
  | 8, 40 => 0x6949992d6945e16e693e0e7b690c411468ed3b8668e6746468e5b1bd68e3853468ddca6368c3f13e68badf0d68b413ea68ad589f68a5f36268a25c636898d213689476316890533d688e3dd568832f49687f2e8068621f6e6853cfd26842c31c68377a7468295b1368281c0d68245bfc67f8c41b67d331a267cad92e67c9babe67c3a34567c29ee667bd3c8767bd00ef67a4d13867a2dfce67a29c53679b211f67711b90676056c6674bb4e8674499106741596c6740053e6739e7116732ec6f673184a96727a97e671d2dc8671b33156718af6867105bc16708a6e16706fbbd6700684766fe25e766efd64b66c3539666c18c7966bf7a5766bd31a966b42676
  | 8, 41 => 0x6c0b94776c02aa3c6bf396be6bdec2256bd9cd1b6bc49cf46bb2abab6ba8875c6ba70ca76b8f400a6b6a4c7c6b61f23f6b5a7efc6b5844706b4831856b3cff2d6b3882866b2caeea6b2888a86b26cedb6b1132856b0835066b04fcdc6aefe1a56adc79266ad963c86acd6b4b6ac0491a6abb11d66ab7b2f26ab6e6376aa9d6126aa5ff476a880bda6a842d486a7b2bc26a6d18a06a5a2f8b6a4c9bb76a46b3706a41f26b6a3e4c1b6a2e487d6a20792e6a1feccc6a161b4269ff93ed69e643d869e3c7a569cfb62f69cbe83769c9e54d69c1a55769c1909169be6e3d69a44a65699d812669904ec9698a46ea6986998d6977dba86970de8f69658e996951e5e6
  | 8, 42 => 0x6f1f7e7a6f17f0286f1392b46f0f3c9f6eedc0386edf7c9c6ed4fec26ecb01796ec5e2e46ebac2536eb94dce6e9fdaee6e977bcf6e94266e6e7dfd576e7680e86e75f0736e6ac1d96e6656486e60538e6e5fea3e6e5814f46e4f770e6e3f40b06e3e42946e3511906e09f0ed6e0616f66dde73c06dcbf6bb6daf5ae46dacc3f36d8547626d6d387e6d69adb56d4b48e86d38fa626d29594f6d2306926d1504e36d09945f6cfba4ef6cee2f236ce6f2346cd46e566cd1b2776cd1684b6cd001df6cc8b3356cba37546cb455396caa7df36c939b406c6c4fb86c62464a6c46273f6c41f6f16c4032af6c384fc36c32088f6c2b9fb66c2278c76c219db26c0ecbaf
  | 8, 43 => 0x722abc8f7224da5c720938237207729171fe46de71ee577d71ebea7c71e31a2b71d6898471bb732e71afb552719895e9719816ba71945f4b719290d47168e4f571686d2e71639b6171518ca57148ee7d7147869471427f967134f84b713286a1712cff7f7124adf0712178a5711a10e471085d3970f44ec570f3945670de6bbf70cd5ae470aef9a970a6e663709048be7084376f707dcbb8706ab0a27063ad08706130407049817d703be599703b31e1703a17a170397887701ebbda700149d46fffa1da6fef05cc6fdbad246fd9346f6fd6db2d6fc2e2136fbdf39e6fbc4ec26f924aba6f89930a6f864cba6f68d3336f51af356f48e5af6f43ea976f34f163
  | 8, 44 => 0x75bfedfe75a252a475a0f83b7596bf2d758859847582fe257580a75f75619d9a7554bfd3755497e57549095c7547b37f753b198375204a6d75178c8a74f44fdf74f32bb574f0902f74e4177e74c5a8447487c7d17465eee47465ab2a7447b30d7440dbf1742553ce741ed0f273e927a173e7a55473bf1ed573ae095d73a4843a737e297e737cee6d736c3eab735a8c397357c994734c9f76733bf8fc730b3a7572f9d5fe72ea4f3c72e9d34e72df19eb72deaf9172d87a3472cf0e0e72bc21e472b3f98c72ab5f4f72a8c26572a64171729e8a85729d024a729b2e07728897d97271ae8e7270bd6872508047724dc0dc7244f1a1723329f8722f6230722d359d
  | 8, 45 => 0x797b37ee7976ef16794afd7079138dc07907abe278f067ff78e6a6bc78db4aa878a09b2a789e7b0c789e5d6b789d0a56789587ea788c2ff578792552785ddb127855208b7845ab2b7843f1fd7812840378106e7877fc252477f91bf477eaf89977e425f577b7d2c177ae613577a6ca0577705e467729d7fb77244b057717640677148ac376f1e97176efc7f876d0c1e376c8994b76c683c976bd270e76bbf7e376bb13ec76ba3b3876a6eed276a0925c769aa388768c9e10765f42f5765216767646787f7644f6db764401fc763e9c90763e2c2f7632d82d7629247976188e84761777c476029f3575f83f6675f5621175ebd31b75d6a3d875cc861075c0517e
  | 8, 46 => 0x7d5457447d4a419d7d2cbdb47d2380ed7d15484b7d06f6c87ce4770b7ce0332e7cbcbdab7c9f7e7c7c9dcd717c85f1297c3f68397c3a28e87c309cc97c1ebfe47c15fc2b7c08c4527c03b7e27bf9d4827be2b7bb7bb70f957bb1059d7bac4d1a7b96b0dd7b6d40887b60a2b77b5f89e47b519c3e7b34c5be7b103aa87b0da6547b0959f47af5b6e57aefd7f27ae1f0077addee5f7ad6d7587ac3e1087ab628477a9763ea7a8700af7a868dcb7a7ab2cd7a5ac6337a431c127a2c53b07a29923a7a1015bd7a0ba63979fcc53879fa88e879f15f8f79efc66479ed473979c9d65079c7fcfc79a5d99b799ecfbd7991bd5e798b8d09798ad6a579874c5779865962
  | 8, 47 => 0x81dbb5a881ca25ae81c242f181a74235819b085f81975c2381887dc98172bda2816e7967814773118141735d8128f3f3810e1b86810d862c810a0ec68107c6a08102ce7080fc270080f5558f80f49cee80e9351080d3e7548077f719806b3a6d806943d18064d1ab80458e7c8034c7078032d812803070bd802e29717ff196777fed34977fd996ed7fd4cd3d7fba54f87fb1a60d7f96b0297f853b897f7cb5047f4a638f7f47f8317f4029b37f3ddfc97f348d087f2ae24b7ee404ba7ec9c7b37eb814087e9e811e7e5c45d67e4c27237e3f7baa7e2044c47e1ca08c7e02e1597dc7732a7dbf7a2d7db63a537da26fd37d95d8897d82c4ed7d7890307d6b70b4
  | 8, 48 => 0x860ba2198603620c85fceaf985cb0ab885c3ded685b1d8b385710d8f8566b4048561fd29855d19438545f70e8539c63e8538e1d18521cc8f84fca64e84f3169584da719a84c31d6184a52c1984a013e3846c9eb584639bb8844e798d844831fb8433a65084252ed784135e958405671983fb5bb083cbd3c083b6834783b377ea83b31a7d83a7f4dd838a09cd8387f4038378819c83729cfa836da8d8836ab0b38356ee5f833e4e7983382a7f832c9ee583079e2782d3b15982c9e5be82b0af5c82a09d79828c5298827133d2826c6957826af0a3826a5feb8251606d824c1683824a9267823262d3821e30eb821ad805821660398201726981f1780481e0321c
  | 8, 49 => 0x89d8100489c7447a89beb1d989aa451189a33502899811a589954a14898d508d898c341e8988d4d9897d0b8e896fdfd88952d794894cbb40894b1129894111e1893e62f189383bbd891c294589148cd388ff63c188d0971f88c3bb4f88ba314888a33de788922f798874344c884d023c8821d7258821a1d88820d24188058db587ecfde487eae08487e710f087dd9a2387da811187d42d0387a3d14f879c795487693cd5874f8de98737650587276c6e870eac48870c485c86edf1e986e609ae86d6c94686d3cab686ccca3686c4aaff86b3a82086ac8c48869276028679a09c8653ba99864db4d086474e2586453eb9862b46ce8626ba468620026c860f0b3a
  | 8, 50 => 0x8d557bc78d50d0008d44e0358d43a7848d3e26588d2ab0a88d2239498d1aac758d1423008d13c64d8cdbc65d8cd3bc148cc877118cc2a6038cbd34358cbc091e8cbb8a2b8cb087818c878df08c839dfd8c77d9818c7346a88c5fd6378c488a708c454c438c25ff8a8c1e6e1c8c1200118becfed08bdfb13f8bd6858c8b99d0bb8b8b52fd8b6856918b5988538b55b5f88b5540fa8b542f898b46aa5e8b4376dd8b3126fe8b2f2b7f8b2d69678b239ba38b226ac38b1bf5ca8b116c008afce0bc8af14a148ababb288aba3f9a8aac9c978aa2abe88a7a9db88a75d4be8a446c5e8a42ef508a34ceab8a3359438a1887e18a16177b89fea0b789f714d089dea0d6
  | 8, 51 => 0x91c0585891b813ea91a20013919a9bfd9172a0c3915aa9fb913b811e913864a290fc61a090acb68b90943691908ff19e90887d9f9082041c9073d5f2905404da9051575690366b2a9011ddf5900fd98f8ff3586c8fe272458fe15abd8fd063af8fcea2618fc4fc328fbc12cc8f982cac8f9421c78f8b65ae8f81c10e8f533e868f4cfccb8f46575b8f3bb5a08f2f8aec8ef3dbf38ef1cae28eed07db8ee119808ecc8e8d8ec7b0ec8ebdafca8eb379d28ea07aba8e9f08e78e660d8f8e6302838e597d7b8e3db65b8e3d634f8e3270a98e2c70988e26e5f78e0690ad8e032ec18dbf9f568da220068d9ceb668d9638048d89f9118d8425078d7a6fcb8d7869e6
  | 8, 52 => 0x9553881e954c91e4954a07bc953bf8af95259173952250039513357b94e8795694e4fe1c94e1a5be94e0725894db9f4494d21c7894c2549e94ad2874949b5431949a1183948decc8947b7e3b947320d894726a869437159c94364615940d7334940b259093e69bba93e335d393aaeccd93a98caf938b73e2937dac379375c33a935f5c6d934ff48a934fa89a934f988c934f2dc49340ec7093384e8a93375dec9326608f9313fe1d92fb6e8992f4f3a692f283cf92e1305c92d8ac2392b1350092af6c1e92794a96925d5d2f924673e49241e7f2923619c0922bcb189224490e921230cb9211ec4791fddc5f91f9fa6091d7069f91d6e11c91cf0a4291c6ae2e
  | 8, 53 => 0x98b47a7898ae89d0989b4beb9897bb259880237c98717466985f40bf985eb308984d174e9849e828983b07d3982253af980f33cf97fd7b2297fd301b97a407ed97a1a09b9777f9ee9773f442976f24a6975b1c0c974deec0974a5a399747c874972c512397239ac59709ef3a9709d55197090d1d96f191d896efd95996ed3dd296e3d35496d72ef996d0132196cc220796b2c9b696ad138c96a0877196862c7b967df136967c8c2e966f0e3996542cf3964ecda7964c72dd96305e10962b5712961b1b099613d2a795ed5cd995ead2b195dd264195d6492b95cb9afe95c7433b95c3293a95bff5a595bf0eea95b1345595acb7129589444b95715b209556d2d2
  | 8, 54 => 0x9d0e318e9cee05e09cde43939cc907cd9cc49e159cba57689ca6e6939ca607d99c9253469c8ac0209c853f169c23bc569c1a014b9c17b0f79bf66f999bdd446e9bda98e19bd6b8b59bce994c9bbfa7c09b6c66779b65def89b4ce1d09b4afc509b2d8f419b27740c9b1d57929b1c40bb9b1464e09b0132a19aef66c49acb54ad9a9c46e79a7dfb289a67f3379a5e5fd59a2a8a2d9a23ea2f9a162c899a0f10b199fc8a9f99ea5c2699e41d0399d7fa9099d5576e99d276fc99d0369e99cbf05099c055fc99bfbbbe99a4e5b6999a421e998dcb3799741d419960525f995a61b799596a0699575198995097ba990ffb6b9906515a98fa4f9b98ccc52698bc4368
  | 8, 55 => 0xa1d8853fa1cb7f12a1c53c92a1c22db6a1b60c82a1b5a467a1a56969a13eacb9a1188bf6a10fa3b3a0e1b041a0bef7eda0a58af5a09ce9ada09609f5a093d74aa0936274a0855b69a079a6c4a055dd18a04acc1ea049ea81a03a73ba9ff7dea49feb685f9fbb6b2a9f9aa9279f57ffca9f5527cf9f50e3f29f4f82389f18c4e79eee8b889eea83349ee00c879ed629319ed49fe19ecfb94a9ecf9e789eaf11039ea300e89e9010da9e8f87939e70f0179e7085b29e6f30de9e33d4ec9e2dbe589e2ab8ce9e04d2e49deb9d439de6eb7e9ddec2fc9ddcdb139db1de389d8cb0989d89c3da9d85c3a29d72802a9d717a869d3e8f329d3df8079d1b255a9d14da12
  | 8, 56 => 0xa737afb8a73478a3a73369e3a71aa14fa715035ca70bc487a7005b29a6f68a14a6f188a6a6e118d8a6b517eca6b21cf5a69e8323a697cd48a62eca13a61e8893a61db38fa61c3eeda615ca79a605b30ea5ecad5ca5e6f26ea5d188fba5b498baa5b33928a58e3669a57dc04fa56aa7dba558841ea538d976a53776a2a529ae31a51016fea50247aea4f72c2fa4cdbe58a4c4de98a4b8cafda46d8f74a4394154a40da61fa40d6ea0a3e48885a3db5ae4a3d2d4daa3c2d704a396e22ea379714aa3731f65a36e07d5a33be304a32d150fa325a409a323fad8a317546da2e8c408a2a2a8fda27eb005a26b8c33a22e1886a2159530a20a0e4ea1ed3286a1e53f60
  | 8, 57 => 0xac801181ac7fc3ebac271ffcac157366abf3f036abb61caeab98adabab909ae0ab86d22fab863718ab7a4e5cab6a950cab608a66ab5fff8bab55e55cab5569e4ab1ebdecab1a39a3ab0cd43aab04b8feab015a50aa8aee7aaa4f8b80aa223d91aa130b43aa0e757aaa069b9ea9e57dcaa9c96e00a9c6eaa5a9c34916a9ae3162a94ee138a94d40a5a9310977a9265bc6a912f00aa8ea8a84a8e0c061a8d8a8f5a8c1ccf0a8bb448ba8b2dd9aa8a06e41a88b6535a853b9a3a852be71a84a37dba82101fba815f509a80e8443a7ee34e1a7dcea2da7dc529ba7db6d6fa7d434d8a7b430eda7927308a78141aaa77ff243a77b96aba7752a14a76b4f4da7412d91
  | 8, 58 => 0xb2121b44b1e1b5e2b1dfb20bb19ca599b196e17eb1838f47b1200722b115fb87b0bebcd8b0ad3e14b0a1d2ccb0772feeb042a818b03e1077b03b1c5fb019799db00c731faffbd78daff8b0d9afbd0f4dafa392a4af957413af78aea8af68f7cfaf637f65af552038af2bc6ccaf1f2f82aedd696eaed0f14eaecb74bfaec40f45aeb614adae83badfae796036ae74cd37ae5c865dae4e36c1ae45eeb5ae43e66cae1a2dfcae0bcf42adf473f8aded0bdeadd89541adb8eb0aad7b5cbfad70b361ad5fd5a9ad444677ad3f125fad214a47ad1e6eddad1dd01cad09eef0ad08763cacfe1757acf0c5a2acebc603accfe86cacb85d9eacad9bdbac90c14bac8550d0
  | 8, 59 => 0xb75e0250b74f8610b74634abb73c8f19b73161e9b72f4b60b72b4f5eb70a105cb6fa4032b6e2d1dcb6cca5cab6c2a497b6bfb898b6af85aab6ac176ab69b0e2fb68f4d76b6837379b67e92c9b63e8ff7b62871f1b60754e6b5e3156ab5c668b8b5902909b5726cd7b556d86fb543eb22b4f322d6b4e84545b4e69dffb4cc3a4fb4c7a572b4c1a99bb496bf0cb47d7e64b47cb37fb46b6fb3b4659c05b460a74eb44cc101b4403971b4265a72b419a44bb3e7bf85b3c2339bb3a42efeb37f3becb36d9927b35f22cfb355bf1ab3304ceab32f6acdb318d19fb31427e4b313de72b2e7202eb2b7ac38b2a50143b299699db26a3914b26820fcb2545b82b243a155
  | 8, 60 => 0xbc92af8ebc896e54bc885194bc704831bc5aa8cdbbf2c6b6bbf1e499bbea9803bbc58979bbbffed8bbacb9abbba7b392bb8c94e5bb4d0b29bb49c479bb3afd64bb067030bae53835bad6e899bad3f0c3bac96e3ebac95e98ba6e48f0ba6ddb7aba68e282ba4f51d0ba2fc850ba2b001fba238b54ba06d84cb9ca7d3ab9c05164b9ac2152b9a868abb9a45e1db9a1aa85b99d53b9b96455b7b95bf854b9552f29b93a9098b9238bb6b9114bf3b90f90e9b90c32fdb8c569adb8bf44d0b893cc55b87a7005b86683b3b863b902b84a1a06b8433f84b82aebdab7faf3ecb7f97f79b7f28701b7ead148b7e6ffa0b7e0f163b7dd1192b7ad2ac8b7a8f6efb7839cd1
  | 8, 61 => 0xc204a09fc1eefaa1c1c59bfdc1ac43e1c1a45c87c1936217c18ac36bc16eae9ec1643b52c160b193c1479627c1438dfbc11499b9c10c93d2c10c1b3bc10593c9c1009540c0f445d6c0c40855c0c3705dc0c1cc5ec0b23988c091d8acc02871dec025e958c024f901bfee0927bfe205babfb0bb14bfb01c31bf90e823bf851e63bf829887bf436f7bbf36dee0bf1361a9bf12365abf09dd46befbe69ebedced03bea732bdbe350c62be334434be24ee5cbe1c7827be02e708bdfcbc5bbddc0217bdbc8780bdb59ca2bd8c7b32bd84e132bd842367bd6f0b27bd6c11b4bd569d44bd4946fdbd1e33ffbd0e755cbcff3844bcf80b4bbccb2a06bcaeee4fbc9391ab
  | 8, 62 => 0xc84d7dacc840555fc83d2844c82ffc6ec7e4a5b2c7bd449bc7ad2fdfc7855f23c77d67cfc72ce86cc72a8082c722c4afc6e39bffc6c5fc43c6b14c2ac6a0a1dac69da3c5c6984ac4c68e8b8dc66c1ee5c65dcf75c634d32ac625e582c61d7ef1c5d38cf2c5b4ceafc5969403c549a5a8c53eb494c53adb2dc538664ec532c1fdc513a7fcc4fb0529c4f838f4c4f6f4d0c4f17c22c4c80a68c495a226c470c088c46975e9c45ba575c441370ec413aff1c402b04bc3f867d3c3db827ac3c36d60c3afc4f4c38bd864c353a2c8c344725fc30fd9e9c30f6613c2fa695fc2f6134ac2ed6255c2a11ebec29ab5b4c28c3f4ec2887a27c276fce1c26e9b1ec2203afb
  | 8, 63 => 0xcfa52a59cf9817ebcf73c5f6cf64025bcf35493ecf0b150dcef9afd4cef74cf6ce8a58bace87419dce6b659dce679a8cce624b66ce43ae61ce2ddd43ce20105ece107466cde6d4f4cddc3d11cdd80112cdd100f8cdbd0093cd5759decd53e5becd23b869cd0200e2ccff35bcccee40b0ccc52a17ccbe1b14cc8f6cbdcc2a050dcc21c939cc1d501fcbea38bccbe804b9cbdbbcdbcb98e3bbcb7ee9e4cb7d8f0bcb4097d1cb303826cb05f924caf413b9caeef13eca91108aca760de3ca575cf8ca53e913ca537f57c9c69c8ec9c45eccc9b9d4ddc9a8fb46c9a4ef39c993ed08c9791836c973ba56c96e364ac8eff533c8e2cba9c8926416c87c4895c86b6241
  | 8, 64 => 0xd68e054ed663bb09d6494dafd6464ca6d644c8f0d636e9add632e366d621b252d5f89068d5e6dcbdd5c80835d5550589d54c834dd5220327d4c93ac6d4a7a19ed46f5a05d46c49c6d4486b32d43a869fd426d787d40b9690d406e627d4034d31d3fcff7dd3f10c02d3e45aa5d39eec29d3846000d33e4a89d32a26d3d3060fe5d2598addd24a1515d2373e4cd225266cd2215634d21cc582d20bd4c3d1f4f67fd1cf0607d1b0c26dd1967357d16ca0bed1650d30d1639c7ad144039cd13d5d1ed11d85a1d11c0b79d113877bd10ff778d10540bcd0ebb103d0eb99b5d0e42c1dd0d0dd80d06fa9abd06f0e94d046f3e8d008a737cfed907acfe4ac6ccfca619f
  | 8, 65 => 0xdcc9e4eedca42ffadc79d3aadc653878dc5e1ca0dc46d9ccdc0b8b92dc026bcbdbff3966dbf9770ddbdcd726dbd66279db80f8a6db4ac3addb2eff92db24685edadc0caddad3c4a1daa7485dda9c6bceda9c4703da6a175ada5f9191da49854cda1f52edd9e94e12d9d49cb2d9b2d8e2d98f9349d93d87e6d934d30cd92e9197d8f702e1d8ed43cdd8cc9343d8caba5ed8c624d8d8b7b395d8b7467ed896b651d85c94d7d85231acd83c67e5d8308176d817fdc5d8114fbed810f5b3d7fb1f2cd7d60451d7be620fd7a7df8cd7a7c588d7861b74d765c9e2d75ca2cfd72d892cd719f753d718898fd70c7e20d6e386a6d6d828a2d6b89eead6ac3a08d69af6c5
  | 8, 66 => 0xe3267a97e3106e12e2fbd24de2dcb27ae2b88a11e2b7708de28dd69ee2836879e27966e2e27552aee2606c98e221226ae22012c9e1f74cd8e1f3f3b0e1eddd9be1b494b1e197c5cbe18be572e1743a74e163a4abe1560784e0d36f7fe0af895fe0950d96e07d4492e0642dace043a1bce02f1a49e022670be01fb826e00d11d8dffe2430dfde83f2dfd7659adfd2da80dfbad3dcdfaafd01df9ef7dcdf99d6a4df89be2bdf85cadedf52cbd9df4a8922df2b4cf6df261013df0c62d8deff8c39deecaf34dede41d5de8a8201de438e50de41b497de318c70de25c4a4ddf07df6ddc931ffddc536e5ddc21627dd7462dbdd727820dd40d0addcecd46adce7a4c1
  | 8, 67 => 0xea51b237e9820a44e9801e52e9686ec4e95ac8b5e928e2c0e90128e4e8c4ba89e89b62e1e881f5cbe8629768e85c848de83d5095e818f2fae810966ce8021a8be7d4f13fe7ca099be79a3c89e7978dfbe79320b1e7926978e78e4310e785da50e77177a8e764be85e72c76c0e711db37e7073220e703f573e6fc9abee6ed781be6b4a2dce68cab3ce6836f2fe67dbcc0e6788f81e64ebcdbe649bbb3e6339474e621e0c9e5f2c308e5d9144be5c87d39e5b3fb89e56e18dee5685c65e55b394de542f83be518d67fe4fea1f2e4f8fc92e4b8c1c6e4b1a3c8e48c5c63e471b5fde46f7636e3fd955ee3f2b4c2e3e4be1ae3e0b54ae3c391c1e38d561ce34dadac
  | 8, 68 => 0xf173db2df1689885f1655f4cf112e5b8f100029ef0d31038f0c49457f0b27562f0a863e1f0a4ef4bf07522b8f04f58d3f04f03a7f047ce9cf0362273f02b4501f0296f4defba3dd3efa89851ef95be8def80305def130501eef1e936eeeacd5eeecba126eeab49aeee91d2c2ee6987e4ee1c0687ee12c54dee1099e0edf00c4cedea85bbedaf0b7aed8eb798ed7b3b92ed42cea6ed14942ced105b43ed08c30decf958ccece124ddecde4e93ec99ef6dec701ed3ec6e369fec64835cec106e73ec0351b4ec00b99eebdeb9bcebce7e7debcbefeaebb11d6bebaed3bfeb9e1ad9eb650627eb47cfb2eb3a0fa7eafcabe4eaec9307eab0b66aea7ea60eea65226b
  | 8, 69 => 0xfb31eed1fb2e4632fb2be108fae61e4afacfb439fa9cd08afa094766fa0758f7fa0187f4f9df718af9c5922bf953e109f91af831f914bcf6f8d57e88f89cc644f86cd156f8552df7f851a3a9f82e5cddf79cbb55f7957734f782419cf768559bf76019c7f7265547f6f4ac3ff6bd3a72f6b22f67f6a885eef68e4a3df66ab1aef639124ef5f1209cf5b4f1e4f59239a1f55afe75f51ac03ef4b303e2f48e01d5f4362cf5f4211c37f41f1725f41b80f7f413fb2bf4120dc8f40c098ef40b3dbbf3b343d2f3a3b590f3733036f367d1f7f332dbd0f32cab17f30e43edf308e7daf280e1f4f2545891f25261f5f21e2f79f1eacdc3f1d652bbf19c2003f1809e07
  | 8, 70 => 0xfff9fc07ffd31165ffc4e429fedd3cb7fec13bbdfe89e276fe214e66fe09dc14fe094fdffdeecd87fdc81be3fdb24322fdaefc54fd408584fd0051b0fcfe3828fcda6b58fcd9a713fcd7970ffcbd54dffca1ed08fc9f63dbfc962091fc2dfa4bfc273ef2fbf5559cfbd12960fb8dd9a2fb854476fb642420fb3e6e67
  | 9, 0 => 0x1742223f174164871734dff016c885cc167ebc1d159b56a614f312d4147be17a147387c81439cce413219169131d3b5412d88d1712b5374512a036a6128177ed126ac74e122bc8a911f546a611c9fc5911b6e00f116093e11106cdc710eee49c10af5719109989db108a8de8106602d20ecd7e060eccb7400e9187990db3a33c0d4c5b2b0d359d660d31a8270d2c2e290cc838990c5bdf350bedd9ed0b8bbf6b0b15b6280a9f6c0309efeca50907828d08cb2a350801277907f0d02407a3890607852a5a0769545207540f0806d33f7406940e5505a02dba0544cdf604be9b5d0499b2c10402104d03e5727602c7e1c6020fff7e01c0cf2f0132a60a002f4827
  | 9, 1 => 0x2f1583e82ee5f83b2ea7d59d2dbb214e2c33b3742b7a0cc62b5379482b384c952ad2a9b42a9cb8fe2a5066c52a339e292990644b292e66d9292c0d9728a5bcb427a4a9782733a62a2563fe1925029ba3249d63ef2492319723d4986c2358f6eb2238b79e2232fccd21d460ea21a9023c2085ba6f204508b51f96edc61f505e561f28e87e1eb180c41dbf2e791da0f8bb1d43fbd41d42c60e1d291e511d22f2e51cc1ea541c91f0b51c8d2d2f1c1160c61c02e4e51ad3e37a1a52295d1a51558f1a3039c419edd2a919b15e6819959b0d196926bf194eea6e194d07b41917953718ed5c0818bc18ae18b98c20189246be186b8f5c17c02815178028051773f915
  | 9, 2 => 0x4b8b4c2a4b0d46544a93910d4a0c99e049e5240849c137dd4937a4af48be36e948a30f484749554c46d9577146cd9c5045d1eda14541e848452bb7f644333198440fed9243cb0728438a0115436b49e54353d32142ed440f42a809fe41a234a6409e34a43ff1a89f3fd242ec3f521ef63f1911403eb72f933d9f9c853d9cd9ed3d41059b3d0bb5b13d084ce73cc117773c8ae61d3c79d3023c05e1c63b6b92a33a9cdd1a3a4a87f938ebe2933889bf72387f886f3860df7e380b1a5e376a4f6935db239335a833393578c84e33dbc03533c0c90033833edf335a9b0e3354954532db8bcc3265f7993263f9b831b30d7c315f0dca307f0a6530797d6f3069bd2d
  | 9, 3 => 0x6a75398c6a314b076a20792e6999900369904ec96977dba868f8c50e685bd80f67a3692b679e3ab867108e526640f86d6438425e63ff7f4763e020e4630363cc619f6a456131850560c081b760965ffb604bbc7e60364b425fecffb25c6c86d75b7badac5b1760205a9a33625a910ab559bf3e1358652e3d57c46348567057c45619d07f55e7a0d6552f3dc75514da2a54bb116253fc1e2653d943355325690852652dd551bfab7251b4732951a2f1b551903a3d516466395123e01950ba5f8b509f8ca3509cfade5046c4424fed6a864fc5f4ae4f4e6d214f1c75a54f01e97c4ed13bb34def43ed4d2e4be94cfebf194cae6cf64c8d80f44c4e66fc4be20cd8
  | 9, 4 => 0x8726336286bb277686ac8c48861a5c8185a3bc0f859d96c685823cea857f377784d2c17583b31a7d836a9b7e83199136824f20f682017269816c4ed8814773118128f3f38112770580d29a3980067e947ed5e67c7e2a903d7dd7bdf57d57e2b57af98ef17a98c0657a5ac6337a51c3047a076bf27985c0977937382478e4f5a278d7caf176e1ad9c76b73a4776abcfae7673e45e7663a7c6764d3db5764401fc75b7bbb075a337077584e273742c1b037414985b73be14ec739f2b397278be2071cfa26f71801e447082196870227bd66f1f7e7a6ee55b736d16df326ce0bd3b6cd46e566c50279c6bee9c076be3cd786bbf6b7e6b3d020a6aeac5db6a866f27
  | 9, 5 => 0xa8fdcabba8f48ae1a888922ba64e8b36a61c3eeda5ef21d7a5c5513da54e664ba549f6c7a4c92733a451de4ea3d3d878a3bebdf8a12a23a9a0c6aa12a022680c9df24a1a9de491ff9ddb52d89dc6e8679d717a869cf9c3bc9cee05e09c6b500d9c31e4e49bed4a379bca85189b4c7f429b0132a199d276fc98a7fe439839f57d97e8ce8197181da9960bbbd995f96264958aec45956af0e495546bd0948431fc93a06ffc93080b4c92e1305c928a0576923c767591ffdd0791505196902d5b0c90016c728faa1b9f8ea1b5b78dbf9f568d29a2818ca877188c5ba5cf8b9a7c8c8a713de389941c668969c355895adeb088c8f86088c3fb8587a846248765a6d0
  | 9, 6 => 0xdb7c6105db4ac3addae1e332dab6ff36da067d68da025fd3d916e5cfd7c3a15ed753c3f4d69e5019d5053b33d48d31c6d3f99519d3f12e28d35f5289d358ca24d2b37aa2d271ba71cf7791e2ceb7c1d8ce16f6e3cb78c448cad7f953ca965058ca93785dc9ad816cc87c4895c5547d17c33bcbb0c2157f87c1ad5ec7c18ac36bc11b76cfc088584ac026c9e4bfeb7902bfb0bb14be769f18bdb79b24bd15572dba322c81b9a45e1db96ac126b9653685b8db3bf4b806c79fb800f691b750509fb5e0fc76b51da5ecb35ff266b1f1f8aeb1838f47b0bd8805b0316723afe37ca7af0a244eae6ff2a8ae08364cad08763caba98afbaba7945fab2b8525a92e1f67
  | 9, 7 => 0xff652815fe09dc14fcd4c3e5fc4e4806fa359d84f8037aa5f75ba0adf42e45c1f071128bedacebaced03ec8bece124ddec85e6b5ec4ae460ec01c0ebeb7d2b56eac36ef1e95ac8b5e8c273f5e7311744e7303527e337d007e2848539e1edd638e0b0bd65df1b03fdde2570bcddf5fcc6dbe0235a
  | 10, 0 => 0xfe971ab2f9554771f61649e1c708d5a6c68acfd0b40748eeb158ad0fa42346309437159c8302b3d677cbd18269904ec944efaef6448b58423d084ce73ba453601957081117a485a0167ebc1d
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x42040040002018c1c000011a031010001a3241230400180070246000036414048c0000c02120318380000000000100000000000000000000a03881400629a8011800011820402307003286280460e0000000018437b28002c80a0400119214023000030082814602020280e049020000018a01101000000000000e00000030044091c624c500902238629a801200055183140e400eca000b20280200000d1008817b28002c80a000000003802203eca180b21a8000000012008813b22002c20a000000003802202
  | 1 => 0x20286a006000021402028c04000000000004001182040230100034a018a60e1d068c5049020008a1aa209800011810402300000b0010246000000006048810008002c80980800020281230180a000301c81000000020388080000000000078000000000004001326a00460e0000000000008008c82c02983801193040a30700328208246000000000214434008002c809800011905881301002026a0046000000100314808008080c0718380000324022048c300a498a8100000816214c000080a80629838011810402307
  | 2 => 0x230a090a6000000806038c000042804091808000203812308000000100c4140065049008c0400001a004902f60c50080a408001322a0046020001816134c00008000407183800850080e300002320b01a60e0046454008c04000000064886001182040630100192a020a602000000000001c008c882071838010d01812300002302081c60000068c9048c0400000040710280194424c130700300248246020016002048c04006c004031800018043412300003286282460e000010000881c000d10a071800018043406300
  | 3 => 0x2306280460e00000000000480042a8086980000d945002300002306281c6000046485038c0000caa0a64980801014000630100300268246000e65081049023b062804092040011931402307000000500440800600c5048c003a0d29262a04001803141230700192200246020060105048c040064a0a01180800d9214023000e834a29828100003802048c0000caa1201183800853500230000192010246020046140314c1c008c12a201808011905841300002320101c60e00650c1048c1c320502c62a040011905901307
  | 4 => 0x208044051d06945205020008c00407180000d800812300000320b1826000040402028c1c0042980091800019421402300000328a01c6000046416204c1c008282c6498080114500c5307002320101460e00000000384340003014071840019413402300000040501c6100021402048c0000c018a05184000593241230100000000000120046055300c00000002007102800000080a20500014070246100000806038c1c000000000003000c90080630100328628046000026015018c040080280629838004135002300
  | 5 => 0x3006280c6000006016424c1fa84c9820920400180454c5307000320b20a602000000010443000a0a8026980470810080e40800192828246021d06915315020008c10207183c7019058c54080010a8a0046000000000008414002c9a801180001092140e3070008005024603d94001640501c000d10a09180001895310530700034428046000041402028c04008c00a07183801000180e307ea312628248110003816405020004281c091800010545081301000aa4282460000464c5028c1c006090a601800000e01812300
  | 6 => 0x212a018a60e0000000000045380c82c62a04001180080630000230a0992602000008100880800ca21a011800000000002104000040a02460e000080e048c00000301c091800000205909307000000b10240fc0624c50490200060980031800000000000001000000818a404000011500881c008c82c0298000015324063010000c0702460e0030006048c00000c82c20980800063241230100328208046031c60485009020008c1aa429800000000000013000320b18a60e0000806048c00008c29a429802759431402408
  | 7 => 0x2326480c602000080a048c20000001407101000d9250023010010a0b1806000000816324c04320102c46a04000060280e307000000a00c40000600c5028c1c008602c8698047099500c54080018260024601d4624c50090200000000070860000040085205000000000000a0060145324c04000a8140318080195400023070000c050246020020449200c04000000405101000000590d207001920b0806021903816215020004c8a801183800060381230800328428046111d06915205020008480c071838018031412308
  | 8 => 0xb28a0046020000000204430008c0820718380118104c03000031aa420a6020016015038c03808c98a05204000d915002301000320302460200650c5008c20000702809183801180140230700000000142180032406048c13928a28062a03801940141230700192a020a6080015416324c04008c82c60983800000080a203000000102440e0006840028c0400ca20a01180800002340a202002306a8826000010016104c000c0501c092040011820440301e018a050248100005514038c0000648a801180800c501812300
  | 9 => 0x42180042416214c1c00808040718380119058c5300002320b18a60e000008d008808000a90203180801804240230700000030144140060085048c04008c18a60180000c00588530000034200246020050540434c00000000c071010099420412408002320b092602000000000002e3aca18a01204000580080a301001300100c6020062514134c03808c98a092040010d00812300000040700c60000000c00088140060a28629800010d0080a30700230248806020010016324c0400c6a08201808001a30006300
  | 10 => 0x232a018a60f1c20406039020000aa0203180c7081500c54080000c0101c601d4604c5009020000a80c07180000003000a20500300a498a60e0021416424c1c004a992091808380a01812408003028280460e0026454008c00008c18a011840000005012201002300a80c6020000006028814000008207101001010280e3078e8344081c8100046055304c0000ca21262983800152140e300000000001221800068c0048c0000030040718380002058c930400192030246020046416134c0000000006008600000400c5203
  | 11 => 0x34a021260e0045416214c0000c01aa4298000114500c53000100c0501c810000080e048c1c008c18a01180000000180e20a8e834a498a810000640e048c00002088007180001182040e308002124280460e0060055324c04008a28024980c7149500c5408000004081c40400460d5014c00008c0920118080000008122040f300628248100063504008c040000280829020000e05909307003282082460f0001816405020000021226101079803140a40800282a021260f1c26441039023a88c98a012047251831402407
  | 12 => 0x21a0500c60e0052509314c1c00ca10209183801180540e3004e834408248100004816434c00000022807100000c00180e3000032824824602000000a00880800010140718380000000000140010aa021260e002150d008c000086804031838004d00812300000320b18a600000000e02880c000a98a0718000115500c5307000346480c602000001640481c008480407183800d921412300000320b0926031c2040e019022320502c80a04001805150d3070100c0702481000214c0038c00000c82c869800000031402203
  | 13 => 0x30086814610001040e048c20000021a42903800005004d200000000301440200000c9008804000010a07100000000081220000230a498a61000000161008040000202051008000003812200000000002421e00000c0048800008c1aa01184000d900806300000000000c21e0040500038c1c00000000000a8000000006102000828a10261000000d4048800000002c849038000000812201000b20b11a610000004103880000868040318000000304c020500000828044080032402048c1000ca18a091800010d05885300
  | 14 => 0x2000b202610000000000003000000aa011038000045002201002304080c61000000d510481c000028062903800d905881308000820501c6100000016324810000902c80984000004044020000034a018a6100021402048c20000d18203184000001000e200000000301c400000001643480000000a80110000000504852000020201014610000014532480400000006488280000058c9201000b20a02460200000c940480400002024290000000000c5102000000100c4000002806048c04008681403184001415008d308
  | 15 => 0x6a0040e006508d008c20002c804091840005930412300000320b11a6100000015038800000020007100000005010d207000002082440e000000e048820000010209102000000080a20700000208804000000000100408008aa28011800011921402301000820101460200000000384140000228209008000043402200000000101c40e000000021443c000020003103800004340e200000008080c40e0000114008800000021207103800003141220700000428044020000101400804000022a60103800000000e102
  | 16 => 0x64a0a402000010100881c000022a609038000021412200000000500c408000000e04881c000018a0510380099500c530800230a6882600000010d40480000000820510080000008062070020a0101c610000010d00881c008c0040318400000001011040000403024610000001623481c000d29a409840000005841200000000100c402000000203880000000004688100000414c92010000042a1a400000011501880000ca1820918400000058c520700292a018a61000000000184100000082091020000020406201
  | 17 => 0x348a98a610000010001880400648aa011808000005901201000008480c4020040402038c20000012a201008000031440200000000a0244000060115314c200000200031000010100812308000004880c4080000041008800000c82c6298400000000851120000c0b2026100042406038c20000018a801038000001812200000000b10a40e000005400881c0000000020810000030406202002000301c6100042540314c20000000000006800004040e207000000a02440e0000000008434000009a091000000045485200
  | 18 => 0x6a00440000464c5008c20006c8040918380000500c920100182010246100001816434c20000010a0110200180434123080000042980400000011410481c000018a011038000010406200000340a02460e000011501881c00c0992091808011905881308000006080440400000c9048804000010a609000000035402207000008281c40e0045514008c04000008220103801014000e3000010201024610000010502880400c011a09184001192340230800000050244080000114104800000001409100800004000e207
  | 19 => 0x20a208000010910481c000002c4090080000415002010000082a084020051514204c20000020a011038000021402200000004680440e0000816314c20000d11a091840000041402201000000000a204000010d4148000000000608810000050105201000006480c402000000a03881c000011a0910400000454852010018a010146100000140214800000000c07103800003244020100000002002080000140434800000102c809840001a45481308000000b20a402000005504880000ca20a40984000850080e308
  | 20 => 0xb28a004610000004132480400ca202469840000043500200000008a01a40e000004103881c00ca10209184000004044d20000000808244000000016300800004c882071840000000002107000008a8824000000140124804000028a649020011905885301000000b00a40e0000041008810000902c809800000010412208001320b18a6100001816434c00000020203100000003244120100282a020a602000010d02881c008680c09184000000008010500000000822040045514008c1c000020a809008001a45485300
  | 21 => 0x648824080036402048c20000000c091008000040402201000340a024610000010d01881c000018209100000004044020100000a010a402000001641481c0000000048810018143402308002302081c610000014131481c000002c869040018143402307000040b21a6100000151324810000001c0310000000454412070000080a00400000014042481c0000082011038000041402200001b28000c6100000100048800000028286900000004544d20000034a298261000464c5028c20004680c09184000000080a201
  | 22 => 0xa020a40e000014c404800000101403180800000280620700000208244020000015048800000021a20903801814140230100328010246100060115214c0000002922090080000150022010011a0b10a6100041402028c20000002c269000000000000018000008680c4000046055008c04000021a091000011820402308002326480460200000000284140062a28409840000030406207000000000002e0046541214c00000001c031038000053485200000008a9824000006416214c200000000600828001a30412308
  | 23 => 0x182010146100000000028408000018260103800000000e10f000008a992402000004d00880000000006008100194404853080032840824602000000a04882000c009a051840011900806300000008a81c40e0000055008810000002c8090000000450c1207000008a18a40e0006949314c2000000800510080000000811050030284804610000010d41481c000d28264980800060588d308001320b21a6100026441048c20004081c09184000d5214023000001c0500c6100046145204c200062804091840000045402204
  | 24 => 0x820101461000000c9008814000c82c829840000040412201000000001a2040036402048c000000290829008000040402200000040301c61000001414148040000182031000000005885200000008a8804020060149314c200000000208878000021509201002324280461000000c004881c008080407180000003040a2020022a8a0046100042402038c20000000c0910380000504c920100000a2a0240e0000040048800000029a809000000041481201000006080440e0000000204408000d1020918400189450c5307
  | 25 => 0x102a021a610000000a04881c002081c091838019431412308000b20b21a6100002816404c20000020205103801944140230800000608044000006416134c1c008a90a6098000000450812070000020824400000014031480000002020710000000454c520700230a2982600006510d214c20008c8820718400000000c410d0020262a0061000068c1028c20002080409180800001540e20000000809804000000000304434000028a8690000000058c120700000a090a402000004102881c00ca10a01180800004540e200
  | 26 => 0x300a291a610000001610481c0064a0203180800005004d207000000b212402000014d41481c00000006088280000058c120000000a018a410001040a048c20002c82c809840010121402300000008281c4000046540234c200000182091038000000000016000342082460e00001010188040000014031008005543500308000000000c20a000009500881c0086a00031840000005885201000006000c4000030402018c2000001920910200000450c5208000004081c40e0000040048804000000009082000000000610a
  | 27 => 0x3440824602000014c40481c008481c03184000004500520000000a498a40e0041402048c200000202609038000021501200000006001c400006014d214c0000caa12609840000040440207000008a01240200000d5018800008a90a01180001180080e308003008a89a61000264c1018c20006c80405184001050080e3000000c0b20260200001040088040080a00031840000015409201000002a0244020000041028810008c98a09184000004240220700302628046100026402048c200080a80429808000a0590d308
  | 28 => 0x822080040416214c000000082801038000045081201000040b20a610000000041043c00c498a091840000202806308003126280461000001010188100086804091838008150105301000000018221e000010d214800000d22a46984000001550020100300268246100046402048c000000000428828019443402307000004a00440200000d501881c0000292829008010005905307001920b2026020003806048c20000010a09100800005050d2070000086180400000001503881c000100c091808000005849201
  | 29 => 0x428144020000806048c1c000009a03100001193040630000000288044040046149304c20008aa806298400118354023070001c0a024600000001603481c000020a09100800020584d3000000026882400000005503881c0080a00071840009950105308000b20a0246100000054204804000012a09100800410081230800000a0a0a4000000115104804002080407180001940081230100102030246020000104100804008c82c80984000020501230100232010146100000081048804000c82c269840018141402300
  | 30 => 0x28a8a10260200000d5100800000102c80983800005008d20700000a4a0240200000020388200000182601000000020402204002020500c602000011510080000ca202629840000040402204002020100c60000000c9400804002c82c409840000e0590530800328868046100031402048c1c000010a0110380000454c520000000a2a1a40e0000006048820000010a0110100000058c520000000a2982400000014540480000001a8011038005945002307001320b1026100026402048c04000702c80984000810080e308
  | 31 => 0x6a8824000006514008c2000002026290380000154c920100232a2992602000010130081c000000a80103800001040a205000140b202602000010921481c00ca09a011838000045085201000004a98240e0063485048c0000000aa609000000015500200001020301c61000654c5400c20006c882051840011905885308000008a88040e0020540314c20008080c07184001415008530800232208146100040540314c20000021a86100001953244130100000010144100000000000028000022826900000000280e208
  | 32 => 0x21a0b20a61000000553008000080a8042984000004240220100230a4882610004150d028c20000000020882800004150920100232010246100000000314414000000403102000004504920100000400244020060145434c200000182051040000205905301000008002440200000150188040000288869000000053505200000006080440a00001053008000007028091840009930412308000008a00a40e0026416414c2000c6a0280180000001050d2000010a468046100040016434c200000004031010000052501207
  | 33 => 0x302648046020016402028c200000228629000000035412200003282680461000000412048040000292861000010101812301001b20a0246100041416434c20008080409180001804140a3080000060a0040e0026540434c200080a80829808000a01812308000000021a21e000010002880400c089a011800018540500308000006a90a4000000115300800000c82c86984000003140220000000a6a0240e004040e048c1c000018a071000000004806204000008a9024020000049048804008c98209180000005110d207
  | 34 => 0x628144100000000200408000020a869038000a058c53080030a8481c6100046441048c1c000102809184000004048120700000688044040010402038c2000c010a091840000032505204002320b18a61000000d501481c000d22a209840000a05905308002020501c61000404c5400c1c000102c80980000004040a208001b2208246100043402018c2000c2a0280183800020588d30800000868144100006514008c1c008c882091840000052101201000340a0246000000105100804000ca2801180800001040a208
  | 35 => 0x820101c60e000014542481c000018a031000018041412308000b28001c61000214c1048c00008ca80629840008d00806308000008009a4040060485038c00000010a07103800000001110f000008600440000068c5048c20008c182031838000000812208000000001c20e0050540314c2000ca992011808011405881308000000000a2080060105048c1c000010220100800c102806308000002a902402000014d410804000012a01102000002148d207000000281c40e0000141134800000021a601000000053105207
  | 36 => 0x32a468826100060149134c200000180031038000010501201001b28000c60e0006885048c0400ca18a409840001a1040e308000346080c60e0032515008c04008a28062984001010381230800000828144080000000214408000012a20900800000000a103000040b20a60e0001816434c1c00000826010000000058412010030242804610006550d214c20002c8040918380085038123080032a868826100040540434c200020804091800000045409201002300101c60e000694d214c00000010a409008011405841300
  | 37 => 0x6480c40a000014530481c000d08207180000003141220800000a0a1240e0063509018c200000212629038000035500200000008a804410003140a048c20000018a051010001a31412307002800b18a6100006881038c20004c82c80984000020380630800000809924020000016404820006080c09180001192040e308002000b20260e0000049404804000012201101000004140a2080020a0501c6100000081008804000000405102000001040e20500000a4a0a40e006014d214c20000000062081000d905901308
  | 38 => 0x282440e0050540314c1c008c8820718000115450c5308000008281440e0000015048804000028064902000004540d200000002088040200001452048040000182209038001a1040a308000004082440e000011521481c000010a0710280140058c5307000008090a4020065509104c2000001028010080181234023080023262a006100006416214c040000282649020000000000003001b20b20a6100036441048c1c0000202869000008d00812308002000700c61000000d500882000ca082091840018d21402300
  | 39 => 0x182428046000032416104c04000022a40903800002140d20000328208246020030514104c00000018205102801415010530800000680044040000014414810000002c829000010d41402308000348a90a6100000006038820000018a601000000000009105000008690240e0003816404c1c0086a00031838000051501201000008090a40e000008100881c00001020910400041008123070000062982400000011503481c0000092201008010d01812307000000280440e00000c5048800000d082091840000005805200
  | 40 => 0x24804402000008504881c008c98a801838014d45081308000000b212410002148d048c2000a0a80869840018131402307000008688240000464c5048c1c0000082011008010100812307000b20a02460e0046402048c1c000d22a6098400002058c5307000000020221e000004d414800000d082051808000024402205000002080440a0000081404804000000062881800c105885300000006480c4080032416414c040000202209038019400812307001b20b10a610000004001880400c0a0a011840000042440201
  | 41 => 0x1822000000041204820000018209104000004508120800000209824100000000134400000029a40904000005344120800000208044100000000104404000000007080000005010d208000000010a200000010503882000000000908000000000051010000086a02410000014d414820000000060883800002148d208000008a98241000000550088200000282469040000053485208000008a91a410000008100882000002888090080000254022080022a8a18a60e0006841048c04000902c809838000021402205
  | 42 => 0x202202000000043441c00000000508200000001001070000080a0040e00001050088200000000868800000000006107000000a02441000001452348200000000090808000043402208000000019220200000850488200000004031040000000006100000000020a2020000000400404000020a80104000000001210700000000042020000140214820000011a03104000004148120800000002122020000000300400000022a42904000004240220800000808244100000140234820000022a629040000043481208
  | 43 => 0x8282440e00000001044000000280829040000023402208000000018a20000000c10188200000182011040000053501208000000020a20e000014931482000002926090400000450022070000080a0041000000162148200000000808800000045002208000008480c4100000101018820000028a409040000000002100000000020a20000000550088040000000030808000000101107000000001a20e0000105434820000000040883800004048d208000000b0824100000016414820000020007104000000000a101
  | 44 => 0xa4a0a410000000030041c0000000488820000000040100000002098240e0000000324410000020a80103800001040e208000008a882410000000042441c000028a6090400000058c120800000001022020000140134820000002c62904000000588d208000000008020e00001494048200000202091038000050505208000000010a202000014913482000000aa0110000000000c5107000000008220e0000085038820000000005084000004040e20800000468824100000085008820000002c409040000000100100
  | 45 => 0x100202000005540082000001aa0110000000424c520800000828244100000100008800000010207104000000584d2080000086a0040e000000013441c00000000508380000000401010000086a004100000101008820000022a40904000000004d10f000008680c4100000081018820000022a0110000000524412080000000092202000014d104800000001403104000003048120800000829824000000115008804000021a09103800000010c100000008088241000000c52048200000202409040000043412208
  | 46 => 0x2680441000001091048200000200031040000031500208000000001a2000000105304820000010a60904000004000220100000a0a1a41000000d540081c0000212071040000013402207000002aa0040e000000023441c000022a2690400000434412080000080902402000010d2148200000212609040000040002208000008291a4100000141314820000012a01100800004350520800000002082020000101104800000018a011040000023485208000000010a20e000000001441c00001aa801040000000009101
  | 47 => 0x20221000000002144200000000868840000000041108000000000c21000000000244100000000408840000030441200000000700c4100000109104804000028a8090400000435012070000000024210000014943482000000004288200000000051000000082a0240e000010121482000000000108400000414c1207000008098a410000000000843c00000000708400000404c1208000000010220800000004244200000202609000000053441207000000011a2100000141214820000028a869040000030441208
  | 48 => 0x4d108000000020021000000003144200000000608840000000105108
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x280901001c0380500c0140200300400000800
  | 6, 0 => 0x5009c1302504808c1102104007c0f01d03806c0d01903005c0601602a050098120220400780e01a0300580a
  | 6, 1 => 0x861082084007e0f81e8070780c01d83a01c0e41483806e0d81a8340660c81883005e0b81682c05605c15029
  | 6, 2 => 0xbc1742e05b0b4164170580ae1582a84f0a814c290510a013c2704d09812c250490900482381708c1142203a
  | 6, 3 => 0xea1d015873040044270720e21c03786e0221b43606b0d41a4270680ce1983286406018c310130c21803005f
  | 6, 4 => 0xcc2204382e09c218210850262104188210204c4007f0fc1f40887c0f61043d0790f00183382f0ee0b809076
  | 6, 5 => 0x13e2782709d13826c4d09913025c4b00e1101b04a81712824c088921222400b03111e23c4708d11822c45089
  | 6, 6 => 0x222b0180ab1542a4088a803004c2287514e1802f88b01c014530a51481980788b1462882f0a11401500281f
  | 6, 7 => 0x480ec5f8be0802f45e0bb1240ec2901f1740d05c8b816e2d85a8b404c2cc0f8b21622c0380af15c0c856894
  | 6, 8 => 0x1a6348688681a033c670cd03e05c2b8cc1963286487019031c630b218a310618511841606086618007c27013
  | 6, 9 => 0x1c4384218e01be378270dd0fa2e46e00002e36c2708b1b43646c01313830c088c300e144370d71263586a8d4
  | 6, 10 => 0x1783bc590ee1b2148768ec0603ac4b8ea1d23a069092060274738e60883944582610c24c458731c838c61826
  | 6, 11 => 0x1fe0005c0fe1fc3f47e0d91f63587d0f91f03dc788f61ea35c318f41e621c028f21e23c00b8c01a018822826
  | 6, 12 => 0x21842c0890a03e360788262124208383d03e2382a9060c84140b9041120982f90302e4084b011202124800c7
  | 6, 13 => 0x600148d8b216a468148fe03e4648c11722c0ac2711509645049831226098890782224408781321c4345702e
  | 6, 14 => 0x9612c9302824a41478124246488819210c04806182e07647c1511e15a3648e84e01a2a01711c00a18c18881
  | 6, 15 => 0x5c184291052162c8818c21164c86181a26205c9802625e044970f125a4b0958ba1c60989503b2524a0938ee
  | 6, 16 => 0x60474a094015005c9f93e27a2049493c2761049d13927022c4588726e0989b0021802989a9340d64cc4a01f
  | 6, 17 => 0x298088381162320185601f230098a584604c150a514929051ca31452884041888a0261244314302e32ca1031
  | 6, 18 => 0x60414ab1552a8520818d82a6028a90632a25404892d12253c1d01311a2504691603e098a70111e01085714d
  | 6, 19 => 0x2cc594130d72c858c131622c2580af95e0a20acae8102b822cad88f2b45644582d0224acac15703e4ec9903d
  | 6, 20 => 0x2e2098b80111e005c1e96f124394b716d2d85ac6e96a03e3088c1152022b8ac8381865a4b41132ce0480882e
  | 6, 21 => 0x1245e85a05115a1c03881f1ac5e8bc8220fe5e0011770d02b8bb01416452cba81f056294ba1731643bc0f972
  | 6, 22 => 0x60238c2030306608bb0f403e180c080622a4b0c009023c22ca404f2625fcbf17d2f8250458362d65eca912d
  | 6, 23 => 0x3e138319410fe044c700d116018c6870186588c60451e004c8b0d53166282e1643126201818730c21c43985
  | 6, 24 => 0x221382319709c0f43319624c65408994326090ac88732410098890322640c1957128460c7830186044458b2
  | 6, 25 => 0x226884e1a108615c3080d340044cf84e0ec6784599d2f62ec3080e33822ca719b33407cc61580606647f198
  | 6, 26 => 0x5d83707334a604189a427642c5e11e1860e86c1a3
  | 7, 0 => 0x3786ecd79ba3726e0db9b61de6d4da1b33646c4d81af35c340d69ac3566a8d48361de6a0d384e062008d3169
  | 7, 1 => 0x3a2234e81ad39e738e69cc02e72ce5113392540e41c73720a8e31c538870cdc1c205c22ce09c037e6f8dc9bd
  | 7, 2 => 0x3d47a4ef1e83ce798471e53c878cf11e1050780ef9de282774ee0313b6768ec9d809c75ceb1d53a874c181d2
  | 7, 3 => 0x3f23400b8f13f0088fb8d81166f0fb1f53e87ccd41f23e27c0f788b1160b8f61ee3707b4f6085064380f58d6
  | 7, 4 => 0x4146e104a0802e44ce718a1c07ad03a0640a6e10201703e80d0107e402800ff9fe3fa7f0590f010e7ec5d1fa
  | 7, 5 => 0x1168710a21b434360dba191b08610b87742c8550a042426849088303b27106121041e341071d341a8050620b
  | 7, 6 => 0x1a0789158121088a9149ba394125142272f46a8858121de898ef22544888d1122110e8810fa1e03e7110e829
  | 7, 7 => 0x47c8f51e23b1248e91ca3846e8d91aa344660c8df88b4646e41884e4628851822f3dc8b8f4a2d04c8b0d41a9
  | 7, 8 => 0x1163f8fa0c21a6924a824843a91cec20712421c25a4602e8f9229c44887ed218ba388908da01739e9052023f
  | 7, 9 => 0x4ae958ef2554a894d0598a06a2c8271a84a43400f8304a207cdca5049e23d2124e484904a69e649a93125a4a
  | 7, 10 => 0x4d2999342673c69992f9e313e995322634c49853025f1b02150825e4ba0312e25b3d49692ca583d40c4da1df
  | 7, 11 => 0x4ee7ad3b16c4ea9d06c26f4e69c938a7003e9bd29a6e0609406c2423be03018a4f4da9b131a6b21693935209
  | 7, 12 => 0x51022d43a8643890445a8507aa10d42835046d940a801de9fd3f11607a9f41203d4f89ec1ea7a4f234071a78
  | 7, 13 => 0x10ea7cf629e53a2ed4e29b5340c54ca9852ea594aa94526a485d291520a3d4703551aa3145a024c6a280ba89
  | 7, 14 => 0x484abd5728838862956a9c5586ed55aaa3bc0a954aa84a0a9d1488b54c248fc2a505c381522a3116a8950aa0
  | 7, 15 => 0x5720c55c0313beadd5b221532ad52a8ba568acc2a03856444c010c21deac5580e409c814e188e5286e8f1086
  | 7, 16 => 0x41407d628425880f4dcac344ab0925a6e5821801e2c0424afc569ea57c778430bc28e6e151abd578add5daba
  | 7, 17 => 0x59e9b81721a34c360e6a7c59c6e12facd44a109662cb364b28f19d3592b21639b207a07d632074f022c9d9b6
  | 7, 18 => 0x643416dada49cb64682d8458b5c8588b5ac0e16aad446290169ad25a20c168167368878671c30240c0df0fe
  | 7, 19 => 0x5c87a9382d43d6b8cdcacd5c40480fa6a44ab84789b15c08e1260d05be894ff1cd1b08b16f2dd4c8b70fc9d5
  | 7, 20 => 0x49c7e8ec9ee5e20c57808b5de764ec9ac3bcbb8eb2ed578bb018ad45d6ba974ae83d6b9c85817062b990e2e5
  | 7, 21 => 0x3c895ced0135f2be0670305ee8d8ed21a5ecbd5661eb5e805c1302e5e68a522aa73d670d0a20527ebc8f19c3
  | 7, 22 => 0x432c08ec8d816474c15a5f602779112701d0779802ff5fc7990f9db5fa360672fc574138a8070060bed7d1b8
  | 7, 23 => 0x35477912b0b6140c4ec90b3bcc24370d0610c1d8301f60ac102885c02e74d190cb27ebb581aa9434aa52baef
  | 7, 24 => 0x1a0a68e1afd4d29a4f8ac73d487989b126221398801236aa251002a61e05d2230e5908c5639de39ea8186b0c
  | 7, 25 => 0x62ec6c85b1a3665e8671af3d677c6131943e3c5379dd56ec618bb1636695d6a03062a3c4dc291628b2126b08
  | 7, 26 => 0x1c0094da0245a4c851a00c4ccc81331b83eebf58f88750aab12c0d811a940a089263cc751c2233f45d010b1c
  | 7, 27 => 0x5348c4e221a3bcc9c0f9de15a3c526b265f2c95920ef48c07ce9b013bcadd91acf37c245911c33bc8282e2fe
  | 7, 28 => 0x4147ac89af150c0c42891344ac6018a4603e710b4b17458b406c278656059951744be10594a57442ca018031
  | 7, 29 => 0x628cd0e4332542b6d560a839e75cecb2a666cc8188d0554cc41433046ccbd8a2ac5fca813c02e062cb996b2c
  | 7, 30 => 0x19cb8d9f8184e0340181a84928299f2cf67a05d3c33c6762e99d1ee0440c19cb3866e0f4f59904e81399b335
  | 7, 31 => 0x68a879533444a05b12c2d440c6f1a181f04cd08e79e2448771280d04007b843a421f45358ab41124d00061b3
  | 7, 32 => 0x6210920aca69476576b493b29c4efb4802e5a4b62c337022c6c2ac3686dcd7a0b3bc89598b473682c9a31e3
  | 7, 33 => 0x674cb10035069ea518d9c306230d052783b23e9a70d8574d3599a7805cd30ec85c3d492da5a0212493d2d26e
  | 7, 34 => 0x6021418b560186a1aab5442ad4c172e1458aacea01707a22c272ca4d22146c270506d49530736a2aa078835
  | 7, 35 => 0x1e2c50e235d5ca7e9ae0301de3c52435b6b4d650e85105ccf9ac1de3da3bc3f2156aece1058ce3b2b989f9c3
  | 7, 36 => 0x6c47058db5037e8944902a0603c55b01757442c2f2076c2a5c5d04a6c06e9af81f6bc1350510b18422d50084
  | 7, 37 => 0x18db5b636b4be74d789fa2d8b3ce181f6d4af5b49cb09cda1202ad662c053c1d96cec4db33654e0d91b1b4e
  | 7, 38 => 0x5989e11b8ba1166b4f537405c6e5b9a2e3ba07d3e89404c86905b7219cdc4ef08b6e044d022d24d2dbdb7226
  | 7, 39 => 0x4ae81043a895563612b9cc6048f8173706f088c18a4e4e0220181b8374dddbb241498cdcf71e0682dd57d2b7
  | 7, 40 => 0x1d0df4ef37c44a7e93c030116ab4ef37b3ee5d14c9166f421dbc9b91248b0189b04d66bce783d03ed9ce5abf
  | 7, 41 => 0x3b2e1dc31dc07ae14d9378124b04f5a1e70822c130263e4bac42aaa38c459213834e8e09c0b806fedf920817
  | 7, 42 => 0x3e360ef38c07a868dc3477166e138813358b40682142a2e293634269c3398585f10a908988d0678d1dc4b88
  | 7, 43 => 0x72613898ae8024ddced342724e4139b173f4a950b359526aad3c3177228f9c838f5907e5c7231060a0dc6a50
  | 7, 44 => 0x9c919cd8d0588e69ccaf64d6b141508b68e3c5cc1ac684e5cf3b9662a6b5681f9414e5512a3e728c618a1e0
  | 7, 45 => 0x7461d1d13a11a01ccf591309c3bc673233682494bba03687a445b9f3680ecd41e03d6e79ce9740ce879ce1f2
  | 7, 46 => 0x1b0eac1704e3bcea9c1b0b04c909d4ba82f4c54ee27d74e07ce182655ee98f51df65ace00fba538c908ecba4
  | 7, 47 => 0x764c5156a7c386770171de6f40b9663b17604c5d78ba3bed45d73ad35042c0639c41605dd60873860c933026
  | 7, 48 => 0xa0e74f13bb774109dca32026c49dc00c02e894f02813bed59dbbb576ced5da25f1a00910a20b0604c5d98d0
  | 7, 49 => 0xf8788ff3c254a779e0a413866d1e008f27e81d4c91622a9e40b8e376a6d1993bf434ef98b9b43b2ef5de08f
  | 7, 50 => 0x62b7d5b97478e9a4673c6704811330ce78ac5d211f858e0c5c884e368db56003078887d41830390d05e19a8
  | 7, 51 => 0x3cc6bdd11ea07aa941c3177968055ca754bef28dd08f5c4e18efa145a8031122ab628f25562cd1b0234423c8
  | 7, 52 => 0x7a242c0fbd0286a092ba3c07a6cd60bcf2e86c9d89d379c7a8ef1c303e091e6b817980c4d61ba5f46d0489c3
  | 7, 53 => 0x588f540babd11aaa56882a3ba74d213327a8030672787a8e2c0bbd3506361ad3d2216d081701f76a82954a20
  | 7, 54 => 0x590f69ecadd070c95acb307b0f5cec830666540eaa760a2a4c181433d6831eb0674f0339cdb143f49f0180ef
  | 7, 55 => 0x5b6f58dd0f13becf10e01255607c779d908405dee0f103a6f885acf5a8b6deda1c372a0c1c33c5400f53e2cc
  | 7, 56 => 0x4080c542a317be42d018f03504fc270266309a46720a7bc871ab240712361192d46c070dee830672954fd283
  | 7, 57 => 0x35edd0e7b854347795f3e629c0b8ef3e53c4ddcec84e7c807c0fa9c7c67d93111d7c4b05f0a845e8359263e0
  | 7, 58 => 0x68efad9904e49caf9f53e9052a25272b30a20c0eeaa0358bec170ce3bcc59f41e03c06d15ebe7386c2c9f81f
  | 7, 59 => 0x62870c45a996b4fc9ce9b47e2765f8208366629f79fa3bafb9f6a554ae8c4ef2dc4440f4033ec6f405d051eb
  | 7, 60 => 0x72e0c18bb4744a05c1308b4a087c42b1407aaf53aac44149c00ba254de338dc9eb446fd4541507e8fccec8ce
  | 7, 61 => 0x7f4139d78296e4879898926aa4c4271bc4d833992bf93b4b418d2e17f0fdcd9a962f46d134a225129b11a3f6
  | 7, 62 => 0x4129bc45b7780270e0018b7c2a58b4a4e7c6a0dff8851fcb41ff0316a023dfebfc2f40f51b1d3062339413fb
  | 7, 63 => 0x80b0108984e4f09fc89b03364214ee22311604c211de40c72201b2b4249093c09001a5d0e901f8049cc211c6
  | 7, 64 => 0x58e6e9890d88127796ba4e52ce740b90b0689a59f21e43c7e8ef40876ac88d3b3e68e4795681280ea2203257
  | 7, 65 => 0x822d21f03b536605e0840f3ee6be071b53650353aa0f8182953c042816ae4d640a0440f4152bc1b0900d7312
  | 7, 66 => 0x23c0b8182184cc7649faaa4ff054e22a93ce6b598a2c3bcaa0fd278440f54131fe82904da990b3b2f0e09239
  | 7, 67 => 0x552340f58bc7b20c10e1d95f2900d41e0834cfa0c8314d2e360c0925f2d28d68d876d05cd441642807c9888f
  | 7, 68 => 0x48c1f9418425a4b4166b62030d460741d78ab3c1daf18380b93c022648b0c85ab759506df1822060848dc309
  | 7, 69 => 0x5be81912af04489bc74b82534811270308429e02e288840b41093e046c9420fbe00f0c3a0f02e0828690e231
  | 7, 70 => 0x58909e1310b57a0f45d2630048910c4257967318910b54109045a5c3c508e1108b61098cecadd5d81701824b
  | 7, 71 => 0x5530ae073db216d04321c25f87680f9cc68e6b20b3426c49f0f036278b0aa04c291247392ac2810ec25502be
  | 7, 72 => 0x62392180a57e86e0ec83122caacf583019cc243f3f185e9bc189130b90b87042d6db0b047a5f3c0ce4458e0
  | 7, 73 => 0x628c4898884cd0cd339eb53e9a5f335e5e2e88e13f617497cf643217470da99e63701c07243137207d661f8
  | 7, 74 => 0x3b2628591f7506d494c0e077e07e1b2c77b807c9b3e90fc5a61aa3139e7040ba661170d05930b196ce047b70
  | 7, 75 => 0x5330ec479e0874bbdce4391d2c38ec83022c5a5c0bff09c7121c4375a0098672207ce4fd1f05c49c8316208f
  | 7, 76 => 0x4830499d9514850587781787e3610b43e0a2764180926830661e9c510f078672f187b0f11ba25628a68ecacd
  | 7, 77 => 0x374d05a39e04cd11027a0034c6f118c43616e892fc425c4c50fbc4176a798e891609d101f69ad7460ba200d0
  | 7, 78 => 0x364cc14bb4d88e766241cf7c311d8c4462d2b28f71ad67407c0bc45370b4485a8f3e47e50ea4607a7950d0d8
  | 7, 79 => 0x11689446a2489a07d319e23682483381f21713225a93660139be24e894b281b1b25c71245d3ad0fad5827246
  | 7, 80 => 0x1168958b82e3d4b519c01f81ee8d2088889c360d19ad34cc2196a7b0180906c08f860998270310186e18c293
  | 7, 81 => 0x8a28c4f62c15066a02e34153c03074b3738622d982fb8a0be94921a810d041a96936ad0e27a973766c5b69c4
  | 7, 82 => 0x41223cf5a6e09c74d2097405cc3a2ac54496e48dc39a0621398c04e07834e29c5202e854f5b4a5a27702e362
  | 7, 83 => 0x4aaba98141d532764d1b1c7269951b8a5124f08b623e8b0354428ce3863bc52c575163600916f3dc1722b2a0
  | 7, 84 => 0x1b022c4288b638d788b0b21b042e2e45b5a813a2d14738833923a395940c4f201f386db563c0905d1644581f
  | 7, 85 => 0xb83907022044a70c78bcf8bf1792a85c02ed45cd16952c885f1c2f4583801883d480a648b02a8ba251a9af9
  | 7, 86 => 0x1241f8428fe054999a989d46319185b41116391c58861b090999b238c718a30a75116df98146006c0b91f1b6
  | 7, 87 => 0x1de3be3483d43422c2e3aa5e11a195c6706092e0a1c83761c0b604909c458e19de428c1d0ac6606508232bd2
  | 7, 88 => 0x44a5a4f929c7e805ce204e1d00c14407f548215bd8304c6b7d062428d610cf5c6a6386b92039d2160c4db42c
  | 7, 89 => 0x8e11bcee83102f1ba154563d6765340243b20c4e234869a6ad8446d6c8bac1e9bf3c0e04f2afc0a31b07408b
  | 7, 90 => 0x3fc3bcdd1eb3be3615f2ca3d91c91384e19ca9d56471364220e41eb27e934f1abe3b20b8181cf03e0c47890b
  | 7, 91 => 0x10ac946747941a139e79f98f06e159a278ee22c7418a3706cc181ce4beda638476582d398bc753b31d133473
  | 7, 92 => 0x4460a116c810cf201448ef2171fe3f1b450a8685e0d88fb1f177b0e1651ed791d90861723d03638805c0b9a9
  | 7, 93 => 0x8f321443a123bc765c4a683510cc0b16906321222817906788c922110eec52facc6e069861c824b87742e10b
  | 7, 94 => 0x38d224ef051910cc1e40ce1b29a41403089f21cd74863fa07c0ba61350764322a03c07ec07aee6420c0f9274
  | 7, 95 => 0x7b891c7f36a4e8a648b01f364d6418a41762d9c120fe834a7d11ad427e108201d619d12c189ad06010a45296
  | 7, 96 => 0x91e340f13386a06bc1701f70c22e473c091a4c445a500e61395e8303b26d0d648c3c00c4f300c3aa6acb4c8b
  | 7, 97 => 0x926d2d5daf75a8ae955aa823d2480b4915269794182e42aa88702243d4895951fe6163ea483843889a4e2240
  | 7, 98 => 0x9300b93e8263b20c85926e92e13814204624b95d51de67c0f64b308371254f139d3d67ad7c9d6639250ef2bd
  | 7, 99 => 0xb8774d984e3d8b2898a6944a8c45d1de34c45847c9b6f8938b649a3c0cc821499532458fd1f406222db11dc
  | 7, 100 => 0x81a090170313f26b5349b844a0c5859ce5f67cd661b85532750d0923bd270a6bc138914c479d95ec42c77a78
  | 7, 101 => 0x6ee360d037e11677d12a573f0bda393e71b022d129133dcd8a4f2026287983804e09423cdc34119caf8899d9
  | 7, 102 => 0x3f2790469c4314355c901f93e144b62451246e10d25647e42df48b2534a24f040f22caf4273e6388771338cb
  | 7, 103 => 0x372fcdf39c442a780f01b857a728ef1d637042c172281226b650b7c3bce41cbbe33bc764bd08501a79a501d9
  | 7, 104 => 0x1161511221f2d221dfb3583b2bb65311394a6e6521d91166d18c46e6bd28d663fe018361050313c12886826f
  | 7, 105 => 0x50622d18a204b02165485c496cb1272b31ee0d8fa3fd1ae77e543151fcd061f1694347d025ca7216ec47f1da
  | 7, 106 => 0xa2139890ce8aee34dda42414778a81e2368b5e562571fc7e18fcab4e8a90189ec0652a86c0d057a459d1a99
  | 7, 107 => 0x4488283f01703ed38fd2232a12b845b1344a031504874f2e0c0ba5a5f6938ba02402e9d25696c83695e4320a
  | 7, 108 => 0x524a5c680301fe869971ec5072bdd8b2202e1081818a42c4fd0f03d5db2852829a463144d2acc0a022d1b1f8
  | 7, 109 => 0x7f26b598c796c44c5de9b435a6d4e431211e10a2e2ad1d251c3c0264148911903103e2ca2d9ac6da09258cb0
  | 7, 110 => 0x529957b3d261430c170421b07651003b4e8e18b6017967251984b23af004d406e7352950d1e006242da5084
  | 7, 111 => 0x1c051c271d31a10f25b83196ceb177cb505c95d3c0d858e98c213444d20f4ba0f15ae9c0789c4624bda5a0ce
  | 7, 112 => 0x974861d12db586e69b2ac458f1c1263d8622109171b3972b0141cb11c80ba048306c8898174b863e7645d1b9
  | 7, 113 => 0x27e27562278482954f01ba1b0d65c5ab206022d829ec5df2f4e220a35aadd2b27c03e2165e4bb4706dd22a36
  | 7, 114 => 0x7b83f846a3c98930d4a42c3d40990e1a898413a60c075293010f1b43b607e5f81f09270d61a230640c25f3b1
  | 7, 115 => 0x4f2b041808b4247653448a3ee30c7f0134e6d1d83cc60b8f95a98303707e4211eb4a07654b4c53bd2958908b
  | 7, 116 => 0x186712652cf434ccc25a3c992338ef03d062f140b9e0440776640ef98ecc8672233f4ce41ec6d4469c1ff07e
  | 7, 117 => 0x1c0c8d8903d062b20061bc69a73d9922512513c8b02e049330e43173ca7d04598b4feaa406b7003ec08594cb
  | 7, 118 => 0x386905b83b11a11156da7007a3f87227439c8852301f99c90a2404e0a93359e1a971a73e1122509c0c077a94
  | 7, 119 => 0x43c9e15104e3723413c9f41162351bb470b8341663db3c52483f34289e3626984e9a5344f5cd02a133e4198a
  | 7, 120 => 0x57359512fb1fc7d0778511161098e0d306335520a241640c652842958190a83c55d8bda2bb419a842cbd2b9
  | 7, 121 => 0x609d0c5266747365891e037407c188311160c48b312814b2a6c1de9ae22c06219772941d79eb3d6ce955909
  | 7, 122 => 0x9b6a18f0224970b75fc84e4aef48183766843bd21128932cc4478ef27a77a6d08b5eade0271ee063170b48d0
  | 7, 123 => 0x4d2d70b60428c821a622cd9c0710191b73f4ab61716911c765894df388c702e4de372c5e6ebb66c08526e27c
  | 7, 124 => 0x5c07e7190b7d8e0a712c440818818bff3f006237b4591b384f22ad6625d0ed04e366bc5d18ef0fe894df085
  | 7, 125 => 0x9ccb310d1de116c4a7282e9c8b41d622b1792c65b1e61163f928042048104181ec116b7d66240062699269b9
  | 7, 126 => 0x8ea895859994590783836d1240c0170f0628d08f5afb4143bc671eb116125664e794c060459c3216e714c916
  | 7, 127 => 0x446b1cdcb983b2bb51281f9d33a15ea233c0c5d4d21a4140ad2fb63370d80dd3c53d632c789e0076d14458ce
  | 7, 128 => 0x1233ac1742b364c00171f48a87d4f5ccc3e242cfa031062f19f53b111a0906c45d8253a87021e5942156888b
  | 7, 129 => 0x34675809ac55500906c1fa678b35898b24340b9c29d911a13a774a546d3b6760306141386c08b1647ac673ef
  | 7, 130 => 0x3b26b5553b56de9fe780324a06d137a1646d1b12387e4aaaf655a6f06007dbc1e09de8964a89115af690585e
  | 7, 131 => 0x9e8381120b24fe9e0d9232572cc6240319e642c89a0b9e525278a4045af1447a69358be8ec94708470ce21d9
  | 7, 132 => 0x1fc0f6443650847ad201ee46e7708b1d97627b81e9e47c6f8d9983d1fcf82170871de139702394cc07cdd4f5
  | 7, 133 => 0x1fc2c955c724489a46701f172d1e1715182edc20a1df390c50dcb0a96ccf0ec81f8cc82c8b0e89ecd04ea831
  | 7, 134 => 0x9cfb55b0062268106101f07b3ee7d2409f2758f5832498778dd4166720c67c46c0620c9061d99ee0b8f71aa
  | 7, 135 => 0x894c55661cf3b34027fa789fc6e93f96c314e06150923f0338f21cc81d3f4ed2208493f10c2d019c8e045b8b
  | 7, 136 => 0x1b08d94a04e2a0fc41883078a24a80afa11e22d381eb3be870ec9c4378360efbfe95e930671b194a07d11a0a
  | 7, 137 => 0x5406e164a423b20c160b706c60c81250444a3393041b1160ba81c72708992642921174097885c1fa79e07169
  | 7, 138 => 0x5de7acba27d8968c5a0885624af44584e122896012fe03e994dc27a8faa693a3141ae86a0f23637057c4690b
  | 7, 139 => 0x1fcb2916030063414da4a2350ee52339c060221419d98d874cd49eb41ed082748c4ac879f71ad3f0735372ef
  | 7, 140 => 0x60d8144d07462b318088f6ace8e59ca57802347208b78a3f4f702ea0c1390f1e63ba2355e03d474b44703ec
  | 7, 141 => 0x84cc48b21c3c07ca842693980c87240a3cc7ac673a301a0090588b3b230c85cc93be22c7002443c9386734d
  | 7, 142 => 0xbc22c8985c11a3914c8ce4ff2acf231203ea81cc81f37070e848e05f23bc468d07c61393b22d4cc0c5189d9
  | 7, 143 => 0xa1642c1808b8b80b81b3324392f92a9de8bd4281820b05c380f001f16410d381dc4a00980f9ba3c477848a55
  | 7, 144 => 0x5cab30db08d05481006c09599130f044c36e0f521070782ba0d950c81e338f59cc47e22c490326c48c445a83
  | 7, 145 => 0x3b20900f9fe8b22c9381a946c138703d97c08d82722229c779a11c3a1b12da09e6122b287820a5ae869da9da
  | 7, 146 => 0x3d52d81882e1c866485b9c216e968783080e3815c8311b2aa1101ea03e0c4dc03d5f23c40f9c8a1cf2d4a345
  | 7, 147 => 0x1b12c8858301248e8f3030958e3445cab4a0e40bd0b246c7ac0f9de3b2109bc2710641723c88b94a33a6905c
  | 7, 148 => 0x43cc18188e407a711562574f29ac725133d69e50f0e08bebbcd445f07a5b0e20e03dd44a88be3a20a91f1b59
  | 7, 149 => 0x99b0192104ea2a9000faca05c978eb1d906c381554b65f2d159f851732c5e2cc9f03ecd07f0b23ed450b4d12
  | 7, 150 => 0x7a3613322c1e0a5d349d94f0cc16805c82efb54e0e046e7648996c1640c28bca510c380ba516346390dbb8d
  | 7, 151 => 0x1740c566ad79567b94a0304d8a557283009c21c1851a34633934b4503f4668c3338dc77d5db7029c9a4eca69
  | 7, 152 => 0x16442e8f51d05c234189d91172c9550421648da14d1c2160b81883103ed90859eb3d4380459843d69400351b
  | 7, 153 => 0x60170490129d472e39051a41254171f79b6810f7501116fd845b1782e2c8e98306d27dcc50d8a3e138f61a8
  | 7, 154 => 0x3a636921a1f0601cd6484e11aa648b1f4406b306c0327df48512afe3c82c82e1747d442cec8ce3bc5b11898a
  | 7, 155 => 0x512f814103111a4585e1e444a0e0ef21a87ac505918c07a77a1cc594a06e11181307b4886703003eb5e38292
  | 7, 156 => 0x5ec5b2559155fcfc17e524a46235d196c4083613f9de122139ccb3145a544ba0fe122234e23276b210918b44
  | 7, 157 => 0x322bb0670700e007d708176c8ce88b4ab486b063c81f4ff0a02108746346818a5519c3bda3d2504c8c4ef8ce
  | 7, 158 => 0x2164c4272183b2390132940621099925046c21a7ea7f0627647014111670e59913116ea8459d9196144ef9de
  | 7, 159 => 0x3f89f8ba092cc07f1698f242ceb2cc
  | 8, 0 => 0x1a08969c537a6d1be9ad3466717e99d32a634c297a9444b4ba96d2ca574a86c031a534a237d277c71bd0ed26
  | 8, 1 => 0xa95526a4547a8c79aa2d44a6b50ea12cf4991bd8dd41a807aa9553f99f4fa9ea94a794eca853a5294c699539
  | 8, 2 => 0xaa662938d5210ac553355105c214ecd4eaa00b90254484678aa7d4e56d536a61de950a5141c1ca9684246031
  | 8, 3 => 0xac277a9fd60abf57aaeac4aaa896ae55b11605ead559a9f562abaa006355aaa88b63007d49d55aa94d5ac541
  | 8, 4 => 0xadd52520d3dada79a74b5705c05c18d6c4f2f8eb5d4446e72ab5569ac75a2b3d66a99596b21de56358eaad62
  | 8, 5 => 0x3ecbda96d78a5f541a09acaef53ebb54c22605df1d3384e7781ed75a7af68dc1e6ae95ceb9225a975c6b856f
  | 8, 6 => 0xa654aa37d5b528841a9a41afd5c41752da555711157daf80ba9257baf47dabcd6c8bf4d6afacf05d57d6424d
  | 8, 7 => 0x6af51ec2308b069c01801f88f4f538d82b02b3c1884e37086ab5a07aaa216a5b031de895a9d801a0362bf84e
  | 8, 8 => 0xa64d06a72c79d80c417341ac0c0d33546b0c22ea754b5060f42755fb0a0c00b8856295301741cae605e26577
  | 8, 9 => 0x56277a2fd413bc87e3858ab13542bbd57562a50271a8ad1620f1d52afcc72aa83106361ea858005d1c027017
  | 8, 10 => 0xaff4b505557a9f10296d8f5ed566afd2ab1d6369b53caba3613f84eb192f29dd2d6ae0c2c5d31ab9492bbd26
  | 8, 11 => 0x46ecce99d6cb274d817580a5b506c9582a6556ab656cab7566a58310600a81ed91b1ebb0174d6b213c9d1017
  | 8, 12 => 0x61622b5d969708facaa74aef2f06c21c73e8954a1e68df57aca9a6754812988313bd1c293d9403ec0abf542
  | 8, 13 => 0xa8d552cdd9a1b1666cc3411dee713e8d803f53eb657ea5165c171dead94cecb1f689888dabd97a8b582c3c6f
  | 8, 14 => 0x4655a1d559ead9564065590614dece9b4a7f2baacd3341962208d7e5f63394a3e3663670da0d8a79582a44a8
  | 8, 15 => 0x7b47ca5e59fa9f4f14a224518d065342fa6b50eb8a25ab7655462b98e14eaa602eaab671f188b378895cf9de
  | 8, 16 => 0xaa15462fa9405d49ad11f7aaa0c06826c9500c4ef554b4361827587ad1511f19deaae0bad0294ac413ab04a6
  | 8, 17 => 0xafd6965320b39e0c06852705c70c1807ea62a52af5a4b328cabb46f8df68045d5bb2d5c6a1a83b474c6d0592
  | 8, 18 => 0x99e3bea8d4eb2752d68d82a8a9318e5803715c697da706369aafd96a995793fd450600bab12c7ab11bceed31
  | 8, 19 => 0x4db6ac0bd55511531ab8d81df5fad5532b5242c68555ac20c10b59eb056a25b830a8f5dd68b303c75420e085
  | 8, 20 => 0xafd57ecbd4a1a16babb031b5b51045d31b59582b64b73c0f8e795a6ae88969fa6da7550eb420b02f52c6804e
  | 8, 21 => 0x6034158d6571b132b25b21df6c6b9d940609e2d85823c5542a5b78ad842ea2568a982cad7d5e8bf4d01754e
  | 8, 22 => 0xb667d8f5d5fa7e05e38531a540baa7a831b152eaad323991c018341374b1dcf9f6a560c2b95b4b660c29b0d8
  | 8, 23 => 0xb6d6d6a157143d4f295560b3d4d6aad5faee05d4a5319790442754baed4d6cc01faae0ba9884e6ae342aaa71
  | 8, 24 => 0x37552693dbb3c4de2dd21caaa896c046fa543606802eb735b07447059b5b2dc537a520c4185b77c704657535
  | 8, 25 => 0x351578778efaa95a2a708bb39642bd5693c15caabd36a676f5ab87e572896d1d27ab130aa7dbca96870684bc
  | 8, 26 => 0x950a96a8831b695aeb603162a7b125d2dad95a2b9dc0a755dd215551b1542ae5b91b1516dfa3cb7cd66b4595
  | 8, 27 => 0xa756e4f64bca6c8de3802ea8f51cf0221af4b3dabc704fef8eb0a2144161ee098a607572381de44b5a6b61e0
  | 8, 28 => 0xafd1bee253303f70ebe5b6abc6d2b0c4c3cc0b8185365e29e06c562978a52b9dc26a2b36afd6aab3415ed59f
  | 8, 29 => 0xb3962299470898869abd8bb409fd0856da893a69f831b3d662bbaa4abed06e2dc3060360ef3891b14ceabd69
  | 8, 30 => 0xa97656ce5b23cd6c54a5c7af68291dd5ca9b705cfd956b961e5e547b5e3403f5345180baa35c6394a5018a9c
  | 8, 31 => 0xb9160654271b04896d0348a95698ef5b4a640b97d5689796594a0314c6954f0572b1c04aa9d6b8234f5462a9
  | 8, 32 => 0x316229d5875795ed0856c4e82c95e3dba7ea52bf5c35280c6c452c3b28494646f060d4eafd57574c929ba94
  | 8, 33 => 0x43c732b4597acd5bec4550b87726a81d966f5c958831a79526a58efa6aa51c6817b435d91282a1df622a9da6
  | 8, 34 => 0xb976eeb446fb7c9b40bdb4b8e13ae4524a5d51ac98d8ac69a4f1d800620c16cdca3155541729c5295a6af00c
  | 8, 35 => 0xa6e1386c5aba5ae16925b4afd726b2c706af679752947c753de31f752967d204703c14f4ef324af4aa5abd38
  | 8, 36 => 0x44b132af55202ea6aa352a58f4c6aad823bd49ab629409cbdae654a3dc6e2c1589a6b5b2ba2f6ae75de2fd4b
  | 8, 37 => 0x59b4aae2d44b9a3c6a9546aed5600fc4c35a13aada25a8f5529d385ae262ac010ba635de2fd80a5b566b502e
  | 8, 38 => 0xb3d7218a5d105d6d6b641cae605ee8017afca30f046f3680c6a521c37173ec5dbf09d5b6b85ce9d35daa7db9
  | 8, 39 => 0x79552c0bd26ad161dab9de0635a69ad2a8de0babf57c6af4c445830b32d5c17344ad550a960d0add6d0185c1
  | 8, 40 => 0xa9f4b65458f09c87ab42acb13562a6d7ca6a0c4185a295152ac0d6857553d9bd5c69d4c8fc294386775a0a89
  | 8, 41 => 0x4475de98bda7c7566c18313ef556bb2944df56427529ba7578f75575294b10d56eba413a9fdcc44a82950573
  | 8, 42 => 0xb396e6c3d7106367a749eb6ae05ea3535aaab46c3db90600c2c9b4eac52e08584ea6751ac25aab2f50c18553
  | 8, 43 => 0x755555f1a941b12dd5d02eae27e0173e0a8d516b92250620c598030ac6ab00601fab15ad505b5a5a10944a2c
  | 8, 44 => 0xb054f1abbe3abd4b55e1c6a976b6c303d06317e3853d3bce7eaf470060d5dab8ef43d5a0ef1de09c3bd4457e
  | 8, 45 => 0x6087aacd2a5d55acc555fab366817223b3954ec058b96f29a9335805c8962fd4c9511aeb88d0b17654184ae
  | 8, 46 => 0x5734e0e302eac76b2a5831400a0ec3d31350a52b8d3a06164acfd9caa35c6b4d6c7c60c6c88306835b0681de
  | 8, 47 => 0x6157966cb78e077ac5d87ad7642a802e4f0bc46859302e82ec7d350635c0181c306292edda9406156112b26
  | 8, 48 => 0x9c342b703105d7569d588a9c0f6b8d80b846e6a65b9458b7edd84eab35b10e4a8aa3752bf56c562d5c18bc7
  | 8, 49 => 0xa2b4ceb8831a9d510171e4416874f25d64655c6ac9f703f5d10503073957aa182e4d20c06754f4156469890b
  | 8, 50 => 0x2f4dd7b1de3bc778171ec82360699ad0a6968ea28176bd50e9e2fbb7362e57294ad80c6b15c8a5775c4582e
  | 8, 51 => 0x609563859137424a9a52ca9e7829ed7e060731cf8d0b2f531a8830484542545735289e2b45a544a788e756c
  | 8, 52 => 0x4656c598a09a6752ec8a83a740c417150a5b4991901fbb15525e596aa6aca61570b8553009557ac14beddc40
  | 8, 53 => 0xa9f5e46c54b56f5b29d0303671beecd381a111d2604eb1172d12d791175b2ad54d794a50e25d60629f068533
  | 8, 54 => 0xa9752e98b799ad54eacd8b63160149817a6207d4a2bd985532e727f73e998dd29c3bc7897d204ad15a29e46f
  | 8, 55 => 0xaca0c018dad3ecbecef54ab227780bd717954b427564b5a9e6b984e1d14b6b42c46b352ea790b82357ecf589
  | 8, 56 => 0x97805c0bd2ca68af4274234855c2c454507b1c2bd1deae6cc6a882eb694eaead67a94af6a657946f5cc77d72
  | 8, 57 => 0xbab5c961ac71df5dabbd4d9e54fea5d4c8deb22a239f82c05d63d77a636c86c531b6207ebbd816aebf1f19ad
  | 8, 58 => 0x4f00baeed6ba897729554cb01540ee5353ed65018031bb749eabd43b9889503ac343d2bac090b979100175da
  | 8, 59 => 0xa6a8fa54598389624ef01fa6b5267959041562111d55b7a0c6a71f9b789e02734852965ea582e404b1c0bb57
  | 8, 60 => 0x1a06f1541deb8b53eebddd3703bd4bd62a7e07e571de70b6501ed94a9f5711284206077abf531a677283f031
  | 8, 61 => 0x7940b8ef4707b4721e3aac47d6200bd4bafd5b2cc555a6b602ad09254b5b027562b0e6a29fdbe3b288696cb7
  | 8, 62 => 0xa8c6b54b831bbd4e8d69b519c05d4653fa48138d455e06362ea9d77063655c822506162257568a836006c533
  | 8, 63 => 0x8e15c00b81752960ad05b2b1d5b69ad339d2722a4030afb1bec244cbbe8314a02eac27dab4544ae60baaa1a8
  | 8, 64 => 0x3e3401884ead351aa71d903f542d9da63bc0f5bc1b5b8b2f2e6831b628952aa944493090b5e08329c6925b4
  | 8, 65 => 0x39ed686824d11770ed95b13bc0c69aabc062362d7d5fa974d2575e1b036caa30315567a8171b48df5a00fd8f
  | 8, 66 => 0x3c1542c85b4bba0ba9b44c9514d298d3302f78ab6596b2a6e136d4244b566bb0318de6e237d41ae14e80624c
  | 8, 67 => 0xac4de2ba5286080bac035752870d55db25e36c6c1d50ad29c6465aab5f4d25459e6af5c6ddd311b0cc1a9d57
  | 8, 68 => 0x9d512bca94a6d572d9d3f8e0729f1d89b7e36150570af20c6a0d73a4d4c512d53b135253e8d8ac605e9a831
  | 8, 69 => 0xbbc42eaa10ba8d4e598d333bd542b556cb76772379deb800c598d467b55562f88ba96a529ec4cac155cef030
  | 8, 70 => 0xab0d06b0593a620c4184ae8dea800fd68a636984952a3c87aeaad4dbab6081ed493f2a313c8d006007c67590
  | 8, 71 => 0x6af4a81856ca97566b6031548d5c182bc95d55512d4b060031265bab115aa96da06ae3bc67558a975b54a4e9
  | 8, 72 => 0x43d5f2a75599d221538d9c05ca52e29deab32f80fcf24e2776a6d80aa34e8681de3bc342bd308a673cae282e
  | 8, 73 => 0x194da9227f117732a9d68ac57045902e06317c183fd4796a6bb279b035fea4a0ab4a99ab88f17c75a00bd6d
  | 8, 74 => 0x5d499abcae2a14cc27547b028941853aadb1c2cc55955013ae2afc4da9e2c02cf38805eafaf996f662d9308
  | 8, 75 => 0x414a50684c23bd1bded54b5187d9054b745aa90184b7af7704183573ec69818a1a95c0c13f84205d5401e9c3
  | 8, 76 => 0xafc03299cb756f78d4a5b2b036c40fb9c06086a9ac1102f5a29a59aab0d06b48d8ab3542b85408df5c69e54e
  | 8, 77 => 0xa98909bc470aae6a2abd55b0f63a38547b72f8017557b7761ebbaa9a7e0c6c7831bc93c8175463cd552b4d5c
  | 8, 78 => 0x63722c42bc8475b137ddbafd1bd4a5e6b00d5eb4d4ead89b2f2cf2ac15d511a7f6a6de29b1e0690712ccdb7
  | 8, 79 => 0xae80314a2253c9542b582ea5b66ae1abd73f54e3859a3876c6a9ab7a75621f00d00635c0fbd984ff79c1704e
  | 8, 80 => 0x616c544d4e52907176031062766d95b1a689b017288b100c2a5031b0f4d6d2d4c6395f2b0d34a96aa0a801f
  | 8, 81 => 0xa6c1094a5576380f4181b48df5cebf1afb780c2f45974f14d912d62368a51202fbb0e0b8f60ef06151a99db2
  | 8, 82 => 0xa9877912c1c3d54c6a5dea4c753af3d37b99512a6a94a5ec5637a42aa607ebbda844a0f6ab8d0bd27dd21030
  | 8, 83 => 0x637051bd453d9726a65db0628dd012efa935c4f046fada1fa96ce958f57abed7ea9213ae284eb9961ede017
  | 8, 84 => 0x5294cae6533b1766ac49d9060cdeb65339d36446802ea7d102a5a78a94d5ef6a78b0357e96d2cbd813af59b4
  | 8, 85 => 0xb0166aaf547a9e6e00bcd6b2f6f9d15884e007ea753597d5c698db7a96789ed56f3bc77addd818de9e6acd3a
  | 8, 86 => 0x9797153f88ba860f40fd558e0be9269f9b915b2e9d7c8e0f8ea75353f26a2afd17116360f5440a99556a81c4
  | 8, 87 => 0xb82d06c000c7c16c90d1f6ae0360d427dada7110656d3bc42c275315f80c6bbd3ab8a36298d6d9d2a500f9eb
  | 8, 88 => 0xa587781853605d54aaad5cbcf61eafd5005d5cc271ac8e1542e0d54ad8894d4526ae151eaac4cb0a07d7b350
  | 8, 89 => 0x950cc296d4a03eae54a54d44a766a3d50aa15c14a568aae13ae2d3fbdd756c0d3aae14e699d59b035ded6d67
  | 8, 90 => 0xbaab425b8d0a6298e9d02e05d5c418d4ea7c711e55333507780bd5c1df4d8e2537556be86803003f2dee3d32
  | 8, 91 => 0x2f540dc4706b3568dc0d8b01556a08ce8e1562c03e01b15b2bba20ad67e101587b8764ea1568add4d525d6b
  | 8, 92 => 0xb42d7a611cc3c72a14a04ebde360f055809d5c58a031af3732cbd6c3bc0c2ec1bc62918931d63ab407ec43da
  | 8, 93 => 0xb2d6094a57d44b1bed5d6cb64d36761f6ad956aaf8315fd51ac102e05d6462fd4b3bc3a0ef56cb8aa25f1830
  | 8, 94 => 0xb995b2b402e6af1bd58d6c0636d00626d3ec0f50adc2a9952ed881703ec1c6852dac1498f181f52957477cbc
  | 8, 95 => 0x602cab85440fca52b2d605d56f80fbe05912dec455582d5ada0d9d1d11beacdcc5280b8e1d3faa34c6ca53c
  | 8, 96 => 0x7c0ae65bd4205d5dd7f5eb02f5a2380ce44b556d91f6ab436077d7671b100188ef8e0778d79c4b3013ac8289
  | 8, 97 => 0xb5877845d6c682362a7d6c34d4cd16cae06213ada54babb77021590b455ae57393aab2ddf183052749aeaa25
  | 8, 98 => 0x62b79c18d5c0635fab821202e0f4d7d71abe0bac89c4b132dd61d5e03f5a14653caa74b5a401f5f330ae2a25
  | 8, 99 => 0xa4f1c2bddc2b0f7546c545b014d5ab9cc7c12b9cfa8c9852de98d71a487380bbca98564018341ae15b2a58d0
  | 8, 100 => 0xa9c71181555aa174299d505595ac1e8d8a7f59ab4017aee7aeaa8313873cac25581b086900524baab28f6030
  | 8, 101 => 0x1b099911d9a44b75e37d6806370ab5b84a896c946546b1c05ea1d315289b6b8b9c3bd50cef2559841f8fb559
  | 8, 102 => 0xbce0c2ad1de52955ea154e05d622ad541a726cea5cae116711a0d36528a52385508807380f831b1a7daaad98
  | 8, 103 => 0x4e67d9788d844b59ac2d88aa03beabd35b8761ec00ef6894daeeadfa98d054a39fba690ab1dbba753a512831
  | 8, 104 => 0x880bdac0294a62789ed5804469b534a25061756b5b020637314a57019c7daa853ab34d04ec831ad951ac4255
  | 8, 105 => 0x3f762382fb0635b2aac70b3d56ed7085a9d7c46c59a3ec07c185f01b013a9254a83362ebe82e683562b9cb7
  | 8, 106 => 0x3156cad89dea494baed5f2b1161ee2dc1a6842d1283110aaa0684bc5296f6a21ebafaadec059db092f14bab9
  | 8, 107 => 0xa1e1454a557b2a0c56555e5914c637a048de360ef54cb217ac1ed9e499492cc46fb356400f83d52961aa69e4
  | 8, 108 => 0x21622ea4d310635098c293a495065f1e396f7cd121c4b572a1619a64cd566ad5d0bc52dc1846fab96f6b62db
  | 8, 109 => 0xaa155699aaba6a81ebf53c35b4d2a7dc5be34d0d9d80b648de9f9f6ad4a680fd5544b572cb8efad67dab4555
  | 8, 110 => 0x9840ba93030a6355cfc553b0572077d43984f68dc555b3b582385554ff5b018d2d3f0f8ea7a6d666362b0d70
  | 8, 111 => 0xa8d4fd5cdb9b0154536dc84466cd52294ada0bab64e9062bda0b04ea9e362e2d9aa4f5acd6a1e1b15a2ebd77
  | 8, 112 => 0xad97d59b82eb8487dabd5ab220c6bf0ce6677d2ced6cb03622a0d24af822eb0d58a9ca500bcb75295da37831
  | 8, 113 => 0xb060c63859eab2362bc9f602e8929b20ca48f82abd6852961a205b2a7805ceca9464b4ac1ea94aec05e98d5f
  | 8, 114 => 0xad822d12dc2a675b0171de978956a5d273bd526cbdb98e09fedc542a78f6a98cbc09ca50ef2efb46361f03da
  | 8, 115 => 0xa480ba38526529532c9ac7ad8766935cb1166e191d7b6615a0ef031b2ef6ab6357beca52abdb411749aaec6f
  | 8, 116 => 0x2175a2ee24daf958512d71b954f00bbfdb9951a9c357a9f690e204eb2952ebb585a4955d0d03105d5113ca12
  | 8, 117 => 0x96eade9aab1bc8bd8f028305c9fc85a9403f4dcfb5dc1b088c3f5473d60c6e65c596f5306c1b3abb52d1e526
  | 8, 118 => 0x5d5a0e2588984b3e9e52405d7229a8311b17213f9e0a8d52ea7030ad00c6ab04eab56e868341a6b0e93839c
  | 8, 119 => 0x8e11c14a0174df5c2615413bc0c6dfd8da8c956a588b05c362b6535afc342b8817beeaa692591ae3620685e1
  | 8, 120 => 0x8995aeca031ad20c2f81d907b756ae5f5a58a300f830ac35ccef5ebaa486a37842b236bec4553aab796ae9de
  | 8, 121 => 0xb100f418030a7407d4a031b2d65958b44a6d64220223060a50f0536a7f7b8f31de3c164d4a559a820c6add2a
  | 8, 122 => 0x480b10f2031ad076459553b997e112d881b165e6156e02f5b1ed597529604ef535ac40c5ed4ae8df6c4189c4
  | 8, 123 => 0x52813a930308df57d7b225bd75b2931f602f716ae1eba6b672a85b2abf6101726d3c8711465d5aab5d14a10b
  | 8, 124 => 0x96f176e554ea736d65bd6905c6b417569b0877ace08b063608d65c1ba717d4a54b05d4f018d24116b41f1b24
  | 8, 125 => 0xa87504459ecaa16e6b8a946834c57b54f562a52c256da5a6e516d3fae15a18ada24ff516cd58b09d492c58d8
  | 8, 126 => 0xb5a0c6932947c60b94a46f7c7706dad91a823bec888b3bca5237a1ab275ce99cbcaef6d6c0d4496e42c18357
  | 8, 127 => 0xae7621ed591aa0d5ee1a947c749292531116b3698b577c0d7a5753c448a50f004e05d778e259a7b4712b4bda
  | 8, 128 => 0x6ae0c2de53a116bbd4a225aa72f2a2269aaa33ad91ea09c900ef470b0f516ee5334395b0ec8319e40c6b654e
  | 8, 129 => 0xac15deb452a1167ba9e030b855301898a3eca32a959544b5b2a62f6a897e69e5a1ab32ba9e10ba876fc17440
  | 8, 130 => 0xa634d477c925280f6b2d53aae22e920d01d12dc181f6117492c683143e362b41bcad898d4a576a6b49a379c4
  | 8, 131 => 0x61585a25b2b631c292593baa22e9a0ef05c0c12003dae60c6e2d9aa620c018d6509c22c77d84b527dec2384
  | 8, 132 => 0x573656ad5faa4952a924e9447622b0d89a9c362ae55b4080c41888b0615daabd4143c3beb4577a827e141cbc
  | 8, 133 => 0xa675fafa9e05280ba385e7a6cf6aa0831aeef6ac001f1160c5f19deab954018a946ae782d88318bf2493982e
  | 8, 134 => 0x61566748d8a886b1abd6d9d3755025c58e0a5018a945ed1c29546fb1b1314a5b95ec07cec8b2bea9fc175c8
  | 8, 135 => 0x635fab0576aae896c0a94aa08b238031b211bed0c4c3c00c46c5c2bce9fec454c3c00c52aa67ab8d0559294
  | 8, 136 => 0x71b1c2ab90b1175f6cb8ef7c0f8d463da682a50ef55bb563be382ea6ae0c14a535a795be921f6a73130fb294
  | 8, 137 => 0xb44a0e2fcbe95d499f1830a9e88e98d71a99582c8cb87c60badcd9506042c6c5e7b8af2eb9d4e3c87da38030
  | 8, 138 => 0xa9f622dc9de6887aec257303f2dcef5b48be8c86c030595605f1bcaad02cab5b577c758637d6803f586b8357
  | 8, 139 => 0x5d4c418c70a99622c2cbcb234f01ea94b63571981e09d277ac41e00616214a3dab5aa514a04e8e036120042
  | 8, 140 => 0x11c1abd73216a52a1d74b980c4ef470898a529a9d9b94712b40d8ae03380fd88a789e14a5b103e0c63802e
  | 9, 0 => 0xc037a40b82ea9e13827550c0178ea7d6844a05ef1dffbe77faf48d0bfa342f6dfc02e0f6fe8d0bf97eec0017
  | 9, 1 => 0xbf978ea98d0bd205e9b54cbd34d8270d0060342ff56cb1013ab4a94bcd7f301571bf213ab8dedb0a05ef1de9
  | 9, 2 => 0x9d614685e3ad74fc175e3a7405c18df9b0a3400bd4c06005eb65fdbdb7ceb65fdbe605ea60d01a17f027031
  | 9, 3 => 0xc01582b8de6bf80c2c2df309c0c6af294b0005ec05f3bda13a9883005c13827017a6213a98d5cbcd80c2757e
  | 9, 4 => 0xbfb79ac2de909d64ef9dfcbfa0c0275f305c05c0bd6cbe752c6802ebfd4c46852dbdb8040bd85bd205ebbde6
  | 9, 5 => 0xbe77ce9681702e05c18555bfb602f9dfc09d1bef98305297fea65e61df79ac2830a8f4c54a5930615fafce01
  | 9, 6 => 0x2e0c0275f309d7b6c5d6809d53c77d5f09c13aaf56cbf813aff53a09d61d4a5ffa5a0f701030bc77b699d59
  | 9, 7 => 0x5d7f4ef58807b54d4a5fcc0605eb484ead3542f684ebf37b6c2dedbe75a2c2e03a7f7e6f1d4b06180af6e03
  | 9, 8 => 0xab97b468017c017b427017ad75b30102ea960ba9ade6c07532f6dff0617ec6857105d54c180d002f802bf57e
  | 9, 9 => 0x9d808175ed1a0342c05ed09d1bebbd4cbd213af9830ac17e4185ff1a14c698dff09d7cc275febff812f35ed
  | 9, 10 => 0xa67567016031a17b6f355c09d7fea3dffbc6342f981709c05ef9d87bfb7fefe535ab95af01533bdb80ebbd85
  | 9, 11 => 0xbf362eff585b177b418601c060baf9df31a00b81703dbe60f512df905c0c2aae0205d80af6dedaaa0bb01817
  | 9, 12 => 0x9d7cef98300617a70181709c8942704e05d79affd88aa17b40b82e05c0f46804e07aa52ff8efc0613b01d6c
  | 9, 13 => 0x7a0c237e03bdb7e41e84ebf34c6fc817b10342f9a940617cf00017ad980af6d680617a4185710617ff0154c
  | 9, 14 => 0x5e60620f6f984ebd20baf3030b0b7e54a5f9c040f6f6d4c0601381804eab81382758709d802c054c
  | 10, 0 => 0x1380b83d07a0f41e83d07a1381e83d07a05c0b84e07a3401e8d0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 14 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_61 roots_61 9 s ws hint
  | 1 => checkCutEntry dom_47 roots_47 9 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 7 s ws hint
  | 3 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 4 => checkCutEntry dom_31 roots_31 8 s ws hint
  | 5 => checkCutEntry dom_51 roots_51 7 s ws hint
  | 6 => checkCutEntry dom_11 roots_11 4 s ws hint
  | 7 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 8 => checkCutEntry dom_55 roots_55 10 s ws hint
  | 9 => checkCutEntry dom_44 roots_44 4 s ws hint
  | 10 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 11 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 12 => checkCutEntry dom_60 roots_60 6 s ws hint
  | 13 => checkCutEntry dom_46 roots_46 6 s ws hint
  | 14 => checkCutEntry dom_25 roots_25 4 s ws hint
  | 15 => checkCutEntry dom_62 roots_62 7 s ws hint
  | 16 => checkCutEntry dom_35 roots_35 4 s ws hint
  | 17 => checkCutEntry dom_39 roots_39 7 s ws hint
  | 18 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 19 => checkCutEntry dom_21 roots_21 4 s ws hint
  | 20 => checkCutEntry dom_38 roots_38 4 s ws hint
  | 21 => checkCutEntry dom_15 roots_15 5 s ws hint
  | 22 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 23 => checkCutEntry dom_57 roots_57 5 s ws hint
  | 24 => checkCutEntry dom_43 roots_43 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 11 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_47 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_51 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_44 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_60 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_46 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_25 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_35 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_39 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_21 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_38 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_43 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_63 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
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
private theorem z6_208 : ∀ i, 208 ≤ i → i < 213 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 208 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 213 → Z 6 i = true := (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208))))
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
private theorem z7_752 : ∀ i, 752 ≤ i → i < 757 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 5 752 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 757 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split z7_48 (range_split z7_64 z7_80))) (range_split (range_split z7_96 (range_split z7_112 z7_128)) (range_split z7_144 (range_split z7_160 z7_176)))) (range_split (range_split (range_split z7_192 (range_split z7_208 z7_224)) (range_split z7_240 (range_split z7_256 z7_272))) (range_split (range_split z7_288 (range_split z7_304 z7_320)) (range_split z7_336 (range_split z7_352 z7_368))))) (range_split (range_split (range_split (range_split z7_384 (range_split z7_400 z7_416)) (range_split z7_432 (range_split z7_448 z7_464))) (range_split (range_split z7_480 (range_split z7_496 z7_512)) (range_split z7_528 (range_split z7_544 z7_560)))) (range_split (range_split (range_split z7_576 (range_split z7_592 z7_608)) (range_split z7_624 (range_split z7_640 z7_656))) (range_split (range_split z7_672 (range_split z7_688 z7_704)) (range_split z7_720 (range_split z7_736 z7_752))))))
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
private theorem z8_624 : ∀ i, 624 ≤ i → i < 632 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 8 624 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 632 → Z 8 i = true := (range_split (range_split (range_split (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64))) (range_split (range_split z8_80 z8_96) (range_split z8_112 (range_split z8_128 z8_144)))) (range_split (range_split (range_split z8_160 z8_176) (range_split z8_192 (range_split z8_208 z8_224))) (range_split (range_split z8_240 z8_256) (range_split z8_272 (range_split z8_288 z8_304))))) (range_split (range_split (range_split (range_split z8_320 z8_336) (range_split z8_352 (range_split z8_368 z8_384))) (range_split (range_split z8_400 z8_416) (range_split z8_432 (range_split z8_448 z8_464)))) (range_split (range_split (range_split z8_480 z8_496) (range_split z8_512 (range_split z8_528 z8_544))) (range_split (range_split z8_560 z8_576) (range_split z8_592 (range_split z8_608 z8_624))))))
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
private theorem z9_48 : ∀ i, 48 ≤ i → i < 64 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 48 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_64 : ∀ i, 64 ≤ i → i < 80 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_80 : ∀ i, 80 ≤ i → i < 96 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 80 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_96 : ∀ i, 96 ≤ i → i < 112 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 96 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_112 : ∀ i, 112 ≤ i → i < 128 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 112 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_128 : ∀ i, 128 ≤ i → i < 135 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 7 128 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 135 → Z 9 i = true := (range_split (range_split (range_split z9_0 z9_16) (range_split z9_32 z9_48)) (range_split (range_split z9_64 z9_80) (range_split z9_96 (range_split z9_112 z9_128))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z10 : ∀ i, 0 ≤ i → i < 15 → Z 10 i = true := span_ok (by decide +kernel : span (Z 10) 15 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z11 : ∀ i, 0 ≤ i → i < 1 → Z 11 i = true := span_ok (by decide +kernel : span (Z 11) 1 0 = true)
theorem checked (s : Nat) (hs : s ≤ 11) : ∀ i < NN s, Z s i = true := by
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
  · exact fun i hi => z11 i (Nat.zero_le i) hi
def RootG (s : Nat) : Bool :=
  scr dom_63 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 7 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 11) (h : RunD dom_63 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_63 roots_63 goal_63 12 := by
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

theorem low_63 : Lower dom_63 roots_63 goal_63 12 := S_63.noCircuit

def target (x : Fin 6 → Bool) : Bool := (12153157879595663371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [2, 8]⟩, ⟨.or, [12, 3]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 10]⟩, ⟨.or, [7, 15]⟩, ⟨.and, [11, 16]⟩], 17⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 target 12 :=
  ⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

def ptN (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val

theorem row_data : ∀ r : Fin 64, dom_63.testBit r.val = true →
    roots_63.map (·.testBit r.val) = List.ofFn (ptN r.val) ∧
    goal_63.testBit r.val = target (ptN r.val) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 target t → 12 ≤ t := by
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
  show 12 ≤ t
  have : C.gates.length ≤ t := hsz
  omega

end PEqualNP.Outside.V_meta_129622__k12_aux

theorem PEqualNP.Outside.V_meta_129622__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153157879595663371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153157879595663371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129622__k12_aux.upper, PEqualNP.Outside.V_meta_129622__k12_aux.lower⟩
