import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129955__k11_aux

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
def goal_7 : Nat := 0xd1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1d1
def roots_7 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0]

def dom_11 : Nat := 0xf0f
def goal_11 : Nat := 0xcc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11cc11
def roots_11 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0]

def dom_14 : Nat := 0x5555
def goal_14 : Nat := 0xccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3ccf3
def roots_14 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1ccd1
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_54 : Nat := 0x55005500550055
def goal_54 : Nat := 0x3333f3f3f3f3f3f33333f3f3f3f3f3f33333f3f3f3f3f3f33333f3f3f3f3f3f3
def roots_54 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xaa55005500550055aa55005500550055aa55005500550055aa55005500550055
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_58 : Nat := 0x505050505050505
def goal_58 : Nat := 0x33cc33cc33cc330033cc33cc33cc330033cc33cc33cc330033cc33cc33cc33
def roots_58 : List Nat := [xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_55 : Nat := 0xff00ff00ff00ff
def goal_55 : Nat := 0xb1b1d1d1d1d1d1d1b1b1d1d1d1d1d1d1b1b1d1d1d1d1d1d1b1b1d1d1d1d1d1d1
def roots_55 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_59 : Nat := 0xf0f0f0f0f0f0f0f
def goal_59 : Nat := 0xaa11cc11cc11cc11aa11cc11cc11cc11aa11cc11cc11cc11aa11cc11cc11cc11
def roots_59 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xaaf5005500550055aaf5005500550055aaf5005500550055aaf5005500550055
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_62 : Nat := 0x5555555555555555
def goal_62 : Nat := 0x33ccf3ccf3ccf30033ccf3ccf3ccf30033ccf3ccf3ccf30033ccf3ccf3ccf3
def roots_62 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0xaab1ccd1ccd1ccd1aab1ccd1ccd1ccd1aab1ccd1ccd1ccd1aab1ccd1ccd1ccd1
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_7
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 6), (3, 7), (5, 4), (5, 7)]
def r1sG : List Nat := [1, 2, 2, 3, 5, 5]
def r2sG : List Nat := [0, 0, 6, 7, 4, 7]
def mpG : Nat := 0x3f
def pool6G : List Nat := [3311470116864]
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

namespace S_11
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (2, 10), (3, 11), (8, 10), (9, 11)]
def r1sG : List Nat := [1, 2, 8, 2, 3, 8, 9]
def r2sG : List Nat := [0, 0, 0, 10, 11, 10, 11]
def mpG : Nat := 0x7f
def pool6G : List Nat := [3311470116864]
def xsM : List Nat := roots_11.map (· &&& dom_11)
def goalM : Nat := goal_11 &&& dom_11
def NN : Nat → Nat
  | 3 => 4
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x65926f6c21e7ded9183c791100f1fb7f
  | 4, 0 => 0x183c7911
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0a505c0cf00a0a303
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0xa99a70d326883
  | 4, 0, 0 => 0x993
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 13
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 12 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3aae35928e5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3c2ff1e2807
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_11 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_11 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_11 == dom_11) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_11 goalM u ys) : RunD dom_11 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_11 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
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
  scr dom_11 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_11 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_11 roots_11 goal_11 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_11 goal_11 := by
    have h0 : isConstB dom_11 goal_11 = false := by decide +kernel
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

end S_11

theorem low_11 : Lower dom_11 roots_11 goal_11 5 := S_11.noCircuit

namespace S_14
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 6), (2, 10), (12, 4), (8, 10), (12, 14)]
def r1sG : List Nat := [2, 8, 2, 2, 12, 8, 12]
def r2sG : List Nat := [0, 0, 6, 10, 4, 10, 14]
def mpG : Nat := 0x7f
def pool6G : List Nat := [13245880467456]
def xsM : List Nat := roots_14.map (· &&& dom_14)
def goalM : Nat := goal_14 &&& dom_14
def NN : Nat → Nat
  | 2 => 1
  | 3 => 6
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 2, 0 => 0x500db159
  | 3, 0 => 0x8773d62f74567b5861f8bd762c529ee11d70052f0e657dcb
  | 4, 0 => 0x1d70052f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x80801416aa85500a0a00156aa04444
  | 0, 1 => 0x1111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x102
  | 3, 0, 0 => 0x438340734063540343033023
  | 4, 0, 0 => 0x4303
  | _, _, _ => 0
def stateW : Nat → Nat
  | 2 => 12
  | 3 => 16
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 15 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xbf972a03790d
  | 0, 1 => 0x72
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x88afe68a85f66c
  | 0, 1 => 0x13
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 7 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 7 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_14 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_14 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_14 goalM u ys) : RunD dom_14 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_14 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z2 : ∀ i, 0 ≤ i → i < 1 → Z 2 i = true := span_ok (by decide +kernel : span (Z 2) 1 0 = true)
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
  scr dom_14 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_14 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_14 roots_14 goal_14 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_14 goal_14 := by
    have h0 : isConstB dom_14 goal_14 = false := by decide +kernel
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

end S_14

theorem low_14 : Lower dom_14 roots_14 goal_14 5 := S_14.noCircuit

theorem low_15 : Lower dom_15 roots_15 goal_15 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xaaaa, 0, 1)] (by decide +kernel) (by decide +kernel) low_14

namespace S_54
def pairsG : List (Nat × Nat) := [(2, 0), (2, 6), (18, 16), (18, 22), (54, 22), (34, 32), (34, 38), (54, 38), (50, 48), (54, 52)]
def r1sG : List Nat := [2, 2, 18, 18, 54, 34, 34, 54, 50, 54]
def r2sG : List Nat := [0, 6, 16, 22, 22, 32, 38, 38, 48, 52]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [59606462103552]
def xsM : List Nat := roots_54.map (· &&& dom_54)
def goalM : Nat := goal_54 &&& dom_54
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x33e2d7b
  | 4, 0 => 0x86e9c2f8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x55005500000000aa000000aa000154000000000002800280028002844004400440044
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x8c84
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 55 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x3f0e7390a43ff
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x3e0c7300b68da
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_54 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_54 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_54 == dom_54) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_54 goalM u ys) : RunD dom_54 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_54 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_54 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_54 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_54 roots_54 goal_54 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_54 goal_54 := by
    have h0 : isConstB dom_54 goal_54 = false := by decide +kernel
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

end S_54

theorem low_54 : Lower dom_54 roots_54 goal_54 5 := S_54.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(1, 0), (8, 0), (17, 16), (24, 16), (25, 57), (33, 32), (40, 32), (41, 57), (49, 48), (56, 48), (49, 57), (56, 57)]
def r1sG : List Nat := [1, 8, 17, 24, 25, 33, 40, 41, 49, 56, 49, 56]
def r2sG : List Nat := [0, 0, 16, 16, 57, 32, 32, 57, 48, 48, 57, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [27595584307200]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xc52ec99bade3731b53e88f2c317adb13
  | 4, 0 => 0xbc812ecca2533b9559b0075a53e88f2c4b3af45d3aad8827
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xc0c0c0c000000000003030000030340404040404040400030303030303c0c00000000000300030003000300c0000000000000202020202020202
  | 0, 1 => 0xc000c000000000303000003030000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x3253204332032103
  | 4, 0, 0 => 0x782547320482904032037820472064
  | 5, 0, 0 => 0x78204
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfe00e3a4a0fff00adaa005b5
  | 0, 1 => 0xac0f1c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xff006336f06ff90c90c90c90
  | 0, 1 => 0xc90f9c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_57 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_57 == dom_57) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_57 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_57 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_57 roots_57 goal_57 6 := by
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

theorem low_57 : Lower dom_57 roots_57 goal_57 6 := S_57.noCircuit

namespace S_58
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 10), (8, 10), (18, 16), (24, 16), (18, 26), (24, 26), (58, 26), (34, 32), (40, 32), (34, 42), (40, 42), (58, 42), (50, 48), (56, 48)]
def r1sG : List Nat := [2, 8, 2, 8, 18, 24, 18, 24, 58, 34, 40, 34, 40, 58, 50, 56]
def r2sG : List Nat := [0, 0, 10, 10, 16, 16, 26, 26, 26, 32, 32, 42, 42, 42, 48, 48]
def mpG : Nat := 0xffff
def pool6G : List Nat := [64021755592704]
def xsM : List Nat := roots_58.map (· &&& dom_58)
def goalM : Nat := goal_58 &&& dom_58
def NN : Nat → Nat
  | 3 => 4
  | 4 => 6
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x8ce1d35d6afaed4d6a280ab8209909ff
  | 4, 0 => 0xd2fd553f5f4bd11c209909ff20264dad1d5f388d0d863f3a
  | 5, 0 => 0xd2fd553f
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a00000000000141400001416020000000000000050005000500050000a0a0a0a0a0b41400000000000280028002800280404040404040404
  | 0, 1 => 0x280000002800000505000005050000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1053204310332103
  | 4, 0, 0 => 0x781048210402103719047804471064
  | 5, 0, 0 => 0x78104
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 20
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 59 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff001e0f61004a551effe100b5aa6b55
  | 0, 1 => 0xa1a0e1f0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe003e0f0000c6333fffc00039cc39cc
  | 0, 1 => 0x1c0c1f0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 16 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 16 (i % 8)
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_58 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_58 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_58 == dom_58) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_58 goalM u ys) : RunD dom_58 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_58 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 4 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 4 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 6 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 6 0 = true)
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
  scr dom_58 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 5) (h : RunD dom_58 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_58 roots_58 goal_58 6 := by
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

theorem low_58 : Lower dom_58 roots_58 goal_58 6 := S_58.noCircuit

namespace S_55
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (2, 6), (3, 7), (5, 4), (5, 7), (17, 16), (18, 16), (18, 22), (19, 23), (21, 20), (21, 23), (21, 53), (54, 22), (33, 32), (34, 32), (34, 38), (35, 39), (37, 36), (37, 39), (37, 53), (54, 38), (49, 48), (50, 48), (49, 53), (51, 55), (54, 52), (54, 55)]
def r1sG : List Nat := [1, 2, 2, 3, 5, 5, 17, 18, 18, 19, 21, 21, 21, 54, 33, 34, 34, 35, 37, 37, 37, 54, 49, 50, 49, 51, 54, 54]
def r2sG : List Nat := [0, 0, 6, 7, 4, 7, 16, 16, 22, 23, 20, 23, 53, 22, 32, 32, 38, 39, 36, 39, 53, 38, 48, 48, 53, 55, 52, 55]
def mpG : Nat := 0xfffffff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_55.map (· &&& dom_55)
def goalM : Nat := goal_55 &&& dom_55
def NN : Nat → Nat
  | 3 => 7
  | 4 => 193
  | 5 => 504
  | 6 => 270
  | 7 => 26
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xf1df5624eb76cd4ca48a66b79cef52b98a17d0bd70c4c148287d1532
  | 4, 0 => 0x4a65e3ef49f5395b48a6753247aa0fa845f660c744e92d954193425a4165b55b40a55c08409cd5143e9ce0bb3c2974d13953e952374246cf3712a33436cbc418356b2c383534f043341a1f0333f8c34131c140d031896d4f312c96e12fc42d292f8f39812ed3d3e32e1f3b212a4e83ae297d797427c1d05a26af60c2255799f523912d3e2361b6c92294500b219ad06c208c95be1f0479c41e9a9d7f1c52f7b81bd497b51bba86ff1bace04c1abda9cc1667bae615e71f40157e216f14f2eb5713625770124ca8330f09c08c0e8f52e10e30c31d0c684bb309dfd5e509d556aa097593bf08e2f8b2088b20ae069e59fd0187a6560137239200b62b94002f07c4
  | 4, 1 => 0x9138c30b90a67e8d8e43e3818c911c548b943f218b264c5188e17d2b87e08688878e4aec876a1a758768866e866fce91866d3d428512ba788494f96a845c07ba84289e8d83981c378254d9548201522b81057f9180c06a9e808c47bb7f4676ac7db94c547d0f83f9797442f77912efd5786eb7337769c54c76d8cfd77619733274951d77727703ab724ded73723926c9713c4996707a283a6fcfda286e4b3ac76ad2dc436a86628f6a406b8767656d0765f835f2653f873e61a7dc2b605e75af5f6429cb5f61987c5f2637955d62a4ee5d1cf9c75c4095095bf3fb2c5b53ed345a6cd97358541962541d84d853cdd467533524bb4fe6639a4e90e9794e31a4d0
  | 4, 2 => 0xfcb4a1c7fc561203f9995ab6f94a1fb0f7709a19f4aee239f4264efbf3b20506f2b8311aefd83203ef47afadec34b8ecea8885cde91b1e24e89228d7e86df162e81e40f1e783ae1be595e8ffe1d24ce3deeebd38dcebdd0cdbad44dfdadb4fdbdaa73e57da16bc01d0bf694bd064f553cff23d81cfbbcf90cf7a802bce936c6acc326f36cb92b359cb1e50d6c8f7947fc7f0287fc742fd35c46a7032c3cf4128c31b1778bffc5ed8beff81a5b7b22353b359a31eb2bf34d3b239e899af57cc53ad42d5d0ad2995b6aa378bcaa5d77239a57f9a35a15d9211a11abfaea0363d359fc9b2799e28af729bb271f299386ab597349ce6932a09b292c7526c922b7571
  | 4, 3 => 0xfe4bf52f
  | 5, 0 => 0x15bdd65d1578ee031483df771358686112e314db12a9544b11927a61118b1f1d113aa25d1136737f10d7a64f10773ac5100e454a0f4d35a40e5960cb0e1da1900ddb20840d9c07c10d946dd00d751e1b0d67cf620d668fba0cc0c6510c8e270d0c8ccfdc0c2689670bf730850bee6b3e0bd437990b293c610b1123b20ab1561109dfd5e509b7aed109b478de093d037708f9ffa208e58a0108e2f8b208886bd207d6490907c18aa107a75ffe0721bfeb06f888ad069e59fd05e7d5c205a15af704d7f95f04ca94c40470925e04660172045ab7b00440840b041f84f202d6e97802c293f302667a4d02548f35021e513501ae924f015eb384014ab98d0001c86d
  | 5, 1 => 0x3005a4682f5ee2712edaeebc2d67c2f62ca3a6292c912aec2b6ad2162b66a2db2b43d1ba2aa6e6ab2a7b58a929b4d32329b28589280e3ec227f40b1d274a1f2e271f425726cc887025b374f2253c6c432502796724c9f85a23d0532b23cd1b27239705a7236d2b7b22b2b23f22b257692298c30e2294500b228afe4021f1b9fd21b5d50c219d163e21803a672108750920835d341ff852aa1fb5d19e1f9c550c1ea736ac1e8109de1e48b00d1e3e24b91e2da31e1e2af34e1daa59791bd676ca1bba86ff1b149f371ae977661abda9cc1a631cec1a005979191f01f018fc710518d339c717b9423b17938c2b1671c1681635af2f16338da8162210f716063eed
  | 5, 2 => 0x494c56c348aa44cb48a8bb04488a72014865c34348447cd347aa0fa8474a2cf846a7f9d2457736344549c97f453857c84526298245239416451f143f44ada5b141c21e984109865540d7ee9c40d32614401d0f3a3fc224e33f1f93493eeed9163ecf93f53e25e0c33d65b6d83cef48743ca844f03c8adb583c4a1a673b8f843d3b692ddb3a27dec339fd60763998237f3968c4c0390a903a388acc753873aed8383d6ebe37e3a5eb37a825fc3783559236e6c8b836ce09ea36a0deba35b2135a358a5bf1356bb2ba356a32e534cd48b834a22a0334737428346cb74b341cc12c33dede7b33cc6b17336f1865322b6e273217f7b031f444fd3142b99530464288
  | 5, 3 => 0x6eafe3d76cccc2106c31ce486b93f24b69e10a2b68e6600a682b9c81681c07a168111a2b6798c319666eddf9664785ae662b380f66122ec9655260e7653470c86476bd386442aa0b62c158066180d1e261039b116083f4af607bccb6603318a86018e503601635005f61987c5eb3cac25db4b8755cf3f2555c4095095c3e96065bf52d115b1304495aedabc05a571d2e59a7fbdf588846925878d24c57e7a625577906125751e74e5662fe9f54ae2e95545086f553dda91f5396b4285339791d5336a00e52faeb7450e6a6ec50982011500091dd4fe65e384ea5e2764e58678e4e3b83e64e2b18d34d940c464cd919a84c6d97484b8491d24b37641b4962a076
  | 5, 4 => 0x8b9c033f8b402dc38a4350908959ecef87ba90eb872489c986d07320866d3d4285bf05a8854ca4e8854bcf3184f4cce484289e8d83e0d78383afaa5083981c3783431fa18329df87822b8cfd81f9508681c2718481adac327fa895c57f9d4d9f7f38d6df7f0519137efcff847e24d0af7e1dffb97defee2d7d9de2217d8d57587d6ea3657ce5968a7cde05107cc9b6c57cb3f8427c9537487c030c487b26855a7a6b5bbd7a4bbaf179ebcb4579e6558979d197a079535c1a78fcc882786efe8c78696e647701fcfe76fabc7675640c547549d8af7428f9437335e43e731f6d9f72efed36728eeb4971d4f9367193337b713c499670f1a600701bb13c6f8f698f
  | 5, 5 => 0xa9ca415da8f45d5aa8cbb65fa89edbeaa8793428a7cd5565a7408565a6a8f265a644f84ba610bdd9a60cc117a5d77239a5d0a58fa5be448aa52d3158a4f19bf6a2a2da4da177e6efa1575fb7a0dd3c66a0058f2f9ee4630d9e30426f9e0da1c49d33653c9cabeedb9c45d26a9bd98b619b48f5379b349e099960bb5a992e5adc9873bbf6972756029713ce8c96f3653096a62be09685af1d95d812e095bb889d9589136394ce414b94360cbf93509ef892ced5cd91050e5190eddeab90a67e8d90918c3d905cdfa68f7cae9d8f1cbef18f1a9e4c8f0f97828f028b4c8ef99e868eaf4a578ea467df8e83bc558db26d248d86df228cb8087f8c479de68c46f343
  | 5, 6 => 0xd69fe627d541b5d4d46e8df7d3cdd285d3b39ee0d394c0a6d34b6981d16130d2d121943cd027a75fcfe1d35ccfa1ef83cf355861ce58c30ecc7ec2d7cbfd40bccb1c30a2cad0e089caae5d3fca1a9275c91db542c7af0354c5f007d3c4ba3de3c44e9322c437da08c25cbe2fc1649486c0c194aec0912a16bf7f8666bf6db9e7beff81a5be93cae5be82a933be1f7352bd77d6bbbce3bcc4bb6faa88bb3ddfc3bae96a48bab45bc5ba9ed300ba228fa2b7e60ccbb7b22353b73f03bab6e92f98b6422687b6387114b5e971f1b5ae2b70b59fecddb4a12997b41556b9b3529809b1129fbdaf9dcdd2af06e65cadf650b7ac44c238ac41af2baa378bcaaa0d13c0
  | 5, 7 => 0xfdbf252ffcb90ecbfc7eafb1fba6b2a3f962009af9367298f8ecade4f8c729c2f7f7315cf76e8b31f75bdc30f71d61e5f68cdf8ff4e43a9bf4c50839f4aee239f3b20506f3020232f2b9445bf2800696f1d4e186f1c79501f1445edff141aa86f0cdc2a0efa466ebeea789b8ea623ca5e86df162e81e40f1e79e3ee7e794f86ae75874abe633f0a9e59b5ebbe5812b16e55a3ccae4f98378e4310ceee4057eece38ad18ae2fc4556e2c63db0e2266365e1f73b54e17ca09de1298632e0be03d2dd4f12eadd1188c1dcab91a3d9f00b22d96eeafad9664537d8a1bf30d7376d63
  | 6, 0 => 0x21b5d50c2182bb76216887d120835d3420430dda2008f5051e286fb21daa59791cab59be1c43f5f21c0f70781b58d5fa1b3fc8261abda9cc199d11721831440d17fcb75317b2a16d164e224616175111161611691570480014a6b23413d1ffbe13c0a56113a671bc133ae37c12c3ea3912bc9db911927a61111a234f10aca41e1085cab810710c501056e1ad0fa80a5c0f7a2c460f2d56380e9757710e50dca60ccf06a10ca1288b0bee6b3e0a5e13fe0a1c195a09f08b5809b478de099a453908e2f8b2066ea6de062565c005d03a1d05c2aad8046f0bf60322b61c02524f20024a52df0211824901e5f4470176ab7100d1709f00804d26007a1d53003c1023
  | 6, 1 => 0x56438df5551d18f75468cfd85159c67a511544f24f577b814f3d47dc4eae918e4e72fc2c4dd5ab314cb41cf049074e7a4865c34347cf14f8479e5ac5477f15a4459eca23458761784578ba8f44f99c16441b9413416dcc4a40c6c33940952ec23f020b743e5066413d7cca673d22f5d73d08c2323c7becc63c61b9213bb10e333aa3c6ac3a27dec339f23b4437b848e4375c925536e6c8b836a95e2935c85379355327d83352dbce32abd2bd2c7c9cd62b4844bd2b43d1ba2afb0b6d2aa13bac2a28e49a2932dee3291eadd52886794928770473284bd6bb271f425726f831bc2659db2825dd97ca25905e7a23cd1b27236d2b7b2352f7d622afdb2821ce839f
  | 6, 2 => 0x8c479de68c2a344e8bf2a1508a5d2de18a3fc44987e8588e87ac813386d07320869f6fdc863cd907861e2514856379f1854ca4e88544b8f78202ddc981b750a681ac4a31811e803b8118f0137fcce0a17fb17ead7df95a5e7cd87af27ca93c367c7dae347a847ae579ebcb4579d197a07959a8bf792c266a783eeb3e7824b79974e14ff774c71c52744373fa73f63aaa72908bda701bb13c6edab9be6e6ed1356e01e2966de3f2776d263ee76d141bb36cf22bba6b70d9b56b56a6106b1135ee68c866b268111a2b67e3cb7066643a24657200c664ee17b563f25c0d63069edd61a0bfac602887c15f214d135f12804e5d5db0445d0008a45996289b58884692
  | 6, 3 => 0xe7eb93b5e55b1352e5371376e445f68de1298632dfe6ef12df4f67d6dd1e0fa6dbfaeb30d9d115ebd3806238d1cd36f1cb1e7674ca141635c91db542c7bf84efc7af0354c5933e73bf98b147bf413fccbe98f3a0be4f6e8cbe053fadb8148454b6e92f98b6422687b27b5fd8b14e5d99aff00714ab525bfca6bd2373a6a2efcea5e2e6eba5dffeaaa52812d9a3f876e6a3e41fb8a3c9ec13a26e0e1aa2103d09a0dd3c669e3895129e30426f9d33653c9ced096a9b722c759b48f5379a1405af990c6155972756029661eed3963660d192096e9e90cf1c3b90217cb18fd40b788f1cbef18f1300818f028b4c8dfb50e08db26d248d86df228d2711818c5f2bff
  | 6, 4 => 0xff3c613efc6186b5fb68c60afa846335fa7716b0f3b20506f20524ffeea789b8eda90527ece08e9decb5009bebabc705eb919360e9d907e1
  | 7, 0 => 0xfc6186b5fab4a6aeede69525d1cd36f1bf98b147ba2e0454a5e2e6eba3f876e69d33653c9661eed3963660d18c2a344e6e21827567d0cec244608fe22932dee32659db28236d2b7b2352f7d6199d11721249c6e811927a610ed4e76f0893e0840322b61c003c1023
  | 8, 0 => 0xa5e2e6eb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc003300330033cc00cc00cc00cca500a500a500a5aa00aa00aa00aa3c003c003c003cff000000000000f000f000f000f099009900990099
  | 0, 1 => 0xf0000000000000a000a000a000a0550055005500550000f000f000f0ff000a000a000aaa005500550055c300c300c300c3f0000f000f000f
  | 0, 2 => 0xff00ff00000000f0000f00f0000ffc00cc00fc00ccc000c000c000c0ff000f000f000fff00000088000033003300330033fa00fa00fa00fa
  | 0, 3 => 0xaf00af00af00af0a000a000a000aee0000000000000f000f000f000faa000000000000000055005500550000ff00ff00ffff0000000f000f
  | 0, 4 => 0xf000e000e000e0f000f000f300f3f100f100f100f13f003f003f003ff000f000c000c00f00ff00ff00fffc00fc00fc00fcbb003300330033
  | 0, 5 => 0xfc00cc00cc00ccff0005000500050f000c000f000cff00cc00cc00cccc000000000000f000c000f000c0fa000000000000e000e000e000e0
  | 0, 6 => 0x880088008800880c000c000c000c0000ff00f000ffff000000ff0000ae00ae00ae00ae000033003300330e000e000e000eee00ee00ee00ee
  | 0, 7 => 0xe0000000000000ff00330033003333000000000000aa0022002200221f001f001f001fa200a200a200a2ff0000000f0000aa00aa00220022
  | 0, 8 => 0xee00ee00eeff000300030003cc008800880088e000e000c000c0f300f300f300f3ff000c000c000cea00ea00ea00eaf000c000c000c0
  | 0, 9 => 0xcc00c000c000c0ff00f000f000f0ff000a00000000aa008800880088ff00aa00aa00aaf000f000e000e0ff008800880088ce00ce00ce00ce
  | 0, 10 => 0xff0000000c000003000300030003f000f000000000ec00ec00ec00ec00000f000f000fbb00bb00bb00bb22002200220022aa00aa00ee00ee
  | 0, 11 => 0xfc000000000000cc003300cc0033f30000000000000000fa00fa00faf0008000800080f80088008800880f000f003f003ff000f300f300f3
  | 0, 12 => 0xff00f000f00f0000000f00000f000c000c000caa00ee00ee00eeee00cc00cc00cce000c000c000c00f003f003f003f0000fc00fc00fc
  | 0, 13 => 0xff00aa0000000011003300330033ee00aa00aa00aaf000f000f000c0ff001100110011ff00c000c000c0cf00cf00cf00cff500f000f000f0
  | 0, 14 => 0xff003300ff0033f0000000f000000000770077007705000500050005300030003000300f00000000000011001100110011aa00aa00550055
  | 0, 15 => 0xc800c800c800c8ff000f000000000000ff000000ff00000000f000f000000000770077aa008800aa0088ff00ff000f000fff000000ff000f
  | 1, 0 => 0xff00f000ff00f0aa00aa00a000a055000000000000ff00ff00ff00ccff00ff00fc00fcff00ff00c000c000000000ff00ffaa000000aa0000
  | 1, 1 => 0xff000f00ff000000000000ff00aaf000c000000000fa00aa00fa00aa00000000ff0000fa000000fa0000ff000000ff0055ff00cc00ff00cc
  | 1, 2 => 0xf0000000f000f0ee00ee00aa00aaff00ff00ee00eeff008800ff0088fa00fa00000000ff00ff000000ffff00ff00cc00cccc00cc00000000
  | 1, 3 => 0xee000000ee00000000f0000000f000000000aa00aa00000000fa00fafc000000fc0000ff000f00ff000f00000000ff00ccff000000cc0000
  | 1, 4 => 0xf00ff000f00fff8008800f80088e000e00000000000005500000055ff00ff000000f0ff00ff00050005ff000c00ff000cee00ee00000000
  | 1, 5 => 0xff00ff00aa00aaff000000aa0000fa00aa00aa00aacc000000cc0000ff00ff00880088ff00cc00000000ff00aa00ff00aaff000000ff00cc
  | 1, 6 => 0xff000a00ff000a0f000f00000000ff00ff00ff00aafc00f000fc00f00f000f00ff00fff800f800f800f8ff00ff00110011ff00ff00030003
  | 1, 7 => 0xff00ee00ee00eeff000000ff0033ff00f000000000f300f300000000ff00ff003300330000cc00cc00ccff00ff000000aa0000cc000000cc
  | 1, 8 => 0x44004400440044cc008800cc008800000000fc00fc000000000f000f0000ee000000eeff003300000000ee00ee00cc00ccfe00fe00fe00fe
  | 1, 9 => 0xff008800000000cc00cc00880088fc00f000f000f0ff00ff00fa00fa00000000ff00f00000aa00aa00aa00000000330033ff00a000a000a0
  | 1, 10 => 0xff00ff00ff00f0ff00fc00fc00fcff00ff00ff0000fa00f000f000f05000500050005033003300000000f000a000a000a0cc00cc00c000c0
  | 1, 11 => 0xff00fa00fa00fa33000000330000f000f000a000a0aa00aa00000000a800a800a800a8f0008000f00080cc00c000cc00c055000000550000
  | 1, 12 => 0xff00ff00f000f0ff00ff00a000a000000000550055f000a000f000a0aa00a000a000a0fa00fa00f000f0ff00a000ff00a000003300000033
  | 1, 13 => 0xcc00cc0000aa000000aafa00fa00aa00aafa00f000fa00f0
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x1060a3020904308060430107043020605302040330201003
  | 4, 0, 0 => 0x1206041c41306041e402061f1e41d06041c40f060d1c401061b1a4010411194180106044171606044020104114021514044130106044120104114100f060e401060d0c40b0106044
  | 4, 0, 1 => 0x2a06041940f04111c4022a060442901060d40f28060440227060440226060440225060440f060424406041c194230f060440206041c40614042240104110c40221140d4020120044
  | 4, 0, 2 => 0x201063a43901060d40201063840230283740f060436406041c3541734010040206331c4012b043240206043140f3014044022f140442e010604406041c0c40206042d42c2b041c4
  | 4, 0, 3 => 0x3901041142c01450442906041c40f0614044024406044130f06044430f0604401301d3744206041c40241060e40240060d4283f060443e01043d402013c1140206043b4290104114
  | 4, 0, 4 => 0x1060d22402010d11440062b0444d06041c41301060d43906041c4210f140444b01064c44b4006044024a06044490104114024004114020148044010604474013037194460106044
  | 4, 0, 5 => 0x10411224021404564130104114060d1c19402060d1c44b011b1141355060440254140440f06045340201525140201065040f064f0444906041c410060e1944e0f060d4010d11194
  | 4, 0, 6 => 0x1306041c40228060444b061b1c45d01041140106045c4015b060445a010604406040e0c40b06041c4020604594173404034022a060d40258060441d28060444e0f041145706041c4
  | 4, 0, 7 => 0x20604654010f060d4022a041140106641940201066440263041c402620604402060461401060460404111c1945f06140440604221c40204111c4400f0604428060419417015e044
  | 4, 0, 8 => 0x430f041146a0f060440106040c4010f04114150f1404402690436402013a1140268060d40201381140f06140d4215f140440106046741306046640221042441734060541029060e4
  | 4, 0, 9 => 0x6f2a060440201063c40230371c40201046e43904111c42f0f140442c016d044026c060444201060442114041940221140440f06041c40f140411439060d1c40201063346b0106044
  | 4, 0, 10 => 0x24006044011d060d45f0104114130604724020137714020d111c41306040e40230140e413060d1c40228060d40248041c45f01060d402100e1143401067040201304c4024030044
  | 4, 0, 11 => 0x11d04114010f0d1140106047540263620445f06041c401060d1941734090440201060d42c402b0441304111c402280411402060e744010f30374400604194024304734490106044
  | 4, 0, 12 => 0x2c012b0d4
  | 5, 0, 0 => 0x172306047d5004b01061b4007e0106044340155303753406041c7c50106047d7c502013014045177604111c5340106047b5010f0604375020106047a5790176060450201061f045177801060457702010604517762806045
  | 5, 0, 1 => 0x10411194172806047d5340206041c5342306048150201060d195000106042240002010411401760f04115830201060450201060436582020106045017604118150201300411500130106044020130068050201067f045
  | 5, 0, 2 => 0x178a0104115000201630441776301404517890106045880201060d502760614045870201060d5020106048651704111c7d50201060d85584020106045793406041c5790106047d5004e0f06044021006041c53406041c195
  | 5, 0, 3 => 0x341093060e5020106047459201060d7d591342390045178f06041c5021501060451734010411534022a0604517341514045177606043650104117d815340106048e5342a8d06045028c01060450206041b1c5340104118b5
  | 5, 0, 4 => 0x6041c194341055060e513020106045000206041c4760f06041c502019606045950201060457606041c815023006041c51734061f1e50243010604517490106045178776060d53401550d1151702400604594015506045
  | 5, 0, 5 => 0x170201060d5179801060d50106041119517437606045020106041153406041c8b5178a06041c5022101060d501061404195019706048150206041c665015576060d5173421140d50201041119502010614045020106041e5
  | 5, 0, 6 => 0x17760614045340106049c5179b061404502016306045173425060454b010604195550f06140454b0201060459a7e06041c5173406041c51701060d19506041c7d8158802010411500022a060443401060499587020104115
  | 5, 0, 7 => 0x206041c195173406042d52c020130045920106049e502010604715179a060d1c5020106041a51787760411517342a06045010f06041c510010f06045920104117d5020106049d53455060d1c50155060d7d517342606045
  | 5, 0, 8 => 0x342355060453428a50604517010680a450221010411517130106045880206041c5022f0106045a30106049e5a2340106045870206041c50155760411517a106041c5340130a037502210114045790206041c517019f060d5
  | 5, 0, 9 => 0x1721761404500010f0604417219b14045aaa9010604517a801060451701060da7517a60106045173406331c5010f3006045170104111954e0201060d5173406043151702010411517980104115340f061404534550604245
  | 5, 0, 10 => 0x179a04111c5799a0106045015506049e50201060453502ad0106045173406043b5020106ac0d5026906041c59a020106045ab3401041150201064f04502010652045173430283753402013037588022a060459206041c7d5
  | 5, 0, 11 => 0x173441060e502b20106045179806041c5b13401060452c020106045179a7606045000f0614044a3340106045022106041c517019f04115557606041c5b0340106045af0201060d502016d06045172114047d591ae0106045
  | 5, 0, 12 => 0x87010f0604534061404b350201040e11517022a06045ab3406041c5ab0106047d5173444060453402010d11517010411a7594020106045000201303744e0201041150201041151582345506045343906041c52c010604195
  | 5, 0, 13 => 0x20f061404502014006045178801ac0d5af02010411517b706041c5179a010604579340604b659a06041c815b5020106045179f06041c5020176060d502b401060450201ac0411588010f06045aa342a06045340210060e5
  | 5, 0, 14 => 0x2010411735000210060e40206040e1c501060419ba517344a0604502010604ba5b90106047d53402060d1c50201060d7d5170604a71c50002010d1144e0206041c50201040d1153e020104115003906041c402010604b85
  | 5, 0, 15 => 0x179b01060d501550f060d5af0206041c502017604115020141060450206041c72517be010604534a028060451734010d115bd3401060d50106043719534bc01041150206ac041c521010f06045bb02010411502013006375
  | 5, 1, 0 => 0x20154060450201060d11517345414045340204111c5020104117d5020106140d517340152515133406041c5173401065053402280604502010480115bf0201060450002060d1c47e3406041c5170176060d50206040d1c5
  | 5, 1, 1 => 0x27606041c534010604c55020104113d5bd34010411502010604c450201060456517010604c3517341404565c23401041154b0201060d51734060d1c5005f01060441701060d7d50201c106045020106049e502c00106045
  | 5, 1, 2 => 0x24301041156a020106045010f06040e51788ac041c517342a060d502302806045797606041c534010f060d502061f041c50201062b0d502010604c95c80201060454e010f0604502010604c75177606140d5020106c6045
  | 5, 1, 3 => 0xaf010f0604501060419ca502010604ca502011404115172a06ac0450206041c7d5340106047c5000204111c417340604595170176041150206041c36517157614045001306041c4179b0104115020604801c500022806044
  | 5, 1, 4 => 0x20130061b5cc0201060454b020104115173404111c501301d0604534010604cb5170104117d5010f06040d50106041c195bd3406041c510010604195020106041c50210010604517437604115173428060456f3401060d5
  | 5, 1, 5 => 0x130206041c5177606041c5923401060d517342a0411517a92a06045913401ce04500120106044179b06041c502012a0604534010f0411502012b041152c0240060451776140411500011d0604402cd010604500010f060d4
  | 5, 1, 6 => 0x20106d00456f3401041154b0206041c51706041c7d594cf01060452c0201060d500010604194020604111c50002010604417019706045013006041951734210424502013006045020614041c50206041c1e5340106040c5
  | 5, 1, 7 => 0x1734013a1157606140481502d401060450201520411517340138115002c012b04402010604d35340f06041c5bb340104d2502062b041c59a7e010604500010f04114215f01060450201d106045349301060d502010f060d5
  | 5, 1, 8 => 0x870201060454e0206040e5d7020106045d6020106045d50201060d517a101060452c0201041156f3406041c502010604a4515010f06045179a01060d534022114045923401041158c010f06045000106040c417346904365
  | 5, 1, 9 => 0x22114044799a06041c5020106040c5923406041c5010f06041150201060dd8510290106045a8010604815173401063352c4b0106045010f061404502010f0411588010604195000f06041c48701060419588020106045
  | 5, 1, 10 => 0x290106044d5020104115020106450452101060419502210106045173421140452c0206041c5a30106047d51701da06045179a0104115177606d9045020169060454b010f0604534550604c45010604190c52c01062b045
  | 5, 1, 11 => 0x2210614045557606140450201060dc75173430371c5170130377d5df02010604502010411de52f010f0604502010437115020106043250201dd06045af3401dc115390106041c502010604db517346c06045020f06041c5
  | 5, 1, 12 => 0x173430140e5020604371c5173428060d54e010604195e1020106045af3406dc1c54e020106045020106045153401060d7c5ad010f06045d50206041c51701ac04e05173448041c534552a060451734100e115021001060e5
  | 5, 1, 13 => 0x17344006045af010604195af0201060451710060e7d500490106044000240060441734013771502e20106045020106044c50106040e19517340d111c517010d117d52c010f06045020130060e50201060d1c5021001060d5
  | 5, 1, 14 => 0x1734280411502010604e3517060d1c7d5130106041c5020128060451734060e745340106508150001060d194000201060d40106040d195020614040e5340104117c502010604245020130060d53e02010604517344304735
  | 5, 1, 15 => 0x201060dd35490201060450201041b11501060d7d815020104111c5021001041153401060d8b502010604735
  | 6, 0, 0 => 0x20104114173401060dd36000201060480534e90155060461734e8010604600178801ac045e717340106046bb17340106046e61734010604617340104111c6173410010411617340106047361734010604e56173401e406046ab1734010604617a9340106046
  | 6, 0, 1 => 0x83173401060461734010604366821734010604617340130041163402010604116174e0201060461734013006806173401067f0461734013014046340201061404600793406041c5173401061f04617017606041c6171001760604600340206041c500020106047d5
  | 6, 0, 2 => 0x17348c010604617017630060460001550f0604517883401060d6173476061404617873401060d68417340106046170106041c7d617341006041c617100106047d617020106040e64b34020106046170106047dea6001734010411500bd34010604517340201060d6
  | 6, 0, 3 => 0x170201060d517343006041c617013006047d60002010604115173443010604617020106040d617340106047460002010614045af17020106046340155060437617880106ac04617341501060463401060481eb600000206041c4001701760604500179b0106045
  | 6, 0, 4 => 0x87bd34010604617340106041160034010f06045000201062b045e71702010604617342101060d60017760614045173406041c6661734010614046173402010411617a9020106046004b02010604500173406041c500170106047d517340196060469517340106046
  | 6, 0, 5 => 0x17342101140460000010f0604479173406041c617340206041c62c34020106046001702010411534010604817c6006f340106045173401060471617880176060461787017606046174b34010604617883401041160017342a060451788a901060461787340104116
  | 6, 0, 6 => 0x173401065204617210176060460034010604b351788342a0604617219b0106046883401060481687340106048160092340106045341093010604600e7345506045173421010411617883406041c617880106047d617873406041c617870106047d60002010690045
  | 6, 0, 7 => 0x17340130375173401041151634020106043761734b20106046172c34010604617342106041c617210106047d600349301060450002010f06045af173401060d69117017606046179a0106041c6002c02010604517340106ac0d617346906041c6179a340106046
  | 6, 0, 8 => 0x173401060d7d6001734010d1150017940106045173401040d11600020106043751734010604b8600af340106dc5af1734010411617017606040e6b51734010604600d502010604517340176060d61734b40106046173401ac04116173401040e11600179a0106045
  | 6, 0, 9 => 0xaf173406041c6af170106047d6173401760411617a9017606046173401410604600170176060d5173406ac041c617017606040d6bb1734010411617340130063761734010411736873401550604600173410060e5173406040e1c6170106040e7d6af17017606046
  | 6, 0, 10 => 0x17340106049e61734c001060461734015406046340130a006046173401060d11617340104117d617340106140d634020106041c634021001060461734010480116001734060d1c5001701060d7d50002015506045af34010604816173406040d1c6170106040d7d6
  | 6, 0, 11 => 0x1734280604500340201060451734430104116173430280604634020130060461734061f041c61734010604c9600340106047c51734010604c7617340106c604617347606041c61734010604c4600170176041151734010604566173401c106046003401a006045
  | 6, 0, 12 => 0xcc1734010604600177606041c517340106041c61734100106046173401140411600020106041b5a96f340106046173406041c7d600173404111c5171501760604600170104117d5173406041c36600020106041c50002100106045003401060419517340604801c6
  | 6, 0, 13 => 0x173401060458834020106046000106047d815173401300604617340614041c617010614047d600340106048b5173406041c1e6001706041c7d51734012a06046000001060419400000201060441701760604116000176060481500020130060451701760614046
  | 6, 0, 14 => 0x17342114045173401060dd8617883401060469134020106046d717340106046d5173401060d600920106047d5340221010604600880201060450087020106045000201060419517340152041161734010604d3617340106d004617340604111c617010604117d6
  | 6, 0, 15 => 0x88aa340106046d5173406041c600020106040e51787020106046004e02010604517341001060e61734210614046173401060dc761734010411de61734010437116d51734010411617342101060460017980106045173401690604600022101060450001557606045
  | 6, 1, 0 => 0x173401280604600173401060d517340614040e6173401060424617340130060d600000201060d400020106040d500af02010604517340130060e6173401060d1c617341001060d617340604371c617010604377d6174e340106046
  | 7, 0, 0 => 0x173410010604600340201060451734010604376d51734010604617340106900461734010604116173401061404600173406041c500170106047d5001701760604517340106047d6001734010411517340106048061734017606046e71734010604617a9340106046
  | 7, 0, 1 => 0x173401060d517340106040d617340106040e617342101060461788340106046173402010604600173401060451734013006046000002010604417340106041c6
  | 8, 0, 0 => 0x17340106045
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 28
  | 4 => 36
  | 5 => 44
  | 6 => 52
  | 7 => 52
  | 8 => 44
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 56 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 8 0) :: stateWires n (ids >>> 8)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xebc7c71ea3a38e09d9db635e5e7929f9fbefe02000c3c3c302020208
  | 0, 1 => 0xc20200001c1c30ca1a18601c1c30fe262493418186d606041c23e3cf
  | 0, 2 => 0xfffe000c23fc0fea3bf8ec202000fe3e3cffe0220015c5c71f7e7e79
  | 0, 3 => 0x3dfdfff3424249fe020003c3c3cf3400000001818601fdffffe023cf
  | 0, 4 => 0xc3c3c30c3c3c71c3c3c303dfdfffc3c20003dfdfffebfbfbe35c5c71
  | 0, 5 => 0xea3a38efe1a1863c383cefe3a38eea02000c203c00f602000c3c3c30
  | 0, 6 => 0x2020208283838e01fdc3ffe03fc03dfdfff01c5c713c3c3cffffffff
  | 0, 7 => 0xc202000ffc7c71140000035c5c713c3c3cf15c5c71fe023c035e5c71
  | 0, 8 => 0x1fdffffe06041ea22208c3c2000d7c7c71fe3a38ef7e7e79c202000
  | 0, 9 => 0xea02000ffc3c30fe260003420208ffe7e79c3c3c30fe22208fe3e3cf
  | 0, 10 => 0xfe023801404041c3c2000ebfbfbe003c3cf35e5e7915c5c7135e5fff
  | 0, 11 => 0xea02000ebc63b1d60200001e5e79c202000e2222083c3dfffc3c7c71
  | 0, 12 => 0x1fdc303c003c03c3838e35fdffffe3a38ec2020003dfdfff01f9fbe
  | 0, 13 => 0xffe600001c5c71ffe7e79c3c3c00fe02000fe02000fe3e3cfcbc3c30
  | 0, 14 => 0xffc7ff1c203c0001dddf7081818601c1c303c00000000000035e4186
  | 0, 15 => 0xe222208fe3e00001fc03f0001c300001df73421e48fffe3cffe03fcf
  | 1, 0 => 0xffc3ff035e5c30ca02000fffffcefffffbefffe0000001fff3401e40
  | 1, 1 => 0xfe3ffc00001ff9c202000f7e7e790001fc0f603e40fe03fc6fe3bfce
  | 1, 2 => 0xc203c30ffffe79ffffffffe23fc8f7e6000fffe03ffffe38eea3a000
  | 1, 3 => 0xfe03fc001c00300001e790001e79ea03f80fe3ffcf0001fcefe02380
  | 1, 4 => 0x3dfc3ffe223e08c3c20000018006fffe030fffe186fe3bfcefffe000
  | 1, 5 => 0xffffe79fe03e40f7e7e79ea02380fffe208fe3a000ffe7ff9fe03fce
  | 1, 6 => 0xfe27fc93c3c000ffffff9ebc3fb03c3dfffe3e3e38fffe000fffe041
  | 1, 7 => 0xffffffffe03ff1ffc2000d7c6000ffffc71003838efffe039003800e
  | 1, 8 => 0xca1a186ea223880001fbe00003cf01fc03fffc6000fffe38efffffff
  | 1, 9 => 0xfe22000ea3a208ebc3c30ffffe790001ff001e5e790001c71ffc3c30
  | 1, 10 => 0xffffff0fffbfbefffffc0f7c3c30c20200015c4000c3c3c30ea3a000
  | 1, 11 => 0xffe7e791401c40c3c3c3035e400021e1e38c203c00ea02380ca02180
  | 1, 12 => 0xffffc30ffffc300000186c3c3c3035c1c30f7e7c30ffc3ff001c4031
  | 1, 13 => 0x38e01e4039f7e7e79f7c3e70
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa04c4d3a2b2b2cbdadaebb1a1a285141410fd01000f3f3f3cececefb
  | 0, 1 => 0xf101000b1a1a284e5e5d702f2f3cfd01000b35f5d7aebebeff10d0c3
  | 0, 2 => 0xfffd000f10ff03f3b3f2ca2b2b2cfd0d0c3fd01a005d4d4d3f3f3f3c
  | 0, 3 => 0xbdadaeb0000000b1010000c0c0c3b101000025e5d702feffffd010c3
  | 0, 4 => 0xf3b3b2cf3f3ffffffffff5d4d4d3f3f3b2c0efeffff3f3f3cfd4d4d3
  | 0, 5 => 0xf3b3b2cfd0d0c30c000c0ffb3b2ca000000f3b3f2cf101000b3b3b2c
  | 0, 6 => 0xa0a0a28000000002fef3ffd03fc0b1a1a28004c4d30000000b3b3b2c
  | 0, 7 => 0xb101000fd4d4d35d01000b1010004c4c4d3b1a1a28fd010c0b1a1000
  | 0, 8 => 0x2b2b2cfd0d0c3a0a0a28b3b3b2cffffffffd01000b3b3b2cf3b3b2c
  | 0, 9 => 0xa2b2b2cfff3f3cfd01000b1a1a28fda1a28f3f3b2cfda1a28a2b2b2c
  | 0, 10 => 0xfd010000c0c0c3f3f1000b3b3b2c000c0c3fdedefb1101000b1a3b2c
  | 0, 11 => 0xf101000a04eb13fd0100002f2f3cf1a1a28f1a1a280c0c4d3f3fffff
  | 0, 12 => 0x2fef3c0c000c00c00000b3b3b2cb3b3b2cb3b3b2c0c4c4d302f2f3c
  | 0, 13 => 0xfda10004c4c4d3b1a1a28f3f3f2cfd4d4d3ffb3b2caebebeffff3f3c
  | 0, 14 => 0xfd4ffd3f103f00025e5d70c0c0c351414100c000004c4c4d3b1a35d7
  | 0, 15 => 0xa2b2b2cfd0d00002fc03f0002f3c00025d7b1a1a28fffd0c3fd03fc3
  | 1, 0 => 0xfff3ffcb1a1a284c00000fffffecfffff3cffffb2c0002fffb101a00
  | 1, 1 => 0xfd0ffc00002fe8f3b1000f1a3f280002fc0f103f00fd03fd7ffb3fec
  | 1, 2 => 0xf103f3cb3b1a28ffffb2cfda3fe8f3f1000fffd03fffffb2ca2b0000
  | 1, 3 => 0xb103b0002f003c0000a280002f3cf103f00fd0ffc30002fecfd03b00
  | 1, 4 => 0xefc0fff1a3f28b3b1000025c017fffd03cfffd0c3fd03fc0b3b1000
  | 1, 5 => 0xfffda28fd01a00f1a1a28a002b00fffda28ffb1000fda3fe8fd03fec
  | 1, 6 => 0xfd03fc00c0c000fffffe8f3f3f3c0c0effff3f3f3cfffd4d3fffd0c3
  | 1, 7 => 0xffb3b2cfd03fd3fff1000fffd000fffd4d302b2b2cfffd02802b002c
  | 1, 8 => 0x212104a0a2b280002f3c00000c302b002cfd4d000b3b3b2cf3f3f3c
  | 1, 9 => 0xfda1000a2b0a28f3f3f3cfffff3c0002ffc00a0a2800004d3fda1a28
  | 1, 10 => 0xffffffcfff3f3cfffffc0f3f3f3c42525145d4d000f1a1a28a2b2b2c
  | 1, 11 => 0xfff3f3c5d014c0f3f1a28b1a1000b1a1a28f1a3f28a2b2b2c4c025c0
  | 1, 12 => 0xfffff3cfffda2800025d7f1a3f28b1a1a28f3f3f3cfda3fe8004c013
  | 1, 13 => 0x2b2c00a0028f3f1a28f3f3f3c
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 28 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 28 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 236 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 236 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 236 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 236 then wireAt i else 0
def stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => wireDAt (fld ids 8 0) :: stateWiresD n (ids >>> 8)
def stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireSAt (fld ids 8 0) :: stateWiresS n (ids >>> 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 10 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 68
  | 5 => 241
  | 6 => 106
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe8825f62e5979118d9e6e79fd621f599d500c192d2cb6c8ecee31cdbcb1c30a2c2993ca9bf5740c4baed94dab7400aa0af5bc735aa908148a7cd5565a77698839e30426f9d33653c98ce986c95d812e093d4496d91050e518f40d8ae8e70988884a3fe657feaa0437e4ccb6979e6558979634cd0753337497078b2af6bb66c496442aa0b641aa78b5ca3bdc75c5c713455c4bdd6559ad1224dce896c4d940c464c1c8cdd458c7b6244c05c763eec912c3d0d0eb63a27dec335bca559353db81d28f7936726210db3249707d6211a88d71651beb516516d3813690bf50fca573f0e98e4f40d9c07c10b293c610a7573c108e58a0104ca94c40470925e016db0d6
  | 4, 1 => 0xf8e5eca6f5cdf078f531f4b5ea9bde71
  | 5, 0 => 0x2aee4bc92aac888a2a0695192983567c291eadd528f4ed17288679492697b06525e1b79c25dff1a22506b8062400a81123c6cd722352f7d6225368411fde1f051f83c3fa1f7459ca1d30a76a1d11ab9e1c41ce671c1870671bd82530199d11721915b22d1844727a1831440d16dfc610164e224616494132162838a1154c63ff14aae807132b12fc1324f570112e719a111a234f0f60ac3d0f39930d0f31ae2c0ebbc8470eb15bab0cba207f0c9667e00bc98e2a0a97226c09dbaf80099a453907d712df07c1826d07308f75072242f306fb432206881207062565c0046f0bf6038bbe22033abe29031db4bd0276fd6301956e550137bec000e13c0800992e1f
  | 5, 1 => 0x60f2cdc6602f30a9601e2a465fc4b3415e2317735d8da0e75ca4058a5b9cbdc15af4f1825727b52f56438df5559aa0b2518c533e517ea54c504e008b4f6fd95f4f06fbbf4eae918e4e9dc4204e72fc2c4c2055264be72c3f4ba5da444b60905e4af737b14a5b065d4a58bc1648cf6ace48af5d53482bf3d14578fab74578ba8f41eff3e0418c2a68417100a240952ec23fa334e33f8bd99d3e6c27083e5066413e1aade73d7a87d63cc9a0b23cadeb663bb5b3403bb10e333a5b975c392d0c6736e95a0735c8537933619ad732ce64ca3274626430d2d2b92fc3c6682f43bb8f2ecd18682e8ced382e1ffc322dc395c22d798f3e2cc1ee642b65b24e2b4d3bab
  | 5, 2 => 0xa26e0e1aa1ebab4ba16a7d5fa0be6b7d9b722c759add48129a065f109917ed7c9837113b96c42477962abfe995eb9fa1959a05df93a4c8cc91cbf96e90cf1c3b90ae63ed8e8a343a8e6bfbb28e3172f28d2711818ca45ba18c2a344e8ad806f78aad5a7b87ea163b86fc4d1886cf128d864426f985956d0684d44dd6843fdd798271b16081b750a67ffbdd637fe9b5387c32ed0479da56117959a8bf777ba6bf7402dfe5712742f96dd982e26cf22bba6b96839a6af3a0e36acd08e669c9c4ab68dd249b67e3cb70679bd60b66651cfa6610730c65e0254a658283dc657200c6652ffb7564610b7363f25c0d63a4b498632f1f996295ca0462430489622b6eff
  | 5, 3 => 0xfc6186b5fc15c69af20524fff131d693eb5c1b7ae74dbc05e5371376e1626cf8df674e0bd139ec44cb1e7674c7bf84efc653b78ac5f440dfc57af2d0c4f763acc3dbe2e6c3a558fdc1a046dbc17240adbe053fadbd3895d6bc8f12d6bc5ec514bc1872cebbf0a090ba2520f1ba12ffb4b5a7e99db59c0c79b4fbc7c9b44f5949b3feea96b35d5f6ab3386464b27b5fd8b165c3d7b0ac8cecb0261a32aa88dad8a9827e00a70b9efda68ebec0a5e2e6eba58d915fa5502bbaa52812d9a47c871ba319df47
  | 6, 0 => 0x73259031704b57ba6f149ea96ec086196ebff4bb6e2182756ddf7d246c5436476b4ba6a06b454bb36adaf0ae69b4de3967d0cec2663d229665538739650a9fb5642975e762457c065fd736de5d68cb145a3bd4ed57227ddb54cfd6d55496adee53083dc54e181c254ae1062c446534ef44608fe24451f24c3d69cb3e3c111c86379e153f362910ed326207383135faf8302266fa2e91394b2de82edb2b02e9f0251c74f32485f879219efe121bda94ab177d485b1760dd5a16a4c38515f3423f153da8bc12c3ee3b128b312f1249c6e80ffabc5e0fe011240ed4e76f0b0410e40ac26e5a0893e0840728131f0544f15804e9a55003f2196303de457102faf5b5
  | 6, 1 => 0xfab4a6aeede69525e96d8581e540dfadd70844bdca21c25cc53e9485c4a0223fc06c3a65bde63789bb2ae187ba2e0454ba154586b6b65401b30c18cdb28f5217afbb20acacfc0ebfabad67c5aa19ff0ea96ded2ca75d78c5a1722eea9f72e8ab9eda4198997e9dea9553dd50941ee1eb928aab7390aa02728ffb421a8c44f85a8a68fb8784d010b8828f11f68289d7c0802b286e7fc5eb4d7cb261947b10204b73a32292737c8a95
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x8c10100001c810100000
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 20 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x5001110400000110
  | 4, 1 => 0x4400104001411
  | 4, 2 => 0x40
  | 5, 0 => 0x800100000040490
  | 5, 1 => 0x20208400002000
  | 5, 2 => 0x8884000200040
  | 5, 3 => 0x34090004100c00
  | 5, 4 => 0x10021020554810
  | 5, 5 => 0x40100000800
  | 5, 6 => 0x4144000006c0800
  | 5, 7 => 0x210500000
  | 6, 0 => 0x28822020800a0000
  | 6, 1 => 0xa82028200a8200
  | 6, 2 => 0xa00002008
  | 6, 3 => 0xa8aa0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 9 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_7 roots_7 4 s ws hint
  | 1 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 2 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_55 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_7 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_55 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_55 == dom_55) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_55 goalM u ys) : RunD dom_55 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_55 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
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
private theorem z4_192 : ∀ i, 192 ≤ i → i < 193 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 192 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 193 → Z 4 i = true := (range_split (range_split (range_split z4_0 (range_split z4_16 z4_32)) (range_split z4_48 (range_split z4_64 z4_80))) (range_split (range_split z4_96 (range_split z4_112 z4_128)) (range_split (range_split z4_144 z4_160) (range_split z4_176 z4_192))))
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
private theorem z5_496 : ∀ i, 496 ≤ i → i < 504 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 8 496 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 504 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 z5_112))) (range_split (range_split (range_split z5_128 z5_144) (range_split z5_160 z5_176)) (range_split (range_split z5_192 z5_208) (range_split z5_224 z5_240)))) (range_split (range_split (range_split (range_split z5_256 z5_272) (range_split z5_288 z5_304)) (range_split (range_split z5_320 z5_336) (range_split z5_352 z5_368))) (range_split (range_split (range_split z5_384 z5_400) (range_split z5_416 z5_432)) (range_split (range_split z5_448 z5_464) (range_split z5_480 z5_496)))))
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
private theorem z6_256 : ∀ i, 256 ≤ i → i < 270 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 14 256 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 270 → Z 6 i = true := (range_split (range_split (range_split (range_split z6_0 z6_16) (range_split z6_32 z6_48)) (range_split (range_split z6_64 z6_80) (range_split z6_96 z6_112))) (range_split (range_split (range_split z6_128 z6_144) (range_split z6_160 z6_176)) (range_split (range_split z6_192 z6_208) (range_split z6_224 (range_split z6_240 z6_256)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 26 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 10 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 26 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_55 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 5 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_55 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_55 roots_55 goal_55 9 := by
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

theorem low_55 : Lower dom_55 roots_55 goal_55 9 := S_55.noCircuit

namespace S_59
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (2, 10), (3, 11), (8, 10), (9, 11), (17, 16), (18, 16), (24, 16), (18, 26), (19, 27), (24, 26), (25, 27), (25, 57), (58, 26), (33, 32), (34, 32), (40, 32), (34, 42), (35, 43), (40, 42), (41, 43), (41, 57), (58, 42), (49, 48), (50, 48), (56, 48), (49, 57), (51, 59), (56, 57), (58, 59)]
def r1sG : List Nat := [1, 2, 8, 2, 3, 8, 9, 17, 18, 24, 18, 19, 24, 25, 25, 58, 33, 34, 40, 34, 35, 40, 41, 41, 58, 49, 50, 56, 49, 51, 56, 58]
def r2sG : List Nat := [0, 0, 0, 10, 11, 10, 11, 16, 16, 16, 26, 27, 26, 27, 57, 26, 32, 32, 32, 42, 43, 42, 43, 57, 42, 48, 48, 48, 57, 59, 57, 59]
def mpG : Nat := 0xffffffff
def pool6G : List Nat := [56294991986688]
def xsM : List Nat := roots_59.map (· &&& dom_59)
def goalM : Nat := goal_59 &&& dom_59
def NN : Nat → Nat
  | 4 => 42
  | 5 => 129
  | 6 => 83
  | 7 => 15
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfba5425ff4283d44ec7c4c35e9e5ecf9e929a396e7470d5bd5d601e5c7d6dcc0b605ddb6aace2241a7c2f2af9e2410189272a40991562e9787816b3c8544b8cb79df92186b5d1c2d6a6ac7ac695891e468bfd76156948ba0521d328549a49b673db233b13babcc23397b6784361e687533f4592d2cdfa6ca2a55769629d477382794046121fe883b1fac1fb017dea64613b2d1ba116934a9104832990f44aa0e0e4619500b3a3a9c
  | 5, 0 => 0x5be2998d5a373a755a0302c8589667f857dea0025762c0f25135d6bb4d0f90e14c15ae234ba837eb4b316cec4a83739e4586913d457e239e44a0d92e440eb47343605dec4281d5cb416c573d40fa423340c59fa43decdcf23d8a7e9e3c092f6f38ed60d335d6e9e7357309473505930f32f551bc329a2e742cb9d8d62b49df1829722d9228f5374f28ed2db827882bf8276193dc236fc31c20322cff201f63de1f40abb21f293b8d1ecd4bc31e54090a1c128b8f1906c8ff0e4df5c20e067cb50c7516ec0c6339da0a598b9708edb31d0797375d06ada57b05bb7c0805a453a8056fe6b303082f1a028503e301c4ec690120ecdf009806e0008219980032d2e8
  | 5, 1 => 0xee65425eebe25f07e9711ca3e7470d5be5105a79e4100680e3a29048dda82ac4d7c61543d6bf8738d3475b44cfe394f7ca1c9840c92cd692c70585e8c6b25db7c217b8cdc0de2a63bfddce8dbf00066ebeb41b1bb96dce27b747241eb432bacfb40ce3ecb0e3cd33acbbfa55a843f20da63c4668a243b188a0658d939e887e6b9e3d16699d2f27299762baae976078ad947299b491a14d319146d2448b79f1ac899bcdb78928b61387d793b0866445cc864584d282a98b697fa29d8e7ece82187e214e5f7bf4df697704f99b75a28321715fb287704288986e51998a6d5dfa3c6ccd54bf695eb0cd695891e467fe672b6640c4fd65f15a6963e138bf61fc3ff6
  | 5, 2 => 0xeeded948
  | 6, 0 => 0x9113e5438f8041d08850daf3883e11d28747e981812576f37cbd1d137adef91e766ca3b66ecfc86e6e6252366dc3019c6d380ad06cf1a4796c842e416b26dd0e68b6b4d4675f981a670c46a45f4ab62b5edd3ff35e63dae35dd032dd5b96a63b56fd873c523241d6518fca975096e8204dd2106e4c2eb4744bc13e3c471b52094677704444f4015f3ecca5da3cee81e5385ec8e5380242eb35359f953483af6e32f551bc3221364631a80ded2f4793972adb6a2a28f5374f253f1e2e2360fa391f65d2121d328cd31c2b91e01bc5544f1bad76361757531115ba0beb15862d3b154ef4240fd568ce0f354dbb0e5af45c0be91c260a625f7c06a72c5f0062450f
  | 6, 1 => 0xff8168a2fc9147a8f390fe98ee6432c6ec401501eac8395dddc13115d4ec02b3cafe0c58ca1aedeac91fe863bffd4df6b0e3cd33a6e3b2c6a60b8ae6a5500f53a162d51b9762baae96f54476
  | 7, 0 => 0xff8168a2ff13f26acf7e460eb5f0be62a6e3b2c69d544d899113e5437e50c0867d6da2187c729c917407ca1a6ecbae435bafac8c0f0260ba0d6ebd47
  | 8, 0 => 0xf0260ba
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f000000000000a0a000a0a0a000af0f000f0000000ff000f000f000f00c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a00f000f000f000f0000f000f000f00
  | 0, 1 => 0xf0c000000000000f0f000f00000000f00000000000000303030303030303f0f0000000f0000505050505050505f0c0f0c0f0c0f0cf000c000c000c00
  | 0, 2 => 0xf0f000500050005a0a0a0a000a000a0000f0a0f0a0f0af0f0101010101010000f0c0f0c0f0ca0a000a000a000a0000f0f0f0f0f0ff0f000f000f000f
  | 0, 3 => 0xf0c00000f0c0000f0f0f0f000f000ff0f000f0f0f000f0000e0e0e0e0e0ea0a0f0a0f0a0f0ae0e000000000000f0a000000000000f0f000300030003
  | 0, 4 => 0xf0f00000f0f0000f0f01010f0f0101f0f0f0f0f000f00f0f0e0e0f0f0e0ef0f0c0c0f0f0c0c000050505050505c0f0c0f0c0f0c0ff0f0f0f00000000
  | 0, 5 => 0x5000500050005f0000000f000000f0a0f0a0f0a0f0af0f0f0a0f0f0f0a00000000f000f000000f0f00000f0ff0f0c0c0c0c0c0cf0f0f0f00000505
  | 0, 6 => 0xf0f0f000f000f00f0a0f0a00000000a0a0f0a0a0a0f0a0000f0000000f000000e0e00000e0ee0e0e0e0e0e0e0e000030300000303000050500000505
  | 0, 7 => 0xf0f0f000f0f0f00000000f000f000ff0f0f0f00050005f0f0a0a0a0a0a0af0f00030f0f0003f0f0f0f0000000f10101010101010100000000f0f0f0f
  | 0, 8 => 0xf0f0e0e0e0e0e0ef0f00000f0f0303f000c000f000c00a0f0a0f0a0f0a0ff0f00000f0f0f00f000f000a000a00f0f0a0a0f0f0a0af0f0f0c0f0c0f0c
  | 0, 9 => 0xf0a0f0af0f0f0f0c0c0c0cf0e0f0e0f0e0f0ef0f0f0c0f0f0f0ce000e000e000e00f000a000a000a000000000000f000f003000300030003
  | 0, 10 => 0xf0c0f0c00000000f000f0000000000f0f0f0f0a0a0a0a0000000030303030000f0c00000f0c000030303030303f0f0f0a0f0a0f0ae0e00000e0e0000
  | 0, 11 => 0xf000a000f000a00f000f000c000c00f0a00000f0a0000000000f0000000ff0f0f0f0f0a0f0a
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x80c11340e286014201010c4200c901404300914200c50141e1018a41c1010c4160860141c0c50141a086014161018a40e2440240e1018640a10182406080804
  | 4, 0, 1 => 0x201018a406280914321010c40e0c30141a0c5014301018242e101824160cb0140e101924200c101408286114080c1154083450c4080c50041c10186428101824
  | 4, 0, 2 => 0x80c11c4080cd8040e0c9014340c10141e0c10142010182408086004320c10142008601420101924
  | 5, 0, 0 => 0x581c20304aa43890809538406295a9e06080aa5521c20314aa138406095026080c12a50e0c10150010683148903840609448406088aa30e1018a50e1018244a1c2210609501f080c529e3a0c1015
  | 5, 0, 1 => 0x409c19602a003830405101d080862a006280aa50ec818202a1c20304c54f07080c1287080c13053a3818202a1c20304bd501d06280a9e08b81825001018a2281d68304054389080c52891e101825
  | 5, 0, 2 => 0x83590304a81d840609458406080aba4e101825404018202a1c20304e553821805c29d080c13856e1c20218ab4c840609420d06080aad083418253c9c18202a9db040431500406d5a2a0080c1335
  | 5, 0, 3 => 0x781c20218b003840609423206088abf0e1010c50e1018a02a0070304050807080c12a00e086015080c10122ab42030445502e04300a87080c13e57a9c20304aa5e040609501d080c32a50e1018a5
  | 5, 0, 4 => 0x3c7420304a9c20a18e16387080c12800e0860143c9c20314a8230406095b8706080a87091418250e101c404b0c20304ad401006080a276c0c101508c8d0304a1c2420609548708c812c10e1010c5
  | 5, 0, 5 => 0x409c50c02a747040609438406080ac10e0c10150e1258304a0020d04311e0706080aa00e1050c5401170a18a0020304010384940c1287080c14950e1018290a1d08304054f2704300aa008086345
  | 5, 0, 6 => 0x407c18202a8038314055384060a7aa05c0c5015404020304a1c2080609670706080aa006080b45001c20a1887938406095b87080c5280080861140f3420304a7838304054f2e06080acc0e101825
  | 5, 0, 7 => 0x4010182a6a2420d0609400706280a00201018240e10182a4a1c202180543ad0808628006080914201018202b443840609480706080a87120c1015414018202aa43830405400d06080a203a0c3015
  | 5, 0, 8 => 0x707101015
  | 6, 0, 0 => 0x9c813830405902382101826008138414316c204e1018264e26b8406098027ac0c10154e2420304e1aaa04e0c1016010438406095027080c154600f0384060950279a10182600fc38406094f204e0c10164131384060980200e0c1015
  | 6, 0, 1 => 0x4011950060980000834182400803840629402008b818a54a8138404319027120c101601383840609503f4e1018a6007938304054020080c1345008020218a94027080c5385409c203056580000e0c1014401c4840609900908b81826
  | 6, 0, 2 => 0x409c221060980000e1018a4008018202a9538406080b864eb420304e19027097018269c8138406298000080c1114409c1c404059027096c182600813831405502db4101826001c4840609502708086016409d684043180290e101825
  | 6, 0, 3 => 0x8138304055027640c10163c8138406099027080c1306409c20304bd90275a0c1016401c232060990045cc81826409c48406299007080c1016401d684060992a04e0c10164e1190304e190045c0c101640b422e060990244e101826
  | 6, 0, 4 => 0x409c203052180370e101825409d083040580204e086015409c203880980200e1010c541053840431802008b810c5409c2031405801e4e101825000038406091027080c1396001c23206094f27080c1016001c203040540075a101825
  | 6, 0, 5 => 0x1027080c1016409c24b060980000e1010c4
  | 7, 0, 0 => 0x1027080c1016409d684060980204e1018a5409c484060980000e1018249c81384060980204e0c10150080384060950414e101826008022e0609503f4e101826009c20304e140204e1010c500813840609502708c81826
  | 8, 0, 0 => 0x204e101825
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 46
  | 8 => 39
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 60 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff00800032116891ff1b801bc9e4f264a51a8d1a32d168d1361b0d9b00e47264
  | 0, 1 => 0xed008000ff1b8000c90080005ae572e5ff008d80cd2e972eedfeff7ec9008000
  | 0, 2 => 0xff0a850a32d1089100f57af5ff24922400fe7f7e3211089100ff7fffff1b8d9b
  | 0, 3 => 0xed00ff00ffff8d9bff1bff9b00db6ddb32f57af5b7008000fb008000ff018081
  | 0, 4 => 0xff00ff80ff24ffa4fffff264ffdbffdbff1aff9a002e172eb71b8d9bffff8000
  | 0, 5 => 0x40a050ac900f200fbf5faf5fff5fff50000726400ff007fff1a8d1affff802e
  | 0, 6 => 0xffe4f264fbf5800032f568f500e4006400db005bb7dbeddb00e50065002e002e
  | 0, 7 => 0xffe4ffe4001b0d9bffff850affd1e8d1ff01ff81ffff801b4824122400007fff
  | 0, 8 => 0xffdbeddbff00ffe5c900f20036db6ddbff00ffe4c9e4e040ffd1ffd1fffeff7e
  | 0, 9 => 0x7af5ffff8d1afffffffffffefffe81c0e040c9c0e04000000d9b12010081
  | 0, 10 => 0xedfe8000c9e48000ffffe8d1000072e500fe007e00e572e5fff5faf5b700ed80
  | 0, 11 => 0xc9c0f240c9e48000fb00fa80001b001bfffffaf5
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe804000f0806800fe874007f1f8fc78a178bc78f0d068500e0703870178bc78
  | 0, 1 => 0xf0804000fe874000f08040005e874387fe8043800f2f97aff1f8fc78f1f8fc78
  | 0, 2 => 0xfe874387f0d040000178bc78fe8743870178bc78f0804000017fbffffe874387
  | 0, 3 => 0xf080fc00ffff4387fe87ff870178bc78f1f8fc78f0804000f0804000fe874387
  | 0, 4 => 0xfe80ff80fe87ff87fffffc78fff8fff8fff8fff8012f97afaf7fbfffffff4000
  | 0, 5 => 0xe070387f080fc00f1f8fc78fff8fff80000bc78017f007ffff8fc78ffff402f
  | 0, 6 => 0xfff8fc78f1f84000f1f868780178007801780078f1f8fc7800070007012f002f
  | 0, 7 => 0xfff8fff800070387ffff4387fed06850fe87ff87ffff40070e0703870000bfff
  | 0, 8 => 0xfff8fc78fe80ff87f1f8fc78fed76bd7fe80fff8f1f86850fed0ffd0fff8fc78
  | 0, 9 => 0xbc78fffffc78f1f8fc78fff8fff8f1f8fc78f0d06850000003870e070387
  | 0, 10 => 0xf1f84000f1f84000ffff6850000003870178007800070387fff8fc78f080fc00
  | 0, 11 => 0xf0d0fc50f1f8fc78f080fc0000070007fffffc78
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 32 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 32 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 93 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 93 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 93 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 93 then wireAt i else 0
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
  | 4 => 64
  | 5 => 270
  | 6 => 206
  | 7 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xff9c137afe8078eaf8a46437f390fe98e9711ca3dda82ac4dc5ec58fd68a058acbada60fc70585e8c702403ac131b2afbff87093bd1db8f2b93b1646a6e3b2c6a1523a86935e2ef49021f2be8bcd79f88928b61388f432ea818e0fc880d8a1f57c64903d7a263ed875a2832174fb19d36d82502d68902c0d675f981a616c3ca65bd38b745bc56cd75b96a63b5762c0f252555483517e6cc050ed4f55451b0b0944f4015f427b35234066d0de3f202e263cead9b538dd48d4364e6a9d295aab762913326928f5374f266f52bd266591dc25a9487925236095223aa3f81f8525271d91b9971cc722fe1b12330f1a63fcd10f5212910e80bbb906ef14bb063bd9e8
  | 5, 0 => 0x3858689d3845c29437f8630f376fd8583552f27f338667e633169a293221364630f44f4830c6c19f2ecfceb22eca48662dec53182c803d902bba153d2ac759e12aad65ef2a1210ca292b13d828e935ec286f8692285a9ad1285a5d1527cc945525c998632586c4542551b650253c66e624bbcf4c24b601762348de1921a31db82004ce7c1fd607a41e03d84a1d3265f71be2e03b1953ee5518dff0211757531116b2f523169c66b3167381c414ed7158139155721232bb6d120461b01171d82b117139681073af3f0f354dbb0f0260ba0df2d9a50c8201ad0a21b2010970e87a08f8524e08f37bbf0658de2f053ff4f804b661f3020147a00062450f00105047
  | 5, 1 => 0x67181f0d670c46a4670125ba65d0cb3665cbf4a76379386e6320624160c3122b602b92985e4d6ea35e156a385dbed3885d515d505bafac8c5b97631f5b96a63b5b794efd59b93f2a577129ca5748f8f855690733553b426e54455ed95440884a535d1e7952032a86518fca9751417a2650ed4f555034b3544f6356314ede100a4dd2106e4c1250dc4b8db8e94ab779ef4a853bf94a51aa0f4966c34048cc6f4047dd7ae04796f424471f461f471b5209464493ee45ff56eb45c5583744f4015f44abc8aa43b0d04b4357125c41fbab01404bd3e23f4176303f202e263e852ccd3e6dafed3d84da433be09ca839ce784a39760cc43966549739379b033862c8c1
  | 5, 2 => 0xa5500f53a39cb255a27eb3a4a0f30876a0edd41ca026c5629e7293a89a7f5c4096f54476967b719a95b359c395433d939425e8cc9415e63993d367fe93c89ddb93835cb49179596a91715b769113e543906042748a50639a89ea67e488bd7caf86a5b2dd86592fb5860154ef85d1a99b84e5d0f284c78ee8842a555f8330e10381e2eb6781d2e59e81c1732780def3007fb960907fb0ffcd7e50c0867d7e58737c729c917c6ef46179bd9d98780dd17a776358027731055c771ded8d74cc134b7347c308715d64c8710b458f70706d206f5eb0136f5de4d86eecf4856ecbae436eca8d4e6e5a87dc6e38799e6abd31d2690e5af168dec62267d46870675f981a
  | 5, 3 => 0xe84879a9e65dbdc1e52ba0a2e3f08d34e2bfc0c4e1230116deddf07fddc13115dbad4effd9cb91e3d9c206ebd9a92de3d7c2c25cd74c4981d656e362d6520cd3d5cad978d537746fd345ee2ed2c8a856d287efe4d2804704d1c331d0d106e86dcfb1330fcf7e460ecc7abf20cbdfaa51cb70c706ca01e799c8402586c6d5942dc6b75525c6a2f71bc649a212c5856f9bc51013a8c3e84130c331efb3c1458dd3bc9edc84bc7eb314bbe54403badb6f9fbac0b88fb74de21ab59a59e7b5153884b35f42bdb0c56063b014b049afb42197aee2cabfad459c54ad34ee19ad317a8caa6eb907aa090094a9de18dea7ca72e8a79848dda6e3b2c6a6125f37a5c2ec18
  | 5, 4 => 0xff7c8b3ffbce457efb901691f840a0b2f50c6904f390fe98f255ad72f250d6e3f1fd5b25efb573b7ef51c8bfed38bb5cec401501e9e8930a
  | 6, 0 => 0x2bad960a2b11d46e29dfe90329d448a429cf72152956333e27cc945527a96b3425f6645224bd8a78249d610824076732226cfde921c98ad1218b2dcc213b33881f67255c1e885fc91c69f4651c610f1f1c311d641c2d5a561c2883c71afd6b9b1a7060ed1a6da0de19c45e5419b8168018b614d516d7f0e01550288014ecd21f13d1fcd7134e83c4128d66fb1227ae8812161f0e120461b0104786801036f8d60fb6f6d10f0260ba0e6d31dd0e310d2b0d6ebd470ca4cb440ca2ad550bbb60490ac4896009d5b74f0994c1c509310292090c821006b4a157068985ba0620e99a04942e540387678202c3087e02ba013b02b60a5f029e0a3400e4e48900667d72
  | 6, 1 => 0x777c7dbb7407ca1a721ce74f71f4eae16fb458d16ecbae436daaec266cb2dc486b3e2fe9696d0a1365de997d6471f464638b81de63760aff61acb038608556705f90f1ee5cf4d2525bafac8c5b25c0045a1c09195921b8ea5557695054455ed95440884a536603795315701e51be7225501b71054fc16e244db5d9b24a002b7b49ce25c8495a244b480b13b746fc9e734638bc0344c40fa443cbfcf34370c8e142ab3da941778be0400634443f6af7753e7591563e70bac73dffed743de9876c3d5622633d45a29b3cfbeaba3c55fb053aa69dd83a9ef4f8396d0f6e38c9eb1636af15f834996d143303b3fb2eb3dbda2d2ec19c2c72e1272c4877812bb26c99
  | 6, 2 => 0xd929f383d88f1b14d537746fd35782aad0fd7416d0c36bd4d0b1d339cf7e460ecdef792acdeaa29bc9193029c8402586c5dd817cc59e75ecc5856f9bc5700b44c3ad22c1c1a9de74c1458dd3bf8fd7bebf67a6ecbc640ccdbc5f363eb960281ab6be870cb5f0be62b31a5cbfb2a3e9edb1857134b13c38caaee2cabfaca4822faac65e3aaa1a58f5a5a38837a2a47ced9fad33469d544d899cf27d5b9b35481d96e8f65a961dd611949eeb8492cc13e392590b09907948c58f5fb4df8e622ab68da572488cda7d408a001e7389a9dbc08902944a864fd87f8471b48a81729c497f60166a7e50c0867e3338b37d6da2187c729c917a230fa47990861f78f12a1a
  | 6, 3 => 0xff13f26afdd207b7fd61eb87fc4496c0fc34942dfba20aa8fb02aea3f0dc2aa3eec460d1ec490353ea01995bdceac13fdbad4effda23181f
  | 7, 0 => 0xbc640ccdbc5f363e89a9dbc07a230fa478f12a1a6cb2dc48638b81de4638bc0343cbfcf33d56226310478680
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x118204000384060a641010000e102001082030532080400400808000210100118202853208080000001000c81020019020200000004000308100084102000042010132080800030803408020180990402c800880920621010000a10009190402000000019001100b200620209190404d0210805a04210132006201
  | 1 => 0x62080800c410260918402c1230809902090123006201640824028c0188080005080a300220100014204000184058a4610080002102
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x818818618c1862c628718a2481461870860c5103082040
  | 4, 1 => 0x3c40030083c81c82083c52c010b00d18120820810b38d1c6
  | 5, 0 => 0x3461861853883d654528d5042084d23413d11c720f19020f
  | 5, 1 => 0x7863c674f5c621c2143483cd4db68d1851943406585c8186
  | 5, 2 => 0x51e1865004c65c819419b1861d321f7c618641486048d7c6
  | 5, 3 => 0x1881934cb3e22085004d55c68db4c42064d318888d18d34f
  | 5, 4 => 0x7c63c318d1a61940934862140484d33d395e222913354193
  | 5, 5 => 0x4e81861482144d82939c43d41203481c60d32063c66084d1
  | 5, 6 => 0xd31863c63c61ab1911861881880461863ea1a91060064c6
  | 5, 7 => 0x2941920864d14d34d45140004d418618a1864d25224c64c8
  | 5, 8 => 0x186362194082506353186
  | 6, 0 => 0x1a31954141958927124941a218618660f1861861861951ac
  | 6, 1 => 0x5c661b6c65151864a05065d218618619e79c546946186546
  | 6, 2 => 0x4a51921864861ac1958a24925517951a03d54951863c6357
  | 6, 3 => 0x1861864c618618618656d20648d5465464934c65068c6506
  | 6, 4 => 0x4155465d5192546212218186492192186198186192195546
  | 6, 5 => 0x49250654f19249219388d19218619245248d6d55d549b19f
  | 6, 6 => 0x4a04924512122125554c6
  | 7, 0 => 0x12492546195192546
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 10 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_11 roots_11 5 s ws hint
  | 1 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_11 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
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
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 32 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_32 : ∀ i, 32 ≤ i → i < 42 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 32 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 42 → Z 4 i = true := (range_split z4_0 (range_split z4_16 z4_32))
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
private theorem z5_128 : ∀ i, 128 ≤ i → i < 129 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 1 128 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 129 → Z 5 i = true := (range_split (range_split (range_split z5_0 z5_16) (range_split z5_32 z5_48)) (range_split (range_split z5_64 z5_80) (range_split z5_96 (range_split z5_112 z5_128))))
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
private theorem z6_80 : ∀ i, 80 ≤ i → i < 83 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 3 80 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 83 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split z6_48 (range_split z6_64 z6_80)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7 : ∀ i, 0 ≤ i → i < 15 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 0 = true)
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

theorem low_61 : Lower dom_61 roots_61 goal_61 7 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x3030303030303030, 49, 53)] (by decide +kernel) (by decide +kernel) low_57

namespace S_62
def pairsG : List (Nat × Nat) := [(2, 0), (8, 0), (2, 6), (2, 10), (12, 4), (8, 10), (12, 14), (18, 16), (24, 16), (18, 22), (18, 26), (28, 20), (54, 22), (24, 26), (58, 26), (28, 30), (62, 30), (34, 32), (40, 32), (34, 38), (34, 42), (44, 36), (54, 38), (40, 42), (58, 42), (44, 46), (62, 46), (50, 48), (56, 48), (54, 52), (60, 52)]
def r1sG : List Nat := [2, 8, 2, 2, 12, 8, 12, 18, 24, 18, 18, 28, 54, 24, 58, 28, 62, 34, 40, 34, 34, 44, 54, 40, 58, 44, 62, 50, 56, 54, 60]
def r2sG : List Nat := [0, 0, 6, 10, 4, 10, 14, 16, 16, 22, 26, 20, 22, 26, 26, 30, 30, 32, 32, 38, 42, 36, 38, 42, 42, 46, 46, 48, 48, 52, 52]
def mpG : Nat := 0x7fffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_62.map (· &&& dom_62)
def goalM : Nat := goal_62 &&& dom_62
def NN : Nat → Nat
  | 3 => 2
  | 4 => 10
  | 5 => 14
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x7bf94fa2317b85cb
  | 4, 0 => 0xfc355cd8f85b0e89e16628a5dd169878a95a515a7643c2326ef8fa9968d9e8061590cb0808262453
  | 5, 0 => 0xfdf6ec6cfdb91edbe04aa215d3c1a21ec314e596ac1fffb2a7d06f8583ae68e77fcca9fb741428676c148a4b4f83c68439b2d1a63393bf13
  | 6, 0 => 0xc872f5e89e7b792b4e683ff44a86810841df3ffd1a3d9d91
  | 7, 0 => 0xc99170a
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa0a0a0a0a0a0a0a04444444444444446aaa800280028002d50055005500550088888888888888895554000000000002aa22aa22aa22aa24440444044404440
  | 0, 1 => 0xaaaaaaaa222222235555555400000002aaa80002aaa80000055005500550055000a000a000a000b4545454545454546aa82aa82aa82aa85555111111111111
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x54332103
  | 4, 0, 0 => 0xed10429134276c424a34243b48473424a64243042946484764
  | 5, 0, 0 => 0xfd4765214735ed9465024764ed9135ed76c5ed4a35029434247365ed43b5fd47350273c4ed4a65ed4305
  | 6, 0, 0 => 0xed147360ed47650ed9435ed4736600247340ed73c5
  | 7, 0, 0 => 0xed4735
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 16
  | 4 => 20
  | 5 => 24
  | 6 => 28
  | 7 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 63 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xccc330a14a92a5cbeadab46d7a5e9725ab6ad1bf5054003fffffffa5415000
  | 0, 1 => 0xfffff2e5fffd4003ea0ffc0285a168d10340d1bdb96e5cbbf2fcb97fe5f972
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xccd334a9e098264fc0300c18791e4680fb3ecd9e00000003ecfb3607d9f66c
  | 0, 1 => 0xfffc1327fff80003c00ffc0786e1b97300c0307f9be6f5f3fcff3e78260993
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 31 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 31 (i % 8)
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
  | 3 => 1
  | 4 => 23
  | 5 => 39
  | 6 => 22
  | _ => 0
def CH : Nat → Nat → Nat
  | 3, 0 => 0x825246ef
  | 4, 0 => 0xf2207786ec16249ee71a58e7dfb60b71d19fe15bae9951d897071fb09152ef6e8d1a7094818ca8247cb85a1d705400386abf1d2562dc7d4d5b782fd74d6205c14d0c1dfc48c66f4341df3ffd2edf25ef2a5f9a3019d3f8a011584c2e
  | 5, 0 => 0xef3c1581e48dcfadde719e17d29b0783c7a31cb7c018f42bbcda4e93b6cffbabaa6fe27e96b0ffc09478e05193787a5493147e409040617787d43a387f75ea0d7d9a06b47c4ebb7074263a837310d2b97005baf45e9e20ba5c0cc67b5537f6c64dd3a95047f34b783fbd7f3a3bdb18913b0dd745297ed9c1266b1acd263206e424f7bb4a22fd99821cddf11717b655ee1380465010e18bce0c99170a
  | 6, 0 => 0xf438b0ceef945754e96adfeab9f5ec8eb0c2758fa92b7524a213004785d3f3cd7d2307bf616ad6cd5f32b75e4a759e843ee011902e36920a2957f7c720b8053b188d805d12ad22850c99170a033d054702274ca801faf53b
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x800021000032040000061000032040b2002200000284040000000c80188000085101000000072041200000084072040200
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 30 (i % 32)
def CV : Nat → Nat → Nat
  | 3, 0 => 0x0
  | 4, 0 => 0x95181449741837576554321
  | 5, 0 => 0xac9b73b9333b14bd3bb37c93a44b1a76
  | 5, 1 => 0xb6b341d
  | 6, 0 => 0xd36636333d63636d666363
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 7 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_58 roots_58 6 s ws hint
  | 1 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 2 => checkCutEntry dom_54 roots_54 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 4 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_62 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_58 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_54 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_62 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_62 == dom_62) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_62 goalM u ys) : RunD dom_62 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_62 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z3 : ∀ i, 0 ≤ i → i < 2 → Z 3 i = true := span_ok (by decide +kernel : span (Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 10 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 10 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 14 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 6 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 6 0 = true)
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
  scr dom_62 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_62 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_62 roots_62 goal_62 8 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_62 goal_62 := by
    have h0 : isConstB dom_62 goal_62 = false := by decide +kernel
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

end S_62

theorem low_62 : Lower dom_62 roots_62 goal_62 8 := S_62.noCircuit

namespace S_63
def pairsG : List (Nat × Nat) := [(1, 0), (2, 0), (8, 0), (2, 6), (2, 10), (3, 7), (3, 11), (5, 4), (12, 4), (5, 7), (8, 10), (9, 11), (12, 14), (13, 15), (17, 16), (18, 16), (24, 16), (18, 22), (18, 26), (19, 23), (19, 27), (21, 20), (28, 20), (21, 23), (21, 53), (54, 22), (24, 26), (25, 27), (25, 57), (58, 26), (28, 30), (29, 31), (29, 61), (62, 30), (33, 32), (34, 32), (40, 32), (34, 38), (34, 42), (35, 39), (35, 43), (37, 36), (44, 36), (37, 39), (37, 53), (54, 38), (40, 42), (41, 43), (41, 57), (58, 42), (44, 46), (45, 47), (45, 61), (62, 46), (49, 48), (50, 48), (56, 48), (49, 53), (49, 57), (51, 55), (51, 59), (54, 52), (60, 52), (54, 55), (56, 57), (58, 59), (60, 61), (62, 63)]
def r1sG : List Nat := [1, 2, 8, 2, 2, 3, 3, 5, 12, 5, 8, 9, 12, 13, 17, 18, 24, 18, 18, 19, 19, 21, 28, 21, 21, 54, 24, 25, 25, 58, 28, 29, 29, 62, 33, 34, 40, 34, 34, 35, 35, 37, 44, 37, 37, 54, 40, 41, 41, 58, 44, 45, 45, 62, 49, 50, 56, 49, 49, 51, 51, 54, 60, 54, 56, 58, 60, 62]
def r2sG : List Nat := [0, 0, 0, 6, 10, 7, 11, 4, 4, 7, 10, 11, 14, 15, 16, 16, 16, 22, 26, 23, 27, 20, 20, 23, 53, 22, 26, 27, 57, 26, 30, 31, 61, 30, 32, 32, 32, 38, 42, 39, 43, 36, 36, 39, 53, 38, 42, 43, 57, 42, 46, 47, 61, 46, 48, 48, 48, 53, 57, 55, 59, 52, 52, 55, 57, 59, 61, 63]
def mpG : Nat := 0xfffffffffffffffff
def pool6G : List Nat := [68437049081856]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 3
  | 5 => 30
  | 6 => 107
  | 7 => 126
  | 8 => 66
  | 9 => 13
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xe8685262d8a4bcc0bfbcfb67
  | 5, 0 => 0xf176b75ae65d3da4e43fd7b4de8c2ac5cbeed1abcb0872f9c95aa7f9ba7d4bebac4ed2f6a18064d894b6d969922fc7b08a5c60e584748fd57bf56c555d37ae835571200b46fd53284476416f4364d0203ec76bfe3da2438e3b9f68693337004f28f5e2401d3e1ee11ae70bcf1937f0e110c135dc08515eca
  | 6, 0 => 0x7ba061757a56c64c7a129b1478bd305875a92f006be933226aade6f56844ba6667d59b016566e56c61d80f30605505955fa601b55e381442589d59fd5816730e5571200b54d12a3b53b9ba09522a864951fe82d4506210e7500c58e04cc706e34476416f40a00fbc3fdd0eb23ccb2b353c2e730d3956271938d5ce743814eae7341f3358334f4b8432f9c3b4303cd9c52923be04287b697b272ae13c26e151d9230caaff21554ae7212acd6b211e2f171ec1a0dc1e1608841da72cc01c885e621625405d1344276f12ebb38c110c79011004b54c0f7e28420d213aee0b8bcdcc0ae3d3bc084e241c07c440f60537d95304e22c8c0498a6dd03f1ee4301949d8e
  | 6, 1 => 0xf5a0b63eefe8bd4decb705a1e72d5d70e367e0e9e0aaafc6df858756db1e79a0d59e56b2cfb96b13cf433dc2ccefda51cb3e53c3c9c0c485c959e7b6c5237affbeee04c0bd23be0ebad1b424b4e801bdb44736c8b3db174dae37b22faab9e12daa45d825a92b84e0a8265848a628727aa5a1cfeca173404a9f73f7109d3cd3939a64879f96fd1a8e95b73f28935e8a098eb171598ae452438895fae982ff1cea81ddbffe7f405c637ee65f3d
  | 7, 0 => 0x5e3814425532c42f54f4c9c45446565453b9ba09518441035146e7915102dbdc4fc4d3114eabf50f4e5a8cf94d6d7cb4494735504819470e473c5cb24696f8e645c4616d44b818194362abf24292c41e423d3c4e4127d0483e2a041a3d10b9f73aab0b8b384c197a3521270a339a8ea93098c3812faf50962f3d7c162dd5e4112c2b3afa2c002f4b2ba9181b2826d6cf27efa8bf2414ac972320811e22725c46212acd6b20d83d991df3a9141db0e50918786d7f17919cb61425a526135b2fff112ec5f5108dfb001082e40b0dff4d740d5e83790cce62560ae4e73e07dff8ba04e90f2c04e3ea02047100080462e13501dfe0b301bb2cb600918f1c005394b1
  | 7, 1 => 0xfa9321d7f8bdaedff2ab5983f100d251efb4d1cfec4f12c5eb9e1ad9e8f1929ce3ac7695e3aae467e2a82170e2835384df858756d58e9e06d474c5c2d364a8d6cfeda67fce317d5ac5d2f840c5322d4bc1009540ba0abab5b4c9c506aab59f25aa82b810a5f1ecc4a227a9579efd7f60989affd6983a402d96f0963e95c9055b91cc01158f4c409e8e29d7d78ae45243860eb7298277192480ed68f38066a3057fd390af7f3654107e151cff7d68d6d77cc80be27ba0617579f15f8f73038d2a71e21fda71347e7f711b87ca6f987e2f6d7b8cdc6d19a2926d182de369885080672e7b7c668db0876412729762a08287616dfee35f183769
  | 8, 0 => 0xf0707dd9ea929339d65b2656b535655eb150ef50acd99b96ac2bb981ab04289ea9536d8da90f5829a8065c70a77db8c7a3ac4ce795f2f05493494f8991cc0115919e0efb902d5b0c8faa1b9f8cac4f718c0b847c8875e2ba87d517c586bb3f81859d96c684fccbd18077f719739f2b3971e3fb216d7b8cdc67108e5267103ec56438425e608a602b55da718053fb90b35365275d4e240b8449370ffd42de07434192ba5d3bcc4b8e376a4f6934bd92e33263f9b82faf50962f0e85a11f601c511d42c60e172371541658ec5614e6fc4613b478a2126f593f0f970d4b09d69a710801277907793dee073b43830499b2c103cabac200f8abef00f26ece00ccee94
  | 8, 1 => 0xffb3f673f8350b36
  | 9, 0 => 0xbc1d1430ba47a138b749d50ab3136853b03b1c5fa0e1879562a89ff75a4cd62f3ef2c9303e51fe3b242a74e019570811167ebc1d
  | 10, 0 => 0x69904ec9
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xccccccccccccccccf0f0f3f3f3f3f3f3fff0fff0fff0fff0ff00ff00ff00ff00f0f0f0f0f0f0f0f0cccc333333333333aaaaaaaaaaaaaaaa00ff00ff00ff00ff
  | 0, 1 => 0xffff000000000000f0f0f0f0f3f3f3f35555555555555555ffffffff00000000f0f0f3f3f0f0f3f3cccc3333cccc3333f1f1f1f1f1f1f1f1eeee000000000000
  | 0, 2 => 0xaaaaeeeeeeeeeeee33333333333333330000eeeeeeeeeeeeffff1111000011115555111111111111ffff0000ffff3333cccccccc333333330000ffffffffffff
  | 0, 3 => 0x5555555511111111f0f0f1f1f0f0f1f1ffffccccccccccccffff000000003333cccc0000000000000000333333333333ffff111111111111ffff000011110000
  | 0, 4 => 0xffff0000aaaa0000ffffeeeeffffeeeeffffcccc00000000ffff0000ffff0000ffff3333000033330000ffff0000fffff0f0f0f0f0f0f3f3f0f0f1f1f1f1f1f1
  | 0, 5 => 0xeeee0000eeeeffff1111ffff1111eeeeeeee000000000000333300003333ffffffff00003333aaaabbbbbbbbbbbb0000000033333333ffffffffcccccccc
  | 0, 6 => 0xffffccccffffcccc00000000ffffffff00000000ffffcccc1111111111111111ffffffff11111111eeeeeeeeeeeeeeeeffff000033333333aaaaeeeeaaaaeeee
  | 0, 7 => 0xffff1111000000005555111155551111ffffaaaaaaaaaaaa00000000eeeeeeee0000ffff00003333ffff0000ffffcccc0000000000003333cccccccc00000000
  | 0, 8 => 0xffffeeeeeeeeeeeeffffffff0000eeeeffffffffffffcccc00001111111111110000ffffccccccccaaaaaaaabbbbbbbbffff0000ffff11110000000011111111
  | 0, 9 => 0xffffffff0000ccccffffffffaaaaaaaa0000cccc0000ccccffffaaaaffffaaaa00000000ffff0000aaaaaaaaeeeeeeee0000ffff0000ccccffffffff0000ffff
  | 0, 10 => 0xffffffffffff00000000ffff00000000333300003333000033330000000000000000ccccccccccccffff0000cccc0000ffffffffeeeeeeeeffff0000ffffffff
  | 0, 11 => 0x3333333300000000cccc0000cccc0000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x81810140a10101406080804
  | 5, 0, 0 => 0x83838120a3c20602594c84061c0a840c1c09051e1070702a602090e0542030e5caa840604b155281018702a00203040502030e4c8292080c8815082438120a3c20e0e35460416280a8412203815
  | 5, 0, 1 => 0x784061c9a8f088438151e103071aa642090e054784401c0a8f080c39f53a1018202a3c21e0e0542030404d29d0818d815081809620a3c20e02594e04061c0a840c6c09a5
  | 6, 0, 0 => 0x181018760bd970406b438163a3c2031a59860406280ac656101812c89800f08183815003020314054784061d5016080c381206987840604b296509c20302598c8f080c38164c3c203025992a4082c3816463c2030e0586041604b226
  | 6, 0, 1 => 0x1e104b20e059b8f082c38161e101871ab182036404b106241018702d98624083838d6003c2030ec15384061c0a9648101812cd58784121c0b4666902030e0587840604b1a618902060e0599ae080c3816080d90802599431080c3816
  | 6, 0, 2 => 0x642030e055f84061c0b46189020e0e059b8f080c696618101877c8995a4080c38d67a10187026992040604b3c6003c20e0e054203641c0956080c38176d99d04061c0b56183c2090e058604121c0a261e1018702e5890406e00a96
  | 6, 0, 3 => 0x56902030e0594240839c0165cfc2030e05878406c809a63a101812c418641080c3816663c2030e05860f08183816661018702898e84066c09a61e1058702b18784061c0c06080c38d2c418784061c0ac6080c09620699184061c0ac6
  | 6, 0, 4 => 0x32101b20e058e8f08183816189020e0259920412b43816183c20e0e0586041c1c0a261e10187031182030e0482c6321018702d19404061c0c36080c3812c4187840c1c09a63a3c20302d18631080c3816569020b0e058784061e1016
  | 6, 0, 5 => 0x1018802595412080dc016189021e0e0595a4080c0966563c2030e05a28f080c0966080c40702d18ebd080c09666e101812c4180040634b105181058702898619080c3816483c20e0e0599a408243816003c2030e5d4784061c69a6
  | 6, 0, 6 => 0x6240884381600101870255638f080c0966481073802a5800f0824381500101872e4140040604b1058c1018702bd9424080c8816080c38168418004066c09a5
  | 7, 0, 0 => 0x6e902030259b380481018d2cd98604061c0a252f30784061c09670090203025a5b00481018794d98612481018702e9878406c8381718482030e054ba5481018702b1c0371e101871ac00604061c0c9618101812c8963a8483c2030259e424080c3812ce3c2030e04b227
  | 7, 0, 1 => 0x183c2030e04d3a4080c38168d9c050080c0966cc00784061c696600742030e0483374a902030259d4371e1018702e02784061c0a2600cd204061c0b241e1018702a5d44e48101812ce00784061c0cd6189c2030e04b38c48101812ca5c62648101812ce30784061c0a97
  | 7, 0, 2 => 0x329040604b351503c2030e05c624082590702e31ba4082c381718902030e35639d1e101b20e05c01d1e101812cd39204061c0a971e101870258838018101812c41a39d1e1018702edc784061c0ac718902090e05a3806e3c2030e059424080c0966ce1018702591367
  | 7, 0, 3 => 0x3c2030e05630090902030259800f080c09644c902035a1c0b4700312041c1c0b0c1e101b20259c0511e1018702cadba4080c381748101b20e05e38c080d9012c89d204061c0b652e30ea4080c096700302030e057b0c481018702e5e404061c09644f15b8f080c3817
  | 7, 0, 4 => 0x6631204061c0b801e10187034d99a4080d90702e0228f080c3816189020b0e05638c48101870301c624080c38158e00627080c09660075e84061c0b1d1e101870269c037080c38120c00004061c690500902035a04b300983c20302598637481018d2cecd204061c0b47
  | 7, 0, 5 => 0x18747840604b3803a3c20364058000080c38120a007840604b10618902030f080b80080c3812c41800f080c096a8c0020302591366183c2030e34b3b71e101b20e05de8f080c3812ce000040620381518101871a5913806e3c203025980001e1018d2ca015a4080c3816
  | 7, 0, 6 => 0xf47840604b3001e101870269800406c840702d14624080c09676e74784061c0b803a3c2030e358637080ec0158e01427080c381648101b25a04b3b7481018702d5c004061c090a6d5c784061c09671810187025ab3808e3c2030e05800f080c096aac00784061c0b46
  | 7, 0, 7 => 0x571e101812cc0078406c809660031204121c0b0c1e1018702d1e38f080d90702e0001d080cd8150030203b005630f080d90702d1dba41e101812ce302030e04b10718902030e04d380080d90702418000080c09620a0060f080c6966
  | 8, 0, 0 => 0x1931204061c0968189920406c83818000120406b43816000260f080c38160031ba4080c38d71890784061c096818902030e04b228015c624080c0967003120406c809670002424080c38160000784061c0a2600312040604b597003078406c8381700012a4080c38160030203641c0a27000060f080c0966
  | 8, 0, 1 => 0x312040604b2270144624080c38178a31ba4080c3818a2a0624080c38180000784061c09660002404061c0a260030e8f080c381718dd204061c0ac80000784061c090600012040604b3660031204061c696700002030e0513665031ba4080c38180001b8f080c3816000000f080c38d50000627080c3816
  | 8, 0, 2 => 0x784061dc0160001424080dc01618dd20406c838180031ba4080c09670000624080c69660031b8f080c3817000060f080c38d60001e8f080c38160031b84061c0a270000604061c6a260114624080c381700302030e0514d70032624080c09670031204061c0ac7003120f080c0967009020364b43817
  | 8, 0, 3 => 0xe8f080c38160000604061c090600dd2a4080c3817ae31204061c09680000784061cd8160002b8f080c38160030784061c0967000078406c8381600302030e04b2270000604061c0d66000000f080c09650031204061c0b4700a0604061c0a2700dd20f080c38170031bcc080c38170000004061c0905
  | 8, 0, 4 => 0x30ea4080c38171890203641c0b48
  | 9, 0, 0 => 0x15c624080c38171890203641c0b8018902030259800c1e1018702c00604061c0a2618902030ee00b8c48101870259c0001e1018702a31ba4080c38170031204061c6b0c98902030e05c6241e1018702e31204061c0a27
  | 10, 0, 0 => 0x624080c3816
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 60
  | 9 => 53
  | 10 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 64 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xab8a221ea221e807ace03dfe17dfe17f85fe13ffe13ffe13f84f413fc413fc413d04ce03c3e03c3e03380ab8bffe17ffe17f8501e599b8599b86ae10bec03bec03bec2fb
  | 0, 1 => 0xfffe2200222000000ce03c3e03dfe17f85fe1a6647a6647951effffffffe22000000ce03dfe17c3e03f85ab8bffe16221ebf85de13c7e13c7e13784abee2200222000000
  | 0, 2 => 0x1e599bed99beeafb5475dde15dde17f85000199bed99beeafbfffe6641222001504fe1a6641266411504fffe22003ffffff85ab8a221ebffe17f850001ddffdddffffff
  | 0, 3 => 0xfe1a6647a66411504ce03c7e13c3e03784fffe221ea221e807afffe2200222003f85ab8a22002220000000001dde15dde17f85fffe6641266411504fffe2200266410000
  | 0, 4 => 0xfffe22003bbb84000ffffbbbefffffeafbfffe221ea22000000fffe22003ffffc000ffffffe1622003f850001ddffc00003fffce03c3e03c3e03f85ce03c7e13c7e13784
  | 0, 5 => 0x199bec00002afbfffe66413ffffd504abefbbbee220000000001dde1400003f85ffffffffe22003f8501e5ddf95ddf97fe5000000001dde17f85ffffffffe221e807a
  | 0, 6 => 0xfffe221ebffffc07a000000001ddffffff000000001ddffc07a54104441044411504ffffffffe66411504abefbbbefbbbeeafbfffe22003ffe17f8501e599bed99b86afb
  | 0, 7 => 0xfffe6641222000000fe1a6641266479504ffffbbb87bbb86ae100000000199beeafb0001ddffc00003f85fffe22003ffffc07a00000000000003f85ab8a221ea22000000
  | 0, 8 => 0xffffbbbefbbbeeafbffffffffe22002afbfffffffffffffc07a000044410444115040001ddffc001e807a01e599b85ddf97fe5fffe22003ffffd50400000000044411504
  | 0, 9 => 0xffffffffe2200007afffffffffbbb86ae10000001e80000007affffbbb87ffffeae1000000001ddffc00001e599b8599beeafb0001ddffc0000007affffffffe22003fff
  | 0, 10 => 0xfffffffffffffc0000001ddffc00000000547400001dde14000547400000000000000000001e8001e807afffe22002221e8000fffffffffbbbeeafbfffe22003ffffffff
  | 0, 11 => 0x5475dde1400000000ab8a22002221e8000
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xa982ee9e2ee9e3e78cea3c3ebfc3ebf3afffe3fffe3fffe3ff8f143fc143fc143c50cea3c3ea3c3ea33a8a9800061c0061c187f9e19998199982a600ebc03ebc03ebc3af
  | 0, 1 => 0xfffd1100111000000cea3c3ea3c3ebf3af061e6667e6667d59fffffffffd11000000cea3c3ebfc3ea33afa9800061eee9e0187cebfc3ebfc3ebf3aff9e11100111000000
  | 0, 2 => 0xf9e3ff9e3ff9e3e78567d1161d1161c1870002ee9e2ee9e3e78fffd1161d11000187061c0061c0061c187fffd11003ffffc187a982ee9e00061c1870002eeffeeeffffff
  | 0, 3 => 0x61e6667c0061c187cea3c3ebfc3ea33afffffff9e3ff9e3e78fffd1100111000187a980000000000000000000061c0061c187fffd1161d1161c187fffd110011161c000
  | 0, 4 => 0xfffd1100199980000ffffff9e3fffffe78ffffff9e111000000fffd11003ffffc000fffd1161d110001870002eeffc00003fffcea3c3ea3c3ea33afcea3c3ebfc3ebf3af
  | 0, 5 => 0x2ee9e000003e78fffd1161fffffc187f9e3ff9e11100000000000061c00000187ffffffffd11000187f9e199f9d99f9ebe70000000000061c187fffffffffff9e3e78
  | 0, 6 => 0xffffff9e3fffffe78000000002eeffffff000000002eefffe78061c0061c0061c187ffffffffd1161c187f9e3ff9e3ff9e3e78fffd110011161c187f9e3ff9e199983e78
  | 0, 7 => 0xfffd1161d11000000061c0061e6667c187fffd9998199982a60000000002ee9e3e780002eeffc00000187fffd11003fffffe7800000000000000187a982ee9e000000000
  | 0, 8 => 0xffffff9e3ff9e3e78ffffffffd11003e78ffffffffffffffe7800000061c0061c1870002eeffeee9e3e78f9e19998199f9ebe7fffd11003ffffc1870000000000061c187
  | 0, 9 => 0xffffffffd11003e78ffffffffd99982a600002ee9e000003e78fffd99983ffffea60000000002eeffc000f9e199983ff9e3e780002eeffc00003e78ffffffffd11003fff
  | 0, 10 => 0xfffffffffffffc0000002eeffc00000000567d110011161c000567d11001110000000002ee9e2ee9e3e78fffd11003ff9e0000fffffffffff9e3e78fffd11003ffffffff
  | 0, 11 => 0x567d1161d11000000a98000002ee9e0000
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 68 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 68 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 90 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 90 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 90 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 90 then wireAt i else 0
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 8 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | 5 => 114
  | 6 => 895
  | 7 => 1676
  | 8 => 543
  | 9 => 23
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xce7cc3aa9de1382562ce539807f8afc1
  | 5, 0 => 0x7fd0fcb67fad73967f3654107cc80be27c6eb8657b6ace8e7acb4ab175da60ef74e4677d74b0fa33725d96c27245b99e70a7b28d6feddc016eb321426d30aade6c0b826e6a89011d69eb70de69dc9756668db08761e283a75efaacdc5eaa0c225d6617c35bc938da5a92f5235a4cd62f59b4f3395975d569505f5f414f4cd6a24e9941514d5fa1334cef5bca4cd75e004cbc456c4b54e79c4a2fbf2c40cd31e039ed759837cab3aa379a1227377d550c35b17ff83462f1b33121672a2f0e85a12e6436072a32cf7d28d7f3c0243e811b1ef16e9e1e762fa91cb0fc15180dcf3d16e3c03d16507c28151f79ca13d5bcb611a8d4160f7e28420a11cac6058e6e50
  | 5, 1 => 0xfff81c70fadedc7cfaad8882f6e50b21f592998aefeb6c74efe8bd4def15487dec4f12c5e7e3a011e1f71b23e0aaafc6e04b8fc6df858756dca9d280d7ce1c5cd4683ccad1548b30d0fc3c87c4aa6cbfc01b57e1b829905bb6eed59cb5a35e4fb44736c8a92b84e0a8cc64e0a8065c70a404ed34a32aa64ca1b189c3a07807e59cb948999c04235a9b5b6c169b192774955679be952525c491d5191291cc011591b6af2a8f8873428c57cd098a3b1970893676fc88a44960879ae29b867d54b686186c3784f343c7
  | 6, 0 => 0xc8d048a0c7418550c658eb20c3ec7d90bfb6cf80bf3f0a80be946530bbc4f280bb7f2590b1b85cc0b0f14520b0117d50a2c4e290a2988840a0726ce09eed1ef09a7b736099f2284098a938509802f08094e06fa0929366d089e070a085df13e08265c8d080e3ef807793dee073b43830722e32e06f2563c0687c99b0621c4ce05eea38305c177d205809e3b05744c2304a89199047100080462e135044213a603f85dbb03b8135103a5d0b3034537ac02e4780302b667330256a7bd02473bb002422fb4024209c001f8881c019b9df00193506101862cdc00f8abef00e7c1ee00ccee94008b8d2e00733d31006ac78d005a457b0049eb460036115800003f00
  | 6, 1 => 0x182601ac17f604b017ce8945176a4d5b1765f31f16f5d99816e3c03d16d6c02216a23af0168446a11662ad751658ec56165469cf164e59a11639af0515d3fd2b15a298ce158b5ae81559fbba154dd21a152cefe614e6fc46148696ac14669fa01428fd6614230f88141dab521400c12f13e967e413d2040b13badb30134ab6f71310578a12eff28012ccbad412c204e11298b8641296c3861294b24112875f031285ea541270b565124a29aa121f921011d5603011d0d96d11ced7cb11c32cb511ac7080113dd32a105cafbb0ff46ee00f56bb400f4b7f560f03be700efd143c0ed3d6e00e6c175e0e5b45950d8463c70d5e83790d16e05a0d0dc8ec0c9c37ed
  | 6, 2 => 0x27deb8cc274de59c271d9fc926e205fd2621546e2608970325b66c75253ed5b1253e0ff12520faee24c03b4524b4f28b24b1c73524a410812473a28e2472bc87247063d22462f264242ea33523e9ac852335d937231a0da522d693482286e3dd224f00732235c853220fd85c220acfe121d2de2121b73a68216983e5215a7bb1210e1de6208d6524208b7a772063e3df205d5b6f1fa329071f601c511eff160a1edeee741ece09b31ec072081ea8db5e1e51fc2d1e0c2f1b1e08e4c21c7573991bfdf2541bd23bb61bb86d0f1b0216911ae0ea851a973c7e1a8610df1a7c6f011a37678b1a187ebd19f26eac19c1ea15197e5ef6187c8b0f1871499b185c14ac
  | 6, 3 => 0x385530e8377e5c10376231f93739bd863708b3283708698c369e79ff3689a07736801aff366e59d6361daa6b35a6565234bd92e334b9fd0f3463924b3417710b33d3d4ba33ac9caf33220f4432124cbd31eb5373310f3f26310ec8b630ffbbf630520eb42fdc65212faf50962f9f39482f7ad77c2f0f2c062f0e85a12ecea57a2e7411662db6d1022d5ebaec2d555d492d1c71902d11c4702cd5650d2cd2b7a12c20f0c62ba9181b2b837a782b7c739a2adc42b92abd21892ab45a3c2a77ce922a6358c12a4c7b362a494e802a0c5f6629f473a129c5952429b67936291f735228d82d2228d313bf28c756ab288e293228638cdd2826d6cf2809cfe627e4d595
  | 6, 4 => 0x44c6e219446b3bd14439e7d743ca5dfb43aebfc643aea16343a66a4d434c1fcb42de58b442dd546142ad9c65429e41fd428b3034422066c341ed10b441db520441d9dd5541af1cd641a4d90b4192ba5d414b4e36413a78384113165d408a372f4080b9734064dfc44038d5dc3ffd5c943f94e8643f3f11bd3f1efd983e9e46c83e6aea4b3e2a041a3e0ee0ac3e08bc473daecc323da7fc9e3d8045ad3d76a8a43d6089e83d0665343d01b1a23cfe0e333c80085d3c5b42293bf02aee3bcc4b8e3bb220bb3b8912583b3d39543b36c1cc3b27e3043aec22903a97de553a4342bb3a30f8f23a05aea539d902953985a29c3939068238d4220938c3ce753866ecd4
  | 6, 5 => 0x551c71df5498ce775409510f53f80382538c091b5365275d53581d715347fb7d52be81a452ae522e52959d84528f9865524aa2d051c9877b51b82863514a58a75146e791512dfbb9512c2ec850bd6252505830e750400a004ff074814fdb3f924f7e89c84f7731ba4ef6e8c04eccd4f24e240b844da1e5d54d5fa1334d2d8b5a4d0a85ce4cccfd004c945e084c35a7314bf0428c4bd111a44bafc23c4ae179954ab8990b4a95175a4a87cdb44a2fbf2c49b8e4024967877e494993cc4947355049376cf148c8b3a848c025b0483ee03647c53c9c471a98f3469fdfc84690b5cd4649ebf9463edf6945f62df145c4616d45b84e384585e8594542d6d844e72752
  | 6, 6 => 0x69904ec9691f5def68f3abc968c1f05d67e9d80e67685714672e7b7c668db087664591ea65b25aa665a09ee46543ff33653d59ad653237c764f83f6464e04fd564ba1bf6645d473264320c03640df01063e005ac6367e6b56346b3d16214991e61d91fd661bb252461a2ee25618b8a4c6173164060fac0da60a978c16077f0a65feaa3ee5f7877265f5716b55f3c4d2a5ee3e9705d9bd25f5d8defb15c9662bc5c73a1975c650ec25c14cbd65b5b08965add89d65ad0669b5a95b43d5a87e8975a4cd62f5a315d8959a2fbca59607b8c59356f4c58276c0f57df346657c42dad57c0fe8557c0ad0f5738c896572a45e756f94a9b564852af5532c42f55300fef
  | 6, 7 => 0x7ac0e12f7ab0457d7aa208af7a71ecc67a41afd679e28233792ee97879200ff07912eac1790bd51578db3eef78d50ddd78d2654778a9d84b784ea53e784bee8a782415f178240e83780b112a77c142c677789a2c775827f176be3ca3768051db7630657275ed6336755b62f074e5290f74c9334074a11a0473bf2ed27372aad073038d2a72cd7a2a720043eb71c7480771347e7f70f5459770ef5f7870d77b7f702be2876fd45bce6f230a266f1b37de6f094e9c6ee453ac6eaa6c316dc7d5696d5caf486d2b61426cfbef9f6cc70a8e6cc4a2426c79f8496c6f8d246c0b826e6b6a6b4a6ad338f26a9fe9bc6a8ab4cd6a6116a969fb30cd69dc975669b7b878
  | 6, 8 => 0x8d92834c8d8719a28d71d6c98d6345228d1c941c8cf897fe8c73f4aa8c0b847c8bd505418b937bba8b30229c8b038e9b8a4f992889cb1d18891b89e488c61277885b1cdf8837458487f10ff587d517c58794d620873b672e871f992f87191cef86d4a7c986bb3f81860eb72985f354ab854830748543a9f7851dd98984fccbd184f343c784c84b558442ad6483ae1402834ed9828329eae5830677ff828624ff8260a47b816a7cf38129f019810d944d80c43fa680519ef18047de8e8034d5137fffd0c97f4467827f34d8e57f32ef0d7f31549b7f09f70a7d68d6d77d58bf897cf782ce7cf6c3ae7cb693997c648b487ba8a0237b1aab307afc5a777ad2de38
  | 6, 9 => 0xa15bc23ca091779fa013624fa00783cea000de489f071d109efd7f609ee781fa9eb5ddb99eb0fb5e9e2b6b509e16f3a29d3ee5a49cb948999c369adb9c27eabb9c12b1ef9b9b45a39b6ec8d19b2831f19b02a6b09af753c99a59886c9a1fad6d99e40beb993a500a98a8b91d989affd69845fc5b98354bba981e212297e7c1fa976f2ad597210dbf963a2c2495df8ab895ace650955cffc693f86a6a93311f0992d2ef4e92d10ea59299e095925cb4bc91cc011591bccf36918c20ee912842bb910bd74a90f6fb2090deef72907c0b31902d5b0c8fea732d8fd9ed048f5e5f4c8f4c409e8f4630708f159a4a8f1475508ef3fe798ecc6a278eb98f4b8dfb9e21
  | 6, 10 => 0xb8d34116b8a12a7db88cbf33b7c717fab7961d97b75b0349b74502f6b7307cd5b4fce0f2b4acd1e7b475a3d7b3cca69bb39d4d71b3136853b2fd8574b2b1c5a5b21a2690b212f857b20c4ce7b1998bedb18a5066b06e9943af74ab65aef8575eaed31074ae560ecdadbae9c3adb0c883ad4407b7ad2e882cacd99b96ac19e613ab3e6622ab04289eaa82b810aa36e021aa14d430aa0be0dfa9debc79a9dd1ae3a9714ca9a9367534a929cf54a90f5829a8e5ac8ba8d43bf0a8cb6c5ca8b3a965a835d35ca8065c70a79f5942a76c0d10a7690c49a745823aa5316af5a4b70614a4af55f1a47b3d13a449e919a387c9bca375d413a308b889a2f65150a248773e
  | 6, 11 => 0xcd483041cc9bf2bccb8a8ddccaf513f1caafff32ca5448fcc84d53b2c7fb3617c7e018b7c7db0ad0c7d67eb9c76d08f5c717b5e2c6feb256c6dbef6ec6ad195fc626a0f2c5de6a3bc52855edc4e6d6e9c4d21492c4aadf18c4906a28c3f5451ec3e6fd41c388318ec3844ce9c368e387c3356c1ac31ea17ac1f44bc1c1e23bdbc1b18d2cc12c3111c110c237c0bd136bc05fca4bbfca4d27bfc710e3bf9f019abf075855beba9214be63175cbe20cfcebdaf1c88bda6a330bda367a4bd8de20fbc72c7e8bc354baebc1d781dbc0be5d9bbcb8e61bbc1d84abb8c47ecbae4e783bab575e0bab2833cbaa4935cba93e9c5ba8090cfba7e2883b9695cedb9422c5f
  | 6, 12 => 0xe397c08be2835384e2673479e076d9cae03fb521e0163afddfb4fe42df62eb4fdf4b5d05df193160de9f5af9de3480bcddccbbbbddc0605addbcbef7ddb9d5ebddadc500dce774badc5a9fa6dc52d925dc30d517dbdeb655da82e279d9c28ce9d9945f5bd96fc775d812a917d7c265b9d72ea17bd6fb14d3d6d8b188d67caa46d64f46b9d63a6d31d630e7b9d6302644d51d0d07d4ebb90dd412aeffd3e0fe8bd3cc2503d3acdaecd38ee6c5d364a8d6d3602ef7d2aa5d9ed27c6ab6d24a5c85d1d8b352d17605e7d137e85dd1148372d1085540cfeda67fcfd18774cfcf93a2cf54d149cee7761fcecdc7f1ceb4625ccd949340cd7f5e51cd5d6530cd4aba5d
  | 6, 13 => 0xffcc7e98ff89e50bff898842ff50ff8dff2ee50efe96e0c8fdebfd4dfdba7997fdb4cf3dfd9113c2fcdb9119fcb15831fc984dc3fc8c96b5fc7638ebfc2a09fefae80e6dfa8a957ef9f67874f99e28fbf96166c1f8f7ec63f83c3e51f70d5bd8f62b3357f610d7baf58e8a19f3cea1d5f3bd61baf313ab9ff2bc0c90f1d497c3f122664cf0b8eefff0707dd9f0629c68efe1d9c1eec6821cee3c1440edd92d65edc10a0fed2150faecbf5635ec0d7e0bebed4b1aebe74499eb9e1ad9eb321ddeea929339ea11a8a8ea112d69e9e08be6e8e4f3bee8e2294ee893b37de7b1a1f2e77243b8e6f3d64be6aa0c0ae6a96b72e68d0435e5f3c66ee3c12327
  | 7, 0 => 0x5411f1e0532d237051d92c40500dd7704fa6d9d04f6544a04f49b1c04ddb57304dc174304d6122404a891990499b2c104378c040404f8460400d1a603f28e3f03eaa8bf03ddb4b703d42f3f03b98d0b03afd08103ae9bb7038433e40372a88703494a34033dff530328859f03274eb402b1ce0c02ac972802a36d9d029eaaa6028683bf027b432e02714fc4026c338002596bcb023de7c802213183021d1b47021cc56902137a50020841bf01febc4701c3552d01b419a601ab6c02019c4bb30183aeef01795e34015f4010015da23b0147154e0118105d01134eb100fc658000fb7f9100f8abef00d64fc3009d282a0063460a00284ad2002526510012918d
  | 7, 1 => 0xad98a7b0aaa5a0f0aa13bdd0a9cd3050a7bfb9f0a6de5ce0a25ae250a200d4a0a0b71d40a0aa76c0a0778440a01adfb09e2e2e609d41c9d09ca1cde09a9e36e09a5fecf099aa7e7098a34cd097f42550975e90a094b711c0945f34c0933d49e090b0c4908f9093008cb9ce1089658ad087caf7b086df8bb0869e1f908582cce084b82f90835910107fea9a507df30ec07ce1bcb07cb813407c8d1c2078c515207793dee076d5b7e0758d02607430c43073325e007318e470719ce8206e4120e06d1977a068d4b130687df06064fcace064b238c06465de50620bd3c0609d93005f81c9c05f51a5005c6c8a205af9a3a05a82a2b057ee34d056bc0f505545054
  | 7, 2 => 0x12559f291227f09d122391de11e85c98119a2057118ab44a11881a5e1182c6e9117d4039113c00b610c9a57610931f54108daa1e105c4fa7104dd56b101cf310100ce5bc0fef386f0fcf05c80fb89c5c0f713d840f4449ac0f232de10f08714d0ef2837c0e79731a0e61175a0e5684bd0e4dee2b0e4b70570e4468b30e41de8b0e39497c0e2e75540de053a40de050250dde4b6f0dcca99c0dc8e88b0dabd4840d91f0030d6a41550d5447930d52fdb80d4e781b0d2f75e70d17b2ad0d16ec7b0cfdf2310cf8593e0cd48c5c0c7e4ac30c7dfb360c578e490c3025590c1f09b30c08d8770bd00f4f0bcb627f0b9e8c080b0eb0c30b0ddcf50b00adc60afaed94
  | 7, 3 => 0x18f4e10a18a064fc18917f94188de5a6184e84e317e4f71b17e17fa41783d36c17729a95176707ad1751b792172babbb170095b516f66d7716f534c416e4f06916d99a0616d5f15716c7550716c4ecbb16a0d74d16942b501682538b16803829167ebc1d166b94be1658c251165469cf163d204d1635ced6162e87fb15b4c0a715ae60741585b9881576c63c15653d6815395a0c150ab87b14fbddd214b895aa14b7c4bd149a4ea1145b12dd145005eb1419704e14157e5113fda56313d2040b13b98fff13a6bef41397836d138bc72e13413a99133bd65512f53f0412eff28012e9494d12d14cd912c7220112c2006612b094461296c3861290e8501288b046
  | 7, 4 => 0x1fde3fe01fd4e8051fcf4aa11fcef5c61f8c9a121f73ab831efc367b1edbc3051eb906901eabde4b1ea7e76f1e9a33da1e78bd001e51fc2d1e240a131e05f2111df8bf6f1d9ebe2f1d6c46091d461d371d134ea11d05f3ec1cf21a8a1cf03ada1cdee72b1cdbe3ae1cb356241c8dc3d61c54452b1c4adf0d1c0377111bfb27261bf4d3fb1bd07d241ba9074c1b9b06e31b8240731b65d7ae1b1744ac1b0cee2b1b086a1c1b01564c1ad576b71a99f23a1a8dde0a1a82a1991a76b50e1a506ed41a3f93451a3f53a11a181d6d1a0fd8341a0397ba19f1274919ed676819bd3c5d19aed0d31972931919657ed519570811194a9f6819324a89191c8807190ce7aa
  | 7, 5 => 0x287632fc283bdc1f27c1b6a527c003a927bf8f0327827f7c2761c81c27360ac1271201df26e793c326dd257b26d2ccfe26c8057926b011362668a73825e5b38a25d1910e25c7bf3b25b7f020258e498025897ae4257d279f25792bf4256c50fc2569f06d25171e0724ff7a8f24df9f9524946f0f2468d0af245dbecd243fc645242a74e024111cab240dc1c623efb985238996f2238685eb237b121b234439c923227eff22e5baf622b1a1ff22b12ef02278eb6c22272e9b21e3cc0521da3c20219c09a2219152842190f9bd216983e521677a51213b91cb2118d8ca2112506520eba2fb20b14afe20ada89020814bc4206d00e3204e5a732038101b202b40b2
  | 7, 6 => 0x2e80ed852e6030d62e5dc88a2e5961532e2ecac82e11824d2dfd8d012df588542def19e22de39f2b2de25a1b2de0fadb2dbb7f932d9b9f0a2d8a763e2d7eac952d7454d32d6124ef2d42d4362d3b57e62d365a682d1957f72cf45da32ce519742cc2692c2c64bf532c60eef42c3a514c2c28fbf22c281a092b93415e2b811fed2b73b5672b70efc22b5964802b54871e2b0b53372b08aee72b070f5f2b0375402ae3339f2abf74ef2ab1acaf2a9871b62a7a04d92a6a88422a3349942a18d0022a08691e29e3d32f29dfd22b29dab51829c7eca729bfe79b29836bb1293e105d2935e74629354f5d292a4ddb291f14fd28c7a1c428b438a3289b69732898a3ce
  | 7, 7 => 0x34b3185b348ee9a3348c578834824e4b346824cf346473883446887b3434cfff340c055d3403b3df33e01fa233b3dc6c33a9acd53366f94e33540e0c3306887e32f5b1f632dfd22e32a2983a329818b0327951d13278a3aa327706ba3276ea7c3274e0bb325ebc0c325af17f322004c1321a0be232008a2931ef11e031e20a5631da2d1d317968cc317940ed316e3c87316d8216314b76b2311656bb3107d3ae30fab30230dae18130b6d8d5308ead5a30640fb230532977303247ff2ff39f242fe8cc2c2fe8570e2fe111d92fcef3112fcb51632fb342932fa75c792fa0d4092f9ebac62f5c13f82f52df4e2f0e601e2efd0d582ee6a1a12ec4878a2ea6e449
  | 7, 8 => 0x3a7dbf433a7c283e3a5372933a4153e53a1fbb5339f42c1539dbb15d39bb472c39a6d15b3977cb6c396612ee395f96ae3918d83838f9f1d038d2815e38c1d91938b70bfa38b1b49938acdaf9389e3ae4388ed17438879a07387cf53238610513385530e83849e4bb3839e4303838dc1f381e276038168c59380acf453805dcb237cb551837a3df4037a336f5378eaa33378ac532378a23b6376f6246376a4f69376907f13739bd86372231663720ad3f371bd762370bcb6c36f8386a36b623fe3694177736936f683647e8c6361a875c35d968a535c47266359b177d35955341357064a43564cd08354c0f9d3545db6c3545775c3508848334cc7b8334b3dda7
  | 7, 9 => 0x41a4d90b4197cdb141953c0c4192ba5d418caa2f4176e6f1415c1409415565984132cf25412ac1804115e7f8410c628041055e2c40ffb32940ee7220407d3646404217e0400af487400633023fe0c39e3fe037ec3fdf8f763fd8fd0b3fd339723fcfecc43f8dc3193f73c9513f3f11bd3ef2c9303eba6e693e51fe3b3e2a98cc3e1624123e0dd0ab3dead34f3dd6ea683da22b0c3d4a085a3d1bc8603d0d28593cfa499c3cdb8ba63cc208833ca233863c771e663c5fea2a3c54033b3c4e2a8a3c1196d73be89f973bd23dc43bd1ee373b8ba3563b62a3043b60acc53b5fe5fb3b49e5a83b1a4b523aea12e13ae45aa93ae2132b3ac921463aa1ab6e3a87e35f
  | 7, 10 => 0x4a06e32449b261b1496f5b4949370ffd4921b5a3491a095848dcf39548c91b3648c22d9b48aff08d4899c9b048954cda4880a5e3486b9cc54860daab485e935b480b1a164804f0f947c2ddf347b3c42747a379854798a982478d1440478c7af347897082477496fa476b1182474faf68470c4fde4708a0ee46da15bd46a5aa93465ec409460067fd45f92e7345f3d85945bd00e6459b34fa457798c84566e491455b3336453113c34515a4e94514c0b4449fb0e7444e189143f9cac343d29aad43a70ae543a4a8934390a2fa436ebc7a43665c36432efcf842fd434042f9159c42c284f04258c7cf424092b34234b332420c355541df900c41b7690441ab85e2
  | 7, 11 => 0x53bb6bd65365275d5359b3fb530dd69552f219fd52d7f15e52bb126f52996d6752475807521c231651e1ba9751cea8ce519975f251752db2514d96cf50fe570750fc577850f2957050ebe3bd50d022c950b00b3f508168075071e50f4fce3d164fc4320d4f69f5e04f419c344f23cdd54f03a1c94ec129fe4ebdb7684ea7c3e84e7d149a4e7429c54e592bae4e2ff7f04e240b844e1ccc4b4de904b64de1bf624dae62e54daa25224d7418e14d6afee04d4c34e14d49206f4d121f5c4ceb75384cde4bde4cc3be474cba213e4c87034d4c66272c4c2e2dab4bce85a34b9c124d4b1bef754b167eb04aee95694ae179954acc8af24ac781234ab190554a7bc579
  | 7, 12 => 0x5a96d7c95a96cceb5a5f46385a5617695a4cd62f5a4971585a4320f35a333d9f5a24f22f5a24817b5a0cf60859d9e0d559d88ff459cb464e59bf3e1358fc5c9c58e8301f58cf441858c008915884c9b15874c9ef585ac21e584fd0ca5830905d58304ff0582edf4d581791b158039e4a57f295f257e5e13d57df346657d590a857d107b557c7823d57c41e7d5790cf04578258d0576511a956fd7fd356f73cc156beabc1565e118d56186cc355e3586255aa677b559369b255836209558258035577a1ce557784d6554f3248553ccb0f5539a68b550d954955055c3354bc06ad548cc5b55478803b5466d4b05456a21a5438ec19542a9fec540a7ccc53f5db04
  | 7, 13 => 0x621a9fae61d9b19f61d9161e61d19e6d61bb252461b648fa61a0aa16614251e66129c74660fd5a82608f820d608a602b6088d7de605c2bfe6013f4555fdc05e05fa1e2d95f83829a5f6459b65f3c4a0f5f1383455ee0352e5ebaaa545e9230975e605fd25e54362c5e4575715e3f5ca45e35d72c5e214a9c5e1161035df298bb5dd47c0b5dc76f9b5da2a9675d37922c5d0c7e285d0ac2365d03b9ec5cf541745cb2738c5caf5a8c5c8e9f345c8c99095c5f8e3d5c1db9e85bfa05395bb7c6685ba41d8b5b99d9e55b7ceef35b791fcb5b7860305b6d297d5b4d15e35b1ab5af5b051f6a5af33ad65aef23a75add89d65add00945aca5d735abecab35ab8a9c8
  | 7, 14 => 0x6a4247fd6a2102706a18a62f6a08220869dc975669d7167669a17d0869904ec96976f69469506ea268f56dca68e67464689eda76688509b6683ff35c680afefb67d6a2c867967091678dd142676ae4a96768571467287a976722ad0067103ec5670425a96700896266f41fba66c18c796678e449665fbe6d664169d965d9faca659e4eb5658fd5736575a4166543ff3365160d1964f83f6464ef0a7e64e21f436473bef56438425e6435c48a640df67563e005ac63d0ca2563b2139263a5592a63a2d80b6367ce0163609ad2635788e8633477f26326e6f9631b9b4d62ec404962e1216e62ce0a6862b5130262a89ff7629b960b6245d47962415fa3623567bb
  | 7, 15 => 0x744c2712742c69d2742722e4739f2b3973536d5d731d845a72d86db472ab5f4f728a2c6b727562f7722375c471e5f7e071e57b5971e17d4d71946f4471541dde70e8ab9670bb007b707543f170176ec06fe9e1636f9d17036f7696206f1b4ff26f1afbf36e74f2986e2912af6e0123af6da3d86c6d8d14aa6d7ee3416d71deff6d2b61426cfd6f286cf10f6b6ceb0d1b6cdf4af96cd78c6a6cd1684b6cca26066cc70a8e6c9918746c98962f6c936a8c6c7367036c3981306bffeeef6beb15676be18fef6bc2830b6bb684a46b9ca6a46b78b4ba6b77266a6b5844706ad338f26accd4e26ac3f3586ab49fc66aaeeebc6a9e81306a876f156a758cf26a5e2e49
  | 7, 16 => 0x800e00a97fc5d8107fb45fc77fae25e77f91341c7f18940b7eeda02d7ee26c7b7ede64a67e7c26bc7e71d2907e5eb0787e0bee307de629e77dd1079b7d182d357d0b4e037d08f1ae7cf678f17ca027e27c8756477c85f1297c62ebb87c5a9d587c3f68397bc8e2c77b7e5a8e7b38ee6a7b235cc07aade3e47a93cd717a5716df7a41afd67a3016097a264abb7a1a61077a0b258079ce438a79bb6d6379603e42792ecc9778e3f329789e7b0c786dfc597862d68977d256437777aedc776e7993772d50a877188e5176d6e3e776abcfae76790efa7673d2a7766cb66a76604375763bbedd75ebac1f75af5d46757b5f07750e8dcf74e4177e74bf559d7480d247
  | 7, 17 => 0x8a5e23ca8a1656d28a0a542789c21aea895b18a3894e9e1a891c294588f67ce388d60512889d2f59885f34ee8856635b8844fe928838fbc387d4a50f87c39f7c87a85dfc873b672e86c8433f86b369b786a9e43f866388cb864773ab8627b7138627784a86129ec28609f05b85ff321785fefde185dfea1b85a6a8b68574e552850f3f8384eb872d84c8ed6e84c583c18490d644846eb856844692f58428a1a9840a61a283b23af88365bc9d8364f3e7835d4e4b835643f98355b860834f6b1f83079e27830165e982fefd9d82f7c97582b6236a8236f38f81f0dfff81ccfe45819b4b08810ac0a18103242c80b63ae38077f7198053b85c805199b48032d812
  | 7, 18 => 0x95f2f05495de3a4a95c7433b95522fc3954a07bc952d57ed9507779f94f6c23a9490138394872291941f7fc493ff390693c13e9b933aba0793384e8a924a0ccc922ca5129213667891f2313691ecb7d991b813ea911bc30c90deef7290be542290b4006f906a716490553c579050b5da901de5909013357a9007b84090004faa8f2dee798ecbd7548ea119658e3d634f8e2e82d68e0c09808df81ec48dc869d08db64b228d9225708d8425078d7869e68d52e9ac8d4cb4338d27d7738d0a84aa8ce6acb38cd297818cb04f7d8ca9d19d8c870c7e8c4bf8c98c3afb688c39f18b8c0906a88bd6858c8bb641348ba664528b52631d8b33bd8c8ab660298a7a9db8
  | 7, 19 => 0x9f67cab99f2debc79f0ee7459eb0fb5e9e8fb9389e8d3b649e68ddc59e5912e49e3e2aec9e2dbe589e2d3ac79d78979d9d5eeb2d9d3f16bb9cd5fbe69ca6bdbc9c3c10989c2db0069c15cc0d9c13384c9bc290909b65def89b2d85a39af9b9ce9ab8455a9a6b6b2f9a59886c9a594c819a533c539a4707359a22a62d99b8bd779944d26b990e95b29908aa0498b5e8a798abad0698a0d984989f8f2f9896d37e988d4e069805a3e197c94c8c97adddb2977cddc1977abe1e974a5a399716c0be9705120b96fce5c696d8c65396ac7d51967edfc89677e2729677bd2a96732c7b96730e92965c958996305e10962eeb3796150b8496109a7e960aedb196079ce6
  | 7, 20 => 0xab1cd5c8ab0aa3f0aae80993aa7e1a06aa6baa8baa69407eaa60e583aa5fbb06a9fd4a72a99fc019a9984c37a974f4a6a9536d8da9387733a90f5829a8bd7df7a8971017a835d35ca80cd805a7e3b322a7d19474a78974f5a778c454a76199bca73abbe9a715035ca6e8ab3aa6602b3fa63aab05a6151b94a60fb293a5f66f26a582b17ba521b2e4a50c7df5a4fe0e27a4847f16a4626ff5a45629cca41c79cca3e292d5a3b74bbea3625f11a342579da33be304a2dee76ea2d910b0a2976a36a2771771a27497a3a22d274ca214873fa1b60c82a16cf75ea1473807a07a564ba06bbb55a06a0ba9a04955cfa03a73baa02da48ea00783ce9fe916dd9fd991b4
  | 7, 21 => 0xb86874fdb7ea4c53b7da88b1b7c717fab77fb9f7b760e134b74adae2b749d50ab735305bb726f1f6b7141b79b6e2d1dcb6af85aab6547e81b641df29b63ed77ab63e8ff7b62871f1b5e1844eb5af91d3b5ac1927b5902909b58d74c5b49463fdb469d736b3fa7eaeb3e147d3b3cca69bb3a41bfab3136853b2d3882cb2a9c6eab269e62db212f857b1620654b1514e89b150ef50b1215442b0e3b6cab0d34201b0a5c68ab06524d7b05fa864b03b1c5fb032770caf4456e2af17b8d5ae49084eae448bcfae40f7faae15c46cadf473f8ade71943adcd7a96adbb5be8ad6ee3eaad2e882cace6fa5facb65666aca8fff4ac3cf233ac2bb981ab3e6622ab368d94
  | 7, 22 => 0xc64c00a3c635a457c5f1f366c5dec007c5b19f3fc58d9cb2c553eeacc5133493c4bfd43cc492aefdc4768dabc45b15b3c3f04a81c3e87bf7c3c143e6c399cb16c398bd53c3844ce9c3101f35c2b6abc8c2a3297ac2848270c281bd36c2760638c27546e9c23ae89fc178c17dc14fc581c1438dfbc06f00ecc02ee938bff50da0bf8c7209bf851e63bf5442abbf4cd366beac0871be3a6a67be16890ebe0f5f33be0a9157bdb59ca2bd569d44bca697d0bc878051bc72c7e8bc354baebc1d1430bb9480b9bb92d206bb6714abbb386982bb151e4fbad421dfbab76194ba54b8b7ba47a138ba3e134fb9695cedb941dd1bb93fab57b9223513b8bf3e45b8b4c543
  | 7, 23 => 0xd444ecb2d3d3e2c2d3b61efcd36a3b59d338bdb8d30841fad305e4a5d2e0f32bd2d4b27bd2d1b7a4d2ad2343d2aa5d9ed28384e6d27cb6d4d1bac628d1303d2dd0ff3f83d06fa9abcfe51cc6cf9d760bcf73c5f6cf5cb84dcf0a6f0ecf025101cee27a34cebbed58ce839dc7ce4ad0efce18b575ce017355cd721b3acd6d5593cce6e03ecccc8a9ecc5ef87ccc38e86bcbcfde06cb82d94acb6be8b2cb6b8752cb4f5e73cb1afab4cac3545dcac304ceca1edfc3ca06b25cc9fb10a3c9f8ee7ac9f3d846c9d7625fc93615f1c8e42245c8c589dfc8b07387c8964421c88028c4c7e4a317c7d1d4a7c705d515c6ed95dec6d99631c6ad195fc69e7be3c673f56f
  | 7, 24 => 0xe3247725e302aa2de29953d7e1b5ea2ee1402214e12ddecce1151f39e09f6d23e057fc0ce001f952dfeb2275df88288cdeee0a6eded930e6ded5494ddea768b3dea44d8dde9849e3de3480bcddf7daf6ddd4322addbf58a2ddb5d32adcd80bdadcc2d6ebdcbe4851dca9d280dc8e32f7dc56894adc52d925dc2c4ec1dbf7b623dbc7f80ddbc58fc1db3dab48db198d7edad4a2f1daa0672ada2b4f54d9945f5bd96bf2c9d94804e8d88c6a34d7fce634d7b66207d7b051d9d78489b0d7806269d77291f0d74c0635d73f0427d71e836ad719f753d6f16f33d6ba1c4dd65b2656d5bd0b15d5aaef71d5791cf1d51d0d07d4f4ed6fd48918c8d47c4212d475a5e5
  | 7, 25 => 0xfb50f6a5fb2abd33fa8559f5f9552142f9194d96f8d2e3cef6ed2ffef6b5bc52f5ed84a4f5ece40cf592998af5373f08f4a1f9dcf484077cf39953f5f396896af386524ef3128f14f2d0b0eef2cc86e4f27f4f9bf1abd76cf16b9253f1657757f1232c5af0ba83bff0746fd6f0707dd9eff058acefcebab6efc6bf6ceec6821ceea663e9eea4cc6eee8f977fed329c4fec6a819fec1f7c54eb9e1840eb3d04aceb222eefe9a8abb8e988cf07e9060583e8e4f3bee8d9c79ee8d01a36e8c694bee85efa64e812d2c2e7bfef5ae75621b1e70076cee6fb00dde6ebc556e5eae77de5972005e4cf98cce4966ad9e47cd358e458c67ce3b83e5ce3b5c088e36cc819
  | 7, 26 => 0xffb3f673ff893ea6ff50ff8dff1f4f19ff0a7591ff00f019feac0092fd90ee05fcb752b5fc7638ebfc7614e9fc02cecf
  | 8, 0 => 0x11f546a611c9fc5911afac1a116093e11106cdc710eee49c10dfc44d10bcd6ce108bef30108a8de8100de95a0f52f7e70eccb7400e62c7b30de1f81f0dbed9ef0db3a33c0d4c5b2b0d359d660d2e3d660cda57470cd4669f0cc838990c536fc70c11c00d0b8bbf6b0b15b6280b0770120af1fed60ae68dfb0a5133e10a4a18090a2c5afc0a25ae250a1781740a0dfbfc09efeca509c8d28f09ab8b68093db6800907828d08cb2a3508610d060858d43308165c6807a389060790ca2a07852a5a075d3abb07540f0806d33f7406940e5505a02dba04be9b5d03e572760346c6ec02c7e1c6026f3bc2020fff7e01dd076b01c0cf2f01737d88009cec3f002f4827
  | 8, 1 => 0x257200952563fe1924f1d90e24ba3ed623fc0e4423937e852358f6eb2238b79e220a9a9b2205790021f40ce021da3c2021d460ea212bd5321fbe639e1f505e561e08fcca1dbf2e791dbda0291d43fbd41c91f0b51b9b06e31b96e8611b3be7891ae554351a52295d1a51558f1a4426601a3039c419edd2a919e4b47719b15e6819959b0d196926bf194eea6e1917953718ed5c0818b98c20189246be180f157b17c028151742223f1728990216c885cc168319a4167ebc1d167506e114f312d414c25be7147be17a147387c8144456111439cce4141f8fdd1418182c140ddc3213ec0a33133606d912fd05a512d88d1712c7ac7e12b53745128177ed126ac74e
  | 8, 2 => 0x3f99636b3f521ef63f1911403eed8b843e0800243da3a9703da141243d9cd9ed3d7b1e3a3d41059b3ce7d84a3cc117773ca49d893c79d3023c5cd0913c05e1c63b9517d93b8c25f93b6b92a33a9cdd1a3a97ffb83a4a87f939dbea503889bf72386dc675380b1a5e36b623fe36209e1535db239335ac365c3547dfa834bca48e343759be33e83ed833833edf3354954533513a6032c96d1e3265f799315f0dca30a6803d307f0a652ff1212a2f21b87a2dc4d44d2d6782ad2cf45da32cbbaac62c9d909e2c8995d12c60dac62c519f3f2c33b3742b7a0cc62b384c952aa950482a5066c52900b4f728f2496d28a5bcb427928aca26c74c062639e61125956519
  | 8, 3 => 0x54bb11625400b90d53e9ff7853e32981533d435d52d41b9452c0d00a52b2351451a2f1b55123e0195111b38450d632f750ba5f8b50a840dd509f8ca3506e3a1a5059609250556e954f85907a4f4e6d214f2308104f1c75a54ef5be6c4ed13bb34e828a574dcff4e94d2e4be94cfebf194c8d80f44c50a0f34be20cd84bba97004b8b4c2a4b550f714a93910d4a258bc54a0c99e049e5240849c137dd4937a4af48be36e948a30f48481a343c4749554c470ecdb246e757da46cd9c50464f440645c57163458b61604514c0b44488eff64433319843fdcee443cfd02243cc4196438a011542d860fb42b0eb2341a234a6412582f0411da5b73fd89f2f3fc0243e
  | 8, 4 => 0x73bf3b3c73793d2472f58c2c70e422b0706ffaba705b213270519bba6fef2b266f1f7e7a6ee55b736ea16f056dad8e6a6d97aec66d7ee3416d42739e6d16df326ce0bd3b6bf5ec266bf2d3266be3cd786afb3f026ad542766a20792e6a0e5a8069da45856999900369904ec96986998d690b8184688858e8679e3ab867360e8c6722ad006640f86d655be55d651a01eb64ede01564d6e24c64bb1a6862ec404962a89ff7618ad0a1611f665760f5b642603fd0126013f4556001d5a75fb55da95ebd6c475e471a635db7a25f5cb7917b5c5597f65bf8a09c5b7badac5a24f22f59bf3e13588124c458652e3d56cff38d564fc87855fdc57d55a8d8d0559741d6
  | 8, 5 => 0x8e0e71cc8dbf9f568d8425078d4f66ca8d29a2818c5ba5cf8c27a7848b9a7c8c8b3625d88ac1d3288969c355895dd9a18911bc2488a3b6dc86bb2776868b6671861a5c8185a3bc0f857f377785276cea8518316384f39d028402ce3784013fe783b31a7d838f9fac836a9b7e83199136824f20f681a2fbbd8129707a8128f3f38124f5e780b5f25c8047ed147f2d59fd7e2a903d7dd7bdf57c40e7c27c3a52057c1b05047bdc910e7b7c8fb07b4367897b2a9c047ac297f57a5bb7ea79fc07f67985c09779200ff078e4f5a278ba6f2e76cf8eee76b73a4776abcfae76518918764401fc75b7bbb075a337077584e27374e1c74f745985b3740279ad73f742fa
  | 8, 6 => 0xb165c8d8b14769d8b0e4f944b0b06ff8af7aafbbadf473f8ad7136f2ab7128a0aa70fe3da99d0106a8fc3611a8f48ae1a7697e48a70cc526a648124ca61c3eeda5dd0329a57263d1a558841ea54e664ba451de4ea304b735a2153475a184c90da156df12a022680c9de491ff9d3b975e9c4dfd449bed4a379bca85189b4c7f429a7af97c9a594c8199f9d8c39839f57d97a2ad88977c745d97181da9967edfc8960bbbd995feb81b95a70165958aec45956af0e49542aab194ea215094dfcd969452b81d93080b4c92e1305c92a935379244de839242763791ffdd07917f8e9790dec3a28f9730f68f95124e8f0950aa8ed4acb68e72c8808e5c135a8e3118c7
  | 8, 7 => 0xe1c02f6ee042b81ddf81d1a5ddf5fcc6ddba2f26dd44ebefdb7c6105db70c79ada5e734eda067d68d90e7f38d7c3a15ed6494dafd58f793dd4034cd6d3f12e28d3ba0645d304bc80d2c7c583d0bc3a17ce904c00cdef810bcd52d7cdcc85cd60cb78c448cb5da1a9cad7f953ca94fea2ca5896e9c9983151c92fe007c88323f1c6579413c6457565c58557c3c5825014c4f70e05c3101f35c1ad5ec7c14eeb0cc09467eac08ae272c016ba9bbfa320febf75efa6bec4c482be769f18bd880469bc41653bbbec788ebb518608ba7a062eba2b822db9c192a0b9a45e1db940c30cb9046fc8b800f691b7794bf6b750509fb7475736b3c7f7b0b399a266b35ff266
  | 8, 8 => 0xfffdfc59ffba92a0ff123350fb236d54f9fa3de6f4b6683ef452118af3c7c4c5f24622c7f0715766f029aa86ef2e9b0fee18b783eccf062fec01c0ebebed4b1aeb6b0ca8eb5bd121eac36ef1ea5d0618e9ea58ffe9e3dfc4e6d2d147e6c3db03e4ee680be4386609e3cc9162e3bfbaace2182b15e1f09bdde1edd638
  | 9, 0 => 0xf92dd199f61649e1eab44034d43a869fc68acfd0c0a94172c02871deb158ad0fa42346309437159c8ff96af68f8b65ae8302b3d677cbd18269904ec94e31041e44efaef6448b58423d084ce73ba45360196926bf17a485a00efe0b3a
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xa2034a2a1880bd81041643100fb26802c82a01b711810406405000300b218609d94101641500c00c622a01182564060480e4030100c0b21880b440694543100c00c0a1801182371181040640300000000000021d160164310178a86a180320180055430023040000000000000006550c008c10000102c86182008060590c403ec9880b18a807c54300201900c00000000000300000000061064ca180b08280a1d1601643100c006c200011820001a5150c3030e8a86802480a0000012320808000002c861008000000002100
  | 1 => 0x40b21860a0036114104c0c008c18a03181800d001812303002026800c60a006150c104c0c006c22820982800c10590c30400000002182020031545430c0d8a0302c86201f650c05841405002180b08260600000d4400807b28602c20a01f150134006403e2b028600c80600404d0008c103a2a21807201b150c008064034e834a2a1880a0034016414c0fb02082c86202d14060590c403000008601c403d941016415016b20302407202a64d005905405002180b18a606410181643100c00ca9a0011820000000005106
  | 2 => 0x2180301c60a0036416104c1400001aa011020001a5150c305000a88601c6060031416430c0c008600403181800c5430063050032a860826060006454038c140000282861020011810406305002180100c60a0031514304c0c008a9a020982801455050c303002320b18a60a003050c018c14008600c07181801150180e3030020a6800c6060051544430c14000302c861818010c4500230400232a09a06080041416340c140086a1803181800410590c305002180b18a60a00340d4018c0c006aa18209818000034002204
  | 3 => 0x3288281c6060046041018c0c000102c861818018543002305001b02080c6060001816430c14002c02c86181800c143006303000820b2186060000000038404000021801102000c5430023030000060a184080056412038c1400ca21803182800d8404063050028aa0a1860a0051544430c0c000002c86102000d001812305001aa030246060034002018c0c00829a003182801050180e303001a00b2026080036416414c0c008202c82981800060480e3050018a8600c6060031406038c0c006282c861828000043002201
  | 4 => 0x322a01c6060001812038c0c000a21807182000d501812305003288600c606006150c008c0c00001a0091008019543041305000008a804408001050c018c0c00c0a1803182801150180e305001a06a00c60a0043016104c1400829a880981801450590c303003028600c60600000d4400810004c82c209828018543041305002b20901c6060000101340810006c20203181800004350c201000000a01c408001050c018c14000000009080800580590c30500000608044080000016340804008c98a86182800c143002304
  | 5 => 0x302829a06060036105018c0c006202c62981801944300230400034a0a1860800464c5430c0c008622803181800d000812304002026800c606004350c008c10006802c82982801193050c3040020a6a20260a00000c1430804006aa18209828018543406303002306080c60600000020388100062a0a68181800001540220400328628246060036545430c0c000100c0718180006058d03050000c07024606000010134080400c2a1803181801815150c30300000a0a18402006150c018c14000020001102000d810406305
  | 6 => 0x20a6800460a0036545430c14000002c82901801415010c304002322a01c6060000806048c0c008c82c209818019410412305002320b18a6060000000340404008a00c071828004134006303000820301c6060050416430c1000829a00118180099059053050021a8600c60a0051416430c14006202c629828001915012303000a88601c60a000000000841800ac8240718200194104123030000000000006003150c008c14008c18203182800d000806305003286282460a0045006038c0c000100c071828011534041303
  | 7 => 0x62a1840a000010134080c0000218209018000045041203000008600c40a000000203880c000000068082000004300220300000829a0406000010541080c000000007082000003150c203000008a01c40a0000054038814000020a091018000005841203000000008220c0041416340c0c002a1a009182800d841406305001b22a0246060061501018c0c008ca8a6818280054340123030018a860826060046454038c14008c82c2098280119514d0303000000a0244080001816340c0c00c29a003181800c500806303
  | 8 => 0x8a81c4080000012038814000022803102800000590c203000006a20a40600000020388140000228071018000045441205000000b1a040800000d510480c00001a0031028000000000004000008280c40600000c531081400001a00110180000058d02050000086a1840a00000d504880c000021a861020000043006203000000002420800000d0310814000028286102800005050c203000006a08240a000010541081400000006008200000431042030000000202208000010c10481400001a809102800000010c104
  | 9 => 0x200202000000604880c0000000010820000034006203000008281c406000014443080c000000c09102800003050c203000008a81c40a000010c40081000000040310280000454c5205000008a98a4060000114104814000000c07101800004540e203000008a18240a000001634080c000000409102800005150c205000006802440a000000603881400001a0091018000035412204000006800440a000010d43080c00001a020902800000080620300000a221840a00001404308100000024071018000035041203
  | 10 => 0x8601c40a0000105018814000018a6090280000514d0205000006081c40800001053408140000004091018000035012204000008a18240600000c531080c000020a071028000031406205000006080c40a0000002048810000018a07101800000381220300000a2a1840600000d404880c0000218071018000045002204000008680c4060000016430814000002c629028000043104205000006802440800000d401880c000018a071028000035105205000000000420200000d031080c000020203102800000480e204
  | 11 => 0x6282440600000d5104814000018a8290180000514d0203000002a024406000010c00881400001a0601020000040500204000000b18a4060000000400410000020a809018000010406203000006a20240a000011431481400001a0209018000000000005000006a00c40a000001610481400000820710180000314062030000060a1840a00000d440480c00000a80710180000304c0204000002080c40a000011431480c0000000608820000035412205000008601c40800000c101880c000018a01101800001040e205
  | 12 => 0x21820a00000004044140000000620818000000012105000000001c20a000000003840c000000068882800000010d105000000020a20a0000000104414000000003082800004544120300000628824060000105008814000018a6090180000504d0204000006a2024080000000300404000020a011018000043406205000006280440a00000540488140000202681028000050505203000008282440a0000114304810000022803101800004040e204000008a01c408000010101880c000021a011020000005905205
  | 13 => 0x20a206000000000841400000006888180000000c1103000000020820a000000043441000000000908180000000c4105000000021a206000000031440c00000000108180000000c51050000000082206000000034040c00000000308180000000c1105000000020820600000003404140000000860818000000101103
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 51 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x10080200
  | 5, 0 => 0x9024001a0c81830170b054281309044200f00838100d0600c160a048200e06028100003
  | 5, 1 => 0x15004280c1480450101387c381e0401c4c121285848230608842200007c3c1d0b8703614
  | 5, 2 => 0x1206c6210000c0000603020000e028bc022b17000521b168240801160045610130542425
  | 5, 3 => 0x2a34070040833078d42c0e1a0180c0c198c4640e
  | 6, 0 => 0x2492892482383c12462291086421980082401f83c00201f0207a1b1e0ec74001c8e06e36
  | 6, 1 => 0x30004b25f1f800bc392e970b60f24968b2582b958aa5429948a25027938984d04020984b
  | 6, 2 => 0x49c896553689ce27037954dc6d361acd4462a9a4c66833998ca641f18c1e620403c0061
  | 6, 3 => 0x1d210ea7a419b8128240a00fe7e3e9f08a083d9e812793c9e0c2493b9d8ea74048247273
  | 6, 4 => 0x2782514630403d1213042201e01391e50e59049e81e202a8cc00690d9e90c094294d080f
  | 6, 5 => 0x219e81e0040a28002a0024d2491480e51e8e45234020129824b0564614c127c209d51657
  | 6, 6 => 0x471d5327b2ca401037460213071299b12e3b4b03cda08000f80009049d524954a1641064
  | 6, 7 => 0x4da80ea72421b4f40106a7c92094f1e8a64a4ea7134082526c740f3d268466000238fa53
  | 6, 8 => 0x39a9408933b2480075548dc72a8249dc1ea702298ba8c04a947ca4069f5464151284aa1b
  | 6, 9 => 0x51a60aa75042c560a5579bd5c0849124fa402aab4fa494a005147a3aab0d4ab1faa91e74
  | 6, 10 => 0x3d1e538333aa3972424d8dd7049049e8dc0f372116eb607ad568b31d2c81e37079000241
  | 6, 11 => 0x5e024108e0792400552b8f92ca51f1c4f839450352abb3a965080f04ae8aa59262281277
  | 6, 12 => 0x2e2cc10c1602e412b11c9cc00bf008007c8504a38860100164b2be001640000372f41009
  | 6, 13 => 0x639009408601d4120f1ca658c8b22954127762a38aa00392597ec461804100861254f49a
  | 6, 14 => 0x3c8e86e5f04a28a6ca3b02492742225c08230022ceac924800c07a139c8f8551f02554c8
  | 6, 15 => 0x61a98020f04a55a0c767b38884a2e024640466b05327d661f4b4cb0788072093e9d4aa60
  | 6, 16 => 0x3d3381e6e6ab50100904b20127a5d34d08556903cdc49468206e60689dc000f3aa598840
  | 6, 17 => 0x2c8dc7c8a6d98c10da6cb61ae59049351c0f2da20886a371d4eacf3ea3dac7a0421958a9
  | 6, 18 => 0x2b9e82a902a821029615165200124928f44e66b19bc08328cc920d24a890cdd1ba29b859
  | 6, 19 => 0x2d1d5ac8b67a0caa0d0409d0c0f048ddaadc70b80fa75511f154000480472376f8dceaac
  | 6, 20 => 0x391dcf2cb078218c3e001d4b8c22aa95420972124e6743695c7c3c47361c6d92b801c46d
  | 6, 21 => 0x2ab00f48b3194cda780494d9c094b82492002aa2dce7a24af802e6048fc7ee5153248aa5
  | 6, 22 => 0x1b9801e0100154dc4d3a8049455740fcea0845b78e2ba4c03cae493a83ceae70692412d6
  | 6, 23 => 0x79d4003651268920873144eaac048e47c8b4c154aaea54210a653079f5d20d4832d3401
  | 6, 24 => 0x1ca391c016f1cc7e53301e894042caa946ec2d0dcfa88758f91c93001547c93299d59c78
  | 6, 25 => 0x5103cda8468005dc592509c3613298dd1ca83c9259e091f2e9b85939295745007bb46e0f
  | 6, 26 => 0x48e53604373bd16552a9253c7507b1c107676388c0551f1c948ca1f96402535d1e4ea00
  | 6, 27 => 0x1251c84393c0125340b39746007970108b42034dc4937804f401519f4ea49478dc7e0f
  | 7, 0 => 0x7c415f70404c0c1102808246f007fbd1fcfd7e3edf4d67c825f0f77b025eaf404bcde4f1
  | 7, 1 => 0x7c4c1f0c0483c6f127eb1d141388c41f30f870261b0c85be61509049d610f43ac1e0d00
  | 7, 2 => 0x91485fb0990000271204c0427098f0263f148f475e6098e46e35198c45e07008b455f714
  | 7, 3 => 0x971ce192d7abe1f00995c6c132d96498132b954a58e0f6b04e50097dc9e4d0e92c92460f
  | 7, 4 => 0x9d4b813398784e713704821f20f9b4d60a0f9a02666fb9903e621381022612f7a4a5f6f6
  | 7, 5 => 0x91bc28afb63cf4131aa200010f39703e8721a103e83409fcfa7b3c04bdc133b09ce8eb39
  | 7, 6 => 0x7e84e9b1397471ff42a63ea4e730982662098cd2a390b84d2e534aa4824eb488635a8f46
  | 7, 7 => 0x654826a0f7dcde312688caaa73e978dc120fa7cf2a53ea883ea00998d3e100fa70221530
  | 7, 8 => 0x95d0e4959953e69f2604a14134a89025eb5804c56af567d03e5a0f3ad563f0c925523cf2
  | 7, 9 => 0x4d3abb5904cbab809adbdc13148e52a911b0783c1e0f09826390207c460c6d65568133a
  | 7, 10 => 0xb14e2bf3193826ad619c03e37557fd801213981cc131c04c1273249bc6abf5ea90266f39
  | 7, 11 => 0x4283c6f35ab446cd0c9ec02192e9e596113477a0ec963ad52df6098632a4b0e7e4f26209
  | 7, 12 => 0x9e3d21f48a2cec132c3b3281f001bc69e60904c181ef0ad57a6105b38ddf71f1b83e6351
  | 7, 13 => 0x651d6196b0784e1f23803fe60f76b5aa0b59983f64e00a6be6d30e95c50100984c0ad164
  | 7, 14 => 0x854726b211bc122cf50402640f5ac482ab39984be13039904ed80804b5a0e730483e180f
  | 7, 15 => 0x8642df6dd945be52769edb9f30304be6955aa2826956d9a83c128591a2a2130aa414134d
  | 7, 16 => 0x1bc326e09b9408132404d2a933004d210b0e804f5ad00950260cf3b8dc20676865921c09
  | 7, 17 => 0x4c1e01009aca64f41ba55a010f00002e709aec56332097caa7d69048de0b2c6b4f6dc40
  | 7, 18 => 0x8cca1e92304be0133c9e825f81393491f808a6c800176b9025fefb078261d759c359fa09
  | 7, 19 => 0x36824131c964da050004c29ad79b33f274767c5c6f0f2a503df144894e01ef4bb825f53e
  | 7, 20 => 0x4d96f91b95359fb7bb50dc13579b41c6f4a9ad201f6bbd5e01321049d994859bc141f10
  | 7, 21 => 0xb535aed7c7fd55f71607cea1d152aca81e7688024130c048265cfb960dcab56a153ced3d
  | 7, 22 => 0x79beef91e04822b9618a5d9f74fb7cb21b6e048027b2607bc5f2762ac281e0909825fa09
  | 7, 23 => 0x91430113dbf400daca87d5811708acb2293a04df6657004822051c8a0266f44afcaa351c
  | 7, 24 => 0x6b1022966c0c32530c91e01e9147a3f688137c3d41f2e07caa374298dfc273707c581e37
  | 7, 25 => 0xc24101ef48e0241308a3025f71109d481209c1c2611227d431f20f07826218207c54ea09
  | 7, 26 => 0x7cf2e20f04408126d86dae5f2c9803c260fc302200f03acaa234fa56166237805b41f21
  | 7, 27 => 0x84472e9151bc021944915a66303c3be9f4097dc924300b243d8f37a7d7e2a09b1cca6157
  | 7, 28 => 0x8004e011c820241f0c984c69a09a547290f6824f23723888264111b902637310032a0d3e
  | 7, 29 => 0x7f84ee6137a5cef4c79c3eceb70989dabf65954de39243adce48fc920deecfa0483dff57
  | 7, 30 => 0x8e411f900c2bec138a36cd8120904c72d60980456216d044f0014a09e241f15c4026c94f
  | 7, 31 => 0xa13e5ee767e2163774c41026148a6ce258f596d920cf9802bb0d00655c41e0963c3a9b32
  | 7, 32 => 0x4cb9fefb86430130ca2024120f9e801fe0963c42f53db9c722ef9bd5acdb3204e2c134b
  | 7, 33 => 0xa7c001ef99c4aa1f00933f413618643c1f02bbbf658008cc78136a9edca18097984e3931
  | 7, 34 => 0x6b0267409a24662809c18261923b253e756d7a9d6194ea19da2a3707ca9f809048de4d35
  | 7, 35 => 0xba4f6d487a5430100f04cdebf8c9949a1a098d8ddfe3739bf5e971bd03c1f0009be5f00f
  | 7, 36 => 0x8e0261e0904cf1f72804cc643608ad11fe0909cf674f493c8b1b2c7c47a9e09984c5ad2a
  | 7, 37 => 0x4cb1f40896d441308c759c1337afdcdf40f7cc090e0890825fe097fcf01325a7dea6710
  | 7, 38 => 0x9ccc622fca559a220936bd06e379904ec130049da9b769e8dea58f87631f4fd7a446d60f
  | 7, 39 => 0x90b1eca3704471ed67b8824e74404c924914b63ec1213b55b5f74f0445de92eae4924af8
  | 7, 40 => 0x7a4b01e099c4a9ee370482254099a4cb234a965d1ed24b45af213ca9824ab8b84c724704
  | 7, 41 => 0x783e00fb8a0dc1e7586418130598c9413891bbdde98f04e48113d8a8269b608ac22b8fc
  | 7, 42 => 0x7fc7210091bcf2aeff205921921bd63295310483c121304ab8116736cde115f8e4f2955a
  | 7, 43 => 0x8ac14271c82dca333e9d5f2c714b082619263b3da3c0f9dcaa6f387dcfaf8096b4a62a09
  | 7, 44 => 0x9d5641ef47c03c130c973295d106ec71ff4bbd0240008933da0f6bb6824135f7ee2c6e00
  | 7, 45 => 0x87cb25c0f7cc5e06f78055e05219ad3c131004d68134a7a4b1e60fa7cedf7938f47c8009
  | 7, 46 => 0x9e83e9502a7c6c1e5599c12477aa2358133d0064d5c0004be60f26ca529fd6bb64726b62
  | 7, 47 => 0x9e4d6331b9a8271f15934f218f48458e191c7ed0ef5278d3d2332798be21314a54301209
  | 7, 48 => 0x204f0110084c023d4aab825f20904cb01326804ea81709ec8e1166ae3f658ff1bbeef40f
  | 7, 49 => 0x9ac31f6ff8e43ef40909b59f67393b2810092a800276f8482601359ee25fb6207826793a
  | 7, 50 => 0x925701f4f1b83f180999c006f24a549c126d9c0221333a55ae716681446817c04802112c
  | 7, 51 => 0x78221b4391bee47249ab1e9f3d87d3e94fb79c32950288ce8db086b025ad4f853ec1f1c
  | 7, 52 => 0x4c0294fb1b9d69e0f914729f3d
  | 8, 0 => 0xd140012f904c5343a1d04533f9fcae7b3b9c81e6f359904e5b317004e5f2c0fca8241213
  | 8, 1 => 0x9eea74796d46834f95d14534c098a6574b00cde9334098183c139f8a68f2fa207bd629a0
  | 8, 2 => 0xccea739abce6b629abcb69f43ae04e681314caeb737a507e9f45ad8a6634a09d66ae7baa
  | 8, 3 => 0xd60274f9aced9413ad9eebf4a1385dc33b9dd10274da38a03f3f00cd6ab5b958a5958fa9
  | 8, 4 => 0xd16b013b0b867f619b09e8f3609d0ebc2776cd03f3fa1cb42f3914d583e299cd0eac260f
  | 8, 5 => 0xd168628f9d2cf74ba48a663359bd3e6a299c6384f2d98d7826299cca84c13a5ce6860195
  | 8, 6 => 0xce66b61b009e9c27ad85e634d3d09e972daf0484c1fa504e872bacd68274d03cd6b335a1
  | 8, 7 => 0x63c173f760983f4da404ec73609bb0272dac0982753a707ea75fb0d50275409d4e9413ab
  | 8, 8 => 0x9eb1f55a2d569f52f9d2e633f9b04bd41396d266f2b95d7680120904e8b5195ce82737a6
  | 8, 9 => 0xcfe6b5fa5cf82601a104e57480fcd8275b9a04ebb48090783e280fd1ea98e0904e874a0f
  | 8, 10 => 0xd8687431404827460fcadd9eba407ec33f9bd431f64c7d10267ba109e741fa88a68e019b
  | 8, 11 => 0x7ce9c13a5cc65b419a7ae975195d2e9751a6d902765a2d368413a1cd67767adcde935f9a
  | 8, 12 => 0xcf8242613cdeaf5c13d403f4faad9453539f09e7b35a59ee9734090784f5714d869b3b98
  | 8, 13 => 0xcfc0343a40484c1395caeab53a1d604c279acfe9f55a4ce66f3f0bcb5c2e19504eab65a9
  | 8, 14 => 0x7a8274babd082751a609c5351a5d967f340904e6f3f978a6541fa5d0e7b67aad0ec36613
  | 8, 15 => 0x7ae9c1f05d3696e19f63ecb4cc7d06622809cb0272f95d56a74ba2d467f6570d5e9201a7
  | 8, 16 => 0x273f95cfe87430004e973114ca83f437063e7f43ad8a686299fd5e9c2795d96af4ac7
  | 9, 0 => 0x31ee17063b1ee0c7b85c18ec763dc18ec78a31e28c7b8452e170
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 12 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_14 roots_14 5 s ws hint
  | 1 => checkCutEntry dom_61 roots_61 7 s ws hint
  | 2 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 3 => checkCutEntry dom_59 roots_59 9 s ws hint
  | 4 => checkCutEntry dom_62 roots_62 8 s ws hint
  | 5 => checkCutEntry dom_55 roots_55 9 s ws hint
  | 6 => checkCutEntry dom_15 roots_15 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 9 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_14 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_61 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_59 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_62 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_55 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 30 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 14 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 30 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_96 : ∀ i, 96 ≤ i → i < 107 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 11 96 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 107 → Z 6 i = true := (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96)))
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
private theorem z7_112 : ∀ i, 112 ≤ i → i < 126 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 14 112 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 126 → Z 7 i = true := (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 z7_48)) (range_split (range_split z7_64 z7_80) (range_split z7_96 z7_112)))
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
private theorem z8_64 : ∀ i, 64 ≤ i → i < 66 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 2 64 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 66 → Z 8 i = true := (range_split (range_split z8_0 z8_16) (range_split z8_32 (range_split z8_48 z8_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9 : ∀ i, 0 ≤ i → i < 13 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 13 0 = true)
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

def target (x : Fin 6 → Bool) : Bool := (12299837258782067921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 10]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [8, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_129955__k11_aux

theorem PEqualNP.Outside.V_meta_129955__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299837258782067921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12299837258782067921 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129955__k11_aux.upper, PEqualNP.Outside.V_meta_129955__k11_aux.lower⟩
