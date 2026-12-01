import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_104904__k11_aux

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

def dom_114 : Nat := 0x50005000500050005000500050005
def goal_114 : Nat := 0xffffcccccccc00000000000000000000ffffcccccccc00000000000000000000
def roots_114 : List Nat := [xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_115 : Nat := 0xf000f000f000f000f000f000f000f
def goal_115 : Nat := 0xffffeeeecccc00000000000000000000ffffeeeecccc00000000000000000000
def roots_115 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_121 : Nat := 0x3030303030303030303030303030303
def goal_121 : Nat := 0xffffaaaaaa0000000000000000000000ffffaaaaaa0000000000000000000000
def roots_121 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_123 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
def goal_123 : Nat := 0xffffeeeeeecc00000000000000000000ffffeeeeeecc00000000000000000000
def roots_123 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_125 : Nat := 0x33333333333333333333333333333333
def goal_125 : Nat := 0xfffffaaaaa000000f000f00000000000fffffaaaaa000000f000f00000000000
def roots_125 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_126 : Nat := 0x55555555555555555555555555555555
def goal_126 : Nat := 0xfffffccccccc0000f000f00000000000fffffccccccc0000f000f00000000000
def roots_126 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

def dom_127 : Nat := 0xffffffffffffffffffffffffffffffff
def goal_127 : Nat := 0xfffffeeeeecc0000f000f00000000000fffffeeeeecc0000f000f00000000000
def roots_127 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0, xs256.getD 6 0]

namespace S_114
def pairsG : List (Nat × Nat) := [(18, 82), (34, 98), (48, 112), (50, 114), (66, 82), (66, 98), (80, 82), (80, 112), (96, 98), (96, 112)]
def r1sG : List Nat := [18, 34, 48, 50, 66, 66, 80, 80, 96, 96]
def r2sG : List Nat := [82, 98, 112, 114, 82, 98, 82, 112, 98, 112]
def mpG : Nat := 0x3ff
def pool6G : List Nat := [88246016041554]
def xsM : List Nat := roots_114.map (· &&& dom_114)
def goalM : Nat := goal_114 &&& dom_114
def NN : Nat → Nat
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xad9f2e14
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xa000a00000000000a000a0000000140000001400000014000000140002000200020002000200020002000250005000500050000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0xe44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 12
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 115 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xc38cd0eff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xebadd5efff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 10 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 10 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 4 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 4 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 4 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 4 then wireAt i else 0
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_114 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_114 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccccccc00000000cccccccc00000000cccccccc00000000cccccccc, 30)], [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_114 == dom_114) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_114 goalM u ys) : RunD dom_114 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_114 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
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
  scr dom_114 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_114 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_114 roots_114 goal_114 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_114 goal_114 := by
    have h0 : isConstB dom_114 goal_114 = false := by decide +kernel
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

end S_114

theorem low_114 : Lower dom_114 roots_114 goal_114 5 := S_114.noCircuit

theorem low_115 : Lower dom_115 roots_115 goal_115 6 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xa000a000a000a000a000a000a000a, 96, 97)] (by decide +kernel) (by decide +kernel) low_114

namespace S_121
def pairsG : List (Nat × Nat) := [(25, 89), (33, 97), (41, 105), (48, 112), (49, 113), (56, 120), (57, 121), (65, 97), (73, 89), (73, 105), (80, 112), (81, 89), (81, 113), (88, 89), (88, 120), (96, 97), (96, 112), (104, 105), (104, 120)]
def r1sG : List Nat := [25, 33, 41, 48, 49, 56, 57, 65, 73, 73, 80, 81, 81, 88, 88, 96, 96, 104, 104]
def r2sG : List Nat := [89, 97, 105, 112, 113, 120, 121, 97, 89, 105, 112, 89, 113, 89, 120, 97, 112, 105, 120]
def mpG : Nat := 0x7ffff
def pool6G : List Nat := [114664224157793, 114698332234096]
def xsM : List Nat := roots_121.map (· &&& dom_121)
def goalM : Nat := goal_121 &&& dom_121
def NN : Nat → Nat
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd5ba44c8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303000000000303030300000000c0c00000c0c00000c0c00000c0c0003000300030003000300030003000300808080808080808080808080808080b030303030303030000000000000000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x46885
  | _, _, _ => 0
def stateW : Nat → Nat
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
  | 0, 0 => 0x7807e0f8f398d940debfff80
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x7d6feafaf39ad955debfffff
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_121 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_121 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_121 == dom_121) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_121 goalM u ys) : RunD dom_121 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_121 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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

namespace S_123
def pairsG : List (Nat × Nat) := [(18, 82), (19, 83), (25, 89), (26, 90), (27, 91), (33, 97), (34, 98), (35, 99), (41, 105), (42, 106), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (56, 120), (57, 121), (58, 122), (59, 123), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (88, 89), (88, 90), (88, 120), (96, 97), (96, 98), (96, 112), (104, 105), (104, 106), (104, 120)]
def r1sG : List Nat := [18, 19, 25, 26, 27, 33, 34, 35, 41, 42, 43, 48, 49, 50, 51, 56, 57, 58, 59, 65, 66, 66, 67, 67, 73, 73, 74, 74, 75, 75, 80, 80, 81, 81, 81, 88, 88, 88, 96, 96, 96, 104, 104, 104]
def r2sG : List Nat := [82, 83, 89, 90, 91, 97, 98, 99, 105, 106, 107, 112, 113, 114, 115, 120, 121, 122, 123, 97, 82, 98, 83, 99, 89, 105, 90, 106, 91, 107, 82, 112, 83, 89, 113, 89, 90, 120, 97, 98, 112, 105, 106, 120]
def mpG : Nat := 0xfffffffffff
def pool6G : List Nat := [97076603019858, 114672814092385, 114672697168482, 89349957380690, 114698366308976, 97080897986905, 114698583896161]
def xsM : List Nat := roots_123.map (· &&& dom_123)
def goalM : Nat := goal_123 &&& dom_123
def NN : Nat → Nat
  | 5 => 1
  | 6 => 6
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 5, 0 => 0xd69e0eaf
  | 6, 0 => 0xd717d1f4d297004fcd1a0691c2118c5a569c0c2d5213c5d1
  | 7, 0 => 0x60d528e8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0f0f000000000f0f0f0f00000000f0f00000f0f00000f0f00000f0f0000f0f0f0f0f0f0f0f0000000000000000f000f000f000f000f000f000f000f00c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0ca0a0a0a0a0a0a0a0a0a0a0a0a0a0a0af0f0f0f000000000000000000000000f0f00000f0f00000000000000000000
  | 0, 1 => 0xf0f0f0f0f0f0f0f0000f0f00000f0f00000f0f00000f0f00000000f0f0f0f000000000f0f0f0ff0f0f0f0f000f000f0f0f0f0f000f00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 5, 0, 0 => 0x432105
  | 6, 0, 0 => 0xb76432674325067432a56643251664329568763256
  | 7, 0, 0 => 0x7643256
  | _, _, _ => 0
def stateW : Nat → Nat
  | 5 => 24
  | 6 => 28
  | 7 => 28
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 124 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 4 0) :: stateWires n (ids >>> 4)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xfc00007ffe003fc007f81fffffff80000e383f07871c0003cf666db00733cd55b6fc00000000003fc0000000
  | 0, 1 => 0x7fffffc03ff807e003ffff8001fff83f07fffc
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfe4aaafffe093fd557f81ffffffffffffe3a3f07871c4917cf666db24f33cd55b6fe4aaafffe093fd557f81f
  | 0, 1 => 0x6c02aa807e001b5550001fffebfaffffc
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 44 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 44 (i % 8)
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
  | 5 => 1
  | 6 => 11
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xa3d899df
  | 6, 0 => 0xdf0605d7c71ce7d492263c097dacd9be61bdb26360d528e8599af9dd4f0f0f5c41e4e9c03ec86bce20203355
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x516a9
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 5 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
  | 1 => checkCutEntry dom_121 roots_121 6 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 2 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_123 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_123 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_123 goalM u ys) : RunD dom_123 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_123 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_123 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 3 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 7) (h : RunD dom_123 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_123 roots_123 goal_123 8 := by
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

theorem low_123 : Lower dom_123 roots_123 goal_123 8 := S_123.noCircuit

namespace S_125
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (25, 89), (28, 60), (29, 61), (29, 93), (33, 97), (36, 44), (37, 45), (37, 101), (40, 44), (41, 45), (41, 105), (48, 112), (49, 113), (52, 60), (52, 116), (53, 61), (53, 117), (56, 60), (56, 120), (57, 61), (57, 121), (65, 97), (69, 101), (73, 89), (73, 105), (76, 108), (77, 93), (77, 109), (80, 112), (81, 89), (81, 113), (84, 116), (85, 93), (85, 117), (88, 89), (88, 120), (92, 93), (92, 124), (96, 97), (96, 112), (100, 101), (100, 108), (100, 116), (104, 105), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 13, 25, 28, 29, 29, 33, 36, 37, 37, 40, 41, 41, 48, 49, 52, 52, 53, 53, 56, 56, 57, 57, 65, 69, 73, 73, 76, 77, 77, 80, 81, 81, 84, 85, 85, 88, 88, 92, 92, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 45, 89, 60, 61, 93, 97, 44, 45, 101, 44, 45, 105, 112, 113, 60, 116, 61, 117, 60, 120, 61, 121, 97, 101, 89, 105, 108, 93, 109, 112, 89, 113, 116, 93, 117, 89, 120, 93, 124, 97, 112, 101, 108, 116, 105, 108, 120]
def mpG : Nat := 0xffffffffffff
def pool6G : List Nat := [110283424624737, 58400102248492, 110317532701040, 101521826065497, 93686614273121, 93583937973337, 101487467323737, 110317532687472, 58400102507820, 93790885915737, 84890520988769, 114681471135841]
def xsM : List Nat := roots_125.map (· &&& dom_125)
def goalM : Nat := goal_125 &&& dom_125
def NN : Nat → Nat
  | 4 => 1
  | 5 => 21
  | 6 => 74
  | 7 => 31
  | 8 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0x1a31174a
  | 5, 0 => 0xfeb23d16f39c705cbd67d18ea865b13da1f538759a53ff3c933399948249e94b81e3472a6595793f5851d2e64fa62d344df5b7ce43bd525e3d1897ff3bd2fad9350b520632e0328f0b405d5e07c402cb079d9602
  | 6, 0 => 0xabdaa921ab927ca7ab643628a5bd370b9d952cbd9b8a75cc974c202696a7afdc959baac0912822ac8be36ea68b63455085f13fbb81c1113881ab09367df7bdbe746d3b22742122b7731587a768c54ba2683d6be967c186a5668cf683663b838f5c5491135b719aa55b6d05985ac2f58355963fc6552361355034afe64f975d444e6c40964c99fa3e470e2b1244bcb20b4406d36a43bd525e3e73a5743cc3300e3b42634e397ce6d234311f75328aca9e2c07dfb32b599ac029605de028894ab42888992f258868f323d79c132253daa820e2b4422034d4b71d8ee6f61a3d0cf5171a684412a98a23102099030c33af110c2551a80a89ffb00656eec800cc62f9
  | 6, 1 => 0xfb3ba15ffb08c3dde6ec9396de7e15d9dad98c86da017a96ce189fc0be4f127fb77b577db5cae217
  | 7, 0 => 0xf36265a2f2c48082d19c27b9cfc91526ce189fc0cdd223a0cccb0285c3e03a50bcf88b7eab927ca7a916c3b29041d7e28bf79fb68b6345508b1f34327f48a6dc73bf584e7225d74b68cbee9b66f7d17c5c5491135588ceb150560ced459f7b623979f2f7328aca9e3012a4f71a9e14f313fcf838135681860fb02c82
  | 8, 0 => 0xc3e03a50
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccc88888888888800000000000000033003300330033003300330033003300c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c22222222222222222222000022220000cccccccc00000000cccccccc000000033003000330030003000300030003000cccc0000cccc000000000000000000022222222222222220000000000000000
  | 0, 1 => 0xc000c000c000c000c000c000c000c0022220000222200002222000022220000cccc8888cccc8888000000000000000300030003300330030003000330033008888888888888888888888888888888b333333333333333000000000000000000cc00cc00cc00cc00cc00cc00cc00cf3330000333300003333000033330000
  | 0, 2 => 0xc0c0c0c000000000c0c0c0c0000000033003300330033003300330000000000cccccccc0000000000000000000000032003200320032003000300030003000cccccccc00000000cc00cc0000000003300330033003300000000000000000000000000cccccccc00000000cccccccf3330000330000003333000033000000
  | 0, 3 => 0x8888888888888888cccccccccccccccf3333333333333332222222222222222cccc0000cccc0000cccc00000000000030303030303030303030303030303034444444444444444cccccccccccccccf2323232323232323030303030303030cc00cc0000000000cc00cc00000000033333333330033000000000000000000
  | 0, 4 => 0xcccccccccccccccccccccccc0000000333333333333000000000000000000000000cccc0000cccc0000cccc0000cccf33333333333333333003300330033000000000000000000cccccccccccccccd1111111111111111111111111111111c0ccc0ccc0ccc0ccc0ccc0ccc0ccc0ce2222222220022002222222222002200
  | 0, 5 => 0xcccc000000000000cccc00000000000333322223333000033332222333300008800880088008800880088008800880333330303333303030303030303030300000cccc0000cccc000000000000000320032003200320032003200320032000c000c000c000c000c000c000c000c033003300330000003300330033000000
  | 0, 6 => 0xcccc8888cccc8888cccc8888cccc888b3333333330033003333333333003300c0c0c0c0ccccccccc0c0c0c0ccccccce2222222222222222200220022002200cccccccc00000000c0c0c0c0000000000003333000033333333333333333333cccc0000cccc0000cccccccccccccccf3333333333300003333333333330000
  | 0, 7 => 0xccc0ccc0ccc0ccc0ccc0ccc0ccc0ccc33333333222222223333333322222222c8c8c8c8c8c8c8c8c8c8c8c8c8c8c8cb30033003300330030003000300030000c0c0c0c000000000c0c0c0c000000033223322332233223322332233223322cccc000088880000cccc0000888800033330000333300003030000030300000
  | 0, 8 => 0xcccccc00cccccc00cccccc00cccccc033333333333333333030303030303030888888880000000088888888000000033333333303030303333333330303030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x6080804
  | 5, 0, 0 => 0x62010b14a0c317020144062e5402882c1459550620a0a00a20985164941861e0402860a440805061828100a2060b222941901e2c52830c1470d5062060b14a0c289020141880c143a830c142015
  | 5, 0, 1 => 0x3103c59850618e0100a6c1860a0541863404028832145985
  | 6, 0, 0 => 0x62031a162981862e2d28a606202891401818848145926061828b020181880c1420a61018b8b2229918310182a26062108b122981880c1500a6062078b144981880c7050060618b8b14058f83101828a606203053c01819d0c1458a6
  | 6, 0, 1 => 0x61828b14ad8188541458a6062030b522981860a8928a6460c4060a0180030c140805062030f442984060a8888a6062059c12298188501458a60620305166181880c1510a64e20305165581860a8850161018985162981880c145a66
  | 6, 0, 2 => 0x620305682984060acc58a6460c405162599030c1458a6062030f140198a3061828b610182911401982f0c1458a6062030514019183101859c606b8305162981881e2d68a6061960b140581860a280806061828b2a0581880c8458a6
  | 6, 0, 3 => 0x621d055a299183101828b60620b05162981b90c1458a606145894a2981860ae058a6062078b122981b70c1470a61014589222981880c1458d61019a8b222981880a2c48a6061859c4a299b08321458a6062033516298406167088a6
  | 6, 0, 4 => 0x1018b8b145591831018b8b606202bc16299b03103c58a60620b8b122984061e2c88a6101828b222981880c2dd8a6460c4061e2d91880c145916
  | 7, 0, 0 => 0x6203053c2c5380062030b3829a003101828b14e0c4060a2c51570621f860a2c5380062030514019383101828b14ef81880c1458a7062030516289383101828b1401c00310182a214c0c406321458a7062033d0a2c53b606203051629c0031018b8b14c0c4060a2d10a7
  | 7, 0, 1 => 0x310903051629c1b7101828b14e0c4060a2c70a7000c4061e2c5300101828b222981c3101828b14e0c4060a2c48a7000c4060a2c532306203051629c023062030516c0c406841458a7062030516b45383101828b8229c003101458914c0c4060a2c88a7
  | 8, 0, 0 => 0x1880c1458a6
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 32
  | 5 => 39
  | 6 => 46
  | 7 => 53
  | 8 => 46
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 126 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 7 0) :: stateWires n (ids >>> 7)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdb7800000e0f03e781c3f1cce390783bb000db7e64034ff00007fffc000f03800003b00ffc0000000000db7800000
  | 0, 1 => 0xc03800003b000d8066403400fff780000000f03e00003f000db7e65b76ffffff8000001f0fc187e3c000ffc07fe03c
  | 0, 2 => 0x1c0000078380e0f03e781c00ff000000000000c03e00003bff0000781c00e0f03e00000000ffff80003f00f0007fe03c
  | 0, 3 => 0xdb7ffffffffffffe65b7600ffc07fe000e331c6f87c44fff2487fffff1ccfbf8783bbe00000781c00fff03e000000
  | 0, 4 => 0xffffffffffc0ffffc0000000ff003f801fc3fffffff81c3f0000007ffffffff24819a4891fcff987e3fb000036665b76
  | 0, 5 => 0x7fe00000ffc07ffb7c0000366018361cfff90783bbff003f80000000c03e60183fe03006781c04e0f000781c3c
  | 0, 6 => 0xfff7fffb7efff03e7fffff1cffff8783bf000db7e01836ff0000078380ff003fffffff00ffc07fffffffffc07ffffc
  | 0, 7 => 0xfcfe3f7f9fbfff0db7fffff61ccfbfe7dbffe0f03e00003be30000787c40e0fdbffe5f7f000d807fe03400ffc0078038
  | 0, 8 => 0xe0fffe7ffc3fffffff8783bb000000665b40ffce397ffffb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xb7fff7d57264e8f4be7a9dbf5cce392f8fbb255db7e65274ffab6dffffdbc8f4ba7a8dbf92ffd2556024255db7c45264
  | 0, 1 => 0x48c4382a8dbb005d92664034b7fff7d5726448d4ba2a8dbf255db7e65b76ffffffd57264170b4185624092ffd27fe03c
  | 0, 2 => 0x5c8a292f8f9be8f4be7a9dbfffab6dd5724068d4be6a9dbfffab6dffffdbe8f4be50102400549200002492ffd27fe03c
  | 0, 3 => 0x255db7eedffffffffff77b7692ffd27fe03ca331c6d07044daa2483bad9b7ddfbfefdfffe8a02c7a9d9bffffffd57264
  | 0, 4 => 0xffffffffffffffffffd572646d002d801fc3ffffffffffff0000002a8d9bdaa24819a4895fcf79afeffb255db7e65b76
  | 0, 5 => 0x92ab407fe018b7fff7fffb7e2054b6621936defffb7fefbf6d002d80124068d4be6a9dbfa03086501004e8f4be7a9dbf
  | 0, 6 => 0xb7fff7fffb7effffffffffff5cdebb2f8fbf255db7e65b76ffab6dffffdb6d002daa9fdb92ffd27fedbfffffffffffff
  | 0, 7 => 0xfcfebf7f9fbfffffffffffff7ddfbfefdfffe8f4be7a9dbfa32144d07040edfdbffedfff92ffd27fe03c92ffd27fe03c
  | 0, 8 => 0xfafffe7ffdbfffffffffffff250925e65b52ffef7dfffffb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 48 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 48 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 68 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 68 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 68 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 68 then wireAt i else 0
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
  | 6 => 16
  | 7 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 6, 0 => 0xcfc91526c3e03a509cc79a977d9a8d127d33b5df73bf584e66c871275323d706488d192b345f24ad3178ef1d25160730176dbcaf1356818604b6b3e704958a0f
  | 7, 0 => 0xbdf274119b78a8685d899d492b929a8119fc30e9
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 6, 0 => 0x0
  | 7, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_121 roots_121 6 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_121 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_125 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa0000aaaa, 15)]]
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
private theorem z5_0 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5_16 : ∀ i, 16 ≤ i → i < 21 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 16 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 21 → Z 5 i = true := (range_split z5_0 z5_16)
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
private theorem z6_64 : ∀ i, 64 ≤ i → i < 74 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 10 64 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 74 → Z 6 i = true := (range_split (range_split z6_0 z6_16) (range_split z6_32 (range_split z6_48 z6_64)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_0 : ∀ i, 0 ≤ i → i < 16 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z7_16 : ∀ i, 16 ≤ i → i < 31 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 15 16 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 31 → Z 7 i = true := (range_split z7_0 z7_16)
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
  scr dom_125 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 5 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 8) (h : RunD dom_125 goalM s xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_125 roots_125 goal_125 9 := by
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

theorem low_125 : Lower dom_125 roots_125 goal_125 9 := S_125.noCircuit

namespace S_126
def pairsG : List (Nat × Nat) := [(12, 44), (14, 46), (18, 82), (22, 86), (26, 90), (28, 60), (30, 62), (30, 94), (34, 98), (36, 44), (38, 46), (38, 102), (40, 44), (42, 46), (42, 106), (48, 112), (50, 114), (52, 60), (52, 116), (54, 62), (54, 118), (56, 60), (56, 120), (58, 62), (58, 122), (66, 82), (66, 98), (70, 86), (70, 102), (74, 90), (74, 106), (76, 108), (78, 94), (78, 110), (80, 82), (80, 112), (84, 86), (84, 116), (88, 90), (88, 120), (92, 94), (92, 124), (96, 98), (96, 112), (100, 102), (100, 108), (100, 116), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 14, 18, 22, 26, 28, 30, 30, 34, 36, 38, 38, 40, 42, 42, 48, 50, 52, 52, 54, 54, 56, 56, 58, 58, 66, 66, 70, 70, 74, 74, 76, 78, 78, 80, 80, 84, 84, 88, 88, 92, 92, 96, 96, 100, 100, 100, 104, 104, 104]
def r2sG : List Nat := [44, 46, 82, 86, 90, 60, 62, 94, 98, 44, 46, 102, 44, 46, 106, 112, 114, 60, 116, 62, 118, 60, 120, 62, 122, 82, 98, 86, 102, 90, 106, 108, 94, 110, 82, 112, 86, 116, 90, 120, 94, 124, 98, 112, 102, 108, 116, 106, 108, 120]
def mpG : Nat := 0x3ffffffffffff
def pool6G : List Nat := [92661309530706, 85994343902306, 110347613777008, 110287719115874, 101387506691184, 97076536174162]
def xsM : List Nat := roots_126.map (· &&& dom_126)
def goalM : Nat := goal_126 &&& dom_126
def NN : Nat → Nat
  | 4 => 1
  | 5 => 5
  | 6 => 5
  | 7 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xa31436f
  | 5, 0 => 0xf402dd657e76b2635f2f28d54d7534e822c98885
  | 6, 0 => 0xd37497c9bfe287be77c76deb4d54fdfa4900c2cb
  | 7, 0 => 0x14e06d24
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xaaaa0000aaaa0000aaaa0000aaaa00011111111111111111111111111111111000000002aaaaaaa800000002aaaaaaad5555555555555550000000000000000aaaaaaaa00000000aaaaaaaa0000000140014001400140014001400140014002aaa80002aaa8000000000000000000044444444444444440000000000000000
  | 0, 1 => 0xaaaaaaaaaaaaaaaa44444444444444444444444444444446a802a802a802a802a802a802a802a8050505050505050505050505050505050
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x32104
  | 5, 0, 0 => 0xb37265372a45398105372405726545
  | 6, 0, 0 => 0x3798a46037264579865463986416b379866
  | 7, 0, 0 => 0x3798646
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 20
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
  | 0, 0 => 0xff007fe03f000037f996dde00ffff80003fffffffe000000ff00007fffc000303800000e300ff00000000000037e000000
  | 0, 1 => 0x7fffffffffc80669221e0f0f8781c3cc7333981e0eeb
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x92ff4affe03f095577f996dde00554a8000273ffffff55c99cffaab57fffd8d230380aa36e392ff4ad56027095577f11499c
  | 0, 1 => 0x2a8d98f6aa880669221e8f0f87a9dbcd733398be3eeb
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 50 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 50 (i % 8)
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
  | 5 => 2
  | 6 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xc4b90b47a241a75e
  | 6, 0 => 0xf1c05751c9dcc0d154c670e014e06d24
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 5, 0 => 0x0
  | 6, 0 => 0x0
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_114 roots_114 5 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_126 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4), (0xcccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc0000cccc, 14)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_126 == dom_126) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_126 goalM u ys) : RunD dom_126 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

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
private theorem z5 : ∀ i, 0 ≤ i → i < 5 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 5 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6 : ∀ i, 0 ≤ i → i < 5 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 5 0 = true)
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
def pairsG : List (Nat × Nat) := [(12, 44), (13, 45), (14, 46), (15, 47), (18, 82), (19, 83), (22, 86), (23, 87), (25, 89), (26, 90), (27, 91), (28, 60), (29, 61), (29, 93), (30, 62), (30, 94), (31, 63), (31, 95), (33, 97), (34, 98), (35, 99), (36, 44), (37, 45), (37, 101), (38, 46), (38, 102), (39, 47), (39, 103), (40, 44), (41, 45), (41, 105), (42, 46), (42, 106), (43, 47), (43, 107), (48, 112), (49, 113), (50, 114), (51, 115), (52, 60), (52, 116), (53, 61), (53, 117), (54, 62), (54, 118), (55, 63), (55, 119), (56, 60), (56, 120), (57, 61), (57, 121), (58, 62), (58, 122), (59, 63), (59, 123), (65, 97), (66, 82), (66, 98), (67, 83), (67, 99), (69, 101), (70, 86), (70, 102), (71, 87), (71, 103), (73, 89), (73, 105), (74, 90), (74, 106), (75, 91), (75, 107), (76, 108), (77, 93), (77, 109), (78, 94), (78, 110), (79, 95), (79, 111), (80, 82), (80, 112), (81, 83), (81, 89), (81, 113), (84, 86), (84, 116), (85, 87), (85, 93), (85, 117), (88, 89), (88, 90), (88, 120), (92, 93), (92, 94), (92, 124), (96, 97), (96, 98), (96, 112), (100, 101), (100, 102), (100, 108), (100, 116), (104, 105), (104, 106), (104, 108), (104, 120)]
def r1sG : List Nat := [12, 13, 14, 15, 18, 19, 22, 23, 25, 26, 27, 28, 29, 29, 30, 30, 31, 31, 33, 34, 35, 36, 37, 37, 38, 38, 39, 39, 40, 41, 41, 42, 42, 43, 43, 48, 49, 50, 51, 52, 52, 53, 53, 54, 54, 55, 55, 56, 56, 57, 57, 58, 58, 59, 59, 65, 66, 66, 67, 67, 69, 70, 70, 71, 71, 73, 73, 74, 74, 75, 75, 76, 77, 77, 78, 78, 79, 79, 80, 80, 81, 81, 81, 84, 84, 85, 85, 85, 88, 88, 88, 92, 92, 92, 96, 96, 96, 100, 100, 100, 100, 104, 104, 104, 104]
def r2sG : List Nat := [44, 45, 46, 47, 82, 83, 86, 87, 89, 90, 91, 60, 61, 93, 62, 94, 63, 95, 97, 98, 99, 44, 45, 101, 46, 102, 47, 103, 44, 45, 105, 46, 106, 47, 107, 112, 113, 114, 115, 60, 116, 61, 117, 62, 118, 63, 119, 60, 120, 61, 121, 62, 122, 63, 123, 97, 82, 98, 83, 99, 101, 86, 102, 87, 103, 89, 105, 90, 106, 91, 107, 108, 93, 109, 94, 110, 95, 111, 82, 112, 83, 89, 113, 86, 116, 87, 93, 117, 89, 90, 120, 93, 94, 124, 97, 98, 112, 101, 102, 108, 116, 105, 106, 108, 120]
def mpG : Nat := 0x1ffffffffffffffffffffffffff
def pool6G : List Nat := [110317784363105, 93765116125778, 60607715697964, 101521826065497, 110292014083174, 93592560479321, 87098167274593, 101496057258329, 114689944146538, 101391818435700, 89384249747026, 110291897635430, 110317566775920, 110317784345697, 101496124367442, 101392724877612, 101491762291282, 43221687824428, 42117881225516]
def xsM : List Nat := roots_127.map (· &&& dom_127)
def goalM : Nat := goal_127 &&& dom_127
def NN : Nat → Nat
  | 4 => 1
  | 5 => 11
  | 6 => 87
  | 7 => 700
  | 8 => 448
  | 9 => 35
  | 10 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xdb285dca
  | 5, 0 => 0xde63eea1b03e1941a60f7d7a9a4ef87b903683da875e2983713d91f24e102712428e7a2e3662e8ee0623e294
  | 6, 0 => 0xb294cb12b1191c34b0ba4e19ac133868ab5885f1aa35ff49a8244d46a43806f8a0fa74469dc905529a58c5f78f6226cf8cdb9e198ca731fa8b84ab528ae9cad588113845879b3f908732e838828f471681de880c802fb1347caa2ad876869a69756cf263756413c170b0d2d87009635a6f617d356d9d2c826b3c9a9769eb281869821b8a68554ecf632caeb6622bb4b85f119dbe5f0090775a903b47594311d458f5e649508759604ce779a247d782a546b4fbfd42419c533d8e5b6a3c43a4023701c371369b368b310f8e122fa987072c9d0cdb2bff77702be12383276dc3d91e39154117f6bf5a0e90ca830b78a465029db88301c6b55201b1e652014a089e
  | 6, 1 => 0xfd58ce12f8beac15f5d78a13f490ecd5e704dad0e4547855e298b4a7df4548b4dec09907d931f4e8d8594c43d08604fccd10d48ecc92de20cc781d16c38a570ec19e9e3ac18e893ebe8a8021b96108cfb896f78ab317c41ab29b4852
  | 7, 0 => 0x16eb16b1166030cc1622a10b15e1007b15c9631715b02ae215a27d0d156c1f6315622a0e152c804414e9bf2214ba806414415da4137d159a1354b8f513525e14130d36ff12a4adf711a581a21129b4bb111824b810c2f5051092fa65107afdb30f4dab8f0e9ae28d0e6fa2b50e150fb00dba13390d903e330c0878380b66c6c60b37ca880b2989630a91bd830a5779500a3ba75e0a16031a0a15f3e70a0e188609b7ea8709928d3a097a662108ff05a508b4f0a30898c72f0891d3ec07b3f6a5074dc38c0706b2c406eb86ba06cb4f900693111505fab79005e8dfaa05e0128305382aab03d14905039fdf8702c3a51a01db1826010daddf00dc2c9a00bd3370
  | 7, 1 => 0x2ffe65202fa0901b2f3126132e30869a2e2d98992dfeff862dfab7c92d993d4d2d3b36c72d0bae422ce16d0d2cc663a72c4f33532c0e6a0c2bffecee2bc090202bbf38c12b57f9062b02cb1a2ae907422adb17f52a5c92ff29e348752931c02929018c1128c747de274327e32738bc4926668a4326089d15256d331d251ff9a02504c39c246cacb823daaaca233cdc4122cbbd5722bcc22e2266942f2254bfff22290fc921af3d442174f91120a799122037593c200418631eb55ebf1df8bd821caf01861ca0296d1c71e4881c60ea6b1c58d3871c1b4f211a9a4dc71a8af6b4198ad642196d810c195cd326190d62d618b84a501815c0da180d010817f36915
  | 7, 2 => 0x44376a15441b4f5a43a169a24398d6e6434e2aa4428bfec142749ce74264aa9e4213fc7641dca50e40bdba3d3fec9e6d3f9cedd33f66c3a93f61959f3e43a00d3e2281c93de22c653dbcd7213d6d90453d49fa513d1eba793cabcc2d3c763adf3bce382f3b8dcaae3b0369a73af7f12a3aef7cbf3a292a323a15bdcf395d73d23927368d390b5718390150a3386169bc3764086736c2c61036ae235836630e693652973f364a855435fff72035f69517350338fa34fde58b34f5a8ff34dc0e5934d5f650347ab70e33e7426f3352c3963348f76f3315346133065c4832bf0662328181fc328060c9326242f332268585321c2ab4318250eb30c187483056d599
  | 7, 3 => 0x5b8875b95b2f385c5a9d9cf05a3f1ea55a38e50759b96e7759a76ea1596704bc595a8fb5593190ac58990b0c584142ca57eebc4c5744d1d6571ac8f056c6a0c756b52cfd56b389355690d60d568abb8e567f2d7855eca32754ff35225497707f539e266753874a47536a91e2533f520a52cde0da51bd31124f902fbe4f56b0d64ea53ebf4e04f6154dd0c4fe4daf738d4dac8f334d9065bf4d849ff84cdeec904cd089404ca055284c83a5fa4bbd02394b6418664b5bdbda4a07da0049dd75b7498c6bec48cbf76248a0f85a48977e174884a17c48697c6e485aadf048471d1647bc7a9a4763d51245ea104045cebaee4598f8e74588bb0045553f8844e41845
  | 7, 4 => 0x756413c174ffc07c74c34c0c74371f6173a2ad457393300973803e2a7372886073146fcd730c3341725f0c7b72562a0c721be5d971f0a60171ee1d66713b16857063380a705a60a2703d20ac6f0d31046e9bb6316e93a4626e57fb536e295eb96de78ef06dd475796cf2b7d16cf2899a6c6c735f6c35f3ef6b9178b06b7f01cc6b7c8a826b34f9f16b12ba756af395f56a5d6d8d6929db1068b92df76884795d685d4325683fecd767b0686766e94840657748676548fcf36526cf0a6501af0364af0ee46412c20e63f6989a63acfd4f637cb3906236c44d6119da725f24d4995f2124865efdb0f25e7a70745e0501665dfd2e695ddd122b5d8215b45d3cf1d2
  | 7, 5 => 0x8d1a424e8cb4192a8c1c911a8bc319758bb145458ba7fbe18a5f09208a420c1389fc154189b3c79a8973e9a4890a3ec588dc4f828822531b880cee8687ef607b8799327c875cc5a7875bae16874822d086e9adc2868ac88b8687d54985c8c0fd85b558cd85ad787d851b1d078505c93884bc4dc284948c63848f9194847892e484289c5e84219e8283c1538f83134f6282649a208142ead87f273ed07f0d5c5f7ebd748f7e69d7817dd0fff87dadb6747d7f39fa7caee35a7c8e66227c5ba6f77bd4fcb57b2246947ae2c92f7acfa6757a9af9cf7a13302a79cd94e079bc33b4799459167897571878804a33786f60a9786ac26e77fcaf747759e18377189268
  | 7, 6 => 0xa45feeeda458f83ba385af78a36da1b9a3120dc9a302407da2d4b0bba279b444a1c4a359a1bba7cca1b8e86da03607f49fc3045b9f4f3b7b9f2dd7079f124fce9eda26c59e5a14da9e522e459e3c8ef89d68ba619cbc98229ca0039b9c96a6b49c8253ef9c1b8ba89c1267809bab27c59afabf3e9a5d01ff9a552cae99d39a8b9980fa6c987ee8d7987b95bc97d5e878974ec90197339121972589099709c6759575994b95738f3a937bc7e492f82e8e92c1d9d292addc80927c3e889254013c9248a43491d10b0191c827d091abe7fd919a97cf9033c7bb8fd8cb448fd08eb88f6226cf8e999fa78e51afca8e2833808dc931fe8dc0145e8d44168d8d273982
  | 7, 7 => 0xbea80c7dbe8be309bdbe8c31bd67066dbce80808bc1a0e58bc1030f8bbc3745abbbb3b4dbace1b3bb8e17e1bb8dfe71fb8d0c4b4b89a4bd5b84bc6d0b80699c4b76678ceb6d16adfb6a0808bb54488cab532e75fb4b86120b3d7dd0cb2df2d80b2b73e45b2789a5bb2706b53b25f9167b2115aa0b15c40dfb12d927fb0c05a58af7c2f46aee51bb2ad5428b2ad49e388ac9d4b7eac65e7a8ac5bd2c7ac564c50ac4cfaaeac05a4c8ab5dfb1eab392a54ab2b35fea9f833afa9b0b1b9a8e27163a88774eca86b4b78a8651b91a84df81ca82e5aaba7466edca73eb1aba736751fa6d67604a6a2b598a638dc61a5f962d5a5f12649a586cc79a53e5d47a4d55030
  | 7, 8 => 0xd43ee6d4d3c0abc0d39c51fed38d79e5d31fd210d2866056d27663d3d260ad2ad240b5b8d234c73cd1c1258dd19027c3d168923cd144a0a0d0f9b3c2d0d19668d0af28cfd045cd86cfce2b98cf407144cf007eb0ce85770ace638dd7cd2dcdf1cd092c9eccf20270ccd5d24dcc9c318dcc88d239cc057ca9cb82671bc945605bc9172d44c8c84686c89102e4c83e3575c825cba5c7d6f5bac793c55ac715877cc6ccbd27c5f5f6a7c5e44d54c55a2346c5464492c537b917c53154c8c4aab6ccc4a27a40c47e3942c47709d4c3487105c30144a4c2849e3dc18604b2c17e92afc1031900c0c99b53c05b6139c049af93bfed5b53bf9f4a40bf96f89dbf3f0888
  | 7, 9 => 0xe95de944e87cd540e8555ecde8439837e83bfeede7e1bd1ee74256dbe716cb7ce668c321e63a5bb8e619fd63e5d3c32de5abbc3ae485ba91e401dd14e3e10bace353a926e329c42fe2fbba84e2a5312be2690cf4e1e899f6e18e4544e02fe6a6df90994cdf87101adf358e02df281c36de7afd5fde50faa1dd8dea65dd777b33dd596074dd5876b7dd3d3700dd191330dc68b887dc185a64dc14a0fedba99926daa84752da6769d9da1f9980d9ec8cf9d9e84218d99c0a74d969bdaed8b84927d8444f58d83a5d53d7b888aed7b762f6d7a88addd7a57b10d786c149d76134f7d74b9fccd723b091d70669b1d66a4724d624b7ebd5fe0f03d5858dc8d4c61c2d
  | 7, 10 => 0xffa8cb86ff4ba005ff3fcb85ff0e5f39fd9c6aa0fd3d5f87fd0886c5fd01813afc792c06fc5978d2fc4ab015fb9fd784fb84ea11fb8189c6fb2e6d36fa009b7ef9573119f92d13fef925777cf8d54773f85763bff7f624edf7f4781ff7aedcd5f7ae3510f766e720f6be1b59f59009adf51b9b1bf4b52652f48dc47df3f55c56f3667e36f359ce90f2a4ccdef2713c5bf2536c16f25253aef2366f09f0f5b7c2f00a7f76f008d9a9f00646fbeffe0a6fefd50b66ee5ea42fee0badebedf84031edb1d2a7ed22a832eca30d89ec007132ebcdba36eba62559eba35667eb477ce2eb291132eab89a10ea4dbb54e98604eb
  | 8, 0 => 0x2629e4ba2603f20d24582c84242898c822cbe4a52276c64522081eaf211ed87820d53b2f20d44a151f7a0c981f6c42e51f598dcd1d6cc1251bfa5e071a69146e1a64ce4919cec22119adf713191da05118d249fc188bc8eb179e9253168f19c115d1728714e4c63813f2b34813e03d4013d5d67113b9b2991398ef5013525e14127e08431212504610cf47f7107bd7e2105fae6e0f011b9a0c96cc030b8bc3500b66c6c60b0609310ab35a530a7b81a90a6e173a0a4627ff0a1fa6d609c00ece0959750709362f25090539cd0706b2c406f852030636a78e048b09aa0455b239039fa6b50335e21d02b2e7c002b1b26b01dbcf0801203cb500ebb0330028e6e6
  | 8, 1 => 0x47aa86504763d5124747e7a8460f732745c4a49d4553225e454ab35b451c491b446905d64464ac9d431145a4429afbc4428f550441dca50e41bedf3841579f7d4129e34b4123d2d440bb73743fb6052e3f3c68383f2aefa63ea9d6383e8e344a3e70b6583d6e44253c9cdd8f3bef7fd43b6409d33b256fed3a292a32394fb8b4391d2efe38b598033828b640379bce5137839df33758d8c1351f28e73517af4535099d5034fd8f94340a2dc333fa8a6f3380ffa7326090e2321af59830f8a7682efb36e42ee480802de250752c54b4db2b7606152b61d0852adb030f2a23fcd82a134ad9299e18fb292cd5a028f77bf628e43b1e28501ec7283e1289267c45fe
  | 8, 2 => 0x6b6945db6af34b896a9e979869a020e96905f1de68cac9576865a01267c3833566ef426166a00faf6633c4bb65a3f96a6548fcf363ce40ab6256236e619d587e6151ec7461437d3a612176f45ffebdc45fe8db155ee1b02f5ed814615ec4e5225e7a70745e46c38d5e10b92b5d220a4f5d17af7e5cd9d4965ccd19515c99a7b05be9bf4c5b4e31865b104e755b03cc9f5a659f5158afec95582b812f5709eed656bc14ea55802c59555817c9554b873755229a355497707f53af9a6d536d36bc52f4ce405259d3f651b693ab4fd860234f8361d94f3dc68f4ef8d9b44db846f84beff0934b7de2204982a83a48c49ed04884a17c48812873485d335648262bfc
  | 8, 3 => 0x8f7e85b78e51afca8cf5db518ca08ee28bfe1f158b313f378abc432d8a59084f8a31c07589bf6639891d8b73887fc317887d9a7e878f7c00873abcfc873a781286a9c1b584554d618379858d8335bccb811449ba80bf2f297faddb687f4e6f717edf79a77e29b6107dbe67387caee35a7be224367b71e4607b6994847b4f81ea7b0410d47a00961c79eed83c79eac4a4790c87ae78684b4e781bbe887761408c770394487656ba3b75ae762f75a338447433b9e774202eff73fcdb2e73f2d57473effae773d65445712eded371246430709007b36f7703606e9f6f316def1a866ddf391b6dd143dd6d7021b16d58edfc6c9dac1a6c7230226bc50eb06ba28d86
  | 8, 4 => 0xba193071b917cd8fb8a6039ab7f3667ab74b13ccb6e81122b54ee1f2b3a73663b36f1e86b3491b5db3294770b2eae545b270e6dfb1e4d48fb1b9b89cb1835a13afb0dd90aba938e9aba72f48ab8d39dcaa913bfaaa8f5ebaa9fe99aea9167427a7451c10a7325707a6cad64ca69ea38aa676e48fa6132c8fa53e5d47a45d8df3a2dc573ea2bcd0bba2856c09a22ad984a1227608a0580e3aa01ea3699fdffdca9f7083209f586b5d9d74f3089d5b548d9d4e86f59c702a6a9bdba5659b2729919a74c3bf9a1ae87b99563c299953801d98a02c33973ed5bb971b78fa960e6f8095ef1abf93ef512a92251e76916cbbed913ca0a89016997d8ff294fe8fd5b827
  | 8, 5 => 0xd909a4cbd8bf007fd7575791d702bf77d6901927d64c5e49d5e16ecbd54dbb4ed513864bd4f48d21d4e71ac7d4029aa7d382f9b6d303e22ad2e7ae7fd271b2e9d220727dd2093797d1bae1c4d170931fd134612bcfe6e6c3cf7e006acecdbb2dce2f4783cdfdc547cd8669b3cd75390ecca371dacba16045cb0bf4d2caada87dcaa8a944ca247a61c9d64155c93813c2c9317ce4c8ca003fc8056c20c74fc98cc749d4ecc5abd254c57678aac4c3a943c397ce49c37a77fbc29e68eec25b793ec24ca125c24a4dcbc22f99e2c2054b3fc1c7c6d9c0b1d38bc01f313fbf258e37be91cc00be9151c1bceb6dddbca76cc7bc61b383bb314856bad4500eba7e2584
  | 8, 6 => 0xffdd1f43fea82cddfe1aa226fe02d276fd22c8dffbb7c077faea3f8cfab63cc8f8213c27f7cd2e3af7c4f1aef7705476f6e3b16bf65271f2f5d284e5f4a87c20f45aea18f425906ef412b20ef2d80fa1f2301733f16dda4df02010b5f00a7f76ef3c85c6eeddb2bbee5c5056ee43f5cfedc22ff3ed87fde6ed235708ec49cb77ec02065ceb6e52dfe9ece1f0e7b46f4be7ab06f8e7a23e5ee6c9add1e6b6c017e646e807e60659a2e59728e6e548998ee5439b84e4fa4eb6e4ee52bee45009ede3db6be9e2079320dff6d8e6dfdbee33df7e4a35df6f721cdf632782df333469df281c36deea97d0ded08536de2301cddb9cc1d4db8792ffda67937ed92f797b
  | 9, 0 => 0xfbec77adf7e6f7f4f4ea3e47f1b3c92fdec9a6b6d54d50f2d292fa8ecd3d5fe9cbc2a3a1c2f82f95b777c4cfaa83b7faa71f529ca11191f4904481bd8e70a8f47be7163e6aa615615c4f4d0e5c19f3644d8b8bdc3dd5d1c13d421e4436c21e2331caa44b30be63352a92cbe419d9378512859ef0120d0f3e11f2fca40ebf39420c51f0e90a79ceff0542e9eb
  | 10, 0 => 0x63e0daa3
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xff00ff00ff00ff00ff00ff00ff00ff00f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000ffff0000ffffffffffffffff0000000000000000ffffffff00000000ffffffff00000000f000f000f000f000f000f000f000f000ffff0000ffff00000000000000000000eeeeeeeeeecceecc0000000000000000
  | 0, 1 => 0xff00f000ff00f000f000f000f000f000ffffffff00000000f000f00000000000ccccccccccccccccccccccccccccccccaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000ffff0000ffff0000ffff0000ffff111111111133113311111111113311330000000000000000ffffffffffffffffeeeeeeeeeecceecceeeeeeeeeecceecc
  | 0, 2 => 0xff00ff00ff000000ff00ff00ff000000ff00f000ff000000f000f00000000000ffffffff000000000000000000000000eecceeeeeecceeeeeecceeeeeecceeee00000000ffffffff00000000ffffffffffffccccccccccccffffccccccccccccf0f0f0f000000000f0f0f0f000000000ffffffffffff00000000000000000000
  | 0, 3 => 0xf000f000ff00ff00f000f000ff00ff00ff00ff0000ff00ffff00ff0000ff00ffffffffffffff0000ffffffff00000000ffffccccccccccccccccccccccccccccffffffff00000000ffff000000000000ffff0000ffff0000ffff000000000000ff00ff00ff00ff00ff00ff0000000000ffff000000000000ffff000000000000
  | 0, 4 => 0xfffff0f0ffff0000f0f0f0f000000000ffff0000ffff00000000ffff0000ffff0fff0fff00ff00ff0fff0fff00ff00fff000f000fffffffff000f000ffffffff00000000ff00ff0000000000ff00ff00ff00f000ff00f000ff00f000ff00f000ffff0000ffff0000f0f00000f0f00000fffffffffffffffff000f000f000f000
  | 0, 5 => 0xf0f0f0f0f0f0f0f0f0f0f0f0000000000000ffff0000ffffffffffffffffffffffffffff00000000ff00ff0000000000ff00ff00ff00ff00000000000000000000000000ffffffffffffffff00000000ffffffffffffffffffff0000ffff0000ffffeeeeeeeeeeee0000000000000000aaaaaaaaaa00aa00aaaaaaaaaa00aa00
  | 0, 6 => 0xff00ff0000000000ff00ff0000000000ffffffffff00ff00000000000000000000ff0fff00ff0fff0fff0fff0fff0ffff0f0f0f0f0f00000f0f0f0f0f0f000000000ffffffff00000000ffffffff0000ffffffff00000000f0f0f0f000000000ff00ff00ff000000ff00ff0000000000aaaaaaaaaaaaaaaa0000000000000000
  | 0, 7 => 0xffff00000000ffffffff00000000fffffffff0f000000000f0f0f0f000000000ff000000ff000000ff000000ff000000fffff000fffff000f000f000f000f000ccccccccccccccccffffffffffffffffeeeeeeeeeeeeeeee0000000000000000f0f0f0f0f0f00000f0f0f0f000000000aa00aaaaaa00aaaaaa00aaaaaa00aaaa
  | 0, 8 => 0xfffff0f0fffff0f00000000000000000ffffaaaaaaaaaaaaffffaaaaaaaaaaaa00000000fffffffffffffffffffffffffa00fa00fa00fa00fa00fa00fa00fa00ffffffffff00ff00ffffffffff00ff0055555555555555555555555555555555ff000000ff0000000000000000000000ffffcccccccccccc0000000000000000
  | 0, 9 => 0xff0000ffff0000ffff0000ffff0000fff000f000ff00f000f000f000ff00f000ffffffff0000000000000000fffffffff000f000ff00ff00f000f000f000f000ffffffffffff0000ffffffffffff0000ffff0000ffff0000ff000000ff00000000ff00ff00ff00ff00ff00ff00ff00ffff00ff00ff00ff0000ff00ff00ff00ff
  | 0, 10 => 0xf0f0f0f0fffffffff0f0f0f0fffffffffffff0f0f0f0f0f0f0f0f0f0f0f0f0f00f000f000f000f000f000f000f000f000000ffff0000ffff0000000000000000ff00ff00ff00ff00f000f000f000f000ffff0000ffff0000ffff5555ffff5555ffffffffffffffffffffffff000000000000ffff0000ffffffff0000ffff0000
  | 0, 11 => 0xaaaaaaaaaaaa0000aaaaaaaaaaaa0000aaaaaaaaaaaaaaaaa0a0a0a0a0a0a0a0ccccccccccccccccffffffffccccccccffff0000ffff0000ffffffffffffffffaaaaaaaaaaaaaaaaaaaa0000aaaa0000ffffffffffffffffff00ff00ff00ff000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f000000000000ffffffffffffffffffff
  | 0, 12 => 0xf0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0ffffffffffffffff000000000000fffff0fff0fff0fff0fff0fff0fff0fff0ffaaaaaaaaaaaaaaaafffffffffffffffff0f0f000f0f0f000f0f0f000f0f0f00000ff000000ff000000ff000000ff0000ccccccccccccccccccccccccfffffffff0f0f000f0f0f000f000f000f000f000
  | 0, 13 => 0xf0f0f0f0f0f0f0f0f0f0f0f00000000f0f0f0f0f0f0f0f0f000f000f000f000ffff0000ffff0000aaaa0000aaaa000000000000ffffffff0000000000000000fffff0f0fffff0f0f0f0f0f0f0f0f0f0ffffffff00000000ffffffffffffffffffff0000ffff0000ffffffffffff0000ffffffffff00ff00ffffffff00000000
  | 0, 14 => 0xffffffff00000000ffffff0000000000fffffffffffff0f00000000000000000ffff0000ffff000000000000ffff0000ffffffffffffffffffff000000000000aaaaaaaaaaaaaaaaaa00aa00aa00aa00ff00ff0fff00ff0fff00ff0fff00ff0f0f0f0f0f000000000f0f0f0f00000000ffffeeeeeeeeeeeeffffeeeeeeeeeeee
  | 0, 15 => 0xff0fff0fff00ff00ff0fff0fff00ff00ffff0000ffff0000fff00000fff00000ffffffffffffffffff000000ff000000ffff0000ffff0000ff00000000000000fffffffffffffffff0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaffffffffaaaaaaaaffffaaaaaaaaaaaa0000000000000000ff00ffffff00ffffff00ffffff00ffff
  | 1, 0 => 0x555555555500550055555555550055000000000000ff00ff0000000000ff00ffaaffaaaaaaffaaaaaaffaaaaaaffaaaaccccccccccccccccffffccccffffcccc000000000000000000ff00ff00ff00ff00000f0f00000f0f0f0f0f0f0f0f0f0ff0fff0fff0fff0fff0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff00ff00
  | 1, 1 => 0xff00ff00ff00ffffff00ff00ff00ffff0f0f0f0f0f0f00000f0f0f0f0f0f0000ffffff00ffffff00ffffff00ffffff0000ff00f000ff00f000ff00f000ff00f0ccccccccccccccccccccffffccccffffaaaaaaaaaaaaaaaa0000aaaa0000aaaa55555555555555555500550055005500aaaaaaaaaaaaaaaaaaaaaaaa00000000
  | 1, 2 => 0xffff0000ffff0000ffff0000f0f00000ffffffff0000ffffffffffff0000ffff0000ffff000000000000ffff00000000fff0f0f0fff0f0f0f0f0f0f0f0f0f0f0ffff0000ffff0000ffff0000aaaa0000ffff0000ffffffffffff0000ffffffff00000000ffff000000000000ffff0000aaaaaaaaaaaaaaaaaaffaaffaaffaaff
  | 1, 3 => 0xaaaaaaaaaaaaaaaaffffaaaaffffaaaaff00ff00aa00aa00ff00ff00aa00aa00ffffff00ff00ff00ffffff00ff00ff000000ffff0000ffff0000aaaa0000aaaaf0f0f0f000000000f000f00000000000ff00ff00ff00ff00ffffffffffffffff55555555555555550000000000000000ffffeeeeccccccccffffeeeecccccccc
  | 1, 4 => 0xeeeeeeeeeeeeeeeefffffffffffffffff0f0f0f0f000f000f0f0f0f0f000f000f000f000f0f0f0f0f000f000f0f0f0f0ffff0000ffff0000ffffff00ffffff00ffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaffffffff00000000aaaaaaaa00000000ffffaaaaffffaaaaffffaaaaffffaaaaffff0000aaaa0000ffff0000aaaa0000
  | 1, 5 => 0xf0f0f000f0f0f000f0f0f000f0f0f000f0f0f0f0f0f0f0f0f000f000f000f000000ffff0000ffff0000ff000000ff00aaaaaaaaaaaaaaaaaaaaffffaaaaffff000000000000000000000000ffffffffffff0000ffff0000ffff0000ff000000ccccccccccccccccccffccffccffccff0000ff000000ff000000ff000000ff00
  | 1, 6 => 0xffffffffffffffffff00ff0000000000f0f0f0f0f0fff0fff0f0f0f0f0fff0ff000033333333333300003333333333330000ffff0000ffff5555ffff5555ffff55555555555500005555555555550000f0f0f0f0fffffffff0f0f0f0f0f0f0f0f0fff0ff00000000f0fff0ff00000000ffffaaaaaaaaaaaaffff000000000000
  | 1, 7 => 0xf0f0f0fff0f0f0fff0f0f0fff0f0f0ff00000000ffffffff0f0f0f0fffffffffffffffffffffaaaa0000000000000000ff00ff00ff55ff55ff00ff00ff55ff55f0fff0f0f0fff0f0f0fff0f0f0fff0f00000000000000000ffff0000ffff0000fffff0f0fffff0f0fffff0f0fffff0f0f0fff0fff0f0f0f0f0fff0fff0f0f0f0
  | 1, 8 => 0xf0f0f0f0f000f000f0f0f0f0f000f00f0f0f0f0fffff0f0f0f0f0f0fffff0f000ff00ff00aa00aa00ff00ff00aa00aaffffff00ff00ff00ff00ff00ff00ff00ffff0000ffff0000ffff0f0fffff0f0fffff0000ffff0000ffff00ffffff00fff0a0f0a0f0a0f0a0f0a0f0a0f0a0f0a0f0f0f0f0f0f0f0f0f0fff0fff0fff0ff
  | 1, 9 => 0xfffffffff0f0f0f0000000000000000000000000ffffffff00000000ff00ff000000ffff0000ffff0000ffffffffffff0000f0f00000f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0fffff0f0f0f0f0f0ffffffff0000ffff0000ffff0000ffffffff0000000000000000ffffffff00000000ffff0000ffff0000ffaa0000ffaa0000
  | 1, 10 => 0xffff0000ffff0000f0f00000f0f0ffffffffffff0000ffff0000ffff0000f0f0f0f0fff0fff0f0f0f0f0fff0fff0ffffff00ffffff00ff00ff00ff00ff000f0f0f0f0a0a0a0a0f0f0f0f0a0a0a0affffffffffffffff00000000ffffffffffffffff00000000fffff0f00000000000000000ffffffff00000000f0f0f0f0
  | 1, 11 => 0xff00ff00ff00ff00ffffffff00000000ffffffff00ff00ffcccccccccccccccccfcfcfcfcfcfcfcfaaaaaaaaaaaaaaaaffaaffaaffaaffaaccccccccccccccccdddddddddddddddd55555555555555555050505050505050ccccccccccccccccffccffccffccffcc000000ff000000ff000000ff000000ff
  | 1, 12 => 0xffffffff00000000fff0fff000000000aaaaaaaaaaaaffffaaaaaaaaaaaaffff00005555555555550000555555555555ffffffffaaaaaaaaffffffffaaaaaaaaffffaaaa00000000ffffaaaa00000000ff00ff00ff00ff00ff00ff00ffffffffffffffff00000000fafafafa00000000ffffffff00000000ffaaffaa00000000
  | 1, 13 => 0xffffffffffffff000000000000000000ccccccccccccffffccccccccccccffffffffffff00000000ffffffff0f0f0f0ff0f0f0f0f0f0f0f0f0f0f0f0ffffffffff00ff00ff00ff00ff0fff0fff0fff0f55555555555555555555555500000000ffff0000000000000000000000000000ffffffffff000000ffffffffff000000
  | 1, 14 => 0xffff0000ffff00ffffff00fffffffffffafafffffafaf0f0f0f0f0f0f0f0aaaaaaaaaaaaaaaaaaaaaaaafffffffff0f0f0f000000000f0f0f0f0f0f0f0f000ff00ff00ff000000ff00ff00ff0000ffffffffaaaaaaaa0000000000000000aaaaaaaaaaaa00000000000000000000f000f0f0f000f0f0f000f0f0f000f0f0
  | 1, 15 => 0xffff0000ffff0000ffff0000000000ff00ff00ff00ff00ff00ff000000000000ffffffffffff0000ffffffffffff0000ffff0000ffff0f0fffff0f0fffff00000000000000000000ffff0000ffffaaaaaaaaaaaaaaaaafafafafafafafafffff0000ff000000ffff0000ff00000000ff00ff00ff00ff0000000000000000
  | 2, 0 => 0xff00ff00ffffffffff00ff00ffffffff00000000ffffffff00ff00ffffffffff0000000000000000ffffffffffff0000fafafafafafafafafafafafafafafafaf0f0f0f0f5f5f5f5f0f0f0f0f5f5f5f5aaaaaaaaaaaaaaaa00000000aaaaaaaaaaaaaaaaaaaa0000aaaaaaaa00000000ffff0000ffff0000fafa0000fafa0000
  | 2, 1 => 0xaaaaffffaaaaffffaaaaffffaaaaffff00ff00ff00ff00ff00f000f000f000f0ffffffffffffffff0000ffff0000fffff000f000f000f000f0f0f0f0f0f0f0f0000000000000ffff000000000000ffff55555555555555555555000055550000f0f0f0f00000f0f0f0f0f0f00000f0f0aaaaaaaaaaffaaffaaaaaaaaaaffaaff
  | 2, 2 => 0xaaaaaaaaffffffffaaaaaaaafffffffff0f0fffff0f0fffff0f0fffff0f0ffff00000000555555550000000055555555ffffffffffffffffaaaaaaaaaaaaaaaa000000000f0f0f0f000000000f0f0f0f0000000000000000555555555555555500ff00ff0000000000ff00ff00000000ffaaffaaffaaffaaffaaffaaffaaffaa
  | 2, 3 => 0xfffffffffff0fff0fffffffffff0fff0ffffff00ffff0000ffffff00ffff000000000f0f00000f0f00000f0f00000f0f00000000000000000f0f0f0f0f0f0f0ffffffffff0f0f0f0fffffffff0f0f0f0ffffffaaffffffaaffffffaaffffffaaffffffffffffffffffffaaaaffffaaaaf0f0f0f0f0f0f0f0ffffffffffffffff
  | 2, 4 => 0xffffff00ffffff000000000000000000ffffffffffffffffffaaffaaffaaffaaffffffffffffaaaaffffffffffffaaaafffffffffffffffffffffffff0f0f0f0ffffffffffffffffffffffffff00ff00fffffffffffffffffafafafafafafafafffffffff0f0f0f0f0f0f0f0f0f0f0f0ffffaaaaffffaaaa0000000000000000
  | 2, 5 => 0xffffff00ffffff00ffff0000ffff000000005555000055550000555500005555fffff0f000000000fffff0f000000000fffffafafffffafafffffafafffffafaffffffffffffffffffffffffaaaaaaaafff0fff0fff0fff0fff0fff0fff0fff0ffffffffffaaffaaffffffffffaaffaafffffffffafafafafffffffffafafafa
  | 2, 6 => 0xffffffffaaaaaaaaaaaaaaaaaaaaaaaafffffffffffffffffff0fff0fff0fff0ffffff0000000000ffffff0000000000ffffffffffffffffffffffffffff0000fffffffffffffffffffff0f0fffff0f0fffffff0fffffff0fffffff0fffffff0ffffffffffffff00ffffffffffffff00ffffaaaaffffaaaaaaaaaaaaaaaaaaaa
  | 2, 7 => 0xffffffffffffffffffffff00ffffff00fffffffffffff0f0fffffffffffff0f0fffff0f0f0f0f0f0fffff0f0f0f0f0f0ffff0000f0f00000ffff0000f0f00000
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x180802004
  | 5, 0, 0 => 0x581a0c0a805406020a02c08a0501020260450901c220c08283c1c0d06005406020402c08a03010200801501814040a022824060501021406070300400a030280808005
  | 6, 0, 0 => 0xc0e06068304cc000283418250981180005120341823023000062210834180460007424070303008c00018801e0d0600580009018143e0d0630003e0d0604c080160000c24070303020c00028780c0d060118001d03818380c023000060703050160460006c0e110683002c000d0640c0d06055800180b8181a0c0830000a070302026046
  | 6, 0, 1 => 0xb8060f0683008c000183c1a0c0a80580007088342a011830000e2f068302a016000b80e11068302ac00168181a0c008b1800030f834180400b0005605038181a0c60000c540f0683002c00018480a07030a580018038441a0c0830001203028081a2860002406050783418c00078341813020058001f0683016130230000e27068302a016
  | 6, 0, 2 => 0xc7a3c0683008c000287c1a13020c18003b018140e061d30000e39068302a0160000c040d1c02c08c001b8181a0c1b00580003068306a0400b0000602068a008016000600e340683020c000183c1a0c02005800030f834180b0230000e060683066046000640c0d0605402c000183c1a04008c180005110c81a0c0230006206068302a016
  | 6, 0, 3 => 0xc1e0d2101002c002281c220d0600580005220c81a0c0230008603028081004600014040d1404c08c000283c1a0c098118000708834841500b0000a0713834181560000c780d0601082c000480c0a0703021800030281c0c401830000a1f0683026046000fc0e060683008c00018081a28058118000307834180b0230000e3e068302a016
  | 6, 0, 4 => 0x140e06068309ac000480c1e0d0600580000018140408022800062107834180460000c040d060d802c03038f01a0c0a805c00050f83484130230000607030200801600014980d0604c08c00258480e11060118002d250181a0c163000220d061242a0160000c0a060683090c000281c640d0611d800032301c0c0d08300006160683008016
  | 6, 0, 5 => 0xd01c220d06055800090287c1a0c09b0000650038181a0c6000680e2f068302ac000193c0c0d060118000527034181302300006070302016046
  | 7, 0, 0 => 0x10c06050381810047000140e5706830260470000c0e4a06830b2047001600605038181a0c7000140e06068a0260470001c0c0d2104c0801700014ae1f06830260470000c0e5606830080170002406050383418557000240a07030c81a0c70000c0e0606810605470000c0e060683016107000140c5306830260470000ca4070303418047001440a0701034181570014434070303418157
  | 7, 0, 1 => 0xc0a0703184180470000c0e6006830080170012c300703034be047000140e060697c260470000c0e0610834bc04700174060503818180470000c2e0606830160470000c540701034180170017006070103418047000ec12030281c185970001c040d0602c260470000c540703034b6017000240605038441a3070000c240503818083070000cb40606830162c7000240605038bc1a0c7
  | 7, 0, 2 => 0x24d203038181a0c7001a0060501034180470000c0e6706830160470000c0a0703034186670000c0e650683008017001440a071783418157000ecc809018140e0670000c0e270683008017000ec120303818180b70002406460281c0c0d70002406050398c1a0c70000c1a0c2c9241604700024060706830b20170000c0a0206830c40470001c220d0604c080170000c0e060683008547
  | 7, 0, 3 => 0xc0e0d061c408017000140e0d21164260470000ce0120281c0c0470000c0a0706830de0470000c0e6e06830160470000c0e1106830da0470000c0c0f0683008017000140e1106830086c70017012070303418137000140e1f06830260470002406050c8181a0c7001901203038181a017000140e6b0683026047001440a070303484157001a81205038441a0c7001900605038181a047
  | 7, 0, 4 => 0xc540703034840170000c0e6b069080801700114a205038181a0c7000181a0c2484c0801700170060703034840470001c0c0d2102c26047000b8060701034180470000c0a070303418767001440a0708834181570000c0e02068302a0170000c0e0606830ea04700024060503034923070010c060501034840470000ce80703034180170000c0e06069cc080170000c0a720303418047
  | 7, 0, 5 => 0xc0a443d83418047001e80605038181a04700024060706830b20b70010c6e0606830080170000c0a0703034087970000c540708834180170017006070883418047000ec060503808180470001c220d0602c260470012c30070303418107000140e0606830261070002406051e8081a0c70000c0a780103418047001dc0a0703034180470000c0e020681002307001440a190303418157
  | 7, 0, 6 => 0x1c0c2106830260470001c940606830260470000c0a7f06830e20470000cfc070303418047001901203038181a0b70000c0e7d0303418017001440a0606830921570012c300703034083070012c30170303418047000142e06068302604700014b40606830262c70000c0e6506830160470000c0e7c03034180470000c0c0d061b4920470000c0e060696c080170019012030281c1a597
  | 7, 0, 7 => 0xc0c212983418047000140c1f06830260470000c0e0d06208080170000c0a0703034be1070000c0e06069cc16047000ec120503818181370001c220d060102a0170001436070883418047000b8060703034840470000c0e0d061c4160470000c0a073d83418477000141a0c2c924260470000c0a8106830920470000c0e06069082a0170000c0a8001034180470000c0e06068306c017
  | 7, 0, 8 => 0xc0e020682c08307000140e6e06830260470000c0e0d06154080170000c0a07030350a047000b8060708834180470000c540606830920170000cd60d06124080170017006060683092047000181a0c2482c260470001c0c3206830080170000c0a072b83408307000240e0606830260170000c0e11068302a0170002406840281c0c0c70000c0a0606831062c7000140e670683026047
  | 7, 0, 9 => 0xc0e060682d140470000c0a570f83418047000240605038d01a0c700014b42d03034182c70000c0e1106810023070000c340706830b20470000c0a0703035120470000c0e2f0683008017000240605038181a8870000c0a07030350e04700024060532834184970000c0e0206830085470011406070303418017000240605038081a427000ec060503818840470000c0a02068310c047
  | 7, 0, 10 => 0xc62060683008017001900605038081a0470000c0a07068311c047002347a0606830260470000c8c0703034080170000c0e6306830080170000c0a0606831180470001c5a4a030341804700024060703034186d70000c0e060696c16047000ec060503844180470000c0a070322c180470000c240503808180470000c0a072b83418047000140e2d03034083070010c6e060683016047
  | 7, 0, 11 => 0x140e5706908260470001c220d0602c08157000b8060606830920470000c320606830080170000c0a070303520047000240a0706830b21370000c0c0d061242a0170000c0e6b10834180470000c0a071e03418047000140e2d0303418047001701203038181a30700024060501034182c70000c0a0735834083070000c0a8f0303418047001440a070303510157000240605110181a0c7
  | 7, 0, 12 => 0x1901205038181a13700024060735834180170001c0c3206830160470000c0e060690808547001701203038181a0c70000c0e9406830080170000d26070303418047000240e0606830161370000c0c0d24810023070000c0a073583418047000140e650683026047000140e0619034bc047000140e2d37034180470012c06120381818047002480e060683122047000248603028081a0c7
  | 7, 0, 13 => 0xc0e1106830085470000d2e070303418047000140e11068302a0170000c8c0503834b2047000240605038441a4270000c240503818840470000c0e110682c08307000140e06069cc260470000c0a0703034203070000c0a1703034181070000c0e2f0683016047000140e0d061c4260470002406050103418497000ec060503030920470000c0e0d0615416047002580e06068312a047
  | 7, 0, 14 => 0x140e2d4d834180470000c0e4a0303408307001900605038441a0470000c0a1f0683026047002681203028081a0c7000740a0703034181570000cb44a03034182c70000c0a0703034181070000c24050384418047000140e020684c083070000c8c0703034160470000c0e6306830160470000c0a0701034089970000c24460281c0c0470000d300503818180470000c7a020683008017
  | 7, 0, 15 => 0x12c30070103418047000680e06068302604700014ae0d0612426047000140e060696c26047000140e1106831440470000c320606830160470000d42a0038181a047000b81203038181a0c7000ec12030281c0c30700024069f0281c0c0d70002406054f0181a0c70000c0a0f06830080170000d3a0501034180470000c0e0606831380470000c0e0610834083070000c0e390683008017
  | 7, 1, 0 => 0xcca0d061240801700024060508834184970000c240503030920470000c0e020690808017000140ea506830260470000c0e4a37034180470000c0a6b07834180470002406a4038181a0c70000c0e3e06830080170000c0c0d06124085470000c0e4a03034180470002406050303484497000140e2d03034e60470000c0c0d2482c0830700024060703034023070000c0e0606a8c08017
  | 7, 1, 1 => 0xc0a070883408997000140e2f06830260470000c0a07032a418047000000e11068302a0160000cf00606831500470029c76030281c0c047000140e0d061542604700024060503a981a0c700014040d0604c460470000c040d06010024170000c0e34068300801700190060503034920470000c7a02068301604700024060703034180170000c0a0703030084070000c0e0606a2008017
  | 7, 1, 2 => 0x240a072b834181370000c0a07068315e0470000c0a07068315c0470000c0e06068315a0470000c040d06010022c70000c0a070303558047001440e06068302a0170012c3007030348404700024060503834b23070000c0a072b034180470000c44060683008017000140e060683156157000140e2d0103418047000140e110684c08307000140c3229834180470000d54070303418047
  | 7, 1, 3 => 0x60f06830080160000c0a07030356604700024060703034185470012c3007088341804700024060703034163070010c06020683008017000140eb2068302604700024ba030281c0c0c7001701203038081a0c700170760303818180470000c0a0758834180470012c8c18038181a047001180a070303426047000140e6306830260470000c0ab0038181a0470001c1a0c2c84c08017
  | 7, 1, 4 => 0xc0a0606924089970000c0e0606a20160470000c0e0d061b4b20470000cca0d06124160470000c0e4a03034e60470000c040d06124080170000c0e0206908160470002406120281c0c0c70000c0a075b03418047000240605038181a5e70000c0a07030316a0470000c0a07138341804700014320606830260470000c0e0606831680470000c0a072b834840470000c0a07069c408307
  | 7, 1, 5 => 0x147a0206830260470000c0a075d83418047000240605220181a0c70000c440606830160470017006ba038181a0c70000c340703034181570000c0a070103418107000140e2d0303484047001440a0706830b21570000d720529834180470000c0e3406830160470000c0a075c03418047000140eb703034181570019012030281c0c0d7000140c0d2484c083070000c0e110690808017
  | 7, 1, 6 => 0x170060706830b20470000c0a075f834180470001c1a0c2c82c260470000d3c0606830080170000c0a0606a14920470000c340703034083070000c36070303418017000140e06068317c047001701203038181a4270000c0a070303418bd7000140e2d08834180470000c0abc03034180470000c040d0602c082c70000c0a0735834840470012c30060683092047001440e060683016157
  | 7, 1, 7 => 0xc0a07068318e0470000c0c0d2112408017000140ec60683026047001701203038441a0c7000ec12030281c040c70000c0a06068318a0470000c0e060e030080170000d88060683008017000145a0606830082c70010c060206830160470000d860703034180470000c0e4a01034180470000d8407030341804700024060503b041a0c70000c0a0760034180470000c540706830b2017
  | 7, 1, 8 => 0xc0a0765834180470000d940703034180470000c0a0703034841070000d92070303418017000240605038181a9970000c040d06124160470002406070103418017000ec06070303008017000000a1f068302604600170c803038181a0470000c34070303418047000140e11068102a30700024f4030281c0c0d70000c0a5706830920470000d90070303418047000140e2f0683008157
  | 7, 1, 9 => 0x14ca0d0612426047000140e020690826047000b8060706830b20470000c0a0708834181070000c0e0d061642a0170000c0ea606830080170000c0a07068310404700170060703034180170001c0c321083418047000145a0606830920470000c0e06068319a047000b8060766034180470000c220d0612408017000140e0619034083070000c0e110690816047000240a070303426307
  | 7, 1, 10 => 0xc0ecc06830080170002406050314c1a0c7000ec12030281c0c4270000c0e06068319e0170000d3c0606830160470012c30071a03418047000140e06068319c0470000c0e0d2c81002307000140e34068302604700170120303034184970000c0e0610834840470000c0e4a03034840470000c0a6b06830920470001432060683008157000249618038181a0c7000140e0606a2026047
  | 7, 1, 11 => 0xec12030281c220c70000c0a0706831a60470002406050395c1a0c700014040d0604c082c7000240605038181a2870001c0c0d06348260170000c0c0d211241604700024060703034840170001444060683026047003440a0703034180470000c0e4a0883418047000ec060503830b20470000d42054f0181a0470001c0c0d061b426047000140e0606831a00470001cae0d0604c08017
  | 7, 1, 12 => 0x24060708834180170000c240703030080170010c0a0206830260470000d720710834180470000c0a0606830921070000c0e0606978080170019012030281c040d7000ecc8030281c0c047000240605038181a5f70000c0a0759034180470000dac07030341801700024060701034180b7000ec06070303016047000140ed506830260470000c8c05038181a0470000da83d0303418047
  | 7, 1, 13 => 0xc0a0703035b404700014040d06124260470000c0ea606830160470002406056c81c0c0c70000c7a0606831b0047000140e0606831a46c7000a80e0606830260170000c0e0606831ae0470001cd60d0604c08017001700e0606830260470019006070303408017000240a07168181a0c7000146e060683008367001a80a070883418047001a4060703034180470000c220d0612416047
  | 7, 1, 14 => 0xb8060703034185470000c0ec106830080170000c0a0703374180470002406056e01c0c0d70001cae0d0602c26047000ec120302818184970000c0e0d061640854700024060503834845970000c0e0d2c82c083070000c0c2106830920470000c880606830080170000c0a070336c180470000c940606830920470010c06050103450047000140e110690826047000240605039ac1a0c7
  | 7, 1, 15 => 0x24060708834180b70000c240703030160470000da80606830084170000c0e060697816047000b80e060683026047000153c0606830260470000c0a0706908e204700190060503834b20470001c0c0d0604c2a0170026806056f8181a0c70000c3407010341804700024060606830920170000c240503830b204700024060703034840b7003780a070303418047000140e240683026047
  | 7, 2, 0 => 0xec0a0703030260470000c0a0703035ca04700391c605038181a0470000c0e0606830025470000c540735834180170000006050f83418046000140c0d211242604700190060703034160470001c0c0d09810023070000c0ae203034180470000c0a071a034181070000c0e0606810029970019012030281c220d7000140ee1030341804700015c00703034180470000c0a076303418047
  | 7, 2, 1 => 0x1c6e06068302a0170000c340717834180470000c88060683016047000240607030841a0c70000d08050381818047000240607250181a0c700014220d06124260470000c0a071f03418047000740e060683008e970000c0ab10683092047003a00605010341804700015ce0703034180470002406050b8181a0c70000c0a0703035cc0470000c0a070303546047000240a070103418137
  | 7, 2, 2 => 0xc0a070696408997001901203028181a4970000c8c05038081a047003b40a07030341804700024060606830920b7001440a07030342a3070000cf00206830160470000c0a0776034180470000c0c5306830080170000c0ec106830160470002406050399c1a0c70000c0aeb03034180470000c0a0703035d4047000140ea606830260470000c3407030348404700024060506830b2497
  | 7, 2, 3 => 0xc0a070303418ef70010c06050103408307000b8062a038181a0c7000b806073583418047000140e1106908081570029c7609018140e0670000c0a0d061c4920470000c0e6b068302a0170000c0a07033b8180470000c0e5706830080170000c0e06068a0080170000c34070883418047000140e0d2c84c083070000c0ab80683092047000240605039b81a0c70000c30070303418107
  | 7, 2, 4 => 0x1c0c0d0604c085470000c0e0606831e40170000c0abb06830920470000c540703034023070000c0e6b0681002307000140e0619034840470000c0a070303420f170017006070303408307000240a0703034841370001c0c0d0584c083070012dc60703034180470000c0e060682c089970000c0e0606831a40170000c341903034180470000c0e060697c080170000c0ef00683016047
  | 7, 2, 5 => 0x240a0708834181370000006050783418046000480a0703030260470000c0e06068e0160470017076090181c0c0c7000140e060697826047001140a07088341804700015003703034180470000c0a0606831e60470012c0646038181a0470000c0e3c068300801700024068d1e8181a0c70001c5a0606830080170000d420703034181070012c300706830b20470000c0a074083418047
  | 7, 2, 6 => 0xc0a020683008f870000c0c530683016047000b8060703034181570000c0e0606831ee047000240605039941a0c70000c340606830920470000c0e0d2116408017001900a0703034260470000c0a077b034180470000c0a223d834180470007430070303418047001700607030341804700000060501034500460000c0a0703035ea04700024060503bd01a0c70012c24180381818047
  | 7, 2, 7 => 0x240605038181a7370000c8c05038441a0470000c0e570683016047000b80607030340830700024060503834187170000c0e06068a01604700014880606830260470000c0e0606854023070012c0e0606831fa0470001c0c0d0604cea0470000c0e0606831f80470000c0e0606831f60170000c0a0703035f4047000146e06068310c0470000c0af90103418047002e40a071903418047
  | 7, 2, 8 => 0xd3e05038181a047000140e060684e04047000140c320683092047000740e06068302a017000240a06068309213700268060501034180470000c0e0606830200170000c0e0606c04080170000c0f0003034180470000c0e060697c16047000140ec106830260470000c0e0606831fe0470000c0a0712034180470000c0a0606831fc047000140e2d06830b204700014220d0612408157
  | 7, 2, 9 => 0x140e060684c08997000140e06068320c0470002486051b8181a0c70000c2e060683008017004140605038181a0c70001c040d0604c08017000140f0419034180470000cb40606830022c70000c0a0703070180470000c0a0781834180470000c0ac403034180470017012030383418597000b8060703034180470001c5a060683016047000240605038081a307000ec06050381808307
  | 7, 2, 10 => 0xc0e6706830080170000c0a0206830083670000c0e0f06830080170000c0f0906830160470000c0a070303610047000ec120303818180170000cd60f06830080170000c8c050303492047000160e06068304604700170c8090181c0c0d70000c1a0c2c924080170000c0e0d211641604700024061a038181a0c70000c34070303510047000240605038181a5b70000c0e6b0683016047
  | 7, 2, 11 => 0xc0e6e0683008017000240a070883418157000140e570684c083070000c0a06068321c0470000c0e06068321a54700024060503c301a0c70000c0a0706830b21070000c0e0206830da047001a99205038181a0c7000600e060683216047018140e02068302a0180000c0a070303614047
  | 8, 0, 0 => 0x18140e020683008018018140e060683222048018140e2d0303418048000140e570683026047018140e7b030340830801814300708834180480000c0a070696408307019180a18038181a048218140e060683026048018140e060683008f28018a80a07030340830801c400e0606830080180181c0c0d8783016048018140e0606831a40482580d420703034180480181430070303484048
  | 8, 0, 1 => 0x1814b4070303484048018140e06068102a308018140e0606831f6048000240605038441a0c70000c2405038181804701a840a0708834180482180c0a0703034500482e024060703034180480000c0e0606830085470181c0c0d0602d2a048720140e0606830260480181e08060683016048000240605038181a4270000c0e060682c083070281c0c0d06124260480181cf6061083418048
  | 8, 0, 2 => 0xc0a4403034180470181e2c060683016048018140e06068322a048018140e06068321a04801c400e06068301604801814b4070883418048018140e0606830081080181430060683092048018140e1106c5018048018140e0606832260482580c0e060683008018049440605038181a0c82581430070303418048018140e0606832240482880c0a070303510048001900605038181a047
  | 8, 0, 3 => 0x18140c0d8a030920480480d9205038181a0c82580c0a0706830b20481d8240605038181804801a340a070303408308018140e020683026048018140e1106830080187400c0a0703034180488c00c0a0703034180480002406050303418497018140e020683016048018140e0606c5c1804801a840a06068309204801814b40606830082c8018140e0606908080185c8140e060683026048
  | 8, 0, 4 => 0x2180c0a0703034083088d80c0a0703034840483500c0a0703034180480480c0a18038181a0c801c680a0703034180482e0240605038181a0c801c640a0703034180480e80c0a0703034180482580c0e060683016048019e00e0606830160480281e08060683026048000140e060684c0830701814b40606830920480480c0e0606830080180000c0a0703034089970000c0e020683008017
  | 8, 0, 5 => 0xc0e0606908080170480c0a0706830b2048018140e110683016048018140e06068323a04802c400e060683026048018140e0606832380480480d4205038181a0c8018140e060690826048018a80a0701034180480000c0a062983418047320240605038181a0c8018a80a0703034b60480480c0aba038181a0c8018140c0d0612408018018140e0606908160480012c30070303418047
  | 8, 0, 6 => 0x18140e0606831560480181c0c0d8a030da0488f80c0a070303418048320240605038181a04801815f20703034180480000c0e1106830080170480c0a5a038181a0c8018140e060683008f880480c0e0606830160487200c0a0733834180480000c0e0206830160470480c0a0703036280c801c780a070303418048018140e1106830260480000c0a072b834180470281c0c0d0604d22048
  | 8, 0, 7 => 0x18a80a0703034840480000c0a073583418047018140e060683216048018140f22030341804801ae40a0703034083080281cf60619034180488d80c0a060683092048018140f210303418048018140e020683008158018140e06068300920801814e80703034180480181c0c0d0601002e982880c0e060683008018000140e2d0303418047018140e061083418048018140e4a0303418048
  | 8, 0, 8 => 0x2880c0a0706830b20482180c0a370303418048018140eb703034180489200c0a0703034180480000c0c0d06124080170000c0e0606908160479180c0a070303418048018a80a070883418048018140e7b0303484048018140c0d06124260480000c0a0706908b2047258140e060683026048001701203038181a0c7018140c0d06124160484d00c0a0703034180480480c0a070303418018
  | 8, 0, 9 => 0xc0a170303418047000140e02068302604704c6c0605038181a0c8018600e0606830080180000c0a5a03034182c72880c0e06068301604801ae40a073d83418048018140e060690808158018140e0606830083682580c0a0703034be048018140e7d03034180480000c0e11068301604701a340a0701034180480000c0a070303418107018140e0606c3c1804801a340a3d0303418048
  | 8, 0, 10 => 0x2180c0a0701034180480480c0a070303418138000ec12030281c0c0c72280c0a0703034180480000c0a0d06164920470000c0e06108341804701815a80703034180489280c0a0703034180480000c0e4a03034180470480c0a0703034180b8018a80a060683092048048140e060683026048018140e110683008158018140e06068312a048018140c0d0612622048019180a070303418048
  | 8, 0, 11 => 0x1814300706830b20481700c0e0606830080180181c0c0d8a030080180181c0c0d0602d5004801b8c0a070303418048018140e0606830c40487200c0a07010341804801a340a070303484048018140f043d83418048018140e0606831b00480281c0c0d0604c086c80000c0c0d0612416047000240607030341801701a840e06068300801801814f6060683092048018140e061903418048
  | 8, 0, 12 => 0x2580c0a1703034180480480c5405038181a0c80181434070303418048018600e0606830160480000d1a3d0303418047018480a1803818180480480c0a071b8181a0c8000140e0606908260473400c0a07030341804801a340a070883418048018140c0d0612408158019680e0606830080182580c0a070303418108018140e06068312204801a340a073183418048018140f160303418048
  | 8, 0, 13 => 0x18140e0d8a030b20482180c0a07088341804801a840e0606830160489480c0a0703034180480000c0a073283418047018140e0606831fa0480480c0a073d8181a0c8288140e0606830260489400c0a070303418048018140e0606830092780002406050383418597018164c07030341804801a840a0706830b20482580c0a070303408308000140e1106830260472180c0a070303484048
  | 8, 0, 14 => 0xc0a070103408307000140c0d0612426047019680e0606830160480480c0a0703034181587200c0a0708834180480181c0c0d8a030160480181cd606068300801802c1c0e0606830260480000c0a0706830e204701a340a06068309204801814b40706830b20480019012030281c0c0d70480c0a071e8181a0c801814f007030341804800024060703034180b70480c0b2a038181a0c8
  | 8, 0, 15 => 0x18140e06068325c0480000c340703034180470181c0c0d0602c0801801cb40a07030341804801815400703034180480010c0a37030341804701ae40a0703034840482180c0a0606830920488c0240605038181a0c88d80c0e06068300801801cb00a0703034180480480c0a076f8181a0c80480c0a0703034083089580c0a070303418048018140e0d06164080180181500070303418048
  | 8, 1, 0 => 0x140e061903418047000240a070303418137018140e0606830086c8288140e060683008158508140e060683026048350240605038181a0c89880c0a0703034180480181c0c0d9803008018000140e1106830081570480d1a05038181a0c8018140c0d0612408f887200c0a06068309204801cbc0a070303418048018140e06068310c0480181c0c0d0604c08018028600e060683026048
  | 8, 1, 1 => 0x1cc80a0703034180482880c0a070303408308018a80e060683008018029680e06068302604801ae40a060683092048018140e0d06164260480490c0605038181a0c88d80c0e0606830160480281c0c0d8a030260480000c0a0708834083072880c0a070303418158018140e0d06164160480181c6e0606830080180181c0c0d0602c085480000c0a0706830aa0470480c0a0703034182c8
  | 8, 1, 2 => 0xc0a060692408307018140e0606831060480281c0c0d0604c080180000c0a1903034180470181c7a060683008018018140e060683008e9801ca80e0606830080184b00c0e0606830160480281cae06068302604804b900605038181a0c80181cf60606830080180480c0a0703034184982580c0a0701034180480181c0c0d0602c260480000c8c05038181a0470000c0e0d0616408017
  | 8, 1, 3 => 0x18140e7b03034bc0482580c0a070303484048018a80e06068301604801ccc0a0703034180480000c0a3d01034180470480d7205038181a0c8018140e0606830da048490140e0606830260480181c6e060683016048029680e2d030341804801a740a070303418048018a80a0706830b2048018160e0703034180480181c0c0d060102a0184d0240605038181a0c80181436070303418048
  | 8, 1, 4 => 0x18140e6b0683008018018140e0d06164081580e80c0e0606830080182e00c0a0703034180480281c0c0d0602c260480181c7a06068301604801ca80e0606830160482580c0a07088341804801ae40a2203034180488d8140e0606830260480181cf606068301604801b240a070303418048018140c0d06124c404801814300703034083080480c0a0701034180480000c0e0d0616416047
  | 8, 1, 5 => 0x18166c07030341804801815740703034180480181c0c0d06010022c8018140e060683008cf87200c0a9e03034180480001c0c0d0604c080170181c0c0d0602c0815801cd40a0703034180480181c0c0d06434160480480c0a07820181a0c8000240605038181a3079a00c0a0703034180480281c0c0d0604c460480181c0c0d060100241801a340e060683008018018a80a070303418018
  | 8, 1, 6 => 0x281c6e0606830260482180c0a075303418048018140e06068302a018018167007030341804801b580a070303418048019680e4a03034180482580c0a0606830920482180c0e060683008018018140e5706830260480281c0c0d063482604801814b40703034083080480c0a0703034840480000c0a6506830920470000c0a070103484047018140e0606cdc180483200c0a070303418048
  | 8, 1, 7 => 0x1814b407370341804801a340e060683016048150140e060683026048018140e0606810023080000c0a0206830082c7001440a0703034181577200c0e0606830080180181c0c0d06124080182880c0a0701034180482880c340703034180480000c0a2203034180470480c0b10038181a0c80480c0a07088341804801a340a0706830b20481700c0a0703034180480000c0e0606830da047
  | 8, 1, 8 => 0x480c0a0606830920480000c0a0206830920470181c0c0d0602c082c801814f60629834180480000c540703034180170000c0e6b06830080170281c7a0606830260482180c0a0706830b204800170060703034180470001c0c0d0602c2604702ca80e060683026048018140e0606831440480281cf60606830260480010c06050103418047018140e570303418048000140e0d0616426047
  | 8, 1, 9 => 0x7200c0e0606830160480181c0c0d06124160488d80c0a0703034083082880c0a0703034840482580c0a071a03418048018140e6b030341804801a480a0703034180480281c0c0d0604c081587200c0a0706830b204801ce40a07030341804801ae40e060683008018018140e0606830084780492c0605038181a0c82880c0a0717834180482180c0e0606830160480000c0a070883484047
  | 8, 1, 10 => 0x181e080606830080180000c0e0606810023070281c6e0606830081589d00c0a0703034180482880c0a19030341804801814b40703034e6048018140e060684c08308000b8060703034180470000c0a9e03034180470000c0e06068302a0177200d4205038181a048018140e0606830085482880c0a0708834180480181430070103418048018140e060682c083080281c0c0d8b83026048
  | 8, 1, 11 => 0x1814b40701034180480281c0c0d0604c082c82880c0a060683092048018140e0606cc018048018140e0206c501804801ae40e0606830160484b00c0a0703034180480000c0a1106830920472580c30070303418048000240605038081a0c7000ec06050381818047468140e06068302604801b500e06068300801801a840a07010341804801cec0a0703034180480000c0a060690892047
  | 9, 0, 0 => 0xc0a07030340830701ae40a0703034180487200c0a070303418048018140e0606830920482180c0a070303418048018140e0606830082c8000140e06068302604701a340a070303418048018140e060683008158018140e3d03034180480000c0e0606830160470181654070303418048018140e7b03034180480000c0a0706830b2047018a80a070303418048018140e370303418048
  | 9, 0, 1 => 0x8d80c0a070303418048018140e06068300801801814b4070303418048018140e0606c5018048000240605038181a0c701a840a07030341804801814300703034180480000c0a0606830920472880c0a0703034180480000c0a0708834180470000c0a0703034840470480c0a0703034180480000c0a0701034180472580c0a0703034180480181620070303418048018140f040303418048
  | 9, 0, 2 => 0xc0e060683008017018140e060683026048018140e060683016048
  | 10, 0, 0 => 0xc0a070303418047
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 67
  | 7 => 76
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
  | 0, 0 => 0xf01f801fff003fc003f801ff87878e3e0fe07c001fe003f8fe33c007fff800000fffff00007ffe1ffffffffffff80000000000000ffe0000000003ffffffffe0000000e000fe0000000000000fe03c007fff800000000000000000000000003f7fef00000000000000
  | 0, 1 => 0x1f801fc0000000000001fc07fff00000000000000000000000000000078f3def0f0cf1e378df80000e733679ce666566cd735aaffe0001fffffc00003fffe0007fffffff02004206062040802004000000000000fffffffffffffe0000003f7fef7e7e77efdff7fe
  | 0, 2 => 0xf01f800000003fc003f801ff80000fc0000000000000000000003ff8000000000000000000000000000003f7ffffe7867efdff7fe001fffffffffc000000001ffff8000000f1e7bdfffffe3c6f1bf03c000000000000ff001fc00001ffffffc0000000000000000000
  | 0, 3 => 0x1f801fff000000000001ff87f8003ff0007fffe001fc00003c3ffffff800000fffffffff800000000003c79ef7878678f1bc6fcffe0000000003ffffc00000000000ffff000001ffffe000000003c07e007ffc00ff000fe00000000000000000007ffff800000000
  | 0, 4 => 0xf1fffe00000003fc007f00000000ffff00000000001ffff0003fff81ff8003fffffffffff801e0003fffffffff8000000003ffff001f801fff000000000001ff87800fc00fe0001fe0000000ffc3c007fff80000000ff000007f181ffffffffffff8000000003f80f
  | 0, 5 => 0xf1c7c1fc0f8003fc007f000007ff0000ffffffffffffffffffffff8000000000ff000fe0000001e03f003ffe0000000000000000001ffffffffffffffffffe00007ffffffffffffffffe0000fffc00001ce7effff000000000000000000003366006666566cd7350a
  | 0, 6 => 0xf000000000003fc003f80000007fffc00fff80000000000000003ff81ff80fffffffffffff80fe01e38f8000000007f800fe3f8c0ffffffe00000000003fffffff87ff000000000001fe003f800003c07e00000000ff000fe00000000000e733679c80000000000000
  | 0, 7 => 0x1ffffffffffc00000007878000000000001fe003f800000007e00000000ff00000007fe00003fffff80000000000003f80f0000001e3cf7bfffffffffffff800039cfdfffe000000000000003c71f000000000ff001fc0000000000033679ce600066cd7350a
  | 0, 8 => 0xf1fffffc0f800000000000000000039ccd9e73fffff9b35cd6a8007ffffffffffffffffffffffe0038003fe6006600066003fd0fffff801fff003fffffffffff87ffffc6332618c6666a64ca32954007e00000000000000000000000000003c79ef00000000000000
  | 0, 9 => 0xfff800000ffffc00007ffff80000fc00fe0000000000000ffc3fff80000000000000000007fffe003f003ffe000000000003f80fffffffe000003ffffffffffff8000ffff000001fe0000000ffc003f81ff8003ff00fff01ff801e1e03f003ffe00007ff80ffc00f0
  | 0, 10 => 0xf1fffffffffc03fc007f1ffff878e3e0fe07c001fe003f8fe33fc00e0000fc00ff000fe0000e01ffc0003fffff80000000000000f01f801fff000000000001fc07800ffff000001ffffe64cafffd7fffffffffffffffffffff80001ffc0003ffffffffff80003fff0
  | 0, 11 => 0x7380000033332b366b9ad0000039ccd9e72019800330cc22800000078f3deffffffffff8df8003fffc000007fffffffffffff00007399b3ce73332800019ad07fffffffffffffe001fc00ffc3fc38e0f80fc1fff00ffe0380e600000003fffffffffffffffffff
  | 0, 12 => 0xf00701980c8003fc007f198457fffffffffffe0000000000003c3ff1ffff03ff00fff01ffff1fe0000e733679cffffffffffffff001c7c1fc000003fc00001fc6780003ff00000001ffe0000003c000000078f3def0f0cf1e37fffe0038f83f80000000000003f80f
  | 0, 13 => 0xf0e383e03f07ffc03ff80e0000078e3e0fe07c0000000000fe03c007fff800000cccca000066b40003fffffffff800000000000000f1fffffc0f8003fc007f1fc67fff0000000001fffffffffffffc007fff800000ffffffffffffe1ffff003ffe007ffffffffc0000
  | 0, 14 => 0xffe0000000003ffffff80000007fffffffe07c000000000000000007fff8000000000000007ffe1fffffffffffffffff80000000000007399b3ce73000330019a85787fc00fff83ffe001fc07ffc3fc38000000000ff00ffe03800000000e73f7fffffffffefdff7fe
  | 0, 15 => 0xf0ff801fff003fc03ff80fff87800ffff000001fffe00000fff03ffffffffffffff00000007fe00003fffc000007f800000000000ffffffffffffc03fc007f1fc67800039ccd9e73fffffffffcd6a80001ce66cf3900000000000001ffff003fffffff8007ffffff0f
  | 1, 0 => 0xffff80064c000cccd4c994650280003ff0007fe000000000003c00001ffe6cf39ccfffcd9ae6bf40000003c79ef7fffff8f1bfffc000000000000003ffc07fe0078787000001f83ffe01ffc0701cc03ff1ffff03ff00ff001fc7f19fffff003ffe007f8007f003ff0f
  | 1, 1 => 0xf01f801fffffffc003f801ff87f871c1f000001fe01ffc0701cc3c07ffffffc00ffffffe007fffe1e00ffc001f0007ff80fe000f00000001e3cf7bc3c33ffffe37f800039ccd9e72000019b350002bfffe319930c63300032001940a0000e733679ce666566cd40000
  | 1, 2 => 0x1fffe000003ffffc0001fc607ff0000fffffffffffffff0003fff800000000000000ffff800001e3ff83f81f0007f800fe3f8cf001fffe000003ffffc00019ad0000ffffffffffffffe0000ffffc007fff8000000000000007ffe00000e733679ce67ffe6fff35fa
  | 1, 3 => 0x7399b3ce7fffff366bfffd7800000cd9801fe001fc00cd42bc07e007ffc00ffffffe007fe1fffc0003fffff8000066cd4000a0f000000000000000000000000780fc00fff801fffffffffffffffffe319930c6000000000000000000003c79ef7fffffefdfc6fc
  | 1, 4 => 0x739fbfffffffffffffffff878e000fe000001fe003f8fe03c0071f07f03e00000000007f19e003fffc000007ffffff003ffff00007399b3ce73332b366b9ad57ff0000000001999959b3500000007fffe6cf39fffffcd9affff40000e70000007ffff8000335a0
  | 1, 5 => 0xf00383e03f003fc03ff80003987871c1f01f83ffe001fc0001c03ff80007fffff00000fe000001e0000e733679ce66657ffff35af0000000000000000000001ffff800ffff000001ffffe0000ffc0000000078f3def0ffff1fff8df9e000003ffe00000007f000000f
  | 1, 6 => 0xffffffffffffffc003f8000000078e3fffe07fe01fe003f8fe3ffffffff870c21000000e1c87207ffc0003fffff9999affffcca5fffff8c6000000cccd4c9946528078fffffffffe01fe003f8fe33c3f800000000000fff01ff800000000e733679cfffff800000000
  | 1, 7 => 0xffc7c1fc0ffc03fc007fffc67800fffffffffffe01ffc07fffffffffffe6cf3900000000000001e03f18fffe637f8007f003ff5f0f1c7fffc0f8003ffc07f1fc7f8000000000001ffffe0000fffc03c7fffff03e0fffff01fc7fffe1ff8f83f81f0007ff80ffff8cf
  | 1, 8 => 0xf0e380003f003fc03ff80e0380078fffffe07c001fe003f8ffffc3f81ce00033900fff01ff80141e03f003ffe007f8007f003ff0f001fffe000003ffffff80ffff8000ffff000001ffffe03fffffc00071c07f032000cc001987f11e1e38f83f81f0007ff80ffff8ff
  | 1, 9 => 0xfffc7c1fc0f800000000000000000fffffffffe000000000ffc3fff80007fffff00000ffffffffe1e00003f81f0007f800fe3f8cf0f1c7c1fffffc03fc007f1fc67800ffff000001ffffe0000ffffc000000000000fffffffff80000003fffc000007fe6500003ffa0
  | 1, 10 => 0xffe0001fffffc0000007f00007fffffff000001ffffe0000fffc03c7ff07fffe000ff001fc7ff9fe03ffffffe007f8007f003ff0ff0e0038033067fc03ff80e02907fffffffffffe000000000fffffff8000000000fffff01fc00000003fffffffff8000000003f8cf
  | 1, 11 => 0x3fc003f801ff87fff0000000001fffffffff003c000000078f3defff0fffe3f8ff80000e733679cffe657fcd7ffaf0000001e3cf7bcfcf7cf9de77effffc6332618c0066000c83211400000078f3defff0cffe37fffe1fc0000001ff8000000ffc0000
  | 1, 12 => 0xffe0000000003fffc3fff00000000039cffffff999959b35cd6bffffe319930c6000003265194abffc0e733679cffffffffff35aa0000000000003fffff366a0000780fc00fff801fe001fc00fffffff8000000000ccffacdfe80001ffc0000000007fe657fcd40000
  | 1, 13 => 0xffffffffff00000000000000000000000ffffffe1e19e3c6f1bffff8000000000fffffffff80e601e38f83f81f0007f800fe3fffff01f801fff003fc03ff80fff9fffffc6332618c6666a64ca0000000000000000000000000000001ffff000000007fffffffffff00
  | 1, 14 => 0xffe0001fffffc03ffffffe007f878ffffff9ff201fe003f8fe33c0001ce66cf39ccccacd9affffe1e0000000000007f800fe3f8cf0fe07fe00000003ffc07fe00787ff039ccd9e72000000000000000001ce000000000000000000001e38003f81f00000000fe3f80f
  | 1, 15 => 0xffe0001fffffc00003fffe000007f03ff0007fe01ffe03ff00003ffffffffffff00000fffffffffffc0003fffffff807ffffc073f000000000000000003fffe0007800039ccd9e73ff99fff37cdee8007e00000000fffff00007fe001fc0ffc001ff80000000000000
  | 2, 0 => 0xf01fffffffffffc003f801ffff800fffffffffe01ffe03ffffffc000000000000ffffffffffffe01e38ff3fe7fce67fd66ff7fdef0f1ffc7fccf9803fc007f1fd6f800039ccd9e72000000000cd6a80001ce000000ccccacd9a80000003fffc00000667fd00003fde0
  | 2, 1 => 0xffe0739ffffff3332bffff9ad787f03ff0007fe01fe003f800303ffffffffffff00000ffff8001e0038003f8000007f800fe3f8cf0000001fffffc0000000000007ffffc6332618c6666a0000329403c00007f03e000ff001fc0001e0000fff367ffe666566cd735fa
  | 2, 2 => 0x1ffffffffff3332b366bfffffffe3e0fffffe01fe1fffffe33c007e319930c6000000000194abffffffffffffe666566cd735aa000383e03f07c000000000039800000000000006666a64ca329543f800000000000fff01ff80001e03fe73fff9cffe657fcd7ffaf
  | 2, 3 => 0xfffffc1ffff83fffffffffffe7f80ffff000001ffffffc00fffc3c3800000fc1f00000fe03800000000000000007f807ff01c0730fffc7c1fc0f83ffffffffffc67f80fffffffe73fffffff35ffffffffffffffffffffffcd9affff41e38f83f81f07fffffffffffff
  | 2, 4 => 0xf01fffffff00000000000000007ffffffffffffff995ff35ffebfffffffe6cf39fffffffffffff5fffffffffffffffffffffff8cfffffffffffffffffffffffff87fffffffffffff99ff59bfdff7bffff1f07f03e000ff001fc7f19e003ffff3679c80000000000000
  | 2, 5 => 0xf01fffffff003ffffc0001fff87ff000032618c0000064ca000143c0000000000fffff01fc000001e3fffffe7fcfffffe6ff7ffffffffffffffffffffffffff9ad57f8ffe0ffffc1fffe1fff8fff3fffffce7fff39ffffffffffff5ffff8ff3fe7fcfffffffffffdef
  | 2, 6 => 0xffe07399b3ce73332b366b9ad57fffffffffffffffe1fff8fff3fc00000000000ffffffe0000001fffffffffffffffffffffffff0fffffffffffffffffc07f1ffffff8ffffffffc1ffffffff8ffffffffffffffc00fffffffffffffe003ffff3679ce666566cd735aa
  | 2, 7 => 0xfffffffffffffffffff801ffffffffffffe07c1fffffffffffffc3c71f07f03e0fffff01fc7f19e0038f80000007ffff80003f8c0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xf41fa11fff003fd543fab1ff87a78e3e0fe07c0abfe0aff8fe33e227fffaa554afffff00007ffe1ffffffffffffd5557d4a9ea7f0fff24a556aad7ffffffffeac07a20e100fe0000aaaa0ad58fe03e227fffaa554aaaaaf000054fe066dbef7f7fffd454754a9ea7f0
  | 0, 1 => 0xc41fa11fd5003fd5415ab1ff87fff9252ab556bfffffffff5603c892452f8f3def0f0cf1e378df82249e733679ce666566cd735aa776000156aad400003fffe0007e649042020000060620408020040000000000005555056ac2b01e66dbef7f7ffffe7e77efdff7fe
  | 0, 2 => 0xf41fa11fff003fd543fab1ff87e20fd08fea801feaa0ad58ffc3fffc92955aab5aaaafa9538000066db6b7f7ffffe7a67efdff7fe000db5aa9552800000000153f8556daf7f1e7bdfffffe3c6f7bf13c41205502a055ff057fc2b01fffffffffffffd5557d4a9ea7f0
  | 0, 3 => 0x441da11fd5001555415ab1ff87fa090a5ab5295feaa1fd58563ffffffffffffffffffffffffffff55b6bdfc79ef7d7d7f8f1bc6fcfff24a556aad7ffffea54eac00444ffff54aa95ffffe0000fffc3d07e847ffc00ff550feac7fe1f1124948000007ffff800015800
  | 0, 4 => 0xcf9fffffd5fabffffd5ff1ffffc44ffff54aa955555ead58a9ffeef897b80abffaaaafa953801e0883b6b7faaa52aaa82b563ffff000da10a950000000000015380620fd08fea801feaa0ad58ffc3e227fffaa554afffff00007ffe1ffffffffffffffffffffffffff
  | 0, 5 => 0x4f1c7c1fc0f8157fc15ff1fc67bbb0000ab556aaaaa1ffff5603fffc92955aab5fffffffffab01fe83f423ffe005500054002a700000db5aa95529555415ab1ffffffffffffffffffffff52a7fffc2effffffeffffaaaafa953d4fe02249c6336718e666566cd7350a
  | 0, 6 => 0xf41200156a003fd543fab0ac07fffff5afffd6b5555f52a7a9c00ef817b80abff00aafa953801e09e38f83f81f02aff82bfe3f8cf776db5bfffffc00003ffff53fffff9252ab556bfffffffff5603fd07e847ffc00ff550feac7fe1e2249e733679cc44454489625a0
  | 0, 7 => 0x88924a4000003ffffc0000ac0067c9252aa0541ffffeaff85603e007e842a5400ff55000007fe01993fffffaaa57ffffab563ffff224914be3cf7bd7d73dfbdef7f99b6fbdfdffff5151d52a7a9fc13c71f07f03e055ff057fc7f19e224942336718e622066cd7350a
  | 0, 8 => 0xcf9fffffd5faaaaabc054153f84cdb7decd9e73fffff9b35df6a80036d6aa554a5555056ac7fffea839423fe6006eaa86f563fd0fffffeb5fffad7fffffffffff87f76d86332618c6666a64ca32956007e842a5400aa000000054e0155b6bdfc79ef55557d0a1a86f0
  | 0, 9 => 0x837fa10a95ad7fd540054fff80220ed08fea800aaaa0ad58ffc3fffc92955aab5aaaafa95380000883b423faa002aaa82b563ff0fffffffffffffffffffffffffffc44ffff54aa95ffffe0000fffc02f817b8003ff00aaf0153801e1e83f423ffe005500054002a700
  | 0, 10 => 0x4f1dfdbfd5fa957fc15ff1ffffe7cf3f2fe07c1ffffeaff8fe33ec00e0400fc00aa000a80000e00eec0002ad55a8000054a9c0000f41fa11fff003fd543fab1ff87c44ffff54aa95ffffe2448fffd7fffffffffffffffffffffffffeeec0002ad55aaaaa854a9d5800
  | 0, 11 => 0x1124f399b3ce73332b366b9ad5089279ccd9e73999959b35cd6a8892452f8f3def5f5cf7ef7bdff113fffd52aa57ffffab563ffff1124f399b3ce73332a244b9ad07fffffffffffffffffffffffffec38e0f80fc1faa00fa80380e600000000000002aaa82b561580f
  | 0, 12 => 0x4f14781dc0e8157fc15ff1bc47fffffffffffff5555f52a7a9fc13ff1fbff03ff55fff57ffff1fe2249e733679ceeeed6fdf77daf4c1c7c1fc050157fc15ab1fc6784402f70002940155e0000003c0892452f8f3def0f0cf1e378df89838f83f80a02aff82b563f8cf
  | 0, 13 => 0xb0e383e03f07ea803ea00e0398278e3e0fe07c0abfe0aff8fe33e227fffaa554aeeeef000076fe0001b6b552aa50000000002a7f0cf9fffffd5fabffffd5ff1fffffff9252ab556bfffffffff5603e227fffaa554afffff56ac7ffffffffd6bfff5affffffffffff0f
  | 0, 14 => 0xfff24a556aad7ffffffffeac07fffffffffffff5555f52a7a9fc2227fffaa554aaaaaf000054fe1fffffffffffffffffd4a9ffff01124f399b3ce73332b366b9ad57a3fd08fff82bfeaa1fd5fffc3ec3880900a815aa00fa8038000177ffffff7fffffffffefdffffe
  | 0, 15 => 0xf4ffa35fff057fd57ffabfff87c44ffff54aa95ffffe0000fffc3fffffffffffffffffa953fffe1113fffd52aa57ffff80003fff0ffffffffffffffffffffffffff889279ccd9e73bbbb5bf7ddf6be66dbef66cf39aaaaf8912c4b41eeff423fff5affaa87ffffff0f
  | 1, 0 => 0xeedb08464c210cccd4c994650280000a5000294000000000003c06693ffe6cf7bcceefcd9ae6bf44492297c79ef7afae78f1bdefc00000000000000000000000000183000001502a000015007000013ff1fbff03ff55fff57ffff1ffffffd6bfff5affffffffffff0f
  | 1, 1 => 0xf41fa11fff003fd543fab1ff87d871c1f01f83f5401f500701cc3f27ffffffd4affffffeac7fffe1700bdc001f50055780a8000f0224914be3cf7bc3c33dfbde37f889279ccd9e73111159b35896abbb6c319930c6333353265194aa2249e733679ce666566cd735aa
  | 1, 2 => 0x889fffea9552bffffc0001fff87ff9252ab556bfffffffff5603ddd800055aab500000ffff8001f9e3ffa3fabf07fff82bfe3ffcf889fffea9552bffffc0001fff8444ffff54aa95ffffe0000fffc00036d6aa554a00000000054fe02249e733679ce666566cd735aa
  | 1, 3 => 0x1124f399b3ce77776b366bbed57a0b508efd801feaa1fd58df43ff27fad7ffc00ffffffeac7fe1eeec0002ad55a8000076edc000a4f10481540a8157fc15ff0ac07fa0fd08fff801feaa1fd58ffc3fbb6c319930c6222252041104a177f6bdfe7dffffffffefdfdefe
  | 1, 4 => 0x336df7bfbfffff7f7bffffffffa78e340fe0540abfe0aff8fe03d1070d07f01405555056ac7f19f113fffd52aa57ffffab563ffff99b6fbd9b3ce7bbbbf366b9ad57ff9252ab556bddddfdbb74402a66ffffeedf7bfffffcd9affff5112df79122847ffff800037da0
  | 1, 5 => 0xb08383e03f02aa803ea00003985871c1f01f83f5401f500701cc1dd800055aab500000ffff8001e2249e733679ce66656fdf735af00000000000000000000000000444ffff54aa95ffffe0000fffc0892452f8f3def0f0cf1e378df8e800002ad400000007f560000f
  | 1, 6 => 0xffffffffffffffffffffffffffa78e3e5fe07d4abfe0aff8fe3fd549284070c21000000e1c84206eec0002ad55a888887fffc480feedb0c664c318cccd4c994652aa78efedfeafd4abfe0aff8ffffd3fc1295502b555fff57ffab01f336df7b3679cfffffc48977da0
  | 1, 7 => 0x4f7c7c1fc0fd557fc15ffffc678006dad54aa94000000000a9fc3ffffffffffffaaaafa953d4fe1e83f4a7ffe217faa87f563ff5f4f9c7effc0fa957ffd5ff1fc7f8000000000000aaaa00000560033e7fffff57eafffff57fc7fffe9ff8fcbf81faaafffabffff8cf
  | 1, 8 => 0xb0e383403f056a803ea00e0380278efedfeafd4abfe0aff8ffffc2f816b0003bd00aaf015380141f93fd6bffe007ffffff563ff0f889fffea9552bffffc0001fff8444ffff54aa95ffffe0000fffc11471c07f032055dd057bc7f11e9e38f83f81f02aff82bfe3f8cf
  | 1, 9 => 0xfffe7e5feafd6aaabea54f50600006dad54aa94000000000a9fc1dd800055aab500000ffff8001e8e00002a81502aaa82bfe1580f4f1c7c1fc0f8157fc15ff1fc67c44ffff54aa95ffffe0000fffc00000000000005555056ac2b01f113fffd52aa57ffff80003fff0
  | 1, 10 => 0x776000156aad400003fffe0007ffffffffffffffffff52a7fffc13c77f47f57e055ff057fc7ff9ff93ffffffea57ffffff563ffffb0e283c03b076a803ea00e02907ffffffffffff5555f52a7a9fc3ffc92955aab5fffffffffab01e001b6b552aa50000000002a7f0
  | 1, 11 => 0x1555415ab0ac07fff9252ab556bfffffffff5603c892452f8f3def0f0cf1e378df82249e733679ceeeed6fdf77daf224914be3cf7bc7c73cf9de77ef76d86332618c6666a64ca32954892452f8f3def5f5cf7ef7bdfe06c00000015a8000000a9c0000
  | 1, 12 => 0xfff24a556aad7ffffffffeac07889279ccd9e73999959b35cd6a99924109930c6000003265104abffedf7bbf7deffffffffff7daf99b24a51228c7fffff366aac057a0fd08fff801feaa1fd58ffc3fffc92955aab5fffffffffab01fffe494aad55afffffffffd580f
  | 1, 13 => 0xffffffffffffeaaabea54f53f811248a5f1e7bde1e19e3c6f1bf3ffc92955aab5fffffffffab01e9e38f83f81f02aff82bfe3f8cff41fa11fff003fd543fab1ff87f76d86332618c6666a64ca32956224929000000aaaaf000000001ffffd6bfff5affffffffffff0f
  | 1, 14 => 0x776000156aad400003fffe0007efdffffffbff7fffffbffdffffc4493ce66cf39ccccacd9ae6b549e20902a81502aff82bfe1580f0be05ee000ffc02abc054e00787ffb7deefdf7b5555f52a7896804493ce66cf398888a8912c4b408e38403f81502aaa82bfe3f80f
  | 1, 15 => 0x776000156aad400003fffe000785f02f70007fe0155e02a7003c1ddb6d6ffffff00000ffffd4ffeeec0002ad55a800007fffc000f0000000000000000015ab00007889279ccd9e73999959b35cd6aa227fad2a5400fffff00007fe0017c0bdc001ff8055780a9c00f0
  | 2, 0 => 0xf41fb5bfff52bfd543fab1ffff8006dad54aa94000000000a9fc00000000000005555056ac2b01ebe79ff3fe7fceeffd6fff7fdef4f1d7c3fc4f8957fc15ff1fd6f889279ccd9e73111151225896804493ce66cf39ccccacd9ae6b55113fffd52aa57ffff80003fff0
  | 2, 1 => 0x7764f39dfbef73332bffff9ad785f02f70007fe0155e02a7003c3ffffffffffffaaaafffffd4ffe8838403f80002aaa82b563f80f00000000000000000000000000776d86332618c6666a4082329413c41205502a055ff057fc2b01e2249ef7367bde666566cd735fa
  | 2, 2 => 0x112df7bbb7def3332b366bdbfd3fbe3e0ff57eaabfe1fffffe33c002410881042000000000104a1fffffffffffff7777f6edfb7fa000181a01502800000000003980000000000000222202448120142f81290002b500aaf015380001ea7fe73fff9cffeed7fdf7ffaf
  | 2, 3 => 0xffffff5ffffd7fffffffffffe7fe4fffffffa95ffffffd58ffffcc1800000a81500000a8038000000000000000000000000000000fffe7e5feafd7ffffffffffc67fedfffffffef7fffffff7dffffffffffffffffffffffeddbffff49e38f83f81f02aff82bfe3f8cf
  | 2, 4 => 0xfc9fffffff52aaaabea00153f87ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff9f97fabf5fffffffffff19f337ffff76fbdd5557c4896a7f0
  | 2, 5 => 0xfc9fffffff52bffffea001fff833200002241080000064ca000173e49295502a0fffff57fc2b01fbf7fffffeffdfffffefff7ffffffffffffffffffffffffffffffff8ffe8ffffc1fffe1fff8fff3fffffef7fffbdffffffffffff5ffffdffbff7fefffffffffffdef
  | 2, 6 => 0xfff6fbddfbef7bbbbfb76f9ad57fffffffffffffffffffffffffff2492955a800ffffffeac2b01fffffffffffffffffffffffffffffffffffffffffffffffffffffffcffffffffd5ffffffff8fffffffffffffffffffffffffffffff337ffff76fbdf7777e6cd7b7fa
  | 2, 7 => 0xfffffffffffffffffffffffffffffffffffffffffffffffffffff3e79f97f03e0fffff57fc7f19f113cfc9500a07ffff80003f8c0
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 105 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 105 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 316 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 316 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 316 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 316 then wireAt i else 0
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
  | 5 => 3
  | 6 => 66
  | 7 => 774
  | 8 => 658
  | 9 => 28
  | _ => 0
def CH : Nat → Nat → Nat
  | 5, 0 => 0xea7972247ffb3a016c65ca1f
  | 6, 0 => 0xf6acce7cf2a1dcc5f113fff8efc27a9be70c35d4e49e8dcedf19e19add5876b7dc09b710dbc56d22d671287ad5918f78d4ecb1fdd3b25371cfb39980c51bce8cc2849e3dbfcbb69dbabdb6febaab50c0a9f3d39ba04abcd09f2836289b5f445199259f9c8cf0d11d88c4b2de8544427884545dae83dcd90780e3ee32802fcddc69bdadf96661ed31655bf562638c698961d4e7265c092fe85bbce4a0586cd59f5131e64046851837442f1a903effa1b937e1ea7f3733d332362ca60432397df42e32b82a2d1031822cc3556625805c2c2435d0ba225ba2a721b7d72221945af41d7dfc5c1a8fab481a892e081a527232183b6ae61776efc3123c59080dcaed1a
  | 6, 1 => 0xffb5558efa4a2763
  | 7, 0 => 0x16672ff0152e337514a271321441992f13c0d0781399e5af13675ed8129de70a1281e01312344f221217d218120d0f3e1153214a110d860010daede3106e8c78103489f20ffd77280fa26a3a0cd582ae0c6357440c5e15e80c51f0e90baad0170b5267ab0b31ff410ae507220ac65b250a5460ed0a35e04f09d4292b09a3f18a0975d7d2093394830914ab76087b508f08205418076ca8b50752c6750710461007053bda0702ce9706ce89bb061fa53005d5497304e2684b04c274a2045ad59203ac647f039d8bc80329e56902dd727602d6b59702c36ffb02c0323a0285c8da0217769f01fe7fba01d9bbc601c0a2e701b907540195f83c0151c79900faaf17
  | 7, 1 => 0x28727a44283e12892773b8db272ca4862718bc6426cf67d32699e792267858ab266ee026265d76572647d3f22604191425b09a14251f172e24a7126b249ed592245979bf23f78d43233bb589231f235d231151c222296db421b89a8621b6d0cc21811b9d2119934a20b16fa020ae5540208cfc25204a2fe5201c7a392014f6c61f545e271f384a711e4bb9171e40eba91db97ebd1d1df0f71c5b2ca51c3f3a7e1c355ec21c0f84c21bf5e1041be5404a1be3ded31b591b101ae869901ac96d751a48c7521a44a1e419f6988819cc5417193520121931313f19011df91885cd541881bb0a183573b7182592c0179f56e0175808f0171b46a816d9da4616d43253
  | 7, 2 => 0x4062af313fc23a413ef440913eb2fc8a3ea2494b3e956d863e7ea2cb3e06d4c33da1925e3d4c1ae43d46296d3d3953f53cf23fa03c58ab683bf15eaf3bdd40a63adc471f3abb8bde3aafa0d538c671e4386201563833d25937e6f41937c3c33a377e35a035d2ac5935cc9a9f3582d56734b1ebf2347febe23407c4b833a2557d335a973e330fd5ca327afdbf32607e9c325fc7243254bfcc31bf4deb312906ef30ea050630cc821c30be63352fbed9f72f3605002f272ce72eecde952edfd7012ea2529b2e44bd4a2e17c79a2e08965c2d7306ce2d3c4e342d36a8552cd3970b2c6d3d172b6264c42b3f4dca2ad9500d2a9d14172a6230c02a4a279928e73446
  | 7, 3 => 0x57beda305795859a56be6d8f56b3e7e0567d76b855e5f96d55cf12405584b28755662b08554d3e565476faa35442c4755422d80d53fe502253f4d42853da855c52bede4352a6a507529eb81251f0fd5b51b27c0b514ae52350216f3b4f9b58fd4f9572af4f794c924ec40e8a4e663a524e6491014deb8f024de45acb4d5727714d00fea84bd466e34b0369744a94580e4a77870c4a6df793494dc8ea49372780491384b748eba98648d1af4748798126484ef7b24784e9054734e518464e6ea446250cd2458405e8454df6fc452fd3f844f49c9a446036eb442f976743dd4b3943c3903843c02be1432d4a3a42e5da05414eaa50413e9ec740af3918406abf2a
  | 7, 4 => 0x6c95aec26bec7d266bdbbe3f6bcc5de36ba157646b2186926a1c891469a3cd4068c9207468c73c986889e0736809bf0f679e92206770f194676adaf16714e3fa670e1cb8662d4d646602c52a64e4a61b644556d463e0daa36322d02c630a18df62d1bbfe62ccf2c462c307896294ae0a6261d50e61282ace612176f4610723526105ed176101f15c60b4ef9f60b1a4a1603392ad5fd6473d5f8d5de55f57bf115f1c13215ee1b02f5e21f32a5e1458e55dab64d65da346425d9fa41b5d557ca95c8581a55c75eba05c6f06355c4483305c19f3645beaa7ec5be9bf4c5bd7019d5b5bdba75b1e81915af9d14a5a25d2055a226af159fde2ca5821f3d6581f7268
  | 7, 5 => 0x81c1eef581b218408191f8fd816145a28141899c80b868b780b062337ff9fce77f7740317f6643967f34ac6f7f16c98d7edf79a77e5eea247e4846677e36f1407e0913087dbea5f77d96e0037d66ed9e7d595e407d58310d7cf4007c7c4de4f57c06d0a07b4357b27b205a2c7af6e92c7967704c79269ed07923b56e791ad33d790c87ae78b9629278af36c1783c078d77f5cd5477be71ec7780c70b776d562d768628ac7655c9c1764e4dc3763400c9758df98c7567283f75490a0e746f70fc746f14e6743ee0ce7431651f73fcdb2e731dec597318b350726aa55e722e46e571809d017145a06f708c04e06f7ac8ff6f11c6f56d5cf94d6cec92016ce79336
  | 7, 6 => 0x993a6305991a769d985fd898983c5c47981c1dba97f13ef197ad9c0c979656a2971b8fdd96c9241496b6da38969f2afe96908a20961a947895d647c89441725a9414be2693e0da4192e1d69b9213dceb91b509e091945fd99110daea90faa9728f4736618f0d1f5a8ee2aa718e87ee538e73314b8e70a8f48da15e9c8d711fb68d4c72af8d32f1478d2d98b38d2b7cd68c54985a8b9bc9e58afb01f28a99bfb08a6c67b389e0e4fd89a81592898c180c89717e8088d4e9c988d0d8398778908f8746381b86a6bff68698f62586798d9d85325e8684f56da284deea4584b54a5f83bdb7d78395fa12836a57f88255a15a8250d81882483f678246c94181ff735b
  | 7, 7 => 0xadf88a58adc0bf04ac52b293ac2c6002aba17a17ab8d39dcab05ec51aafa63baaa9ffc77aa91324faa1d5a1ca9de09e9a964a337a9430d46a93de178a86871caa7776998a71f529ca6c5ca76a67bea5ba61fc95ea616e4bfa5a8c2cda5034202a4cde5cda44f2b4aa4086663a3d75291a3c6529da30438a1a2202828a16164ffa14e09a6a13f318da11191f4a0f7dba7a0ba5741a00a0aa49fd08e859f73db939f3b1ca49f2837459ef5815a9ee8402f9e9673539da4174a9d8d93ed9d693aad9d5752709d4c36309d1992669c6c5b109c542b6c9bdba5659b7fba939b5a5bf79b53d81d9b1fd6049aff38ec9aa4855f9a9a9c9d9a74c3bf9a71029c9a3a2cdd
  | 7, 8 => 0xc3b495f9c3aba13ac33fdbf7c2d5e48fc27e8ab3c25b691bc24e5a2fc1816788c1609695c1322c55c11c134cc047c27ec03691f8bfee87bcbf74741ebf16cc31bebb03bdbe1065d6bda6d551bd3c256ebd0f724abcce58e0bc85fc39bbe2090bbb3418a8b99cedabb966b376b951b987b9113bbdb7f16464b78e6097b777c4cfb75ffb31b7103733b6c80653b678c9cab6783b91b63d3effb5f54fdfb5f12616b5c10d88b5a4d64fb55bb435b500b7beb4cbe86fb40281c5b3ce7facb3a760c3b3532f07b2de4f3db1da3ee7b1c24a7fb16a1d73b10c4537b0ad722cb0613004b04110c1b03607c1afbc9eafafa095e0af842c8dae996afaae3e1debae322b3f
  | 7, 9 => 0xd7d4e6b9d79fc674d72631afd6cee20ad69e9c4fd6617c80d654ba97d61d082dd5cb5d14d57d0288d545c405d5221d85d4fca1f7d4f9c91cd4a27a0dd40fa247d40d082cd3cffe8dd3984e2ad271b2e9d24b9753d202a09cd0cd38b1d0a00e0cd0344fcdd0107cc3cfcce651cec931e8ce973472ce6fb730cded8847cdd53e1bcd458b17cd3d5fe9cd368637cd203388cca371dacc669e25cc478247cc3dd6abcc15e770cb214f4fcb1b72d4cb034330caaacbaac9539d23c8d67235c8c44279c8929108c861f688c7dde41ec7adb006c7088ac4c681c795c661a852c65ac91bc639282cc57678aac56630fac53386e3c5049210c4dc8a9bc45af3f8c412c2ba
  | 7, 10 => 0xe8bdf12de8b96856e84c056fe7f9ecdfe7d79663e7bf7392e7759e87e6d61eabe6d02b6de69c1567e6311454e603d098e5eb0704e5d574bbe5a6d58ae592816be580e850e5331b8ce53031e4e512fc49e4d7559fe4b3fc33e36622a8e2a40986e243d4c0e2269ec9e20246cbe13c0a65e123dac1e0f8803fe075f5ffe05786c3e027789edfc005fcdf7434b4df6f721cde1e15cfde096a95ddb33bb8dd6ea5dadd188955dd17a9addd008157dce8dd81dc9f5b07dc348dbadc1e7956dbb49797db8828b0db8792ffdb80ec10db57c61adb126aabdae8fa02da40abe1da208f12d9c529f5d9bfef42d9b7986dd9541a87d90c5cb6d8d29febd8c49050d8b3a6c1
  | 7, 11 => 0xfec11671fe6c9d00fe2588abfdd7a6affd3cf676fd3b8b21fbf8e9a3fbec77adfbb3eaeffba17b77fb9b0fd5fb7b65c8fb44f4a7faecee6ffa0eb0fff9ff19d6f8aa079bf822de5cf7c4f1aef785e04af76ec7a4f7610cd8f6cd4f05f6b2e08bf5ef30d3f5c732fdf4f61812f47bcb1df41548bef34f105cf3412ecff2ef5589f2ee2e0bf2c866d9f264f621f25ab8fef1ee5b8bf1814993f1710cb0f0b3f493ef728f91ef102628eed4f82aeecbb1d5eebbc534ee9f484bee5c41c7ee587d50eccf103bec581153ec1a55b1eba6de57eb936030eb7388ebeb6b3dcfeb5bf8a1eb5b6847eac73b67eab87239ea3b2c37ea2c7e8aea0dd1fae9d2a346e96612c8
  | 7, 12 => 0xffed5e5cffe836c7ffdf9f6affd52eb8ff76e918ff68985b
  | 8, 0 => 0x19056fde185592fa183573b717beeb921795e897165c071915ecdf7b143b447a13a0aeff13741cbf13172ba712f6841612d340b412afea6012034bf411aa665d1134d98b1133706110fb98ac1046f544100673930fd78a7a0fc3b1df0f5b4b4d0f3fa5900f3ad1d20f0eb80d0e0815b50d7d6c860c995b070c773f860c5d09e50c0d30c80bfe0a830abeb7b10a39349c0a2c156508f35af208acfdab089092cb085d45d508132e7707db97c807c4f17b072f7f9a069910f8068a0226060e483705dedabf05c70dc804d9263804c0635403b7b653030b9f2e029f3d0302364b0c02073845019e54010151f42a011ae94c00e34df100ddf2a300274461000825aa
  | 8, 1 => 0x330fd5ca32f7a62631e4c1ee316d48f4316461b031579351314800192fd2b83c2ecb0af82ecb07db2eada9342e8161812e4d59812e1d54c32dbc729b2d9c2f0a2c76797b2c75d4d22c07c3d52b745f432b6edaf12a709c152a4383fa2a2e847a2a03bd0c29cf964b29c14690298a64c92946da2728d33cda281f54352770017727335ae826e82b01258b0893254a64ef25050bbd2417f12f2406283b23d66c0123c8f7f1224ab559213adaef210bef7d209f67772073dbac1f233dd11ec5cdd51ebe6d631e1f0c7f1df557b81dedaf2f1de9b2d51d29cf891cf51ab41cca14431c4f9d401c4397801b7a5e6c1afe2ed51aea0a4d1ab270b81a8a871e194af0fa
  | 8, 2 => 0x4b8bd0864afeb50449f6a9c1488161e448729a87479eb2bf4745eed14729fcca4719203d46710d20462e36a1455186bb44fac76444bce07c44a1f912449bf73f446b0d1e43007ac44273a13c422334834210a9cf416b83fa411a357840fbaa5140656172404f1c0b3ff68f7c3f96d4a93ef803273e95daab3e050c1e3db6d5af3d79f0be3d4653de3d421e443d156d413cecc7523cc69ad73c82caf53b6203c23b26574a3ac2405439b588833958a0f3394f0793392c4c5d38e133903804dfb9378e462f375cae6737599ab236b8da2f36703f8936650291362d840b360eea82360b2631357b370535758c3a3539ee0d34f24128346df1223415ef49331bd8e2
  | 8, 3 => 0x62e1516562df2e22623d59bb61cbcfb861c4ca0961aab76f611f4c9560e2837260de9ed760b4fdac5faa0f485f0070025ecd2f0b5ec0a0d45e76f40d5dfdfb1f5d9313835d7a22bc5c5a729c5c09abb45b642e405abc8ed05ab1743c5a4f1bf45a3189ca599a7f12598a107859140b1a58d9d417586cdc5d5843cc1457897d1856f6dacc56b3b5c6561f193b55c416e95531749d54faa4b6548865cf547a381d53a138d552d9dbb352c743405288adbf52877815526dcb4f5214412e51fdb13b51e8ca485169f3c25146eedb50cbe845504068654fb656414f47666b4f23b3f54ea4dd984d654bd94d625a1e4d5b0f1f4d1f0d0a4c976bcf4c197ce34ba43278
  | 8, 4 => 0x775fe21d76f5200b76ce8273769239d87610422375d9148e7583527675799391756a51b375091c447506df3b7432ac4a73f5bfea73c806ee739aba4d7238ba2071d9b716716e180b70c409cc7014b70e6ffb47d66ff842d26fe334a96efb5b9c6ecbe70b6e99fac66ddf9bf86dc9ac696dbc6b376db8b9526d9049156ce1db266c53776b6c3fb0cc6c2af9786c21c35c6be59fe46bdfc9916aad1ab56a865dcd69b050426990f250698745fb696c7d4d68ef120d687be4eb686b79bd6820446d67fd978d67d1ec95679d2e7c670c27f9668492776673a3f3661c891c65cf86ba6589e6d0657e3cb1653f837665141a55650d018563e0daa363794d0762e4a824
  | 8, 5 => 0x9089b001904481bd8f0d1f5a8e6174548d9263128d8d8c8c8d6196138cf9d90f8bf9ac1f8bd5dd3d8af104c38a80765f890870db88d6de5487d44ae6878bfb7786df1b5f86ca8c49869920c38679d8ee866762fa863e8dca85618e7785096e7584c7ef06848e733984515c628335077582fcaaae82bdd06b82912c53825ef9ea8245fc6c81a96b4a81a0fddb81825f1680f867438080963d80761e008059a252800163fe7fd0a08c7f3218677e439ce07e22d36f7df89e587cd1c3137c5139427c35fc257be06ce07bc5fc4b7ba151157b34b1e67b0689127a915ed17a73dcc57a72d5957a4a86af796de2c779478440789c2ad67824a817781b5a2d777bd8b3
  | 8, 6 => 0xab80dad7aaab0016a9dcb0daa87d0737a854886da81a4110a7d6ccb2a7c9a9c0a7b45779a787170ba6c36e48a624e046a5131d6fa503ab16a4c972f6a3bc95ada2816e63a250b03aa1f93924a0996627a02f27be9fb826309f8dc5079f665d639ec3ced29e7fde839e6b37349e57715f9e2ebeaa9d99e6009d7dd3be9d4346a79c2db8489bab54569af4a6149abe4f199a24df7599f3538199e605dd9980045f9856c76d980b978697c1956c975a855b971d106396d0746a96bfd52d9676bde995f6170295a5e4029575775e9535e3b29501a085948b20549462b9ff943c37c093bc1949936e5d7d92b76c1d924c0e44923e8a8f92271bc39193bfe890ca03d5
  | 8, 7 => 0xc3fbbc62c3c94e1ec35c2706c31a71ffc2838668c1c961a3c1a17268c0ded9e4bf932072bf203be4bf043721bed389eebeaa9bedbe46a967be3cff8dbdbc371ebda79e73bd29a123bcb08eaabc493651bbec2fc5bbe65413bb73ec4ebb4b2d4bbaf6b536bac7e909ba9b07fdba84f501ba6412eaba5dd02cb9b6b765b91526ddb893fc46b7304f88b6b9fdb8b6b87180b5f3d32ab55cf615b4e46663b4ca53c9b38388a0b359fd8cb31d631cb288bb04b1c03c6db1969067b12b8a76b0ba412eafe6373aaf29480eaec60e88ae42d19aadeac070ade48d5aade1302badb40031ad512624ad2b887fac905a35ac857047ac0707d9ac03c689abd1ae2fab8343f3
  | 8, 8 => 0xde2863bfdd82e64bdd4e61d9dd2676c2dcdb46dbdcae7700dba8f6f6db34880bdb22e5a3da3e4308da3bba91d9ce1a0cd9997548d980a4dad8a178c2d8a058a1d76b586dd744e4e4d72c1efbd70629ebd6d9413cd6069045d56e1b5dd4a765cad4a1fb70d4555e61d3dcceafd3c2bc15d395ba5ad3360f72d3261dd9d2ef6187d2ef3c3dd2cc32a8d20732cdd0a58c92d0a04b2cd08ef8b3cfa4cb5dcf2bfc21cee4c0d7ce88a557ce21b05acdaa8891cd6a2309ccf611f9ccaea0ebcc498e70cc48fdc4cbf8a2e1cb9ed109cacc134fca6f605dc88e04d1c7b2b977c78ef939c712a95cc705df31c6baaf4ac6961c3bc665ab70c65c11b6c541960cc401c7bc
  | 8, 9 => 0xf891dd94f7e6f7f4f7984b9cf6d70d67f6ba45b7f6b1a46cf65a6128f6318ff3f5fca222f589f083f4ea3e47f4e5aef1f4d53b27f3f7ad9df3e99500f39a63bcf28e22a6f2721ab8f1c13b9ff1585dc2f1551f9cf110d2ecf0cb414af0c94cbff0787967f062e301effe5403ef56e089ef463ff4ed560f72ed4cb68cec628b55eb9a0147ea52f08fe9c11186e98d012ee955a311e90c618ae8a34a82e7ee5fdde79942e3e7919837e7484ecae682d354e6593239e5b9d19ce5b3348ae4f1973be48b24f7e3693597e2b31bb3e2a438f4e2699555e1b418c1e11b01c6e0ad28e6e052c65fe02ff8c6e0197569dffc3c88dfdc66f4df752a01df6958f2df3041e7
  | 8, 10 => 0xffa59132ff87ae4aff4ee851ff42f187ff27f417ff26a433ff11ddb5fdae81a5fd7c02acfcfd74c7fbd7cab9fbb254fcfb8c9ad2fb7f6cb6fad91c3efa8ae9a3fa3b72c5f9ebca26
  | 9, 0 => 0xfbb07c3ff98822deddcd7784cd087d4bc56e85b2be137c31b398956eb2f317faac905a35aa179779a31aba409222e77085e9baae7b9511f56992b6f763e0daa3586cdc5d475dbbe84328eb013f2081f1343d60ba2efa42272eaf124025b09a14227957f715d5932113753dcd06b831c8
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0x115028800000036055200000000021040c000036095200000010435080000846510930000354d4050c00001e3501430000174d4050c000012350143000042194424c000006350143000041114050c00000060109201000010921080c000a350143000047095250c000104350143000070109210c0000001548420300700d5350c0001c8455143000075181430c0000843501430000000000000100000450d42010027059350c000000000000020027059048c000104450d43000017580424c06805d35014400
  | 1 => 0xc000003812200000000a35080000000080e200000011405080000000001410100000000584000000000d410300000d40508000000018122000000095210800000000806200000018d05880000000180e2000000059350800000000016101000000a0388000000058d4200000000041040c00000011410100000c821080000000000000100000150288000000000d4101000001205080000000000a101000011825480000000000610300000060288000000000000000000000048404000065101200
  | 2 => 0x842508000000434062000000188314800000025504200000001621080c00004600620000000d8054800000045514200000009500880000000580e2000000188434800000021012200000011815480000002549420000000d505080000000000e101000001605480000001640a20000000840088000000154d4200000008425080c00000580620000000123508000000000c8101000001645480000006011520000001040388000000410122000000194434800000005814200000010d3508000000324c8200
  | 3 => 0x8405080000000588420000000063508000000454d420000000020288000000650c120000001193508000000068d420000001884048000000260062000000114350800000060416200000000004840c000005812200000010445080000002540a200000000003840c0000410022000000084028800000063115200000005503880000000081220000000d53508000000600552000000109420800000000108103000000005840c000042484200000000002840c00004340e2000000002350800000002812200
  | 4 => 0x8403880c000035504200000018143080000004101420000000d500880000000540e20000000164108000000000941010000000200404000000140101000011503880000006500e2000000015018800000005802200000000e050800000016412200000011501880000006010d20000001944248000000000021010000006050800000026055200000008435080c00001541220000000d521080000006211520000001803548000000054d4200000001625480000004100a200000010d430800000043412200
  | 5 => 0x11521080000001540a20000000d503880000004340a20000000d5018800000015402200000010d4108000000434022000000195038800000025412200000010d210800000045414200000008402880c00002540e200000001635480000002100e2000000095018800000021012203000000042440400000541220000000c821080c00004541220000000550508000000254d4200000019400880000003540a2000000084350800000043414200000000a05080000000580a2000000195048800000026041200
  | 6 => 0x320400000000095100000000005440000000011410000000001044000000000d4100000000030440000000010d10000000004304000000000c910000000004044000000000c51000000000204400000000085100000000021040000000000a10000000000504000000000021000000000410400000000012100000018025480000004101520000001154108000000354122000000016154800000045402200000018445480000006110d20000000164348000000610952000000084054800000025414200
  | 7 => 0x941000000000354400000000108100000000045440000000010910000000004144000000000061000000000038400000000055100
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 50 (i % 32)
def CV : Nat → Nat → Nat
  | 5, 0 => 0x10100
  | 6, 0 => 0x41103060704071103100f0706050e030d05020c0b0b0a090804070605040302
  | 6, 1 => 0x40d191218040304061117070607070503160702150d05140a130f12030c0705
  | 6, 2 => 0x71a
  | 7, 0 => 0x2a31302f2e07282d2c2b2a2928272604252224220404232221201f041e1d1c1b
  | 7, 1 => 0x43420741072a401d1d3f073e3d3c3b3a07393807043736353406222233320704
  | 7, 2 => 0x2a07575655544e535251504f4e4d044c4b2d0404242a044a492a484746452244
  | 7, 3 => 0x73f2f602e3f2a0404305f58224d5e5d5c5b04285059235a3f591e58071c3f30
  | 7, 4 => 0x2a3f0422401d6d6c6b223e6a69313f333e2a68673a2207046665642a63626136
  | 7, 5 => 0x657877767475742273530456720704044e0434712c5f07284a074407706f6e04
  | 7, 6 => 0x672a2d84838281288065657f047e7d7c60042c2a1d7b1d3704227a2c792a5a3c
  | 7, 7 => 0x711d908f21218e8d8c07048b07043f8a0489071d227e6c886622288786045085
  | 7, 8 => 0x72a9a04990798506a28044876971d329622955327720422639493922b910704
  | 7, 9 => 0x21632a26491da09d079f3f072a223f9e9d7d3a5007220474073f047f669c399b
  | 7, 10 => 0x4e2a2798a75d38a607382da504075904a4552a212a508c07a307a24e388643a1
  | 7, 11 => 0x3e6530043a0781a524ac22222a642a2a211e04ab98480732369caaa95fa8582b
  | 7, 12 => 0x7b10798b0a33f493f903faf286126ae426304046f046d8a07210769ad983133
  | 7, 13 => 0x34075f33583a040731485d2a07b01159072a787775250721b2391b2c4e546f4d
  | 7, 14 => 0x69316a333e2238693d043c3f3004823f64070765652a04251d04367e732c983f
  | 7, 15 => 0xb60773285504548c3f0752903a22071d3f44b5b46e04b34507436d6d07382842
  | 7, 16 => 0x28048a6f7b07376f04042f2e542d043f997378040477753828240423071e941c
  | 7, 17 => 0x44a207973f2a043f262c22403fbab9252a266aa03f4d8269047eb853b7070460
  | 7, 18 => 0x287294070474bb929156383838a5904e48070704046f508b8c654a392c07633f
  | 7, 19 => 0x8a5230042d7fbe04376e7474073f733f6081073899bd2b070437bc075a040404
  | 7, 20 => 0x7f21b031046c2c98c128908c26a03f1c07ad24043f670765300738c007bf046c
  | 7, 21 => 0x7c5a5c4982c66643f049104077b71c3ad730421c22550a207071b6f6f078b07
  | 7, 22 => 0x3781303d04c928c8049c040404048c04ad43c74376c6a7333f27223153a77238
  | 7, 23 => 0x55b0542a52cb90492a22922a8661482a0445390743078a2a86ca9d077d264807
  | 7, 24 => 0x732c657348a3
  | 8, 0 => 0x22cc07ce073fcd22d12a2a3fd06fd0cf2acd222a2a07ce22cc28cdcc3f24262a
  | 8, 1 => 0xd03f2a50222a3021383907d807d7d6d0392204cdccd53fd4223f6f2ad32a65d2
  | 8, 2 => 0xcf3a0773ded1242204ddddcdd0dc042ad8dbda2acf04393f392ad9ce3f3a0704
  | 8, 3 => 0x3f3f0766d004d10439de3fdace043fe0cfd3df1d0473dd3807d76f3f2ada3f39
  | 8, 4 => 0x3f22d00422cd2acf38d33f042a04cecf223fcfce21392c3f30073f2a2ad1e139
  | 8, 5 => 0x24dacd0473cc2a39e222042a2a3fe1282a2a07dae4e304e21d6f2a3a3f2a1dd8
  | 8, 6 => 0x2a2dda042ae63f633fd0cce2de04392ae12a6f2ad107d007070404e5d050dbda
  | 8, 7 => 0xce3fdf3ae1d2e13fd83f8c73d1e6e0043fda04e2e25004d0e72ad12d04cee148
  | 8, 8 => 0xe5e1ce072a8cd42ad1dc2a63cd3f2a3f2a042a63e23f04d704043fda39222a39
  | 8, 9 => 0x4cc982226da3fe2dd04042a222ae1cd38ce3f3904732a0707d9e22a3fd12a04
  | 8, 10 => 0x2604dae8e104ccce3fcc65e0cf3f65ce2207ad07e13f392a07d621d039de2acd
  | 8, 11 => 0xe039393fd9d53fd0e130cc042a28d0222acee7e4cde2042ad78c3f2a1d22d0cd
  | 8, 12 => 0x222d26cc2adecc3f3930e1dade3fd03f042204073fe3ddd8dae8d0ccce07da2a
  | 8, 13 => 0x38cce13965e63f2ae12a8c1d2a2a3ae1cdcfe2da042a2a2ada042a2a3f3921d4
  | 8, 14 => 0x3f2ae12a2adfe1d2e3042d223fe02a3007e23f2204073804e73fe239db63cf04
  | 8, 15 => 0x3f2ad9ce3f656fda223f2a2d3f2407dacf26dc2a0424042a04041d282ad3cc04
  | 8, 16 => 0x30223f502ae02a63cc04e21dd63f2ae7da22d83fe7cc222ae6da283fcc3fcf6f
  | 8, 17 => 0xd1d122e150e2dcdad024043fe4d03f26e2e3da3f3fcfccd1e8dfe1d2cc3f073f
  | 8, 18 => 0xe23f8c040704d1d1cfe2ce222d6304652ad1733fe10422d57304d039043f28e6
  | 8, 19 => 0xe4ccd1cd046304cd2a50e1e53f3fcfe8cc3fcf07e13f2ace38d4d12139cde1d6
  | 8, 20 => 0xd52a22d02adbd0d007e5cc2a21652222e52a
  | 9, 0 => 0x22222222222222222a223f3f223f2a223f2a222222222a222a3f3f22
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 11 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_125 roots_125 9 s ws hint
  | 1 => checkCutEntry dom_123 roots_123 8 s ws hint
  | 2 => checkCutEntry dom_115 roots_115 6 s ws hint
  | 3 => checkCutEntry dom_126 roots_126 8 s ws hint
  | 4 => checkCutEntry dom_114 roots_114 5 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_127 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_125 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_123 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_115 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_126 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_114 _ hc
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
private theorem z4 : ∀ i, 0 ≤ i → i < 1 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 11 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 11 0 = true)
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
private theorem z7_688 : ∀ i, 688 ≤ i → i < 700 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 12 688 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 700 → Z 7 i = true := (range_split (range_split (range_split (range_split (range_split z7_0 z7_16) (range_split z7_32 (range_split z7_48 z7_64))) (range_split (range_split z7_80 (range_split z7_96 z7_112)) (range_split z7_128 (range_split z7_144 z7_160)))) (range_split (range_split (range_split z7_176 z7_192) (range_split z7_208 (range_split z7_224 z7_240))) (range_split (range_split z7_256 (range_split z7_272 z7_288)) (range_split z7_304 (range_split z7_320 z7_336))))) (range_split (range_split (range_split (range_split z7_352 z7_368) (range_split z7_384 (range_split z7_400 z7_416))) (range_split (range_split z7_432 (range_split z7_448 z7_464)) (range_split z7_480 (range_split z7_496 z7_512)))) (range_split (range_split (range_split z7_528 z7_544) (range_split z7_560 (range_split z7_576 z7_592))) (range_split (range_split z7_608 (range_split z7_624 z7_640)) (range_split z7_656 (range_split z7_672 z7_688))))))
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
private theorem z8 : ∀ i, 0 ≤ i → i < 448 → Z 8 i = true := (range_split (range_split (range_split (range_split z8_0 (range_split z8_16 z8_32)) (range_split (range_split z8_48 z8_64) (range_split z8_80 z8_96))) (range_split (range_split z8_112 (range_split z8_128 z8_144)) (range_split (range_split z8_160 z8_176) (range_split z8_192 z8_208)))) (range_split (range_split (range_split z8_224 (range_split z8_240 z8_256)) (range_split (range_split z8_272 z8_288) (range_split z8_304 z8_320))) (range_split (range_split z8_336 (range_split z8_352 z8_368)) (range_split (range_split z8_384 z8_400) (range_split z8_416 z8_432)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_0 : ∀ i, 0 ≤ i → i < 16 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_16 : ∀ i, 16 ≤ i → i < 32 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 16 16 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z9_32 : ∀ i, 32 ≤ i → i < 35 → Z 9 i = true := span_ok (by decide +kernel : span (Z 9) 3 32 = true)
private theorem z9 : ∀ i, 0 ≤ i → i < 35 → Z 9 i = true := (range_split z9_0 (range_split z9_16 z9_32))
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

def target (x : Fin 7 → Bool) : Bool := (340282345286325987776921703960757141504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [4, 11]⟩, ⟨.or, [8, 12]⟩, ⟨.and, [6, 13]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [14, 16]⟩], 17⟩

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

end PEqualNP.Outside.V_meta_104904__k11_aux

theorem PEqualNP.Outside.V_meta_104904__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345286325987776921703960757141504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282345286325987776921703960757141504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_104904__k11_aux.upper, PEqualNP.Outside.V_meta_104904__k11_aux.lower⟩
