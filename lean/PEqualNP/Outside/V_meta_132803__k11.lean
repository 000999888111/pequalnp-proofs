import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_132803__k11_aux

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

def dom_41 : Nat := 0x30300000303
def goal_41 : Nat := 0xff55ff55aa00aa00ff55ff55aa00aa00ff55ff55aa00aa00ff55ff55aa00aa00
def roots_41 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_49 : Nat := 0x3000300030003
def goal_49 : Nat := 0x55555555ffff000055555555ffff000055555555ffff000055555555ffff0000
def roots_49 : List Nat := [xs256.getD 0 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_52 : Nat := 0x11001100110011
def goal_52 : Nat := 0xf0fffff0f0f00000f0fffff0f0f00000f0fffff0f0f00000f0fffff0f0f0000
def roots_52 : List Nat := [xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f0f0f
def goal_27 : Nat := 0x3333aa003333aa003333aa003333aa003333aa003333aa003333aa003333aa00
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_45 : Nat := 0x333300003333
def goal_45 : Nat := 0xfff5fff5aa00aa00fff5fff5aa00aa00fff5fff5aa00aa00fff5fff5aa00aa00
def roots_45 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_53 : Nat := 0x33003300330033
def goal_53 : Nat := 0x505f5f50f0f00000505f5f50f0f00000505f5f50f0f00000505f5f50f0f0000
def roots_53 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_57 : Nat := 0x303030303030303
def goal_57 : Nat := 0xff55ff55ffffaa00ff55ff55ffffaa00ff55ff55ffffaa00ff55ff55ffffaa00
def roots_57 : List Nat := [xs256.getD 0 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_29 : Nat := 0x33333333
def goal_29 : Nat := 0xf0faa000f0faa000f0faa000f0faa000f0faa000f0faa000f0faa000f0faa00
def roots_29 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0]

def dom_61 : Nat := 0x3333333333333333
def goal_61 : Nat := 0xf05fff50f0faa000f05fff50f0faa000f05fff50f0faa000f05fff50f0faa00
def roots_61 : List Nat := [xs256.getD 0 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffffffffffffffff
def goal_63 : Nat := 0x301fff50303aa000301fff50303aa000301fff50303aa000301fff50303aa00
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_41
def pairsG : List (Nat × Nat) := [(0, 32), (1, 9), (8, 9), (8, 40), (33, 32), (33, 41)]
def r1sG : List Nat := [0, 1, 8, 8, 33, 33]
def r2sG : List Nat := [32, 9, 9, 40, 32, 41]
def mpG : Nat := 0x3f
def pool6G : List Nat := [36426173390880]
def xsM : List Nat := roots_41.map (· &&& dom_41)
def goalM : Nat := goal_41 &&& dom_41
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0x80d00bcb
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x30300000000c0000000c020200000202
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 42 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x30332
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x39ba6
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_41 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_41 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_41 goalM u ys) : RunD dom_41 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_41 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_41 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_41 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_41 roots_41 goal_41 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_41 goal_41 := by
    have h0 : isConstB dom_41 goal_41 = false := by decide +kernel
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

end S_41

theorem low_41 : Lower dom_41 roots_41 goal_41 4 := S_41.noCircuit

namespace S_49
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 17), (49, 17), (33, 32), (49, 48)]
def r1sG : List Nat := [0, 0, 1, 49, 33, 49]
def r2sG : List Nat := [16, 32, 17, 17, 32, 48]
def mpG : Nat := 0x3f
def pool6G : List Nat := [54087346294800]
def xsM : List Nat := roots_49.map (· &&& dom_49)
def goalM : Nat := goal_49 &&& dom_49
def NN : Nat → Nat
  | 3 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xec0aa458
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3000300000000c0000000c0002000200020002
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x243
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 10
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 50 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 2 0) :: stateWires n (ids >>> 2)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x38a3c
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x32b4c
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_49 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_49 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_49 goalM u ys) : RunD dom_49 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_49 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_49 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 2 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 3) (h : RunD dom_49 goalM s xsM) : False := by
  have hmin : 2 ≤ s := by
    have hl := run_len h; change 3 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_49 roots_49 goal_49 4 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_49 goal_49 := by
    have h0 : isConstB dom_49 goal_49 = false := by decide +kernel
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

end S_49

theorem low_49 : Lower dom_49 roots_49 goal_49 4 := S_49.noCircuit

def isoMv_52 : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2), (0x2222222222222222222222222222222222222222222222222222222222222222, 1)]
theorem low_52 : Lower dom_52 roots_52 goal_52 4 :=
  lower_iso isoMv_52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49

namespace S_27
def pairsG : List (Nat × Nat) := [(0, 16), (1, 9), (1, 17), (3, 11), (8, 9), (8, 24), (10, 11), (27, 11), (18, 16), (19, 17), (26, 24), (27, 25)]
def r1sG : List Nat := [0, 1, 1, 3, 8, 8, 10, 27, 18, 19, 26, 27]
def r2sG : List Nat := [16, 9, 17, 11, 9, 24, 11, 11, 16, 17, 24, 25]
def mpG : Nat := 0xfff
def pool6G : List Nat := [29803232104464]
def xsM : List Nat := roots_27.map (· &&& dom_27)
def goalM : Nat := goal_27 &&& dom_27
def NN : Nat → Nat
  | 3 => 1
  | 4 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 3, 0 => 0xaeebf789
  | 4, 0 => 0x9d277db1
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xf000f00a0a0a0af0f0000c0c0c0ca000a00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 3, 0, 0 => 0x883
  | 4, 0, 0 => 0x50b4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 3 => 13
  | 4 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 28 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xcf0a8ef80fc8880
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xcfaadef250c88da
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

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_27 goalM u ys := cutHitH_sound h

def symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)]]
theorem symsG_ok : symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms goalM == goalM)) = true := by decide +kernel
def ori (zs : List Nat) : List Nat := pickMin 0 zs symsG zs (hk 0 zs)
theorem ori_ok {u ys} (h : RunD dom_27 goalM u ys) : RunD dom_27 goalM u (ori ys) :=
  pickMin_runD 0 ys h symsG ys (hk 0 ys) symsG_ok h

def Z (s : Nat) := bar dom_27 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
  scr dom_27 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 2 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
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

end S_27

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S_27.noCircuit

theorem low_45 : Lower dom_45 roots_45 goal_45 5 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0x303000003030, 33, 37)] (by decide +kernel) (by decide +kernel) low_41

namespace S_53
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 17), (4, 36), (5, 37), (20, 16), (21, 17), (49, 17), (33, 32), (33, 37), (52, 36), (53, 37), (49, 48), (52, 48)]
def r1sG : List Nat := [0, 0, 1, 4, 5, 20, 21, 49, 33, 33, 52, 53, 49, 52]
def r2sG : List Nat := [16, 32, 17, 36, 37, 16, 17, 17, 32, 37, 36, 37, 48, 48]
def mpG : Nat := 0x3fff
def pool6G : List Nat := [58502639783952]
def xsM : List Nat := roots_53.map (· &&& dom_53)
def goalM : Nat := goal_53 &&& dom_53
def NN : Nat → Nat
  | 4 => 21
  | 5 => 16
  | 6 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfbba17ddf679243ddeeda3dfdddb893fd0f2582fcf1e7bb9c3d1acaea456bc0b9c778d239736108a77ec0a57701ec6ec6c2657a54b506e333f8abb813f58217f3ddc1e4c360edae12ff20cfc2f79f19622d1617b
  | 5, 0 => 0xd6ebbf24c718bdfcac23ff769f0353f58c308bbb8ae29d8277ec0a576f7e33ba531db19e4e565e094b506e334757feec43ca2f9142547b2634e74be6218c6610
  | 6, 0 => 0x531db19e
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcc00cc00cc00033000000000000c000c000c000c22002200220022cc00cc000000033000000330000440044004400443000300030003
  | 0, 1 => 0x4400440000000320032000000000000cc000000cf200320032003204000400040006200220033003300000000cc00ce2002200000000
  | 0, 2 => 0x33002200330022cc00cc00c000c33003300220022cc00c000cc00c32003200300030
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x1100941942d4115094189c541142941948d4291a941b0ad4114894130a94188ab4188aa4115494189004398a44188204
  | 4, 0, 1 => 0x1900d418a054388a84188af41950d4
  | 5, 0, 0 => 0xc44020c46291403115080188a141d045228c4c291403291a87188a4500c45224c6229140229128018985490c45228c452354622912a3888a45
  | 6, 0, 0 => 0x188a44
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 24
  | 5 => 29
  | 6 => 24
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 54 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 5 0) :: stateWires n (ids >>> 5)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xff83c80b1e1bd4fe03ce090ad387
  | 0, 1 => 0x9003f800c7fffc000dbff01fdb80
  | 0, 2 => 0x3ff4ffe3fd4f3e3ff8
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xffff0003860ad4fc6b0e5d4af1e7
  | 0, 1 => 0xd428e183c68edcc48caf50394a10
  | 0, 2 => 0x3af5fc6bfdefbf4e18
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 14 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 14 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 21 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 21 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 21 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 21 then wireAt i else 0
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
  | 4 => 18
  | 5 => 7
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xea0d9de9e593b895d6ebbf24cb260c72c0e29857b3399fb6ac23ff769f0353f5937325b581033d7c600260f0531db19e50a540c04757feec447c45c440f5afb83fdbe76030c22fcb
  | 5, 0 => 0xefae9e0ce28df28ba9f456bea7355e989c09c6a7327f83aa15d5e500
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x3c198
  | 5, 0 => 0x16
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 6 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (fld (CV s (i / 32)) 1 (i % 32))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_53 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_53 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_53 goalM u ys) : RunD dom_53 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_53 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_0 : ∀ i, 0 ≤ i → i < 16 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_16 : ∀ i, 16 ≤ i → i < 21 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 5 16 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 21 → Z 4 i = true := (range_split z4_0 z4_16)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z5 : ∀ i, 0 ≤ i → i < 16 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 16 0 = true)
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
  scr dom_53 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 4 3 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_53 goalM s xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_53 roots_53 goal_53 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_53 goal_53 := by
    have h0 : isConstB dom_53 goal_53 = false := by decide +kernel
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

end S_53

theorem low_53 : Lower dom_53 roots_53 goal_53 7 := S_53.noCircuit

namespace S_57
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 9), (1, 17), (8, 9), (8, 24), (8, 40), (49, 17), (33, 32), (33, 41), (49, 48), (49, 57)]
def r1sG : List Nat := [0, 0, 1, 1, 8, 8, 8, 49, 33, 33, 49, 49]
def r2sG : List Nat := [16, 32, 9, 17, 9, 24, 40, 17, 32, 41, 48, 57]
def mpG : Nat := 0xfff
def pool6G : List Nat := [54087346294800]
def xsM : List Nat := roots_57.map (· &&& dom_57)
def goalM : Nat := goal_57 &&& dom_57
def NN : Nat → Nat
  | 4 => 3
  | 5 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfda35008e013debfbc812ecc
  | 5, 0 => 0x4b3af45d
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x3030303c0c0c0c0c0c000202020202020202c0c0c0c0000000303000003030000c000c000c000c0101010101010101
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x4664acc46884
  | 5, 0, 0 => 0x68c4
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 16
  | 5 => 16
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 58 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 3 0) :: stateWires n (ids >>> 3)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0x7ff80f8cf80c80070073
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xbdfeba9cf42ca9a74563
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 12 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 12 (i % 8)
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
def idxH (s h : Nat) : Nat := bsr (htAt s) h 3 0 (NN s)
def idx (s : Nat) (zs : List Nat) : Nat := idxH s (hk 0 zs)
def CN : Nat → Nat
  | 4 => 4
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xe0a8eabe4b3af45d3aad882715c724c6
  | _, _ => 0
def CV : Nat → Nat → Nat
  | 4, 0 => 0x2
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 4 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_49 roots_49 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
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
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_57 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_57 goalM u ys) : RunD dom_57 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_57 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
private theorem z0 : ∀ i, 0 ≤ i → i < 0 → Z 0 i = true := by omega
private theorem z1 : ∀ i, 0 ≤ i → i < 0 → Z 1 i = true := by omega
private theorem z2 : ∀ i, 0 ≤ i → i < 0 → Z 2 i = true := by omega
private theorem z3 : ∀ i, 0 ≤ i → i < 0 → Z 3 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4 : ∀ i, 0 ≤ i → i < 3 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 3 0 = true)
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

def isoMv_29 : List (Nat × Nat) := [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)]
theorem low_29 : Lower dom_29 roots_29 goal_29 5 :=
  lower_iso isoMv_29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

namespace S_61
def pairsG : List (Nat × Nat) := [(0, 16), (0, 32), (1, 9), (1, 17), (4, 36), (5, 13), (5, 37), (8, 9), (8, 24), (8, 40), (12, 13), (12, 44), (29, 13), (20, 16), (21, 17), (49, 17), (28, 24), (29, 25), (33, 32), (33, 37), (33, 41), (52, 36), (53, 37), (60, 44), (61, 45), (49, 48), (52, 48), (49, 57), (60, 56), (61, 57)]
def r1sG : List Nat := [0, 0, 1, 1, 4, 5, 5, 8, 8, 8, 12, 12, 29, 20, 21, 49, 28, 29, 33, 33, 33, 52, 53, 60, 61, 49, 52, 49, 60, 61]
def r2sG : List Nat := [16, 32, 9, 17, 36, 13, 37, 9, 24, 40, 13, 44, 13, 16, 17, 17, 24, 25, 32, 37, 41, 36, 37, 44, 45, 48, 48, 57, 56, 57]
def mpG : Nat := 0x3fffffff
def pool6G : List Nat := [67333226762256]
def xsM : List Nat := roots_61.map (· &&& dom_61)
def goalM : Nat := goal_61 &&& dom_61
def NN : Nat → Nat
  | 4 => 60
  | 5 => 967
  | 6 => 1841
  | 7 => 484
  | 8 => 27
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xfc7f5199f8cecb76f31ed7daf2108f0af1975030ed1cf9a9e98767a4de40b583db128d5ed191598ac739e9ccc64ca89ec3572a94c2808ec7bd500166baffdf2eb8033200b53bd933b4c844eeae82dd1aadac414dacab2052ac0981fba9f52712a87bb3eca6188e81a0678bb99c6f5c9598e52c049520d99875578c927221507a70e630c47026ff316bc2dd786786c39f64999d935c40117e55baad1a4fc550194a87c14d4949526d4934bf894620cd5645bb4eac3d3f2b443b6fcd333b111c7b3a30573b34ef60362e30871e2e125f642819328617709b5e16e487ff0fd599fd0af953b20a9aa2fa0a22b7e501f14723
  | 5, 0 => 0x1178b5f11135ddcc10afdf0d107ece260fec133e0fe825670fccc18d0f6e10d50eff9bb30e1f84460e1f1c710c599a090c55b0240c3267940c101f070be7245b0bd3b6dc0b8c13510b8873a30b0632a30aa9e3ee0a93af490a8827650a105bd409a3f9900984487508bb2bbb08a524eb07b404360792b4b3076d1c94073598a70714562206f8938406b5a56a06722b4f064338270536623c05009fc204d43b8c04b65d4a047c1ab204704c56045629b9041d69fa03da44dc0346c74303013fb502dfdd2e02dee15602cb8d5b02c92c7a01e7ba1e01b9a23c018eb781017d5898015ed70f012a907a0118915d0116a1a800fb660000ab53ef003311870001500e
  | 5, 1 => 0x1fe78a0b1eb6bcbf1e6a4df01e580c071e007e9b1da1cde31d98f4101d4283141d3da1e21d3a43581d2eed0a1d0e4ce21d0434671ce3d25c1cdee35c1cd2cebc1c46bb5d1bff16671bf1e1501bee08b51ba383df1a9387c91a317d9119c8c5fc19a56a3219a2d85a18f2b5c718eeaaac1894050f1887c84a187ade041875fc2d1864266f18174b75180575b717f1861917d15cc7177404a717220f5016beecfb16a8e23c1680e8971671c0001622280815f8907c15c37750157fa16915579a1a15103ce914d91aa414a57554147b6cf0147a7c80140e8b9d13cd77ae13c2a636136ec6f61363c5731330b9ce12f2a03e12a2bf151283e4e71248a9a0121b5563
  | 5, 2 => 0x30cb38312ea310882e9e576c2e5e9ca52e46a6362d9251832d7866ba2d44e0782d2029722c2a0eab2bf7f1ef2bde62f72b9941372b90933a2b03bd352a8b97162a7454f32a44d3ea2a2ce65e29f668c6294fba6a294033db292457ad28ae34c7286af6ac2819328627dc9dd4274ef48226f043ca26ba602026aa58f6260020b925d6cba9259f444d256170742535970d251e595624e4ebdb24d6e65524cff3c524c9619023dac66923d3e92d2395a6c323678f5e22a163e52295b3ae2273e1342248c8c92246ad372245627c21f2609a21ea1811219be9d52175b346215c23eb2117028e2106b50e20f86f0420bb71d520a80456209af796205cc11d2052e943
  | 5, 3 => 0x42dae0f842d9b00242c8b26d42a5a73442169fcd41c98c59411b3c2d40cc3f69406d8eb1401813673fb019483f80805d3f5839853f49697e3ecbf9933e5e0c243e4d1d3c3e1d2a843d7cb2043d2781c33cfc76703c702cc33c1c41a23c17b0223bc191593bb0bb333baea5363b7f9c1c3b3491e93b3396113aec227a3a600f1b39fa0a913943746838baf3f337cbb4c737a5d5bb3784b89c373f2475371277c236ec417036e5995736be2a0b36b3c70a369fa7803662129b363cd59436154f1f360a010b35ec4e5b35d976ec358e5668358d9da335256d7e34e48e7c34d522a334c148fe348b5453346d9d3b346298463437ad5831a746cb31513d23313e5072
  | 5, 4 => 0x5306b3f552a8033d5233e0cc51a431fa50dc7d0550af71515008df635007e38b4efb1f174ee212a34ec674bb4ea8a5284ea0df5f4e9c6e5f4e4109444df2e82a4dc4d0c54d727c204d6f3bbf4d1dee504ca2c8e04c9894ee4c4490904c3ed84f4be027974ba1ef054b7877a44b5b9b8a4b3660154b19c6ec4b15dba64ae872b94aba67764a9b6f424a61a68d49f9baf8499af4cc4930e09f4913e8dd490bfad248fb3ba848e9dba048e0976448d22fe74830d74a4826676e47d403ec4730ddec46c62f90465f8957462bb2054621ca1c45fa0ee045ec038f45a658ac45816c3d4547a7f4449d8be2448bfad744657190441bfaef440023be431af3b043025b1e
  | 5, 5 => 0x67d4547c67bd3750676d829266948d606650bd8c6638c28d66069c8465fc379265f192a365b0ca7f65abd85f65392ae664ad1787643317b2642a76806406700763eb3cad63d150c2639ac235635f294e63179a5a62c2103e62b8e9a2626ea913625e134861f19aa861e295b461c1332d612786166118de0a60bfab675fef2f9b5f907ee35f3c97e45eb24da35e99d8fa5e4ce7e65e4bd0355e3438cf5ddc5bde5da529065cf348025c3eb1185bea5b7e5b7f97525b37feab5b1561a45ae958605a6f5c0d5a1fe3eb59c58bf659000f145879563257b992075783e4cc56dcf5c8566b470e55eef6675562fcac555fd87254c54d5b54aa42f354662ecf541db6f8
  | 5, 6 => 0x77ebe7d4778e6eb6778d371c776e244977691ede77673c4177667914773d4571773260c276f668a376ed86bd76de94b97656c4427593f8e17517cdda74b91d22747e20c37476e8537444ce9a737b63017340d73572fb72d372dad2ab72c0ffef720d9ad971bd17707100eb1270f1e38870bea8f8709332d07049e2af6feeed606feb31f76fe9af1e6fe02a1c6f9b974c6f954bc56f903ca86f43e5646f24dc006f12dec66e7b44836e63d3516dd2c6d76d4d27a16d25488b6d0340006bc516456ba13cca6b20a0526a948cf36a3aed2b69b9b4446996cfd869824dff696fc8ed6928cedb68ca1e2368be2047686bbcbe684a2d74680d0c0667feea3b67e2a048
  | 5, 7 => 0x889d69b08841b55e881cbe18881524af880fb7cf87af2025868f27148630765c85b388b084c33ada84648a2284546dd483e72c4083af495483aad0da839b77158364e22c83078a0c82f9e63f82e06d8482a8d95482a71451827b76ad82435721821cc5f581f29c1181549bd480de2b0f80d0241480cae95680c7358880858c058052816c804511968008c2107fb8fe377f83e8d97ef74ad87ef2b1a77ee2f26e7e773aff7e36447a7e138e287d5789437d03180a7cc9d6a17c9cfcc87c8957f87c88a04c7c52e3867c42eaa87be439f07bca62177a95e7597a90e6b57a7582db79fb403779eb280d798f53ed7968ea317907652c78fe81b5786290eb78200bf8
  | 5, 8 => 0x999f66df98e52c049830d98c97b341de97ab088197aa0ca9974c57c996e7c1f69665498c95e6237995ce1bb395b155329585cf02956f6afb955c297f9559d97f95516e0b9546bf299527f79a94fe3cda94dd0f8a9441ba2c940aef3a93a91c199300ac059279d87b9261529b924f24e9924de58591ef34cd91415233913d335e9132c9b290a41d27905282f98fa97e338f4c0f288f4acd7b8ebffbc98eabe3318e481e188de96d608db48d2d8cfef7ae8cc9209e8cbbf9108c88cb6a8c8783f08c3b89bb8c1e74948c1c46d68c1261128b45ee338b1ff2c88ae11f7e8abd1cce8aa47fd58a2a8bb78a0e805c89cbc7a98979cf6a88e15bab88aa294d889e0687
  | 5, 9 => 0xac9eb3a8ac46d642ac03d614abd8c58dabd017bcab1f856daaeba60aaaa2f276aa3be9b1aa2ce64eaa00ce40a9fc4514a9df8752a9b0afe9a8e96248a8bb0728a85c5670a7d4f97fa768a6e3a751164fa6c502f0a6ab6511a4f3e2dfa4205ca2a41a7129a4190659a3fbb35fa3944943a385fe79a32b568fa311e620a2c8154ea288daa7a1d34528a1bb3910a19d8670a19502bea16b8c33a0950fa9a07c99a2a041aa19a00122a09fdf66179fa271e89f750f419f165e899ee06ea69ed476c79e5374029e475f629dbcf3529da2b0279d5bfa429cc45b469c8611d09c65aa8e9c4824579be9739f9bc2a6209bbfe0169ba60e379b612f5e9ac35dce9a633b52
  | 5, 10 => 0xbfc1ade2bfb54368bf2f603abf1368a2be75d928be5fd054be3ef3f1bdaf7543bda34a63bd975689bd5ffd5dbd3621ffbcd77147bbfaae96bb922986bb86d0cdbb3f0303bad04b12ba759808ba6e4749ba6d39f8ba3c2a8dba16e750b9fb4968b9e984a9b9dd79d5b9b0172eb9a3e065b98ad3f1b9648b53b9516676b817fd0db7959d38b74b8a2eb72d2784b704b3a9b6e7999db693f20ab6671528b6293524b6086470b523e8b3b3ff839eb3ed9f73b3b4bc20b371aecfb324a4ecb2f90c95b1aa0eafb19dfa0fb198e662b13f4957b0ca41bab06b9102b01ca94cafe32371af97ab48af7caa5baefca8e4aeddc33cae9df82cae342003ad7173bbacd0d155
  | 5, 11 => 0xd1b66b01d157ba49d0f97edad0edf136d0c5d896cfb88ecbcf89459dcf514943cecf96e2ce927ef6cdeac0ffcd9c7223cd167fabccfb4259cce0355dcca93d36cca48dd6cc7e5784cc7cec14cc50401fcc2a41d7cc06b340cbdcca57cb7e7cf9cb5aa095cb17bb92ca5c277eca5981bbc9fad103c9ea8cb7c9bd78dec9a567f0c95a71f2c91c2c0bc8b780f0c8569f34c845fc49c7c7ed0fc7bbf2b1c6eb2f5dc6e58968c68c9edcc6597609c4b770ebc46cf7f2c3b5db57c396635bc380c838c372fc86c3572a9fc2d60cb4c2633517c22902a0c1d9cb14c1827bccc1814d5dc158dd8ac1229ca5c0f68211c0f07fe9c0e67c74c0a46536c09f93b0c0646c8a
  | 5, 12 => 0xe06d1a58e043c2e4e02eee0fe026ede5e011a628e00e69a0e00a6db8dfb4b8efdfb2f570df8592c9df46f936df37d739df2a1e9fdf26e211ded49bd2de70a5b2de6b278fde40b583dd876c03dcfc029ddcb7f673dc9d51e5dc5945bbdc27a1ecdc2087f0dbe3ecb3db6ae15fdab82109da75cad8da47b373da1c0b0ada0c4215d9e33989d9bcb042d96cc824d95dff8ad956cbb4d8b8cdf0d8b7eee8d86beb13d79e352ed795953cd7378291d6d46918d6aae6f8d5c4cd63d5779394d56905a4d538ba04d50a24a7d4dac68bd4d7bf0fd4af7837d4790e57d41c93e3d40bbb02d3ddb2d9d3cdeddad37f0221d2d03375d255ddc1d23d8cdfd213825fd1e10669
  | 5, 13 => 0xf19b8fd7f13fbd7af10b550ff070d010f02c5248efbe8f65ef81dc3fef77229def6fc320ef5e556bef4a1852ef1c00edeedbd6a8edb04b5aed6b6649ecec186fecdb237eecba6a07ec9530f8ec42542eec2aa98ceae45993ea8d7f31ea8ad2ebea47c377ea2b03c5e9d4f881e9cc530de9af1405e98bb3bce98767a4e9315a22e916bd8ee8d2a96ae8485a8ce8004a91e78b1f7ee77b2d2ae72c6ec6e6ebabf6e6cd2dbce6adbb8ce6a76407e6902621e66e7d04e63509bbe610ac95e5cf93e6e5c81d6ae5a7ff4be58abf03e55fcd53e495b76ee448e4e9e3e339b9e2f803ebe289ee08e2615c14e25582fbe1e606bfe10fbbe3e1050f89e0b10b2be071059e
  | 5, 14 => 0xff1c10f1feddf0c6fed98cb1fe215cd5fd42e1d2fd2b932efcd0b8c3fccce276fca9545cfc918abafc7626e0fc619052fc29d68dfbea1381fb90013ffb56e53efb38dca7fb315087fb27327cfb0d3870fa045639f9d66868f9c83928f9c55467f9a5a581f963c95df94b36ccf9288f74f8c9debcf8b66800f8a5af10f857b748f8194ef0f7fd42dff7d87ce5f7ba9e38f7a2b905f79f254cf779cc2df76d0779f729d075f7240ef5f71871dff70e56c1f6cc1d38f6c4c58bf6b9c127f68b5810f663d291f637213af62dadc8f6188d1af5e4095df5abf1dbf58f15c1f58558a5f565de1cf55a7aaaf54d4123f3f8b627f3e6de41f3dc434df371edbef271cdb7
  | 5, 15 => 0xffebcba5ff922bddff8d1aedff8b6ed9ff5b936eff5af4a8ff3a3e23
  | 6, 0 => 0x71cff0306cd6a2506a33364069be8ba06627b3f05ad69bd059c1b1a05829868056415dd054eb9050547f8750547ce590531d83605282ac10523e7b0051f6180050f1fe6050d8bc204e366e104d5218f049cbf21048c0783047c1ab2046ca06304341b57041d69fa0411d7ce040fd09403fc830603fa344103ef1f7e03be6a8203b32716038f0eff03706fa7036e20e2036938310345bc53031b255302fd642402e70b9b02cb8d5b02b9f6a9025700ba024a0fb7022ab9e1020a16de01bb25e701b9a23c01af129f0182928b017e037f01554334012c27c500ec6a2800aa3dab009b257f007f3dc30076dd010062681a005b5bd0003c74c700208d0b0001b54d
  | 6, 1 => 0x103df37410341efb10148b420feef3230fbe106d0fb0bc360f962cb10f8950ec0f73d1ac0f5e67910f4114950f377bf90f31fd0e0f2aa0340f22fa510efa15560ef484be0ef22e1c0eefe14a0eb501360ea8bb410e9fcc080e714a700e1f18990deeeb1f0de725430db01a610d7581530d64d7280d16d09b0c6f88b80c5f4e270c5825150c546a2c0c009d6f0bfa8f920bec9c250b8311020b8299c00b6022120aa9e3ee0a4259630a301ddf0a105bd40a0a9cd009ebe86709bee778099a67ec098448750962e8c9094a8c4d091d43da08b7a6f208b32f4d089c2b3c082e05130821e48407fd437207c8cedd07c333cc07af7895079e92ba0751f67907349094
  | 6, 2 => 0x1862019b18455fff182837d1181a09cd17f7b74317c75c4117bb591517ab75b716de645816c4552116a25f60165250f91640f032162990ae16164c0115dbf44f15d43e8b15cfa29315c0423115b64ad215b4aa2d1594a6341588fb5215538b3d1535f57c15342ed214f4da8514e144fd14bc695b148ece6b14829445147a7c8014771cb51468faea140a4a3213fd201e13f859d513e2e65e13cbdd2f13c2762b139121d41363c573135345c51326811212d5171f12a75a5812801aec122c2687120a56ac11c1d73911b2d01b1179c0a11171a79d116326811160321b1147a3e51116768010e8f32d10e4428b10c09fce10bb660210b62d191092cfb3107b0682
  | 6, 3 => 0x23678f5e234597ea230971fc2295b3ae227d91a8225651862249cecd223f5b7b223d4445221ebb53220831da21eb1e1521d771f321cbefb921b130e6218a9c932176a9772175b346216d3f01214a018821232dd12117028e20e112ab20cb0541208195582056e73a1f9520f11f7941ae1f57a56f1f0c50991ed9346d1e5417921e21e6bd1e13f64e1dfaa2761d95d35e1d77c17e1d6f4ea51d61377d1d1225ba1cfd437f1ce994011ccbf28d1cb848041c5542a61c4f4e3d1c47f0511bfa4d571bf09d851bb4ed7c1ba5b7ea1b7476cd1b19cc521a4cf6831a2b8c2519ed4cd019eb7122195a01f61944d73e18afb57218a15742188a4ac3187ecbf218646a99
  | 6, 4 => 0x2c9b71eb2c7ecc142c67eb642c5912782c575e252c455e992c3cc1332c37f6da2c19f4872c08d8b02be0e5702b93e28d2b7ed27e2b755ee62b62a3b82b5aa35d2aee52652a948fab2a60e2bc2a2f97ce2a087c4c29ddfa7a29dca44d29d4cf5d29d0e71629aa03b1297065a72956ff07295090ee29365b90292ad93828fc5d3928cc288028c5a6f528960ff828656f4e27b45350279efce5275468662752250d2746fbcd272f64742703821a26fae38426f3745526d6c04525bbc8ca2594ed48257eb0c8256e45e7256c3388252fb56b251240ee250d82d024898002246dcaf124393d1323f747cb23f6fad723e1b79223bbdd152395a6c323948e212378e504
  | 6, 5 => 0x36afdfcc3692d14136600ca93621e45836160fa33614908e35da45f235be075c35b560253599c8e635863def35623019355028483545f85d3540c7e63539d81c3537f89934fd929234cf4cd834acdb6834abe53a34a8d38234a0ca673479c87e342bf2e9341b17c633edfb5833ad81e73380842e33720f1b33679f62335b89fe334716b332f9b3f532ee12ed32e5fbbc32af3863324fbdff322c839b31bde17b3183e47831430c2d3139af583133177030feca3730ce9ad130b6f8ce30a0197f3096c462307a05643068c0672f7217c02f3fda462eff6b282efd119b2e2d17932e05f44f2db911722d96e7962d8a63572d75a4bc2d3836de2d1738102cb60edd
  | 6, 6 => 0x3f3af3ca3ef57bdd3ee3e92a3e9725ae3e5b4d7b3e59457c3e2b4c813e0a75e93dd9844f3d0d2ae23d06ba2c3d009e5e3cfff9103cb983e73cac98fc3ca1eda63c72da423c4ee8fc3c3acca63c312e9c3c23597c3c20859d3c03b1ee3bea28ae3bd7cf943bb0bb333ba4846a3b8b77f63b6fda0e3b520a7b3b21e6243a943ea53a18a112394c2e333948ee88390efd9138eebd7438e83da238d6ccca38ca238938c4e09438b71cd538a1b82a389e255f386973fe3868db9b38662fdc38566a0838481177382efd94382e90ec3821dcf7381a9fdf37fe927237bbfe18379da407379238a13773ca85373de641373387e93713a8f5370e908436f308cd36c87cc5
  | 6, 7 => 0x48b41b04488e93464885320248662373485a1a0e482fe28e48219e154809862847da101447ce016f47cb400d4774051e4742e83447112220465831f246499b76462d8d3b462160a7461f957b45d317b145b8d22945abba4a458f816445816c3d457466f9455a346d454e37d64502f49d44f70ae944cb2da344985a3144099ede43bf601d43bcb59743b9fafd438ca306437d8b7f435ae6114355f4de42f132ca42d4fca742b67b93426b12b74265108f425f518b425e55ec423ffde2421f0a7a41dd90fb41c16aa941c059c2411a626940ddaf1d40b8f75940a3b386408ed18b40318ff13fc98de63fbe86113fb019483f935be03f8683c73f651f443f40a2ee
  | 6, 8 => 0x5255cec8521ada3451d43bf8516d47b151611096512336765117c4ff51025fde50f04bd9509c6edd506b030a50442788503d0b37503771364fef30ad4fc0ffad4fa482f14fa182294f186f924f097ff34f0776204ef2f0fb4ee877534ed6b9b24eb06aad4eafa2294ea829a04e365eae4e24574e4dec48474dbec81e4d99e4c54d8b6a4f4d6e0a354d2ab7824d1cd7494d0dd1664cef4afe4ce89eff4ce1f6d64c9d5bc64c9894ee4c65983e4c06e7864beac60e4b9eac244b5cb7874b3ffb6c4b29f2c94b1298c54afca5f14ae8de084ab3e80d4aa42aac4a5df1574a3096964a22452749e1687149cb2fda497eb24b496b2b3b494511ae48cfbb3d48c248d2
  | 6, 9 => 0x58f9de2458ea8f6a58e558db58e0758158d2eeb958a3843d589cf60e588d9b9c588a566358684bb2581f779e57eed491579ca909579023d9577cf5a65774eda05760398b575c5ef4573df85157395e0957339f055715faca5712ef0b56fdae3c56e33db356d4262c56b74a1256b43e5356ac8f8b56848cfb5608ccd055f8799c55ddadd455d2342e55b5ec385552437f554cbd51552406c1551a4e9b551522115507004654f392c754f215c354c6671f54bec87d54bc605454a84f8e54a05678548661925441a5c05437cb875430a3cd5427b0da5414431953fa4e3353dd721953b5926153a37cf2539b9d7b534194a0531d45d153007f7f52fa22df52604f57
  | 6, 10 => 0x62a552de62688d9462476285622947e661ca5a3761c1332d61a94713618636ce612786166114f61560fb85df60c765b660b3a32a6091ceba60874bb86084115f60831dac607e143d604de7886014c13e6005bb5b5fb292fb5f953a005f631d445f5d82335f0a77245f046c8c5ee01e1c5eb096645e808d765e42261e5e3f78b55e21dcbe5e18cdcb5e107d855df47a175dd9cb315dd79dfd5dc0e8435da408b75d9b48db5d95c95f5d7808ab5d62378b5d330abd5cf348025cd9a9d95cc27fac5c9955605c9852b35c9703a35bbc44195b5385f95acfe0485a712f905a569ccd5a33ed0059e07bb959d3183d59c69e04598e4854595a5302592f979c590234f5
  | 6, 11 => 0x6cfbdfe06cdb3f316cb971516cb82fd86caaf3a76c55b9546c43c6ef6ba6fd326b9970e96b9292336b90307d6b8c57c16b5f37666b4a802d6b43e6cd6b3e973e6b3ac0316b041d1e6adfe9d76ab2e2ac6a8a39b26a8910506a8138566a69113f6a0de4bf6a00ee9669c86e6969b122a069901a93698d4733693f81c06921e4bb690b87f868f34ca868ec4ffb68eaae2268ad2aaf684139466824605d67f9105867be6e7367948f016791bfa867651b5567510db266928c8d66096fec65e79ed065ac7140656d1dcc6513c231650bbeb065024caf64954d2763f8690063e6aac4639738336384b82763399cf262f8a4c862e1b1f362dd661962bc2c9962b59777
  | 6, 12 => 0x74819bb87446ecd473dde66573773e9273070fb872e4caff72caa5d272a604c0729535bd7236b8c9723685057205363c71d8081171c74ca771aaa56a71a9c8347196cd26716ca02d714bf4b27110b7c070e5847a70e23e6a70db7dda70db53be70b76d157094ef0e70909193706f9a9c70562b0b70235e057010eff870091dfc6fd438736fb0ef5f6fa8e7b46f82a4e36f5cf6996f52cb3c6f34e15e6f24dc006f23f42b6ef92c106eecbc746edc025f6ece99b86ebab38b6eba991c6e97e0cc6e7a91006e6994e96e66e0456e5265b26e30f0626dee7da16dec2ca96de9e46d6dd77df36dc4f0fa6da9cda86d8cad546d7c83996d5a90986d537d9a6d3fcc7a
  | 6, 13 => 0x7d19c8467d0dd7437ce05acb7cc1f5777ca0d9757c8fd8bb7c68dc7b7c63dea67c3128037c198fe07bf065337b7d49627b75b3cd7b6f6b4f7b5ca93a7b3b91017af0fa4d7acb015e7abe25997ab180f87aa3c0637a8c3bf37a7f78687a450fab7a3eedff7a32123a7a30087a79f9cd9e7990c45779600a99794ed396790159e178c53c9d78c0305778b4b5bd78aa5600788d02857870c3ef782e51cd781e42a1781722547816a0b57812133777ed213f77bd7dca77ac95e07798515b779422d47789e4f177668221774de5287720c4cd77080f7576d08fcc76549d6676355df4759f45f2758734307517cdda75014db774cef90b74cc1eb474b91d227486f643
  | 6, 14 => 0x845fad4b84546dd4845371fc83f360df83bbbd3683afb6a48394b0278379f8b2834ede7a83472a54831b47fa8317bde883053ddc82c2cb1b82bc97c5827781068260face825c5958822ede128222180e82114e3881d02d5a81c683ad81a7a22d8199c669815e70218124ef1180ef372a80df1c6880c97ae180bad82e8090867280853024807327ab80648ffc803d67828031d9de801619aa8000e8087ff13e087fe912d07fbf1c007fac54017fa5cc577f8a064b7f81ee867f652aa97f606b487f5585d07f3ce5e17f207b637ef74ad87eb5d2137e9531eb7e881a727e57215b7e4549697e3681337dfc07137deab7867dbfabec7db81d0b7d5789437d1f0916
  | 6, 15 => 0x8ed77b7e8ea226318e3c2b908e11170d8dfb956e8dfb16b58db3866d8d9baa588d9b17048d84afad8d7ea37a8d6e77e78d1690178d00c4668cfd434a8cf2901b8cdb164d8caa87f38c88cb6a8c7c65958c74b1078c4f0d268c1e74948be147998bde5c2f8b84ec7a8b4b0ab58ab504128a5697e38a1e1d6c89d59b31896dc099893d5f83891ac6ba890d554e88db55ad88bfb7c588a1e832889ab45c88993fae888a989f88694569885e59d5882b52e38824ec5a881fa4aa88049df987f937ac87e244fd87b9bfce878422ea8728cec68631b38a85f195e185ee9980859a87198584ee9985777546856ec4e78562be0d854bad30850a76db84b94e4f84b20614
  | 6, 16 => 0x9868fda1985e49ad9854b03f983fa8e4982aa9fb980a892697e650a697d0469897cde5b7977d46b797443339971b0d91971257e396fcf17e96d542319681e31796769179966e13e3966bc51e9653e15796369fde95f7133e95d40ec9958f25a895646c7b95477e3a952e5e94952d936d94fb764f94f7185c94e65e4c94cee2b594cea7ab94c9e0f5945fade593dda44c92f68f0d92e927fd92bc348b92a9bcdc92888f789286f9ba9276480e925d83d3925d149e9234cfd6922c566e9187558191609d8290f88a2d9095c60690662b1f906471f0904f427f9005c1388ffd16f78ffba9988feba1758fc23c1d8fb4ee468f854ce58f37f26e8edb8fe08ed941b6
  | 6, 17 => 0xa39c0815a381103ca3786770a36da1e2a3662063a3289336a3107a7ba2cf642fa2b5d666a2a89f32a243707ea23eb0b4a23af9efa1f82d45a1e6ac37a1b751d2a1b569bda1af63c7a1840059a150b30fa0b59513a07f8743a04a0096a0149a53a00122a09fa271e89f89518c9f83634f9f6ff2aa9f6998859f34f6dc9ee7201b9e8d395a9e77176b9e4ff2429e475f629e0125fb9df1418a9de314c99da9ce299d94053f9d7dfda99d73a70d9d0f7f629ccd85269c339ee49c336a9c9ba60e379b8282949b771d799b5e14179ade97f29ac2e6fa9a3eab4e99ffe62799fc58f099f266959925f3b69903fbb998e6837598c7ae5998c55f9498a29c439894ba3b
  | 6, 18 => 0xab26e145ab0ed9fbab04ef92ab02731baac8308daaace255aaab48c3aa9acde6aa8b6d84aa70c84eaa3c1d2eaa2cbcccaa02ac0ea9df8752a9931483a959f9bea9458c98a936f325a9300879a90c21d0a90abda2a8fb4906a8f75a06a8c09a02a835730ba82eaf08a7d7599ea7a95faca778a8e6a7770880a7624535a735c3e3a732a51ca71efd5ba6e58fe0a6dbe826a6ccd3f1a6c87843a6baf5f4a6a865e3a692e9fca66a1afaa666323da65d3eb0a6597c81a612a4b4a5fb7b81a5e25b97a582f11ba56ce2e7a54631d5a533ef6ba50a3769a4f5a2e3a4893bc0a4717f47a4447cafa4353d8fa430b761a4263c0ea40c3fe8a3f9b541a3e4e538a3ad8f30
  | 6, 19 => 0xb46a751db418b767b411ad49b3e0339ab3c54776b36186d4b3375494b32d3f99b31fb619b2ed1210b2d57375b2b76243b2406e61b2146000b1d7302eb1d5506eb1d34426b1cdb218b1b4e60cb148f920b1334b71b107ec5eb0edb9d2b0e918a7b09ffa20b063fa5db05f40aab02bdf96b01bbbb1afe8d78faea0e703ae85e64cae7763cdae2ab2b0adfa67f5adf895f4adcbeecbadbe93cfadbad0efad99e53cad90a37fad76e9bdad6c8295ad52f39dad48f903ad0dd1ddacf63f56acf55686acade7ceac778967ac6a2bf7ac4f3716ac377645ac07d508abd8c58dabd57362abc3a638abab6decaba98fababa2a76aab7def33ab6d8ab3ab4adef3ab3792d9
  | 6, 20 => 0xbdcba780bda5bf42bd2ad0debcaba718bc95e543bc60b320bc56522ebc4cf660bc3c9a2bbc09d1e4bbfaae96bbf3855ebbd82184bbb42499bb989a3cbafe499cbad770cfbacffbf9ba867660ba865145ba6713c4ba523a5eba0b8e5fb9edf961b9d8ae23b9d797f1b9bca21db97f7b00b97c19d7b95528a5b938f644b90ec94bb8dc3578b8da458cb8b932b2b8b01893b87d7526b86af4c9b862b6a0b832bab1b8287000b8143826b7ef0285b79a6cebb7686052b70e598cb7086f98b702e70eb6f2a2c2b6dccf2db6cc3a18b6a9bee0b68f0ee4b67a6c83b6476d72b641033ab6210cb8b61bbbcbb60538a3b5db32ecb597b7b8b59101f1b53aee9fb47a4ae4
  | 6, 21 => 0xc420c707c40b0599c4056577c3b48e88c35221a1c344b8bcc333391ac323a93ec30e4354c30de679c2cce36ec27d1ff7c26e32b6c24acf77c24824f1c247c3b8c2456a57c240d00fc22d87ffc225b6f4c208fad9c2052042c1f781b0c1e21f57c1ca31ebc1bebc18c1bbb059c1ba709ac1b6f6bdc18bff01c1812462c1713339c158dd8ac1489750c124a9eec1128281c0fb6c20c0e51fdac0b53394c087182cc0866f22c07fbb66c06dc6b1bfd8d7a5bf9cb82dbf76386abf5fbafebf4917c6bf2ffbe6bf2f22e0bf2c0e0fbf010a46bed5da6cbecd5d57bea7cfa0be9b85fcbe8728dbbe63590dbe491ee8be0dbf0fbe0b409fbe0455f3bdfa57cdbde06f4a
  | 6, 22 => 0xcc2ef81ccbd281fdcbbe16cacbb11ca7cb5dfc94cb232454cb148ce2caff4bdccaf10798cae76c87cac49cd8caaad92fcaa766faca9256e0ca64f439ca0bde92ca064381ca03967aca0323ecc9dab419c9cbba6ac9a567f0c9a45407c99d7d69c97e8289c9725678c9615bc6c95d3ad6c94de30bc9461c75c9294ec4c9289dfbc9008e79c8f5bcf0c8b72ab4c83d3a6ec82a8908c7f40393c7de89b6c7cbd850c7bec6acc788d32fc6f7aeeec6b376ffc6b02c63c68c9edcc6661595c665cbc8c60e3780c604b4f5c5af86c8c58b717ac578a196c5736119c56afaadc5578630c53ba9b8c4ff5e1bc4fe15bec4bd2509c4a64b39c49f93cdc49dc2dfc43709a2
  | 6, 23 => 0xd6db8641d6d46918d6ce4596d6671eeed61ed399d61c95b5d5fc992fd5faf238d5dabf75d5a9b448d579c6f5d53c801ad520cc98d5012384d4fec2a3d4c21be0d4ad251fd477dd1fd4572e2cd4447137d4360881d43484d1d3dc7724d3d4dffdd3836ad9d35a5479d32de505d31eaf11d2f8a0bad2e2cddcd2ba175ad2b01556d2a1d1a6d26c8d5bd210eaf4d19e029ad1908ad1d177c44fd16eec76d1690a2dd0db2249d0cb1677d06a2073d03f9845cfd5d8a8cf929df7cf670c9ecf2ddabecec681f7ce022e36cdb92136cd791ba9cd4a2453cd37041acd1e95b0cd1a6af1cd167fabcd133ccaccfd49f6ccbb0b7bccb48c12ccb462a0cca3d373cc76c50b
  | 6, 24 => 0xe130c238e08a27c6e00b26bfe0087f11dff51e1cdfdf9b12df966d64df7c0d52df74421ddf4b4eeade514f2ede47d385de30c1a6de20a95addca0a6addb18c49ddad80e3dd914628dd314ec6dcdf7a17dca1fd67dc89f24adc688fecdc4e69fcdc2087f0dc06c07edbbe1646db3c6d19db3a1942dafec81ddaf91602dae6c016dad7b450da880f5eda313a17da2b6631da254cc4da226c55da0a1e78d9c3bb9dd9b83d9bd9a2bfd9d98488d1d941922ed932bf97d915f03ed91139afd8f7f739d8f38acbd8daa819d8d4ca31d8b98fc5d8b288f7d86beb13d80b1c2cd80351e6d7f91da1d7e93eb9d7e5c25cd7dfd7b4d7cc49b8d772c0fcd720867cd71af2a0
  | 6, 25 => 0xe87642a5e857be31e8396692e834d7a2e8004a91e7f90d79e7ad1545e7389a09e72b7aaae7058c6ee70343d2e702f0b4e6adbb8ce6a7879de6847fb2e5f86c53e5d1f4c7e5b79219e567b1e3e5664ff7e55fcd53e54c81b1e5362e5de51f3580e513e5bfe508e978e5029c89e4c2b443e4a3ebd1e497237fe494df46e481e238e46fae44e43b5a18e4346e29e4185af3e4166ccce408cbe7e3e339b9e3d20c87e3c1d732e3a5989ce3851080e37b9600e351032fe31dd7b9e31ce548e2f7a167e2ecdce2e2c98a02e2bfce60e28d6eb0e2651018e255572ee2393588e1f7ae52e1f2e32ae1f0ff94e1ee9eb3e1cb7ddfe1ba67ace188b01ae15b89b7e131be7b
  | 6, 26 => 0xf15d9a9ef122b776f1066bb3f1024a4cf0f2a8acf0ec06c6f0ebcd70f09884d1f059a541f0028f8fef7289f0ef28358cef205e68eefea1dfeede6bf2eedaafb9eec1b847eeaecd5fee9c222dee9adc24ee22ba00edfac2efedb2c75bed6715dded65a3cbed195fd4ecf24f9fecf1f586ecec6050ecd79f60ec9530f8ec7553c7ec3b9130ec277352ec240bd7ec181caeeb97f878eb82f204eb4fb84eeb3fd966eb2972e0eb014306eacac228eab192daea718d4dea67dd4eea326c8cea271c42ea12dc95ea099ac7e9f2de2be9eaa6c0e9d4f881e9ca0698e99fdeb7e960fb0ae9542df5e9531d87e93df339e92b035ee90cd113e8f48324e8f2dc2de8809451
  | 6, 27 => 0xf978394bf9625a49f92f2fbdf928a344f908b37af902ff5cf8eca86df8ddaf84f8dbcce7f8d133d1f8ca5d59f8ae28d7f8aa157cf8a31c5ef89089aef84fe37af84b64c4f7f92999f7f199aff7f132c2f783d79bf74b9fb1f72155cef71871dff700b5dcf6eaaccff6b9c127f68c5e80f67cfa75f64ecb4bf634be31f62dadc8f60a1838f5bed4fff561f566f55e7540f55cfa0df53c4096f533e051f510be18f4eff3a7f4ea99fef4cb49d7f4bc1a41f4ba6223f412a38af3e866bef3bdbb75f3ab496ff34c98b7f2f73578f2ed0811f2db2b1bf2c99a06f2b723a2f260431af25a1520f256cf10f23a5ff6f1e42b42f1c033a6f1be7355f15fc29df15e3fc4
  | 6, 28 => 0xff82c712ff1213ecff0d5be7fedde841fed58bdafea3d7b3fe6482abfe62c6aafe4a8b5afe046961fe0415f2fdebdaa2fde075a5fdbfdbd3fda5b8a9fda52852fd64f5d9fd5f8b50fd54e1cbfcc1f08dfc918abafc7626e0fc6c23bafc571332fc41edf4fc3f9204fbf9cff3fb99469dfb56b20dfb0d333efae9c2f3faa4ff3afaa2d154fa9f8432fa6cc71bfa6b00e3fa5daf94fa598f90fa598b61fa3e68e3fa18ebdbfa0c502bf9fadaa9f9e0b3bcf9deed84f9d6ea03f98d2b9ef98263eef9803ccc
  | 7, 0 => 0x21232dd12100a281202c3c242001ca001f4d06a41e4218c01e1e6ccb1da82f8a1d3015511c9766421c3278921bb39d141ad67adb1a404ce91a1fb86a1a0469c919876df1195f74301944d73e18d4033b1886e8891794ea17174486b6172a91d01717584a16d8fd21163e719b15d43e8b152d7348145db8a313fb8a60126e845a124c7d47121598db103f816c0f85a7b30f58b4be0ef334200e75550c0e1f18990e1515b80dc70b680d9783eb0d4a772e0d0dde120a8bed6d0a2114ba08f8b39007b25e6a0599a84b04dd395404c36f20036b99820367beeb02ee9daa023e0b8701fcf090018aaa500182928b0165ceae0112603d00abb66f006bdb7e005bada7
  | 7, 1 => 0x41b065994149bbcb412fc6e540bda86c40a3b386409c766e401f7a96401671513e0a75e93de862883ddc935b3dc29e753cfa3ba43c618c953bfb07063b801f053b287f753aa0a12e399b0e05390efd913848117737bbfe183537f89934dae90734d6177a337a6745332976b2327c7d0432624a783226d52131a0703c3120cccf3004e6ab2f6d269a2f1459e42f0e75e22ec86fcd2e6acffc2e2278742dc3c7bc2d3836de2ce64b1b2c9b71eb2c694f432c3cc1332a2668082a0c732229aa03b12962e93a27f405f927770a2125a9ce352581a054256e45e72548fb58251a2e00243b9df4241d2fd823b7f5d72329fa632306141d22891845226f235f2124bdb4
  | 7, 2 => 0x5e540abd5de2eadb5cb0fdbf5c2c0a365b9ff6d75a03f5eb59f0cafd59e07bb9595dcf5f58d37f4e58bee1c658b947c5588db3be5842d63c582358b857bfc0645791265b5732413c56955d3e5636ac865610e49554a275ab546d316050e66cfc4fc4bec34d8eedbf4c65983e4c0c82974c06e7864b29f2c94a9ddf6a4a751f1f4a6a4d96499f19ae494068f647bcca59479898e74779459b470ee36247000220469151954637ada745ab9a484508b67344b1ccd1449839e444460e5c4441741444265af944099ede4405c44743fbf3be43e2c35c43bf601d43bc545e438ca306437d8b7f433ec29143008fa742e5c3df42ca85374287132741fba8d241cac517
  | 7, 3 => 0x81d6f8c0817645f3812c2c8f80acf2d57fae091b7f6599de7f3f611b7f346c797d41b43c7d0dd7437c5e53997c198fe07be157c17bdf91897bbaadb37b80e0d17aa3c0637a8814957a1ea62279bff56a798c9eea79847ba0790fa312788d0285782e51cd775dd8ee76fc678f76ccbbd776b2c6f175a9f64d7276daf271b91530709cc632704f405f70235e056f52180c6ed843656dcb11836d989c7d6cb46a0c6c7434ef6c6881536b5f37666b3e973e6b3863c96a1a9a796a00ee9669393e0e6921a5eb6877815a67f910586762bf3a674d25b666096fec651a294264c593d56455fb33640080c561c1332d6070cf115fe3e2c85f5fa4595f3e9b105ee01e1c
  | 7, 4 => 0xa664eb58a5e25b97a5b82e9ea5b49906a4dc2004a4b57573a3b1d4eba323d1d6a2e90667a0c6a72aa07719289f9677639ed5c8239dd878eb9b84d4069b78659c9b697f0a9aa1fb479a9192499a15e7e899574d219956c53d98e0db9898d9c96598be55769852f4fe98459a629816f00698031e8297d0469897c4fcd6974433399734d2d796f744c996dcb8859696e22a969046ad967ced4496035f119480bef194631e2892bc0a07928b072691ef972891af0a429132a11390b5a53b8fd6f0de8f59f5068e58c91a8d9537d68caa87f38b84ec7a8b7f2d768af957958aceb9468aa3ee9d862dcc4c861f6ee9857113ac856ec4e7848fb5f984156377837ea784
  | 7, 5 => 0xceda4d2dcd718b83cd133ccaccb48c12cc9e836fcb977c60cab9a254c9dab419c9696d97c93de1eac8d0be88c853c2b0c7902569c70fd321c6cbd1a8c6a98a84c68f959ec628a439c5f6e68fc5ba9f02c57e2f84c50133acc435fb28c2a4578bc1ca31ebc13e1e8cc0e48d2fbe5d097bbe2129a2bda7e030bd0f3121bb4e45baba2280fcb9bca21db80761e7b79a6cebb750cc4db70e598cb6ac893fb67a6c83b61bbbcbb4e69fc1b4d3ee5bb42d447bb3a11441b2b79cd3b1793095b0b46aecaf7648c1aeea3562ae1a988cad8e852dac092051abd57362ab5134f3aaad701caaa6de28a975d895a9550c6ba7305970a70f0fe9a6e0c42ea6821376a67660da
  | 7, 6 => 0xeea47380ee5ebb01ee343dd0ed448ad2ed28a316ed1d6cf7ed04c123ebdda1e5eb41a4efeb0c2bfdeaf3f0adeaadceb4ea56ee67e81063c6e7ad1545e72101e6e7146636e702f0b4e68852d7e6804f56e5537acfe5249f21e4f948cde43fecd5e3c1d732e3a73dc6e39d9898e335c3d3e23bf65ce2065f60e1c2782ee0f329e0e054aec2dff51e1cdf966d64de67d8a8de4e3a7fdda09adcdb02d8fadaa42842d8d4ca31d8c16ed4d857ce59d7f91da1d7d2d833d71af2a0d614e71ed5faf238d5b63666d59c4180d5012384d3d4dffdd2bea29ed1df93b0d1ac01dcd177937fd1191397d0da2292d089c182d024fb53cff11273cfee29d9cf0e756bcee29adb
  | 7, 7 => 0xfffcab18ff343c92fe6b3c8cfe0448a3fdf10938fd3c3506fc3f9204fc32b63ffa1ee6a6f908b37af7e1bbdaf7aa0c1bf74d31f7f71871dff6b9c127f68c5e80f66afed4f62dadc8f5fffff6f59ed49ff4cb49d7f4a6a8c5f499f33df3d1f12df3ab496ff34c98b7f256cf10f24fe464f22bfdbbf21735f1f1258005f0f81934f0f73589f0bb3d21f09884d1efef21a6
  | 8, 0 => 0xe3c1d732e335c3d3e054aec2dda09adccc9e836fc7ac3e4dc57e2f84c50133acc2be4c71c2a4578bb9bca21da323d1d6938a2981788d0285782e51cd6921a5eb6888f6dc66c80b75653667d8433ec291390efd9136487f0130ead9672f8f29321c168bed1acbddc71944d73e
  | 9, 0 => 0x653667d8
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0xcccccccf300330033003300c0c0c0c00c0c0c0c000333300003333cccccccc000000030300303303003038888888888888888033003300330033
  | 0, 1 => 0xcc44cc4488008801111111111111111cccc00000000cccc303030303030303c0c0c0c0c0c0c0c2222222200001111cccc0000cccc0002121212121212121
  | 0, 2 => 0x444444448888888b3333333330033000088008844cc44cf230220032302200c4c4c4c4c4c4c4c70303131303031318888444488884447301330133013301
  | 0, 3 => 0xcccccccc00033113311330022008c048c048c048c06200220022002200c0c0c0c0c0c00002301230122002200cc00cc00cc44cc46222222211111111
  | 0, 4 => 0xcc008800cc008803311331133112200ccc4ccc488008803333333333330000ccc0ccc0ccc0ccc30300000303000008888888888008803300331133003311
  | 0, 5 => 0x4444888844448889111111133332222cccccccccc448803311331133113311cc00cc0088008803030202030302020c800c800c800c803030303030303333
  | 0, 6 => 0x8800880088888802222323222223232c0c00000cccc0000000000000330033cccc0000c0c000033303330000000000404040404040407301330122002200
  | 0, 7 => 0xcccccccc8888888b333000000000000c8c88888cccc888b3003300333333000404040444444447333333333332222cc88cc88cc00cc00000111100001111
  | 0, 8 => 0xcc04cc44cc04cc47232222232322222ccccc0c0ccccc0c002200220022002200c8008800c8008b330333033303300000000000000cccf030000033333333
  | 0, 9 => 0xcc00cc00cc00cc440003333000000000c0c0c080c0c0c0b330330033303300888888880000000323232320000000044440000cccccccf330333033003300
  | 0, 10 => 0xcccccccc0000ccce222000022220000cccc8888cccc8889111333311113333ccccccccc0c0c0c30303030000000008888888880808083333333333110000
  | 0, 11 => 0xccc00000ccc00003333000022220000c8c8c8c8c8c8c8ca02020202020202004040404cccccccf3003300330022008888888888cc88cf030202030300000
  | 0, 12 => 0xcccc0c0ccccc000000003030000030388888888cccc888a200220033002200c0c0c0c0cccccccc000000030303030cc44cc44cc40cc43333330033333300
  | 0, 13 => 0xcccccccc444400033331111333311114444000044440002200330022003300888888880000888a2002200000022000000000000004447311331133003300
  | 0, 14 => 0xcccccc033003300000033008888888888880002200330022002200080808080808080b333222222222222c4c4c4c4c0c0c0c3030302030303020
  | 0, 15 => 0xc0c0c0c0c0c0c033113311331133008888cccc00000003331333133003300000000008888888b0303030303030008888888888888803300330033333333
  | 1, 0 => 0xc0c8c0c80088008b330331033303310c4c44444c4c44444000000011111111008800cc008800cc033003300220022cc44cc00cc44cc03232323230303030
  | 1, 1 => 0xcc448800cc448803131313111111111000c000c00cc00cf333323233333232c8c80000c8c80003232323232322222cccc0000cccccccc000000033330000
  | 1, 2 => 0xc8c8c8c88888888b200320022002200cc00cc00cc04cc06200220033113311cc00c800cc00c803333333330300000ccccccccc8c8888a222222220200000
  | 1, 3 => 0xc0c00000cccd11111110000000000cc00cc00cc008b03030303000300044444444cccc444733333333232323288008800cc00cc03030303030302020
  | 1, 4 => 0xc0c00000c0c0001111111110101010c8008800c8008800000000003030303cc44cc00cc00cc0222222222220222088888888cccccccf322000033220000
  | 1, 5 => 0xcc00cc00c800c80320032002200224444444444004403333333333300000c8c8c8c8c8c80000003003300030033c0c0ccccc0c0cccc000303000003030
  | 1, 6 => 0xc0ccccc03300220022002244444444cccccccf232323222002200cccccccc44444445111111111110000c0c00080c0c00083301330133113311
  | 1, 7 => 0xc8c8c8c8c800c800303020203030202000088880000888911011101110111040404040404040400011111000111114444444444cc44cc101111101011111
  | 1, 8 => 0xc0c0c0c0c0c0003230323022002200c8c88888c8c08803322332200000000cc40cc40cc40cc43333333333332200c4c4c4c400000000303030303030202
  | 1, 9 => 0x8888cccc8888cccf232222200000000cc440000cc440003030303030303131c840c840c840c8400220022003300338888888888808803333333331310000
  | 1, 10 => 0xc0c4c4c0c0c4c4c303020203030000cc44cc40cc44cc433333333030300000c0c0c0c0000000220022003200320000cc008800cc0088032003200320032
  | 1, 11 => 0xccc0cc00cccccc00000333333333333c8c88888c8008803333020233330202cc00880088008803030202030302000cc888888cccc8888303333300003333
  | 1, 12 => 0xcccccccc000088881010101030303034444444400004444000003300000033cccc0000cc00000303030003030300088888888888888cc303030303033333
  | 1, 13 => 0x4000444444447311331100000000000c000c000c000f0320022303200220404040400000003030303033333030000000008888cccc202020200000000
  | 1, 14 => 0x4444440044444402222333322222222c0c0c0c0c0c0c0cf3330202333300000000ccc00000ccc3131313131311111cc00cc00c800c802222222232323232
  | 1, 15 => 0xcc000000cccc0003333000033331111c0c0c0c080808082323222223232222ccc0ccc0cc40cc42222222222232223008c008c008c008f232222230300000
  | 2, 0 => 0xcccce222222222223333ccc8ccc88888888b03031313030333300cc00cc000000cf3003301330033010000cccc00008888000000033332222
  | 2, 1 => 0x88008800cccc8803232323232323030cc00cc00cc88cc0330033000000220088880000cccc0002222222223232323ccc4cc00ccc4cc03300331133113311
  | 2, 2 => 0x88088808880088000330032003300328800cc448800cc47010301030103010c0c0c0c4c0c0c0c72323232333333338880888088008803332333233003300
  | 2, 3 => 0xccccc0c000000003333222200000000cccc0000444400022202200222022008800c8008800c8011111111111011104444444444444403332222233322222
  | 2, 4 => 0x44440000cccf3332020333320200044004400440046222000022222222c4c40000c4c40002222202022222020cccccccccccccc03333333320202020
  | 2, 5 => 0xccccc0c0cccc0003322332233223322ccccccccccccc0c0000000000030003cccccc88cccccc8a222220022222200cccc8888cccc0003332330033323300
  | 2, 6 => 0x4040407333303030303030ccc8cc88ccc8cc8b300333333003333cc80cc80cc80cc82200220022222222cc88cc00cc88cc03300330033033303
  | 2, 7 => 0xcccccc0000000003303330333003300c0c0c8c8c0c0c8cb333333033333300cccc0000cccc00cf332333233223322ccccccc0ccccccc3333332233333300
  | 2, 8 => 0xcccccccccc88cc8b333333300001111ccccccc0c0c0c0c33333333222200000000004400000047333333333303300cccccccc000000cc303030303000300
  | 2, 9 => 0xccc8ccc0ccc8ccc3332333233323332cccc8880cccc88833333333333033300000888800000000000000011113333cccc0088cccc008b333333033303330
  | 2, 10 => 0xc4c4c0c0c4c4c0c2220222022202220cccccc888888888b333330033003300cccc0000ccccc0c3232303032323030ccccc8c8ccccc0c3333111133330000
  | 2, 11 => 0xccccccccc8c80000000332200003322cccccc88cc88cc8b0300000303030300c0c0c000c0c0c03300333300000000ccccccc8cccccccb303330033033300
  | 2, 12 => 0xccccccccccccccc0000333300003300cccccccc40404040000000000110011ccccc8c8c8c8c8cb232320032323200cccccccccccc8083232323032323230
  | 2, 13 => 0xc0f333333302020202cccccccccc80cc80000000032323232ccccccccc8c8c0c3333333333333322cccc444400000000000000033333030
  | 2, 14 => 0xc8c8c8c8c8c0c8c0303030302020202cccc8888cc88888b332333230303030ccccc8c8cccc888b333222232322222880088888800888a323232322222222
  | 2, 15 => 0x80808080c0c0c0c0000010100000101cccc8888cc00880000000002020202000000000ccc0ccc3030303010101010cc00cc00ccc0ccc3333333322222200
  | 3, 0 => 0xcccccccc0000c0c3300332233003322ccc8ccc8ccc0ccc3333330022222200ccccccc0cccc00011111010111110100000cccc0000c0c3300330033003333
  | 3, 1 => 0xc0c8c0c8c0c8c0c83020302030203020000444444444447333330033303300000000cc00cc00cf030303032323232c000c000c0c0c0c0001000100010001
  | 3, 2 => 0xc8c80000c8cb030303031313131c0c0ccccc0c0c0c30303333000000000000000c0000000f300333333003300ccccc8c8c0c0c0c3333222233332200
  | 3, 3 => 0xcccccc00cc88cc03030303330303033cccccccccc88cc00000000000000033cccc0000cccc888b030303030333033808088888080888b020302030203020
  | 3, 4 => 0xcccccccccc880003333101033331010cccccc88cc00cc03333333300220022cccccccc88808883030101030301010cc00cc00cc88cc8b333332233330000
  | 3, 5 => 0xccccc8c88888888b333332033333320ccccccccccc8cccb33322223333202044440000000000033330000333303030000000088880002020202022222222
  | 3, 6 => 0xcccccc00c0c0c003300333033003330cccccccc04040407302330233023302ccccccccccccc8c8000000013131313cccc0404cccc0407333222230302020
  | 3, 7 => 0x8888000000000002222223322222233ccccc8c8cccc0003333333322222020ccccccc0cc00cc00000000033223322
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x48182e0c40b0241e0b40183c160440483c160740182416154018242813401818241140182420084018241e0b406818160e406818020c404818160a40181810044048181007403014020440180802004
  | 4, 0, 1 => 0x6818160140482c301c4048180a0e41208c4421401880161140302c1c1f4018243c0b401818220c40682c0200404818300c401824261d40682c021c4068183601401824161a403008020740486416184
  | 4, 0, 2 => 0x182410004048140200405804001f4018245208406818500140182c2200401818040e4018243808404814021c40189c16114018244c0b40482c3000405804381f4018241e0c40182c221c4018244a0b4
  | 4, 0, 3 => 0x302c2207401824600b40302c5e07404818162e40302c3004401808021c4018181611404818161840302c2e04416824580b4048ac161840181854114
  | 5, 0, 0 => 0x18240c280728240c0b2003947e03048b016a241f0b016015048187a0b03a824780b0081d40609058ec00a3a048e40c0b50181816111c282416011b81d4060b1b07008a03058d402005048c816011a2890660b0087142c091902c1ca030489c16315
  | 5, 0, 1 => 0x182c383102280c124f058054120b0e0c40ea090302c424e5018240c0126a8fc124c0592d47e092502c00a090302c1c4952402c020403a80c160122011406092391816a4511004000750482c024403a80c120b0090d406092106c1ca3e030a002415
  | 5, 0, 2 => 0x48a8021c03a8e8bc060592d4125d0e1700ea030482c385b501824580e0628e8125a0592d406090316418a0605838080751f8240c5825a818020c0201d4ae0b008009ca031382cac3852a818165403a94c125228871406092507018a50048b0160e5
  | 5, 0, 3 => 0x12024460b10a80c1656000e1412062e8a80ea53049480244504818164b34a8e80c0b25811406680583808a093402c1c0750199c16010e280c4401001994120b329900ea06318040862501824c20b00a80c54010e011406602f82c1ca032e870b8045
  | 5, 0, 4 => 0x1e02c020403a8fc12231c82d4743e0302ceaa0304870b83152a818165603a82c6a010001d4061c061cc08a0305804e804504870187303a824980b0081d40672048b016a03049c4161c504818e00103a9bcdc06059b54120b009b00ea03059acd4045
  | 5, 0, 5 => 0x1974525c0228244e2a0081d4125d149700ea161f824580b504818b00103a82c02440201d406093e02c1ca091602c0e7b5018240c7a3ca824f00b009dd4a6062903808a3f018b016045018240c1b10a8fc122c0581d448330580400a093b02c02075
  | 5, 0, 6 => 0x1824020c41280c1214058394066e04a0416a03048ad000b51f8240c1b25a80c1206009fd406090802c1ca0605884084e501824200106280c1206150c5406550591008a03049f8160e52a824164403a8240c0b3e839448092d02c96a03138a802045
  | 5, 0, 7 => 0x18250e0b00a80c0c8505811406094302c1ca090321416075018b01c0c022824580e0601d406230588408a031597416045120f8520b00a824460b1081d448090306c42a090302c42845120f84e0b00a824565d0581d406090583906a030482c1c825
  | 5, 0, 8 => 0x18191c0b02280c0c2a2b0e147e091592816a03048b11e0b5048191c0b03a80c120b072354062c0580408a034622c161c5048b0160103a80c540100011406091497062a032e97000045048a8020003a8240c8a0581d4125d2e0000ea890302cca885
  | 5, 0, 9 => 0x1824560b18a82c026c0201d406090580528a034982c0204501824520e06280c12270703141293058040ea030491816445019140c2210a824320b25a11406670580400a6f04818160e5490240c0b072a44120605a4140655048b016a090318c36015
  | 5, 0, 10 => 0x1f9140c2225a80c12234e0854120605a6c0ea9a04818a451501824b831002a24123c058054060b00a6408a760580408075018240c1207280006090782d07e090326096a034ba581604504a5d2c0b03a93016010201d406094a82c02a240318c44015
  | 5, 0, 11 => 0x49024160122280c12a3058394066e4082cdaa0304819440c50482d421c3da8907c06059e54a6091614802a5550018160750181816014fa80c121c4f0314061c0703008a06059f41c045048701c0c03a80c12060586140609058053aa030302d36045
  | 5, 0, 12 => 0x4819300103a80caa2c058115240905a4038a030482c1caa52a824580b03a80d52010e2a140667030054ea090302cd641501a94160102280c120b0e2994580b008100ea095282c020751f82c961c02280c12970591140c520081148a030488024015
  | 5, 0, 13 => 0x4818960c42280c12b100911406060595070a030482c8884501825609705a80c12460590d40609058055ea030302d5a04537818160e02280c129705ab9524060583808a090302d5a075560240c0b07280caa560e03140003030080280304aac161c5
  | 5, 0, 14 => 0x1824581b072824469c0081d4120605ad508a060d80408075018240cb405a80c126805ab5416014c8100eab30481816b2501818240e02280c4e0b00811412060586096a0304850164b50182450010e2824164000871512060583910a890300418885
  | 5, 0, 15 => 0x12024161c5aa8907c2b058055660605a7808a032a89cac0c5018240c7a10a80c122c2302d40609030a842a03070300004504838180003a81816014f81d406094082c1ca0304819720c512024961c06280c120b0e2e140c0b008116ea030482c02b65
  | 5, 1, 0 => 0x1f8240c2a25a9540c8b0581d4065503048aca240302c021f501824580b5e2a24780b00a214060609aec08a030302cac3850481826bb03a80c12a505ae1406095087018a030489c960c5018240c0500aacc06093402d4120b50800f6a030481816ba5
  | 5, 1, 1 => 0x1824560e06280c12130e0c5406096082c38a035480400a850182416441c280c0c0b1d81147e090308418a3f0592c00045018240c0160280c12780588547e09032fc16a090302c76075018240c0e5f2acc126805a79566090302d42a030591008bd5
  | 5, 1, 2 => 0x49024580b00aa4812063180547ec40302c08a03228b0440e51f818940b02280c12c305839406090d8701ca030302cf204504818167903a80c1219058394064b0e03008a090592c3841501954ac0c002824961c0601d406090c80418ac20481816215
  | 5, 1, 3 => 0x1a04160e022825020b0701d56603048b018a0304908160e50482cfa010e280cdc0636831406091400400a0905900020050182c38b50228a416010201d4a6520087008a27058040807501824589705a824161c5a81d406090331416a6f048b016015
  | 5, 1, 4 => 0x1824160e6528240c650601d406092c12c38a241f018162150302cac3803a80c124c05b25412a10e0300eac804818160e5120f80c0e0628240c7a0081d40c22009980ea03048181cc7501824580b42280cce0607031406096302c1ca030482d70005
  | 5, 1, 5 => 0x4b0c160e03a80c121c539cd406096702c38a090c82c1c075280240c0b07280d4006058e14a6090301402a0330334160e51d0240c0b10a80c1248058394120b258709ca6f0482c021c501824462210a80c12066600540645110701ca0304b2c160e5
  | 5, 1, 6 => 0x1824160e6828fc0609061114a6520080008a030480418d0501918161c02280c12750e03141246058700ea3e0302c1c4150182d9e1c5ea80c0c0b0895947c060083082a03048181c0c5048ac160103a80c121b07001406090900438a036182c1c045
  | 5, 1, 7 => 0x1825001c062824580b03a11406091182d72a03048b0163851f8ac164b02280c12510e031406090782c1ca0905805a4075019540c565f2824167d008014123c059940ea030482c1cd1501824020c68a82cfa010e0114062c058117aa0304b394a0b5
  | 5, 1, 8 => 0x1824640b10a80c122005839406091000418a03048ac960c5018240c016b280c12d50583947e09032d418a03048b0540e501974380c022824ba1c0601d5a80903005a6a032329416045030a8020403a8248ca50581d40c5d2e0100ea241f16816015
  | 5, 1, 9 => 0x4920160e03a80c8a2207001406dc030054ea241f36c160150592c38042728252e0b0e01d406090336842a0304804184454902c021c022825b2060581d40c0b00b600ea03059ac3804501824780b0728240c016b81d406091384802a030486c961c5
  | 5, 1, 10 => 0x1582c020403a8240c017001d5be0b1a8040ea240302c1cde54482c021c442890121b258714120b2587108a0304818ba085018240cdd05a80c121c060c547e091182c42a0303170620453782416010028240c5c1881d406480583808a034b82c38045
  | 5, 1, 11 => 0x191816000228240c630718941246058000ea0d0302c024151238c0c0b07280c122a0e039406064582c70a030982c380450182d9e005ea82446e20081d41a3e0302c02a090982c38075018240c0b70a80c121200801406060703008a090303818075
  | 5, 1, 12 => 0x1824161c73280c120605b954066e1602c08a6e048b0160751f8240c0b0ba80c8a2225871474090312c18a03049a01c0c501824ba0b0ea80c580b020e1406090782d3ca032f82c02e45059f402000228907c0614005474030482c88a0304840ba5c5
  | 5, 1, 13 => 0x4818160174a824780b0701d406090599438a091e0041807537825020b07280c124c0583940c0b00b7882a240302c4204501880160e02280c120638039474090302d6aa3f0302c9604501824380c742a68124a058715ce060592c08a240302c44215
  | 5, 1, 14 => 0x18240c5807280c160e220114065505959a2ae30302c024150482c1c4403a80c166b00011406010611008a3f1c8181604504804184403a819d4220081d4483e1602c1ca090302d42215018251e0b00a8fc06091603142c091902c42a030480438be5
  | 5, 1, 15 => 0x1824580f05a80c122310831406097602c02a89058040088503038180403a824164b002114065a0580408a092d02c0207501824161c75a80d2e0b0001141297058000ea0304818500154902c020002294c12062908540609138a81ca032a82418445
  | 5, 2, 0 => 0x1824540e00280c122c008314060905885daa09620181684504818940b422a4412066702d406093082c1ca0605a84087b50302c420403a80c0c122b0e14483e0306c1ca0304818262a5048340c0b00a80caa20059594a0091602c02a090311854075
  | 5, 2, 1 => 0x182cd80e022890124a0587147e030484016a030302dca045120f8161c0728240c0b7281d4483e0087018a03048181031501b6c1601022825b60b0081d40609008718ea0333804380c5018244e015f280c120605bbd406090302cb2a1604bb8160e5
  | 5, 2, 2 => 0x1818502200a80caa094782d406551515838a161902c0204501824166500280cec0b07011406090817062a060580408e950482cca1c03a9540c560601d40655049a016a3f048181618501930160e022824980b0701d406680580408a065480550075
  | 5, 2, 3 => 0x302c02490228001a0605805006090803818a092106c0207501818500102281816400081141206140040ea03048a8961c50182436750e280c120b0e8c54060b0e1cc08a030489c940b51f018360120a824161c3981d47403048b016a03048057c005
  | 5, 2, 4 => 0x1824160141a80c120b00a094060654805e6a090302c02185018240cf20da80c940b0e011412062903948a092502c3807501bc41601022825e20b0081d4120b780700ea030302d7004501824200b00a8240c0b5c01d47c0b0087082a03049f816015
  | 5, 2, 5 => 0x182402c700280cce010600140609032b418a0304819300e5378240c0e06280caa271515940655048b018a602f82c0207501bd00c0106280c580b07011406060596408a091602c1c075018b0020c02282458010601d47e092587018a890481816215
  | 5, 2, 6 => 0x4818360e03a82416650001d40c0b7b12c08a0905a641c07504805320c03a80c12067a8054122b0592d08a241f02c1c005018252c0b1da825be0b0081d524090302c42a241f0041800529824940b0e280c12271512d47e090592d04a030486c02445
  | 5, 2, 7 => 0x18240c0b7d280c120b073e54a609161481ca0903118160751202c021c6f280c0c010627d47e09033e016a06140040807501824580b7ba82416013201d41206058396ea032a8a8ac005018240c1200a80c12234e039406060580422a030306c1c045
  | 5, 2, 8 => 0x182c028302280c160141011406451100488a090580504075018501601022824280b0081d406550484016a0931804386251f02c020020a94c12060d839406100580408a0304819f873504840160103a8e812060d92d566090327818a0304bec160e5
  | 5, 2, 9 => 0x120240c0b5128fc12062503148a06110380ea030481802085018240c790628240c0b3581d4060b00a3408afe04818164b50482c028d03a80c121311071406550302c5ea030302c6a0e51f824960c0028e8120b2587153409033f496a2c0583808075
  | 5, 2, 10 => 0x481816a180280c120b0e2c9406290583808a030489c169e51d0240c9825a80c4e0b0701141229058380ea5304948380e5018a4020c0228244e0b0701d406270083008a03048716a0c5048a4020c03a981fe0b0081d41227008300ea3f04b100c0c5
  | 5, 2, 11 => 0x1824581b00a8e812270592d40c46058100ea030481a080150302d9ebd03a80c120b00c0d406090587402a0304a041c0c501826040b00a8240c0b25c05406550302c22a03030480204504818240103a8240c0b25a114ae06058389ca03048ac940b5
  | 5, 2, 12 => 0x1824540168a8240c0b5101d41206058060ea241f06c021c50182417060e280c125d2e34140609031e81ca03058713c04512024164b0e2824161c4f01d4060611038cca0b0e03808075048e40c0b422890160100379407050302c08a010e03008075
  | 5, 2, 13 => 0x1824402a00a80c120b85071448090302d72a2419818160e51d024164b00280c12b0058ed400090302c2e80304c24160e50302c6a0e03a80c120b5087140c35008300ea09318040062501826100b00a80c0c0b510114066e0302d9ea030315818385
  | 5, 2, 14 => 0x1824580b56a9bc122c058394483e2e82c38a92048b0160e501c3016010228192e0b0201d474090312816a241f01802c752a82cac1c03a9540c0b8581d412060d80548a0305805540450482c02aa03a818166b0201d40667030058ea030481802be5
  | 5, 2, 15 => 0x182c030302282416018181d47e091592c18a060592c09015018248e0b00a94c120629289406098702c38a060592c0884529824a40e00280c8a2c11005406091500488a240489c164b501824320b00a8261a0b0081d406200595870a3a04b100c0b5
  | 5, 3, 0 => 0x830000403aa4812060d839412520087148a030302d720451202c961c0228240c0b5c81d41281058040ea090318c02b7501818540e0228cc0c0b0090541206150380ea030489c16a151202c444b0e28240c8a0d81d40c3d058d40ea3f04864164b5
  | 5, 3, 1 => 0x182d421c02280c4e0b258114483e059d438a091382c960751d0240c2a25a80c12060735d4066e049a016a241f018160e52a89c165603a80c120b00c3d4483e0d80400a030481802c750199c0c0b07282c1c000201d448161188802a574481816015
  | 5, 3, 2 => 0x1f8181621022800120605861006092402c42a03030057c0450182c03110228240c015f01d4120b00c440ea3f018241e0b504818166503a80c120b00b29448b3048b016a3f04c400c0b537824161c072a48120b0e039406090302c22a3f0182416d05
  | 5, 3, 3 => 0x1864160102280c122b05a794aa0b2b0000ea0001818162f4018ac160e022824320b0081d4060903039c0a030483c0c0b5048ac160e03a80c560106011406090304d70a030488e280e5018240d1300a82456010601d406091182cf2a0304c48161c5
  | 5, 3, 4 => 0x489c16a103a9b80c0b3681d474091582c96a030482c02d050182416018b28240c0b0c21147c060580482a030482c031550182446e207280caa09151114120b008716ea030484c380c50186c021c022825860b0081d4121b008700ea0b2587008075
  | 5, 3, 5 => 0x33818020c03a8258c0b0081d406090345c18a3f04818960c55980c580b02280c120f05805566091602c0ea0337024580c501a58160102280c120b00b455340903128b8a9104818164b504a58160103a80c1a060580541242058040ea241f02c02445
  | 5, 3, 6 => 0x5a84380403a80c120b0e0ed406091002c02a03058d4021c504c600c0b03a80c122c150054120b00c3c0ea03048183679501955160b0e280c0c0163811406094002c38a09030058e075049480200522890120610831400030302c228036302c02045
  | 5, 3, 7 => 0x1816010fa1540c2a2b01d448094002c38a0903175fa0751f824940b0e280c12062304d48a22008700ea0605994080751202416510e280c120605c654de090583800a920482c1c0050482c02ca03a80c120e061114480d0302c02a3f048e40c0c5
  | 5, 3, 8 => 0x1824160157280ce4090591141206008300ea030489d000b50186c020002280c0c2106011412060588482a090d8040007504819420c3da80c16018d81141206108300ea030491c16b852b82c021c27280c120605c69448091582c96a090302cfa385
  | 5, 3, 9 => 0x182cea1c022891c606058854060b00c7008a09059d4380750000c12060420240c0500a914120b00c700ea0313974160450482c02005ba80c12b005805406060583808a091397416075000240c0500a00caa8b1482d41206058380ea032a89d160b5
  | 5, 3, 10 => 0x124740c0b07282416510e01d4060905994c8a0304be0161c50182c02d102280caa0905b41524090592c38a09059100e7b50482c02d103a80c12067e8c54062200870cca3f0182c880451f824164403a80c160168011406091582d42a0905805a0075
  | 5, 3, 11 => 0x1955160b0028240c0b073a547e0605ad408a5d05870080751d4780c0b2b280d000b0e011406065483950a094002c380751f824942905a8e812060592d406093402c1ca030595838385490240c0b64a80c1268008314060b2887008a3f0312c18045
  | 5, 3, 12 => 0xc400b008114062b0592c08a091002c0207501824980b10a80c128f0583940655048b054a0b1a80438075
  | 6, 0, 0 => 0x24780b0081d406dc04818020c60000caa06059594a60304804380c6120247c0b0087181206058064407601824160e4f001a420304818162160181816013a8118060b00870b80460000c121c061cd6400304818160e601a240c0b008118120605804ea0760482c021c2e01d8071f04818160e6
  | 6, 0, 1 => 0x481816012881d80609033e0160161200c12010600181206008300e8860481816019201d8065505804380460014c1206290394066004818e00162a82416010e01d8003f01824580b5018259a0605839806090348c160e6490240c0b0092d82c8904818160162980c120b0e039806550481816756
  | 6, 0, 2 => 0x2a8240c0b2b01d8000304974525c50181816012b0e1806602a818165660302c02de0201d806092e928161c60000c160122011406091002c0238601825860605839800090580488075018181601288118060978974160161200c120b0700181206058380e8860302c02560201d806600493016016
  | 6, 0, 3 => 0x29a241206058058065504819000b60317416010201d806091f0a416016018247c2705805806064002c020460000caa0905911524030302c020465600c120605805812064002c0207604818162a0081d81206058054e07601954120605945806090300418c76490240c0b0081d800030489c54015
  | 6, 0, 4 => 0x18020c0201d412a00302c02076018240c0b25a1180655048181725601826500605805806090302c0327612024f0060580582c03048192e0b6019540c5d0581180606058064a04601824585d058398aa09031741607601c98120b0080181206058064a0760b2481206058058071e0482c02006
  | 6, 0, 5 => 0x1824024b06001806099701854016968240c0b0081d806096182c020e6018240c0b00cb1800241f018360150182416010e13980003048190a0b50000c122c07031400030488c1621501cac120605ca98000605838080752b80c12060583980003048acba0b501ca4120b0080180606058d802046
  | 6, 0, 6 => 0x182660060580580003048191c0b501818160e020e18064504804180061200c120b25871806090318c02a4601cbc120b0087180003048b016015120fc7c0605805806091181816a260000c122a008014063e05804380460000c125d2e0014123e058043807601a30aa0605959a5a030302c02046
  | 6, 0, 7 => 0x182416cf00871813310302c02076298240c52009458060903128020c601824160e0001d806091602c4401601818160118811806551382c0204601824160100105806090318c4401601914120b0700181206058046207601824020c0001d8aa091382c02076018248c0b008718123c058040e886
  | 6, 0, 8 => 0x1824580b00811807330302c020460195413310302d8066e04818169e601980122c05805813330302c0207601824580b009b58066e0302c1c04601819520b070118dc090302c1c0760481816019901d800241f02c021c50182588060083180655048181631601cc40c0b008118060903128160e6
  | 6, 0, 9 => 0x18248ca505805806062e804b804604818ba012e01d806091602e280160000c12974b02d406090302c033761200c12064506d800032602c0204501cd8120b00871800092602c020754481816010201d806099a8188c0b60b00c120605a898000305804d80450182402560e031a68060580408076
  | 6, 0, 10 => 0x195412061500587e03048181c0c601824ba0b0e039800033b02c02045018240c0b50a1187e031582c020460195412062e9718060b00970000461f824560b0081d806092e804380c60482c025c0001da42030302c02046019e00c0b008118060924018160e6908240c0b0081d800550302cac075
  | 6, 0, 11 => 0x9694c1206290058071e04818540160481816015401d8065505804000466a00c1206058058a6030481816a262a82416010001d8073b04818160162980c120b0700180609081741601601ce41206058398a603048041800601826744805805848091f02c0200601ce4120600831807380481816016
  | 6, 0, 12 => 0x4818020c3981d8073c048181601601824bc0b0087180609031c416016018240c0b258e1800032aa800c0b50198012060d805806450482c961c6018240c0b29085806550302cac3861f80c120605805806060592c08bd60000c121c070315ce0304818160164d00c125d0587187e030481816216
  | 6, 0, 13 => 0x1cfc120605839806090300419406000240c5200a914073f04818020c6018267c06058058065504818187362b80c0c0b0701180609034f416016018240c012e0c5806090580438a4601a301293058058ae090302c0241601824900b008398060600830e6046018240c0b07189806094b82c021c6
  | 6, 0, 14 => 0x120240c0b009ed800031602c0204530024460b0081d812067502c02076018240c0107031800091602c02075000fc120b258714065504cb80c2a601cac1206150058060905804004e6a100c124c058058060905804184460182416010e1b5a820304818160160182c021c02139848721f01816016
  | 6, 0, 15 => 0x2481206058394072f0482c02006018240c5d05af5800032a824580b504819160b0081d812063188802076018f8160100011848030486c021c601824ba290583980609058043884601954122b058058123e0580400076018240c0b00d0d806601182c0204601824ba29008318a6030482c961c6
  | 6, 1, 0 => 0x1d14120605805a8803048181601601818160e06011848031f018020c60182416cf008018120605838180760199c0c010634d9340304818160e6120fa5c0605805806092302c020060b00c120605ae59340304818020c60000c120605ab54006f04818160e50182d9e010e011806099a02c02e46
  | 6, 1, 1 => 0x2a8240c2a0081d800090580532075a300c120605805807360482c020063c01816010201d848030490816016018240256060018062303088020461f80c125a05805806090087018a7601a30120b008718060903174168460488c0c220081d8de090302c1c6d61200c7c0605839800241f02c02005
  | 6, 1, 2 => 0x120240c0b00885806092e82c1c0061d00c120605839800030306c0204501824ba01060018068c0322c16016a380c1206058398740304818020c6000240c1b0081d406720481816016018240c0b3281d806090580438886a380c12060083188a090308802076019540c2a00811806602281844016
  | 6, 1, 3 => 0x1f80c0c0b00811806091482c02046018244606548058480304974161c604818160e5d81d806091382c020461f8240c0b0081d806091f0ac16016018265c0607031807490482c024467380c0c0b00811806093c02c023460302c02045401d800090302c02b7501d20120605805848030481802c76
  | 6, 1, 4 => 0x1a308a0611005806092f02c020060181a7a0b00811800b304818169e504818160e039898060605804094b601825dc0605839806090302c034a601954120600b5d848551f01816016018181601021ed82c3f04818162160000c120e0600141206058040e7b60182458cd05805806060583976046
  | 6, 1, 5 => 0x1a301227058058120b00870080761200c12480580580609a7018020c601824200b008c5800030481826bb5018240c0b0734d806090580400a460182c021c022f5a980304818160e601d341206058058063e0302c024160182c44010e011806094b82c02006a600c1206008318120b1100438076
  | 6, 1, 6 => 0x18240c0b0727980609a7818160161d478120605805806090302d38216018240c014f03180609030a016016019c8132e0302d806060083818046018241601368018120600838180760182416010e0e18060b00800084e601a3012290580580609a7018160e60000caa064582d406098801816016
  | 6, 1, 7 => 0x481816011081d8060926018160e601818ba0b022f581206a902c02076018240c0b2b0e1806095482c021c60000c1206058ed406090325c163b6000fc120b2580140655048181c0c601824d00605805800030302c6a0151f80c12062583180751048181601601824ba0b25871807500481816016
  | 6, 1, 8 => 0x1200c1206058398132e0302c0e7b601954120605885800030492c380c501824ba0b0e01d806060580408f361200c1206008318064504974161c61f80e5c0605811806320302c02046a98240c0b0081d87e0997018160761200c121b00801806060580442046018241601002118120605a84027b6
  | 6, 1, 9 => 0xfc12c40302d4003f04818940b51200c120b3a8718065504818160160481816350081d800030481816795120240c010634d806090317416386a200c0c0b00811a40030482c021c6001140c220081d4a63f04818a4016120f80c0b009058060b6780400046a20240c0b0081d8071f0482c021c6
  | 6, 1, 10 => 0x1824580b008318120b008700e886019801206059e5806090304c440e6125507c0605805806090318c020c601824020c53801800031482c0204501a30120b00801800031382c020450000c120b0e2d5400091482c020750014c125200871400091382c02075019b812062e82d82d440481816016
  | 6, 1, 11 => 0x2980c125d05871807550481816016019540c012b03180609032ac16016490240c0b00a41806092602c020e6018241601002218072904818160161f95412060592d806090302c02a660015c0c0b00939406720302c020461f80c12f10580587e060580496046018240c63058398e4090302c02076
  | 6, 1, 12 => 0x18240c0b072c982c3f0302c02046048181601ab01d80c0b29004080760b00c12480580587e03048b0160e6018240c012583180c0b008100e7b6018244e0b008e1806091f0181c0c60188c0ca9008118000304a04160e51f81816010201d8a7440481816016019c812db05805806090302c1cf76
  | 6, 1, 13 => 0x18240c0b00905806091602c02bb6018245806008318064504818160e6018240c010601d806090355c160e6018240c0b7b005806094082c1c6d61fca412060592d8491e04818160160000c0c22009994000b00870080752b80c120b00871806091f0181621601824580b290398060605806ac046
  | 6, 1, 14 => 0x1200dc60605805812330302c02076018240c0b108d18060b1100400046018240c0b0d839848030482c0244601824720600831800030302cac3850482c44010001d8125f0302c02076019801206150058066004818ba5c601818020c6981182c0304818420c604818020c6981d806090302c1c076
  | 6, 1, 15 => 0x199c12060580580606058393c04604818169c0081d848090302c960e60001816350081d41206058393c0761d00caa0605959806552f01816016120240c01258318120b0080008076018240c0b00ae180609ac0181601601825000b258718065504968160160182c0200022f58066004818f4016
  | 6, 2, 0 => 0x2980c120605839848030300418046018240c010656d806095482c02006120240c010601d8075a0302c020460b0240c0b07279807590481816016019801333058058740304818164b60009066060580540655048188c2a601aa416010e011848030302c440e601824940b00871806090580400386
  | 6, 2, 1 => 0x9000c120b008018481604818160e601c7c120b0080180660049e016016018240ca10083187e03048188c0b601a301206150058481604818020c601a3012062e9718000304b0c160e5019540c0b008118aa090302c02076018240c0b2c805848030302c1c046120240c0b00ad5848090302c1c076
  | 6, 2, 2 => 0x4818c60b0701d8a6030482ca21c604818c6010601d806091e02c0207601ca40c0b11005a4c090302c02076298265c06290058071e0302c020461f80c120b0e03984954048181601604818175c0081d848090302c023461f80c12010e031806093402c1c9e601824bc2b05805806090302d420e6
  | 6, 2, 3 => 0x1f80c120b00a09806091582c020461214c12060083180609058048807601ca40c0b008118120b008000e8861d09012060592da52090302c0207601914120b00911806090302dfa0e62980c12062903980053049480200501824ba0b2b0718060905948380e601d741206058058000304918161c5
  | 6, 2, 4 => 0x1818164b07011812230302c1c07601824560b00a11abe03048181601604818164b0701d80623030041804601818024b060118120605804964160488c0c010601d8060605804095e604818024b0601d806090801816016018240c13008c587e0304818ba0c6000fc122b0592d4485304818160e6
  | 6, 2, 5 => 0x9701816010201d8000304974380c52b80c16010e01180003030a802045018249429058058060903580160160195412062583180003049194a0b50000c0c5d2e01140009030a8020751200c124c05805806090306c020e6448240c0b009ed806060588802416000240c5d2e01d406230302c1c046
  | 6, 2, 6 => 0x1818160e0201d806559701816046048b00c0b0701d8000b00800080752b80c120b0080180606058040841601cac0c0b008118aa099701816076019140c0b0701180606008300807604818160103905a56090302c020760181816f60081188a090302c1c0761200caa060595988a090300418076
  | 6, 2, 7 => 0x18247cdb058059243f04818160160b0240c0b009058060903588160161200c7c060d80582c09030041807601954120605ad58a6030482c0244601ce48a06110058a65504818a40160000cce06058054060605805da046018b00c0b070118120605805da0760181816015a811ac2030481816016
  | 6, 2, 8 => 0x1d8c1206058058000304a5c161c50302c025c0201d800920482c021c512059c60605805807540302c02046aa0240c0b0081d806060580408346018240c1205805800241f01816015018240c2a008e187e03048192e0b60b00c0c0b0701180609163b8160160b0240c0b0701d82c030300418046
  | 6, 2, 9 => 0x298240c0b0701d806090302c030061200c7c0b008718a603030041804601824980b0092d8a6090302c024160182c021c06011806092502c020060000c12062e0c54a60903004180761d00c12060d8058120b0087018076121807c06058058000304920160e5018240c0b07379934030482c021c6
  | 6, 2, 10 => 0x1954122c05839806092e82c02d06018240c0b071998c0093c02c020760481942010601d806600488c4401601824580b00a798062c058041c0462a81816010201d806551181816566048b016010701d8060903174160e6018240c0b00d918a6030302c1c04604819fe0b0081d806a90580400046
  | 6, 2, 11 => 0x1200c122c058059340304819fa016018240c580092d8480304819140b6019540c0b2b01d80003048181c0c5018240c0b072b5800031582c0204500024560b0081d47e0304818260b6b380c1206058058060971818160e601824980b0081d8120605a841c076018240c0b00d99aca0304818160e6
  | 6, 2, 12 => 0x18240c0e06011806fe04818160160198012060703180609059481c006018240c0e368318000304918160050b00caa0605959800030484c161c5019140c220083987e030482c1c006018265c062302d87e0304804180060b00c124c0580580609030a00241601818165407011874030482c021c6
  | 6, 2, 13 => 0x18240c0195031806090304c1c0c60000cdc091602d4a6032a818165665980c120600831806090302c420461f824f006058058060605804084e6018240c01539cd8120b008700e6261d00c12062e82d8120605805c80760198012237100581206058040f686018240c0b00a91806090302c44216
  | 6, 2, 14 => 0x48188c0b0081d8068904818020c60181816cf00af5806091f0b0160e62b80c160100011a5e090302c020760182416010e34d806099a018160e60302c0204039058003f04818164b50b0240c0b009398740304819300161f824bc060592d87c0605804080764d00c122905805848030302c02a86
  | 6, 2, 15 => 0x482c021c0701d806090302c030160195412062302d82c030488c16216018260a06058058120605b3c0207601824ba0b0091180609118b016016018188c0b0081187e090302c444b601a241206058398002404818162151200c12060d805806090314802a46018240c013a831806090302c02846
  | 6, 3, 0 => 0x1954120b0e0398060903174945c601824580b0081d806090302cb23461f80c120b258718065504804380c61f8240c0b2581180645048b016016b580c120605805ad403048181601601da41206058398060905804389e6018244639058058060b008701c0461f98012060592d848090302c02a46
  | 6, 3, 1 => 0x1980123205805800030482c1c4459b0240c0b0081d80606059581c046b700c120600831ada030481816016490265c06058058000304804184450481816560701d874030489c16016000fc12390302d406092e82c38316018240c0b00db18a6090302c024e6018240c0128831812060095818076
  | 6, 3, 2 => 0x4d00c120b008018000304a5c1600504818ba010601d81206058040f0063780c1206058398060903200160e6018240c0b15039806090302c1ca764900c12060583982c03048b01601600248120b00801448b304818160e6018240c80008318068c0481816016018265c064b82d87e090302c96846
  | 6, 3, 3 => 0x1d00c1206059d5806090306c024b601818160102599848030322c16016018240c0bb8005848031f02c020060195412062e8318060903004192560182c020c00011806062e82c1c0460482c020c0001d93403048181651604818ba0b0701d806090302c036f601818ba01060118064504a4c16016
  | 6, 3, 4 => 0x1d00c120b00801800090302d427b5000240c0b1081d406090306c020769680c12060083180609033f0020c60181816013581180609970181684601dcc1206058058a603048b0160160000c0c0e06011406093182c021c612058122305805807720481816016000240c0e0601d4060605806e2046
  | 6, 3, 5 => 0x18240c0b00add80609408181601649154120605805806091f02c380e60000c0c0b00811406064b82c02046000240c0b0081d406091f004380c60302c024b0213980609ba01816016048192e0b0081d848031181844016049780c0b0081d800030302c420451200c12064c005a5a0304818160e6
  | 6, 3, 6 => 0x302c02042701d806090302c1c31601954122705839806099a93016016018181601022f580775048181601601980120b00d5981206058057a076018240c01060c5806550489c020c61200c8a0611005806090302c02be60195412064b82d806060580408a460b00c12060d80581206058040ea46
  | 6, 3, 7 => 0x1200c122905805806090302c023861200c1227058059660304818169e6019540c5d05959966030302c1c0460482c020003989806090300419766598240c0b0701d812060580408076019b8120607031848090306c024b6018240c4605ae18120605804da07604818160125a118060998818020c6
  | 6, 3, 8 => 0x1824160169801806090302c02776018240d77058858000304930160e51200c0c1b00811806060580408846448240c0b0701d848090306c020760000c0ca900aa141206058040e846448240c010601d80003049a01601501cd00c0b07011806550481824016000fc0c0b2581142c0605804084e6
  | 6, 3, 9 => 0x1205812060d805af00304818160160b0240c0b00a1187e03048ac020c601818160102405a420304818160e6018240d7705805806093c018160e6018240c2a00839806060982c020460302d9e010201d87e0304818167369080c120600831800032a818ac0c501824f00600831812060982c02076
  | 6, 3, 10 => 0x182416014f0019340304818ba5c60182c020e00011806092ea2c161c6298181601021398120b008380007604818160103db180016048c8160151200c1622008718120605b88020761f80c12190580582c031182c020460195412060982d87e03048ac160e61202416012587182c091182c02076
  | 6, 3, 11 => 0xa100c120605805800030481850015000240c0b20005448030580438046018240c0b072a1806dc04818160161202416010e01d8068c0302c0204601954120b0700181206008314e076460240c0b0081d8064503088024b61f80c120b2580180655048041800604de40c0b0081d800030482c38735
  | 6, 3, 12 => 0x2998012062900581206058040f7b6018240c0e061cd806090302c02c760b00c120605ab58064503088020760182416a1008718072e0302c08bd6018240c01063a184853048183601604818160103a218a6090314802a464d0240c4a05805806090302c02e66018240c0bbd039806090c81816016
  | 6, 3, 13 => 0x1824585d05805806090302c037e612480120605805806091482c020762980c125200871806091382c020761d00c1206150058077d0481816016018240c0b32805800030481816b850191412290580581206058040f7c60191412270580582c032281844016018265c06058e1812630580438076
  | 6, 3, 14 => 0x182c024b0e01180003048b0160e50000c1206059654120b0092c3807601980122300831806090302c1d8260000c122c0083147e0304974161c6018240c0b00e0580006058040807501827000605805848530482c021c62b80c0c0b009398120605806fe07601824c60b008018000304928161c5
  | 6, 3, 15 => 0x3001816010201d80784048181601601824580b11039806090322c160e69080dc60605805806550482c961c601e0c12060580580c0b008117a0760b00c12234e005800033017c16015018247c0b070018480304818167960302c44010201d806600488c160e601825265d05805806091f00418006
  | 6, 4, 0 => 0x18269c062e971806091182c032a601824580b070118060903005a6a76018181601020e1806600482c02ed60481816011c01d80660048b0160e62980c122905805806091602c1c6d62980c1227058058060b0087008076018270a06058058064505804380464d00c122b0580588a090580438076
  | 6, 4, 1 => 0x1d00c122b058058064504818440e601954120615039807860302c0204601ca4120b25871812780302c1c076019b80c0b00811806090302c420c601824580b8a0398060911818440e61f80c1248058058dc090302c02076049e00c010601d81206058040e77604819520b0081d87e0304818bafd6
  | 6, 4, 2 => 0x2982416010e01d8480305888020060302c440103a21848032f818160161200c12062e9719a80304818020c64880c1206058058480905804960060000c12060d8394120605e24020760182416010e379a40030302c02046018240c0b00e21b0e030302c0204601cf0124805805a40090302c02076
  | 6, 4, 3 => 0x1202416010001d87e0304974520b61f8240c0b258318060903004187b6018240c0b00e2d8060903628160160014c0c520081147e0304818160e6120f80c0b008398480304818f40161f80c12060083184803198181601601818160e022a182d2004818160162980c16010e011848030481854016
  | 6, 4, 4 => 0x481816650081d806099f018020c60b00c1206059e580609031199c0b60182416a100801806550489c164b6018240c7105839800090302cfa0151202588060580584809031281601601e301206058058120b50804380761200c16010001180c0b008100e8860182416010e199806098c01816016
  | 6, 4, 5 => 0x1824161c070118ae090302c0207601818160139811800030482c0282501824021c060118120605804e607601824161c071b580655030a8025662980c125200801806550481802be60000c121405805406099d018160160498c16010001d8060905888380e60198012062302d800030484016015
  | 6, 4, 6 => 0x18240d52058398060b0092c00046018240cbf058058120b0092c000761f80c125d05801874241f018160161f80c122b0592d806090302c034060000c580b07011400091602c1c0751214c120b00801806091181802a76019541206059cd80609030a8024b601818160102605806090306c02756
  | 6, 4, 7 => 0xc1206059ad4060903004198e6018244e5d05805a880304818020c6598240c0b00a118060911cc4160160000c120b00a35406550482c960061200c122b058058060919018160e6018240c2a0081d87f1e04818160161f80c132e030318060903174b8076018240c0b00e358060903004420c6
  | 6, 4, 8 => 0x32a416010201d82c0304818f401601818940b0081187e030482c02446001bc12060580540609c782c024460182c02000201d82c0304818540160481816f00081d8000322818440e50182440060580582c0304818ba5c601914160100011a880304818160e601a24120b0087188a090580400076
  | 6, 4, 9 => 0x195412c40302d80003048a4160e50000c122705839407900481816016124fc1206058058060903174172a6018241652009118066e0302c023860000c1229008315660304818ba0b60195412062502d806091e018160160000c122700831406c40302c0204601e40120605885934030481816016
  | 6, 4, 10 => 0xb00c133305805806094002c021c60182416010e29d924030482c021c60198012064b82d812480302c0207601954120b2b07180609244b816016019c81206058399246004818160160182c02560e0118067204818020c60482c02560e01da42030488c160161f8240c0125831812060580616076
  | 6, 4, 11 => 0x1f80c0c0b07011a72090302c020761224812060d80581206c502c020761f8240c0b0701d9343f04818164b69680c12060d80587e0303004180460197416010e011a8e0304818162161f8240c010601d8125d0580438076018241601003798000304818240151f80c134e0302d806480302c02046
  | 6, 4, 12 => 0x18181652070118060903174165160b0fc12060083181206059481c0760000c0c46058114a6090312816016000240c460581d47403048181601604818160e039ed8065504974161c62980c1601000118060916334160e60000c0c0b67af5407390302c020462982416010001d81206008300e7b6
  | 6, 4, 13 => 0x1824560b0081d800030482c389e501914122b0580580003058701c0450481816015d81d87e090302c023460482d42010001d80009058701c07501e441206058058060905804006660000c021c0601140006059f4020450000c13050302d4000900870180750b0fc120605839912090302c02886
  | 6, 4, 14 => 0x18240c0b678e18ae060580408076018246606058398060903654160161214c66060580580609058881c00601824be060583980606ca02c020461d0fc12060592d806090302c039360000c120605a89406090303818d36a38fc12060592da5a030482c021c6018272406058058065503175160b6
  | 6, 4, 15 => 0x1f8240c5d2502d806090302d380e601824d006058398065504818544b601d40120605839806090583800046018240c0e4f031a420304818360160182416010e0c58073f0302c0204601824020c000118060905838da00601954124805805806090302c03976a600c120605885806090365816016
  | 6, 5, 0 => 0xc0c0b358115120905804380761d00c132e0302d8125d1482c02076018181601cc81180606058041c0461200c1206070318120605e600207601dcc12064b82d81206058041c0761200c120600b81806091f174161c62980c122b0580587e032a818165660195412270595987e030493016016
  | 6, 5, 1 => 0x1200c120605885934090302c0207601a24120b00801800090325c16075018240d9a05805924090302c02b760000caa0b2b071400920302c0204501954125d1482d800ac04818160150195412272e82d8065504818160e6120f84606058058065504818020c601974520b00811800030482c02aa5
  | 6, 5, 2 => 0x120240c0b00b4d874032f0181601601c98120605839806550482c02d161f80c122c0302d8079b048181601601c781206058398494c04818160160302c020c0201d8740304968160161200c1206058058071e04818020c69680c8a06110058123c0302c020764d00c0c0b00811800030325c16045
  | 6, 5, 3 => 0x1954120b2b001806090304c44016018240c0b00e718060b009580004601ca4120605839800890302c02885120587c06058058120b00958000761f80c12390302d8072904818020c6000240c0b25a11474090302c024b601824d00b008398060905888961c6018240c0b07299806091602c1c0c6
  | 6, 5, 4 => 0x18240c0b009a5806090312c1c0c61d00c0c0b008118125d05804000760b00c122311005874090302c02076a380c0c0b00811806090367816016120fc12060592db3a030481816016a38240c0b0081d806090592c3804601825000b0080180609058054e0061f80c122b2e82d924030482c02006
  | 6, 5, 5 => 0x90120b25871448531f018160160000c1281058054132e0302c1c0761d0581206058058072e0300418046018240c0b00bdd8000304818540e504cb80c010601d8065504974160060195412200580580609008701873601824520b008c58079f04818160160197416010001180609118181c0c6
  | 6, 5, 6 => 0x18245806070318000300830000451f80c122c0580580609030056a0c6018240c0e0601d8065504cb80c0c601e480c0b00811800090083000075018247c060583980609030041841601cac120600831a88032a81816566018240c12008e180645048181c0c60000c120605ae54072e0302c1c046
  | 6, 5, 7 => 0x191412060588580c0b008100e626a1248120605805806091602ca4016018240c0b00ac98066e04818166d6018240c0bd1039806090302c1ced604e840c0b0081d807a004818160160000c160e000114a60903148020e600024160e0001d406090302c1c41601824580b072ed8072b04818160e6
  | 6, 5, 8 => 0xa600c0c0b008118075404818160e6a60240c0b0081d806090302c1c34601d5012060083180609ac018020c60181816010265d848090318c160164d14c12062900580609030041834601954120b00911a5a030482c020060000caa270595940606ca82c02046018240c0b1081d82c03048181c0c6
  | 6, 5, 9 => 0x120247c060583980609058701c0c61200cbc06058058074e0302c0204601818165c0701180609058046200604d380c0b0081d81206059701c0761200c125a0580587e0911818164b6018181601698118066704818020c6d180c120605805800030482d421c50000c12270592d406094582c021c6
  | 6, 5, 10 => 0x2a8240c010601d8060997018e00160181816014f011848090302c024b61f91412060592d800030481802be501824460b008859340304bc4160164880c12062302d80c0b00838080760000c120b00c454065504d380c0b601824565d05805b48030482c024462980c120607031800030481816655
  | 6, 5, 11 => 0xc122b0083142c090302c029e62980c120605885912090580400076019300c0b008118065504818169e6000fc1206058854124c0302c02076019540c0b0701187e03048183601601824992e05805806090302e0c0161f80c0c0b258118aa090302c1c076019540c010601180609160041c0c6
  | 6, 5, 12 => 0x120247206058058481604818162160000c121b00871400030592c38045cd8240c0b0081d800032a82cac00501914122200871800090592c380750000c121905805448030302c02046018240c0b00d6d80003048ac160e5120240c0b0081d80655048a8021c601e9412060580582c3f04818164b6
  | 6, 5, 13 => 0x18240c0106139806090300418e46a614c120629005806090302e140160195412062e8a9806063182c02046018240cc1058398a63f04818164b604818160103ea58120605807500761d15412060592d80609058701cbb6d380c120605805807a604818160e60182c021c022a1806091f02c02446
  | 6, 5, 14 => 0x1824020c398018123e0302c024160b0fc122305805806550493016016048f80c010601d800b301824580b52a81816012b01d84853048181601601954120638005806094ba5816016018240c0b07139806090c82c02846018240c0b0739180609458a416016a600c12064e0058000337018166d5
  | 6, 5, 15 => 0x1f8240c0b7e92d800030481802c75018240c4605839a5a0319818160160000cce06008314072f04818160e6018240c5d059ed8060605804960460000c12c6058054120605ad41c07648a48120605805a42030481816796018f80c0b0701187e0304818ba0b6120f80c5d058058123e0302c1c076
  | 6, 6, 0 => 0x18240c0b076ad8480304818500160181816010201d8060903174b8316048b00c0b0081d800241f018160e5018240d0e0580580609008701c0c6228240c0b0081d806090302d9e0e60182458ee05839800241f018020c5019563c0605959807aa04818160161f80c12064c0058065504818164b6
  | 6, 6, 1 => 0x1201816220092d812390302c0207601954122c0302d80609031581c0c604818161b0081d82c030302c4204601826a40b0087182c090302c420761f80c8a061100582c030482c035660002416a10e01d4480304908360160000c13180302d4485304818a4016018b00c0b00811806550489c54016
  | 6, 6, 2 => 0x1ca412062c005806099d0192e0b61201816012581180609031741c0c61f80c1229058058000322888021c51f80c122705805a88030482c021c6000240c0b3281d40655048e40c0b601824ba0b0e0118073604818160e601825160b00801806090302c1cbc601a240c0b00905806390302c02046
  | 6, 6, 3 => 0x1200c122c05839806720482c021c61201816010201d8072b2a818165662980c0c0b00811848160302c44016298240c0b0081d806099a81816016018240c5d05885a420304818f40161215412060592d800032a8185456501cac120638005806091602c1c9e601824160e06001848060588802076
  | 6, 6, 4 => 0xd680c120605805924090302c020e601a30125d05871800030486c020050181816a1008118000304818420c5120580c0b0081180655048b0160160191412220080187e030481816756120f80c0b009d5807ac04818160160198012480580580655048a80200601825c60605885806099701836016
  | 6, 6, 5 => 0x318c16010201d8060b0080008a860b0240c0b508058120b008700e7b60000c12272e82d406090300418a46000f80c0b009054120605804a80760000c120605839406090325c160e601954120605a8587e03058043804601824bc0605839806090302c02ad61f82416010e01d8de090302c020e6
  | 6, 6, 6 => 0xfc0609059114065504a4c160161f80c1206059458067204818ba0b60000c120b00b41406090300418bd62980c0c520081187e0903174164b601824160e5d8018120605bf4020760182ca4010e011800030482cea1c50482ca4010e01d806098e818160e6018240c0b07291800030482c031c5
  | 6, 6, 7 => 0x1824164b0e03187e0303174160460000c120b2887147f1f0481816016000fc12062583147e090317416076018240c0b0701196603048181c0c61214c0c0b0081182c5304818a40161f80c12064002d806090302c1c6d60000c120b00b45407ae048181601601818160e021398060600830084e6
  | 6, 6, 8 => 0x2a8240c0b2581d806091982c021c601ec01206058058480304818360e60000c128005871406090302c1c846018240c0b8a03981206059940e88601ce412061100587e030481817256018240c0106211807af04818160161181816010201d812062e82c0e7b60302c024b0201d806090087018d36
  | 6, 6, 9 => 0xc122b0592d406091f0b0160160b00c12230583980609058701c9e60b00c1223008318003f0481816b552281816010201d8060605b3c1c0460000cba0b0e011407b1048181601600024ba0b0e01d406550481836016019540c0b25811806090304c020c601824462c0583982c3f04818ba0b6
  | 6, 6, 10 => 0xc123c058054068c04818160e61200c12010e031a433f048181601601a3012060083182c060580408076968907c060580584803048188c0b601d50122305805806090302c03b2601824580b0701d806090302dc40e601824460b008d18060900838180060000c12200580540645048b0160e6
  | 6, 6, 11 => 0xb700c120605805a88030482c02006018240d7000831806090302c1c88601ce412067100587e030481816316d980c1206058058120605804ac0762980c12f1058058064597018440160b00c120b00bb5848030482c380e60b00c122c0583982c03048181659601826a40b00801806090303818a76
  | 6, 6, 12 => 0x1818ba0b00811812062e82c0207601ed80c0b008118a606058040807601c98120b00871806550322c16016018241622009118071e0482c021c63780c120605805806090320016016da80c120605805848b3048181601601827680600831800032402c0204500024900b0081d400032288802005
  | 6, 6, 13 => 0x1f80c12061500587e0304818ba5c6018240c1b00905806720482c020060302d42010201d806090302c023b604b8c0c0b0081d806090580488046000900c0b00b79407290482c021c60195412062e82d800032a818165450481816013301d8a603048b0160e601edc120605805800030482c38315
  | 6, 6, 14 => 0x481816220701d806090300418be6120240c0b0094587e09058040007601824024b0e0318060940818160e61f8240c800592d800030302c1c04504818020c03a91806550481930016000240c0b0701d4000303004180452a8240c0b5081d8060903118164b6908907c0605805800090300418075
  | 6, 6, 15 => 0x482ca4010001d84892048181601601818160e022f58060903118160769680c120605805800090318c026250482c0200039ed8002471818160150000c122a00871406090302df8016018240c0e060c587e09031281601601818162207011806060083008bd60000c125d0e17147e030580400046
  | 6, 7, 0 => 0x182416010e105806450482c380e6019800c0b0701180609008701807601824460b00b918060605838da0461200c12064b82d812060083008076300240c0b0701d8120605838da0760191412010e0318066003004180460182ca4010001184809032001601601914aa06110058c0090300418076
  | 6, 7, 1 => 0x1eec1206058058060900831a600604818160e03a118003a04818164b50000c12680583940655048a416016dd00c120605805807b90481816016018240c0b008c581206058040fb86018240c0b070e182c03048188c0b6018240c01060e180609058701c07604818160e0201d80606059f402046
  | 6, 7, 2 => 0x1825020b00839806090302f7801601824660b00801813340302c0207601c78122705805806090302c0376601818160195011806060982c1c0465980c0c0b0081181206058065407604818260b0701da98030481816a26018240ca905839966090302c020761f80c1206061cd8066e04818020c6
  | 6, 7, 3 => 0x65504818172a6
  | 7, 0, 0 => 0x19c8123e0302c02e16018240c0b00839e4203300240c0b00b80006550482c02006018240c0b008380ee032a8265c0605805c06450481816010738007e03048ac160160000c120b0097000c009080c12060580580000019540c0b2b280006093c018160160000c12062e804b8c030488c0c0b00839c000001824980b00a8e848030481816017
  | 7, 0, 1 => 0xc1206058077ac00018240c0b07031a98030488c0c0b00b80006090322c16016019563c090302c02e00018247c0b008018000330024460b00b0000003048b01601501cac132e0302c02f470b00c120605805c06091f4b80c0b00ba68a6030481816017018240c5d2502c02e53018240c0b00839c06550481816012e380006090300418736
  | 7, 0, 2 => 0x1200c8a090302c02e00018240c0b072ed8003f018240c0b00b0fc06092f018160170000c0c0b0081150c0395954120605805c48030488c0c0b00b89006090302c024b701954123e0302c02e000000c12060d80540003228240c2200b00006550481854016a605806090302c02e00049e00c0b0081d800030488c0c2200b00c134e1181816017
  | 7, 0, 3 => 0xc12060083818c9a018240c5d05805c060911818160125b800060905804380461f80c12060580508e0304818ba0b00839c066004818165200b800060905888021c61f80c12060580408e3f01980120605805c4816018240c0b00b89006090302c360171f80c12060588802e00018240c0b009eda9853018240c0b00b89006090302c02077
  | 7, 0, 4 => 0xfc12060580496c16018240c0b0081dc2c03228240c0b00b8000003228184401501d50123e0302c02e00a200c1206058058064504818160103b85806090302c024b7000fc06099701816c00018246406058058000304818160110b00006090354816016018244606058040ee0322824460605805c064504818160125b890a6030481816017
  | 7, 0, 5 => 0x18269c062e82c02e000000c16010e01142c53018240c0b00b800000905804380750000c120605806acc000b0fc120605805800030302ca40102300012060594802076000240c0b0081cf6c53018240c0b0081dc003f01818160102314c06450481816017000fc1206058040ec5301824460605805ca60304818160125b80006720481816016
  | 7, 0, 6 => 0x1824460605804ace032a8240c0b11005c06600481816012e3800065504818160160009006090302c1cc001200c1206008318000304818160e4f3090060903174160170000c120b0080008c0304cb80c0b00811c0003048cc0c0b00b000060905888020060000c125f0302c02c24018240c0b00959c000304818020c69b00c132e0302c44017
  | 7, 0, 7 => 0x60903174b8a00018244606058398000304818164b073000060911818020c60000c12060092c18c0304818ba0b0081dc064504818ba0b00b85806090302c025670000e52090302c02c030481816012b01dc060911818ba0b00b80c12062e82c024b70195412060580408e0330154120605805c0003930240c0b00b000071e0481816016
  | 7, 0, 8 => 0xc1206058056ac00018240c0b0701d800032a8265c0605b00d1855048181601700000120b008000ea00018240c0b0090580003958240c0b00b000064504818160e60000c1206008300ec00018247c060580580003228240c01063000072e0302c020460b00c12062e82c02e0004cb80c0b0081d80000018240c2a00a89006090302c02757
  | 7, 0, 9 => 0xc120b0087018c000181816012e011800090302c025c03b14c060903174160171f80c12060580418e0001d501206058058072b300240c0b00b80006090302c0234601980123e0302c02e000b00c12060583980016018240c0106314c06090302c025670b00c12e30302c02e00018240c0b00bb580003048b00c0b07300000030580400045
  | 7, 0, 10 => 0xe5e090302c02c3f018240c0b00839c00031f0181601023000123e0302c020769089006090302c02e00018240c0b009398000304818160172300caa090302c02387018240c800580496f2d1200c120605805c00032a818160102300006091602c020e6001541206058040ec002980c12060583980053018240c0106300048091f01816016
  | 7, 0, 11 => 0xc12062e80418c0304cb80c0b00831c00039b0240c0b00b00006090302cac0e60000c12060095818c000182416010e0399343f018240c0b00b80000241f018160150000c120605b3c02d2d01914120605805c06090317416012b380c120605948020e7018240c0b008109ce00018240c46058058a60304818160128b80cc0090302c02e47
  | 7, 0, 12 => 0xc12060580408c00018240c0b009b5800030302c020427300caa090302c020c70000c1206058057ac00018240c0b00a9180003048192e0b00b00006092f018160160000006090302c42b210b00c120605805c0000018240c0e062cb4a60304818160171d0fc06090302c02f471f80c120605805c00030482c020c003000060903174160e6
  | 7, 0, 13 => 0x9006090580438c00018240c010629d80003460240c0b00b09006090302ca40170000c120b0083800c241f80c120605805c001601824460b00b000060605b3c020460198012060580408e00018240c130580580024018240c1b00b00006090302c02846018240c0b008117ae03300240c0b11005c00001f8240c0b25a801660304818160e6
  | 7, 0, 14 => 0xc0c0b008117ac03048181601039edc00030302c4401023000120605888020761f80c1206058040ee000182416012587187e03228240c0b00b80000030302c02045000001206058040ea0304818ba0b008c5c06550481816010738fc060911818160171f80c12060580496f47018265c0605805c000304818160144300cc0090302dc4017
  | 7, 0, 15 => 0x48006090302c02c0001c7c120605805806091f018160107394c7e0304818160171d00caa090302c02e00019b812060580580609a74b80c0b00b8000609032a4160160b00c12060594802e00018240c0b008e1800030482c021c03b000120605804080760000c8a090580438c00019800c0b0081182c3f018240c0b00b800c0090302c02076
  | 7, 1, 0 => 0x1914132e0302c02e0001824160125801848032a8240c0b00b8000003048b0160e5000000c0b008100ea002b80c1206058058000304818160139b09006090302c025c7018240c5d4582c02e16018240c0b00885c7e030481816fd00b80048030482c02006000240c0b0081d10c000014c1206290054480304cb80c0b00b800a6030482c021c6
  | 7, 1, 1 => 0xc125d0580438c53018265c0605805c066004818160106380caa091181816017018240c0b009700ee032a8240c0b0092dc0003049200c0b00b000060905804ac1c61f80c12062e82c02e000182588060580580003032a41601023000060903128160161f80c120605804ace000182416010001d8000322824160100300c132e0302c02077
  | 7, 1, 2 => 0x1ce4c0090302c02e000000c120b0e0394a603048cc0c0b00b800000304804380c50000c1206059481cc032a8240c0b0081dc0000018240c4605a80c8a5504818160170b00c120605804b8e002980c120b008018480304818160120b800073904818160160b00c120605a7002e001f80c12060583984803048f80c0b00b8007e0304818020c6
  | 7, 1, 3 => 0x18240c0b00838dae004d00c12060580580000018240c9705a85806091f018160170000124090302c02a0304818162200839c000304974520b00b00006090302c020e6019827e090302c02e03048f8460605805ca6032a8240c0b00b800073f04818160160015c06060580408d44018240c0b00959c2c032a8240c0b00b80e52090302c024b7
  | 7, 1, 4 => 0x6090583800a000000c1201060014000304cb80c0b073000060997018020c60000c125d0580400c001d00c12060580580147018240c0b00b00c132e03174160172980c123e0302c02e16018240c0b008d1c00030482c025600300048031f01816016018240c0b0083808e0001818160106011800090302c020c03b00cc0090302c020e7
  | 7, 1, 5 => 0x6090592c38a001200c12060580580003049300c0b00b000065504818160e6000fc06090302c96c0001954120600831800030481816014f30000606058041c046000240c0b008380ec00018269c06058058000304818165c07300caa0903174160170000c120605805a6c00a600c120605805806550481816012b38001206058040e626
  | 7, 1, 6 => 0x18240c0b0092c08e032a8240c0b15005c066004818160125b800060916018160160000c1206058040ec0001914120605805806090302c440125b80006090302c024b60000c123e0302c1cc00018247c0600831800032a81816012b300c123e03174160170000c12063182c02c24018240c0b00811c4803300240c0b00b89006090302c44017
  | 7, 1, 7 => 0x1f80c12060594802e53018240c0b00a91c002401818160102300048090302c020760014c06090302c02c16018240c0b00811c002401818162200b00048090302c024b6018240c0b008100ee16018240c0b11005c066004818160103b80cc04504818160170000c12390302c02c030481816220081dc0016018240c0b10b00c12230302c02047
  | 7, 1, 8 => 0x244606058040ec000481816012581d8003f018240c5d05b00048530481816016018240c0b0081d10e002980c120629005800030482ca4010e300c1206058041c0c7000240c63058040ec00018240c0b009518a6030481816010238007e030482c021c62980cc0090302c02e0346114120605805c00030481816a100b00048160481816016
  | 7, 1, 9 => 0xc12062e82c02c002980c0c0b008118005304818160103b000000304920160150000c120605805bcc00018240c0b00959800160181816010230002c090302c020760000c0c0b008100ec03048181601072edc00032281816010230008a090302c020760000006092e82c38a000195412060592d8000311818160102300006060580496046
  | 7, 1, 10 => 0xcc0090302c1cc00018240c0b071b580003300240c01063000060905948020060000c1206058881cc0304cb80c0b29005c003f01824160100300c12062e82c020470000006090302c1ca03300240c5d05805c7e0304cb80c0b00b800000304818020c50000c12e30302c02c000481816a10081d8000304818160133300cc0090302c02567
  | 7, 1, 11 => 0x195412060594802e03300240c0b00ca9c000304818160191300006090302c027560000c120b00870b8c3f01954120605805c0003448240c0b00b00006099a0181601601a3012062e82c02e00018240c0b00ca98000304818260b073001660304818160161f80c120605804b8e24018240c0b00831c000304818160e02300006090300418046
  | 7, 1, 12 => 0xcaa090317416c00018240c0b00c95806090302c020e4f380c120605804180770000c0c5d0580408c0004818ba0b0081d8000304819000b00b00006090302c02a760024806090302c02c00019541206059598000001824160122280c120605804960c70000c0c0b0095808c00018240c0b00945800090302c025603b00006550482c021c6
  | 7, 1, 13 => 0xcdc090302c1cc00018266206058058000304818160118b00006550489c160160000c123e0580438c009680c12060580580739228240c0b00b89006090302c020e71f80c123e0302c02e000000c0c0b070114000004818160e03a800000303004180450000c12a00302c02c00000240c010601d42c0304818160106380e72091181816017
  | 7, 1, 14 => 0x2241206058040ec0001cd00c0b008118000304ccc0c0b00b00c1206058040e627
  | 8, 0, 0 => 0x18240c0b00839806090302c020c60000c0c0b00811400090302c02075018240c0b00811806600481816016018240c0b11005800030481816015018247c0605805806550481816016018240c0b00971800030482c02005018265c0605805800030482c021c5018240c0b2900587e030481816016
  | 8, 0, 1 => 0x304818160e50000c120600831406090317416016018240c0b009598a60304818160160b00c120605805806090302c0207601914120605805806091181816016018240c0b0092d848030481816016
  | 9, 0, 0 => 0x30481816015
  | _, _, _ => 0
def stateW : Nat → Nat
  | 4 => 40
  | 5 => 49
  | 6 => 58
  | 7 => 67
  | 8 => 58
  | 9 => 49
  | _ => 0
def wireAt (i : Nat) : Nat := fld (dictB (i / 128) (i / 8 % 16)) 62 (i % 8)
def stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => wireAt (fld ids 9 0) :: stateWires n (ids >>> 9)
def S (s j : Nat) : List Nat :=
  let packed := fld (stateB s (j / 256) (j / 16 % 16)) (stateW s) (j % 16)
  stateWires (packed &&& 15) (packed >>> 4)

def dictP1B : Nat → Nat → Nat
  | 0, 0 => 0xdffff1831f80d7800e3c01c0ffffff200035ff738fad7b41b0e7ce07f
  | 0, 1 => 0xd68840014a12f93ff823ffca1c838fd78df1c2b5c8f93ff8fc00214253e3
  | 0, 2 => 0x528941b3fff9f802977bfff5e37000d78dffcf5e37ff3ad0b7e4f1831f83
  | 0, 3 => 0x7dc0035a3100084084e0e1021000d78dc0021021000c60cfe4eb5daf93
  | 0, 4 => 0xc60c40035a33000d7884003ffff000d78dffc35e37000ad7a40031831f93
  | 0, 5 => 0x52f481b14a3706cfffec0035a33f93c60840035e37060c60c70035e37fff
  | 0, 6 => 0x84094002b5edc7cd78dc000000607fff8fc0035e0000000000e0f1821000
  | 0, 7 => 0xfffb41b3fe08000ffffc1b31837f800004be4fffff06cef7e7e000000f93
  | 0, 8 => 0xc60c7e4fffff06cff8ff1c0a5cc06c39f381b35e37f8000003fff5e37fff
  | 0, 9 => 0xc60c7e4c01c000028720e335e37f80ad720003ffc8000528dffff5e31f80
  | 0, 10 => 0xfff23ffeb42d000ffffc1b14bd2ffffffff1c35e00000ad7b4183fffb000
  | 0, 11 => 0xd78dc003fe2d000fffff1f21425060000dffff1831000ad7bc1ff5e37000
  | 0, 12 => 0xffffc00001c038fad7fc1b21031000d78dfffc0037c70d68cfe43fe3ff80
  | 0, 13 => 0xfff68003fe3ff93528480021021f80ad7201b2100000000003e4f5a31f80
  | 0, 14 => 0xdfe031800f80ad7b4002102100028720033ffed06cd78df1c35e37c60
  | 0, 15 => 0x28720e035a33f80ad7200035e31f80000941b35e37c00ad7b40031837fff
  | 1, 0 => 0xfff301b35e37f90d78dfe4c0012f93297301fce7cc06cd68cfe03ffffc70
  | 1, 1 => 0xd68cc0035e12f93287381ffffffc7cff8fc003ffff06cff8ffffc0037000
  | 1, 2 => 0xfffb41b31821000c60c7e0e1033f93c60c7003ffff000ffffc1b2b5ed000
  | 1, 3 => 0x3ffd4a0000039f381b35e31c00528dfe4fffffc7c840c7e035e37060
  | 1, 4 => 0x280200014a12c10c60c4000000038fd68c7e02b5ed060ad7fffffbc3d000
  | 1, 5 => 0x39f381f0e7cc06c52843e03ffff000ffffc000a1c807fd7fdfffc0000c70
  | 1, 6 => 0x3ffce7cc06c528dffffffe9000fff6be4d4a12000d78dc1831833f93
  | 1, 7 => 0xfffe7000a1c800c007001b14a12f905284b0400000f935285bffc0000f93
  | 1, 8 => 0x287200035e21000ffffc003bdc8000d68cfe43ffff000d7800000a1c800c
  | 1, 9 => 0xad7b7fffffc8000d68cc0035e37ff3d68cf040a5ce07fad7b4003ffff000
  | 1, 10 => 0x28723e7ca1c8000d68cfe43ffc8000287200021031c0039f381b0e7ce07c
  | 1, 11 => 0xd78dfe0001f7ffffffe4003ffff00cc60840035e37000ef7fc1b0a1c8fff
  | 1, 12 => 0xfff201b0000038f52803e4c01c007fff8e40035e37c00ad7b41fca1c8fff
  | 1, 13 => 0x4be4f5a000002872003fffff06c000000035e37c7000097ffca1c8000
  | 1, 14 => 0x5284be02b5ed06cd78df1ffffff00000003fc35e37f93c60c7002b5ffc7c
  | 1, 15 => 0xc60dc003fe3ff93d7894182b5ed06cd78cfe42b5ed06f297301bfffff000
  | 2, 0 => 0x3ffeb5edffffffb41b35e37fff39f201ff1831f83007001b0003706c
  | 2, 1 => 0x840dc003ffffc70c60d7e031800000ad0fc002b5ed3efd78dfe031833f93
  | 2, 2 => 0xac7a4000e7ce07c84087e4f5a33c10d78df1cffffffff85084003fff9f80
  | 2, 3 => 0xff820003ffc8000ff8680021425000840870014a12f905284be03ffff06c
  | 2, 4 => 0x3ffffe3f0601080804eb42d06cd78dc002b42d060fffffe03ffed060
  | 2, 5 => 0xff8fc003bdfdfecfffff1c0000000fffffffb2b42d000ffffc003fe3ff80
  | 2, 6 => 0xe0ffe3fc70ffffffb319f1fffc70d7f82102506cef0f7e031831f8f
  | 2, 7 => 0xff820003b9f9f80d7fdf1f3fe3ff80ff8fc1fffffdfecff8fffc3fffff80
  | 2, 8 => 0xffff7fb3ffc8f93ff8ff1c3ffed0000000004ffffff80fff201fca1c8380
  | 2, 9 => 0xff8fffc3ffffffcff8fc183ffffff0007000000012fffffffc1b3fe3fff0
  | 2, 10 => 0xd78df1c21425060fffb41b3fe39f80ff8ff1c3fe3fc70fffff1c3fe3f000
  | 2, 11 => 0xffffc00001c0fecffff7fb35e37c7028020e0319c0000fffffff3b839f80
  | 2, 12 => 0xffffffc001c0f80fff6b0400002013fffff1f3fe3fc00ffffc183fe3fc70
  | 2, 13 => 0xe3fffc800cffff7f800037c7cfffff1c3fffffecff8200000037c70
  | 2, 14 => 0xfffff1c0a1c800cffff41b3ffffc70ffffc1b3ffff06c847841b2b5ed06c
  | 2, 15 => 0x850df1c00000383fffe40000025060000dffc35e12c10c60dffc3ffed000
  | 3, 0 => 0xfff231c319f1fecffffffc3fe2d000ff8fc0014a12c10007031c31831fff
  | 3, 1 => 0xfffff1f0a1c838c0004be4ffe3ff80007181ff5e37c7cc60df1c00000003
  | 3, 2 => 0x7031f35e37ff3d7fdf1c35fc00000070003f19f1f80fffff1c3ffff000
  | 3, 3 => 0xff8f7e035ff7c7fffff7e00000007fff8fc1b35e37c7f857941b31c35c60
  | 3, 4 => 0xffff4003fe3fc10fffe7e03ffcc06cfffb41835e37c10c60d7fb3ffff000
  | 3, 5 => 0xfffb41b3fe3ffe0fffffff3ffff06052800003fe3f38f00094002142506c
  | 3, 6 => 0xff8ff0031831ff0fff20e0fb9f9f8cfffff1f00012f9fff8fce0fffff060
  | 3, 7 => 0xad020002b5ed07fffffc003ffed060ff8e7e000035fec
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0xfd6b79931fa407afa7741fc1ef6fff029480140286a56b53b066ce05b
  | 0, 1 => 0xfed87ad96a52b13f8005293e17e38f07a071c29580040f80f842574d3763
  | 0, 2 => 0x5a9b7afbfff1ff60127852691214a45fb4fdcc1ec1e72a29b286bf973fa7
  | 0, 3 => 0x7ffad6ffb71fb6fc5cde9e91214a407a02143f1616a6e64cfe969592141
  | 0, 4 => 0xe44c5693fb73fb7fff87bdbfffeb5be7ec7fd00000000a56853939b71fb6
  | 0, 5 => 0x5d64d7956a7ffbffffcffdffb73fb7e6487a901481460a64872901e81cf4
  | 0, 6 => 0xa44b52b29fadcfc000f8424000e009f80000039f80a5058148c0ff961ea6
  | 0, 7 => 0xfffb7bfbe000000a56fd7b7993ffad58148c0ffffffffe76c7f900a40a12
  | 0, 8 => 0xfedcfede95ad4ecffaff5e4048c048012301239fb1ff400005290003f5ad
  | 0, 9 => 0xe64c7e901fc0a52f84f8e379931fa4a56001029f80850580fd6b79fb1ff4
  | 0, 10 => 0xfff07bda802c008fd6fd7b57fd3ff7fff079c81e80850a5605183fff2b53
  | 0, 11 => 0xe00c0403e02c008a7eb73f01481460581fdebf9931fa4a56bd3b41480040
  | 0, 12 => 0xf85f8c2c0140286a56fd7b691315a407aff7f40001420fedc7edbf93ffad
  | 0, 13 => 0xfff4ad4fea7eb1b580484069921ea4a560539291014a400000003fb71fb6
  | 0, 14 => 0xfd6b79901ea4a56b01229921ea4a04b0233f5ad4ec5fb079c81c81c60
  | 0, 15 => 0xf85f8e3ffb73fb7a7f0294bfff1ff6000b52b01e81c70a56b53b3993ffad
  | 1, 0 => 0x7a321639b31fb45a94ac4c001210101b3016866cc05afe4cfe969f81c70
  | 1, 1 => 0xfc4cd6957ed2b531813802fffbfdfda00b00229fadcfcf80fd6b4003e109
  | 1, 2 => 0xa7eb73f29921ca4e64cfe9691335a5e64c7693ffc0a52fffb7bfa9580040
  | 1, 3 => 0x7a073d16a40a1219b3816c1e81c705a9fac6fffedefea44c56901e81c70
  | 1, 4 => 0xf80f84256a40a12a4485290003e18dfe4c7e9295a14e4a56fd7b7803c108
  | 1, 5 => 0x19b30168068c0585a942c4bfff0b52a7eb216066ce05b07f07bd81e81c70
  | 1, 6 => 0xfd6b4648c0485a9ffefe9fa1cf4fff4ad4d6a52b1301200103f973fa7
  | 1, 7 => 0xa7e873d3e13e18d056053910a10b10028020406a42a135a97ac6d6a52b13
  | 1, 8 => 0xf85f8c2e9fa1cf4a56853939d80a40e6cc7ed3fffffff5fb0294be17e38f
  | 1, 9 => 0xa7fb7bfa9580040f80c84041e81c70a6c872d0048e049a5685393ffd2b53
  | 1, 10 => 0xfadfae7fe13e109feccfed7fffeb5bf850080a91214a419238124068c058
  | 1, 11 => 0xe64ffeb41ffffffa5685393e13e18de44852901481460e56fd7b7ffc1ef6
  | 1, 12 => 0xfff07bd9607e38f5a90284806c0052f80c04001801c20a56b53b3e17f7af
  | 1, 13 => 0x1814840ffb40a121813802c048c048581008081ebfd79000b52b28100000
  | 1, 14 => 0x5a04ac069fedefe07a071c3e13e10907e07bd17ed2b53e6487a9295ad4ec
  | 1, 15 => 0xe00f8427e03e10907a071c3f5bf5ede7ec7fd295af4ed1933812e9580040
  | 2, 0 => 0x3d2b695ad4ece7eb7bf01ec1ef619b0014b9971fa607f07bd8003f5ad
  | 2, 1 => 0xa44fd6b69fadc78e64f7eb39901ea4a00f842695bf5edfe4cfe979b73fb7
  | 2, 2 => 0xa4485290668e059a6d87ad81a01c3007b071ca9fbfdfda56853939fb1ff4
  | 2, 3 => 0xffa02143f580040f804840691214a4a64872916a50b125a94ac4f95bd5ec
  | 2, 4 => 0x2907adbf4bf5691890804e802d4ac5804840694ad468ffffffffffc1e72
  | 2, 5 => 0xffafa5679dbdfecfffffdec000e009ff6fffb6912d4acfd6f8527993dfac
  | 2, 6 => 0x48407fe81c70e76f7fb39ff1ff6e76c7f92912d4ace64f7eb3993ffad
  | 2, 7 => 0xfe402803f971fa607e073d3ffbfffdf80f84279fbdffcffeffff7fdbffed
  | 2, 8 => 0xffff7ffbffc0a52ffe079c3ffeca5a0090004bfff1ff6fff0294be170386
  | 2, 9 => 0xe7ef7ff39fbdffcfd6fd7b7fff1ff60560010000135a5f92f8527ffb1ff4
  | 2, 10 => 0x5fa4f5c695a14e4ff6b7bb3f931fa4f80fd4a69eadc78ffeff5e7ea7eb1b
  | 2, 11 => 0xfffb29681d81ee4ff6f7fb00001420f84f8e379fc0a52ffeffff7f93ffad
  | 2, 12 => 0xfffffffc1fc1ef6fff029480002001ffeb73f2992dcacfffffdee9fadcfc
  | 2, 13 => 0x213ffecadefffc7fd8002d4acfffb79ebffffffffa902848003f529
  | 2, 14 => 0xa7e873d3e16c28efd6f57b39f81e70ffeff7f7f5ad4eca5685393f5ed6ee
  | 2, 15 => 0x52051800040202fd6c57900001420000c56901e80850e64c7e93ffedefe
  | 3, 0 => 0xfff079cb9db1fe4e7ec7fd3f92deacffefad656a1291107f079cb9931fa4
  | 3, 1 => 0x7a371e3813c38c0294ac4ff931fa401b3816c1eadcfc060070806042003
  | 3, 2 => 0x7e073d01e93d7107f079c81fc0a520010000b9ff1ff6ffe071c3f5bf5ed
  | 3, 3 => 0xfe4f7eb01ec1c72ffff7ff80000000f80fd6b41e8fc79056053901c81c60
  | 3, 4 => 0xffff2d6bea3e919ff6c7f93ffcca5afff87bd80a00810e64f7eb3fdbeb49
  | 3, 5 => 0xffeb73f3fdbffedffff7ffbf5bf56958000003e03e18d000b002014ad4ec
  | 3, 6 => 0xfe4078839fb1ff4fff4ad4f993dfacfffffffc003e18df81f8c2ff581460
  | 3, 7 => 0xa000000297ed4feffefa567ffede7affec7fd0003d5ac
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 30 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 30 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 446 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
def wireDOK (i : Nat) : Bool :=
  (p1At i == projBit r1sG (wireAt i)) && (p2At i == projBit r2sG (wireAt i))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem wireD_ok_all : span wireDOK 446 0 = true := by decide +kernel
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 446 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := span_ok wireD_ok_all i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 446 then wireAt i else 0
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
  | 4 => 20
  | 5 => 1268
  | 6 => 2337
  | 7 => 372
  | 8 => 5
  | _ => 0
def CH : Nat → Nat → Nat
  | 4, 0 => 0xfa0655fbf19b8fd7eb08b810e026ede5d3626a8cc7bbf2b1bcec2edfb0b526faabdb5f74a3d2cb30a34aa693a33e2520937064406f9aebd26040bbab5e2649e05b1806fb4e3e8127383744822f8de081
  | 5, 0 => 0xdfc14960db01a610da30da10d646ab10d5ed9620d3eabf40cedc2b60ccf6ed40cba719a0c8f11fe0c52dabb0c0b4b5f0b9d99050b840ba80b8311020b6022120a92a9fc0a42596309ebe86709554b95090cb6f608398f730815f1a507e18ab9077d8fdf077cf904077b526006f17c8006f0e5a50694ac14068d6e04067a38a30668a16406015aa505cd12a1059c1b1a0558cefb052e4b99052274a8051f618004d972d204d41e4704c2461c049caf3103d2939d03c7030603344761031b255302a5056e025fb0250252cdf7024d2182021852f40208a2b901abd1150182928b0181076c016189ee011b6c3400e90bd60076dd01006c0b89006bdb7e000378e0
  | 5, 1 => 0x1b640b2d1b2f10e91ae619211a9e99b51a5276c61a4cf6831a24ac5118a15742185f227318503e88184f25ea18300d7f17fbb4eb17f3cbd317bc2af717b335f6178b26201778905f1774bfe6176c43bb1734fc6917160f2e16e0379316dbc47716d8fd21165c863b162572d215cdbd00155c33f913c2762b132d5c1f13016fcd12e99f5712c74be61286cdf111e1968a11defc601155832b114481761117c1761114a75b110e8fc5110d82ab10c09fce108c1d8f108818211070e6b01034660a102ce05c101628360ff8e9810fe383630fb98cc10f9f33390f84b71a0f5770040f5485800f2fe2ca0ef5d4c80ef22e1c0ea3027e0e90bb3d0e8f1b8b0e1f1899
  | 5, 2 => 0x28a14e6728938e012862425b285a2086283fb611280ee9c327fdd74927c7bc6b27b3215c2779b3e12717fd6426fe1594269f27572623b96a2614f05a25e1d02525a9ce3525a9c1d12594ed48253e4b382508b38424e16d5824db21b0247a7e3e245559f923fe67a823d63a8b23bbdd1523b78a992377735a231217162311d55b2309936422f5cde622db7bff226c7bd6223326dc2215c57f21e8fb04219b6410216aae51210fd67620dbe0ac20a88afe206e56051ff51c5d1f7c08c71f11e1251e8165b31e3de26a1dfaa2761dedc8ad1d8f17f51d5117441d1229431d1072b31c5bf0a51c43610d1c2faa761c168bed1bcc77ff1bb766841b800b581b730308
  | 5, 3 => 0x34f1febd34b6f89f33f05a6d33ea639e33da433f33a6ae6433679f62335d50d1335548e032f7888932df3516328fed353273f2bc31da630b31a07d8531146a2631143ba53103f7f030f13b0130b66f272fb5a0612fa516972f7217c02f6d269a2f496efd2f298d022f1a4fe32f0e75e22ef4d8ad2eb08c002e8cb9f52e89a8fd2e4b7c3d2e3cb3ce2e2e093d2dffd7a42dc0b90c2db918592d75a4bc2d5e14bf2d336fed2d24a7442d0a81542d0467602cc5ddbd2c8640a72c6175072bc691da2b524f982b4854fe2af4dd1b2af3b5be2ad9b36f2aa999e22a64252d2a36d2402a2f97ce29d8218829d0e716298731c1297d4b2e293730c228a89f9f28a3cb05
  | 5, 4 => 0x423be64f423aed82422c88e2422176f741fba8d241d878ac41b06599415a8e21412e067641284ab740fec09d40cdc7bb3fe459ab3fcac81a3f6ab1353f2405e93e7bdb3c3e60daf93d64d1843d0daad53d06ba2c3c988ca73bf225193bea28ae3be4b4bd3ba4846a3b8b77f63b520a7b3b38246e3af806e43af316803aa12e033a18a11239fbea1d3956b3c8394c2e33391cb03038e83da238c9d54038bdff7838a1b82a3821dcf737ce793137a12053377e12c93743914e3740c950370e254636c5303e36af748e36adcfb136a5bcb33668b1c3366644f8365a797a363216ac3613942135da319935b56025359f50ef356230193552d4f93513037e35024309
  | 5, 5 => 0x5291ae1d528616fc52059abe520202695192efb85121033a50e0944150d3dbd3503375fa4ffdcd614fc0ffad4f0c401b4e2f9c214d765bba4d5bd7454d4f2f7c4d4162424c30424e4bf2b7674bedaff54bcaa89f4bba42a94b024f944acf225f4abfbe114a8370e14a6619314a641c884a5212a749f361ef49cb2fda485a1a0e483e900747ecdc2247eccb2047e8190347b36ea7478c478f4760b7c14727f9f646a781e94666a0c44648d13145ef497e45aec3f6459847064522fed044fa1cbb44f8bc7944c6d85944ae6ccb4447d5ae4441741443e2c35c4368ef7f4361076f433e57ca430c3b0e430256b742f70c7242ad8a56429d008c428027af4265108f
  | 5, 6 => 0x614ce4a560fd545a60ac67df602f6c0b5fe8f84e5f0495f55e7c693c5de70d6a5d9b48db5d8b211a5d2d29085d0d986d5c9852b35c6734a35c3e01c15c0494465be1c5955bbc44195ba043f65b6be95c5b6812485b128dce5a7c2c2a5a6975045a2d5e9659e07bb95973eab65941cdfa592ff35359291402590ed2de58b5ba9b583d3cf9581f779e57f8934757e5f0bd575ac3e757395e0957321b92571ac81f56bc8ad6567eb54d566c82a4564da71f5629123f55fb87a655e6caad55d2342e5572b6a65572170f55670d955552437f5514644f5507004654f392c754a84f8e547f3a3d54270051542550dd53da1b7053c951215383c5a453098ed552fa22df
  | 5, 7 => 0x6e982deb6e4f0cc06e33e9876dbd949e6d88ea426d83f9436d58a3cb6ce67d4d6cc114426c7cfd846c4c2bea6c1e4ccc6c056a4d6be8256a6b8c57c16b1761936abc47e56ab3627e6a48fe916a242e316a00ee9669d54ffa69b6cd6f698c8b6d6946621b691554c768ec4ffb68dbe74c688aabbc687c3ee36858131e67ffd8b2676d50d5673f64bf67281f496706dd1266e175b266b30acf65b7617f656b876b653667d8652e866364e1db0a64954d27647abe5f6455fb3364291d1863e6aac463abeea66393dddc6353736e630d519262d95ff362ccc65062bc7c8262b7cf42628cc0c362813e336275283a622e100b6215c8c7618636ce617efe5e61625201
  | 5, 8 => 0x79d3e27879a55d8e79656bca79194a2f791560a07902593c78fd6a9278f8194e78c253af788d0285782e51cd78229763780443817803132577ac95e077968404777f117977783022776682217755195b7754868b774de52876dd0b7f76ac2f8c764c7cbf7625c6ff7615867775d2d38c75d1a1d475a61c9274d85ce074d5990b74adac7074aa93cc748fb4827476b24f73e6b484739721e4734ac65273388c6772ef4fa272bb763c72972c4871d5d6e2719d9764716ca02d70909193708bb60f707eb128702a3f5d702452096fe0abad6fbdcf506fb0ef5f6f94ca266f78b0e86f5f1e986f5079a46f4f7d206f19e4f96ef45c3b6eecbc746ed15a716ecbe3b7
  | 5, 9 => 0x88d1608f889689fb885e85258847976e87eb446287d32a50872f8f29870376568648cc3285ea6c4d85e84a218552fea2851da80c84caab9e84bb57e9848fb5f9846bfae6845371fc83ee327383c8a9b583ac751a82c7a19a82a99493829cc49e82967187828dd747827d6f9882778106823b7f4a82227e648210cae381f4b0f781da0fe181c3cdac81a8966681a7a22d81a160fe816d68448123f77b8109c2ed80eb1f7f80d9b7c7803d17fa7fde67427f81ee867f1bd4757ee89d9b7e8526057e7a9cbd7e6b37797e2f531d7deab7867ddc2f057d4d0bac7cad6d4d7c4c96237c13b2397bf1a0d47b98c6177b6c5a697af1836b7ab4035b79fd46ce79d6595d
  | 5, 10 => 0x9396ad7693829e989335407992aa52aa9275ba8b91f7b5d091e249e191c1d22691970bbb917090069163216e91581409914bdd7e90e2a17b90deaf4a90c5ee4e90a6b6539077a76490731190906a6bba904f989b9012e3ac900bec49900a6df18fde585b8f32df558f233f8c8f0b0f388ebb159f8eb162e78e7efbd98e5851788e537ec08e2a43758e2a273d8df6bd908def72018dddfaa78dd5544d8dbc10688da42ec88d9e8f348d8aef798d84afad8d71aab88d3595f18cf18a178caa87f38c799fc08c4eb3fb8c04d9d78bf003438b91f5318b84ec7a8b39b1518afa147989c92b428990396b89756d7c8973342d896dc099895f7e0d88fcb73f88f189aa
  | 5, 11 => 0x9e5ee7609e0778219dd0814b9da9981e9d90ce259d0f25409cfde38c9cb806319ca3a18f9c5678459c48bb329c351f7c9bf6ffd39bd177559b9be20d9b72c69d9b6f34949b5899579b267bbb9aff39ad9ae048c69aa1fb479a67d3e29a62427f9a1be2809a15e7e899fc58f099c4998899357b43990229ca98e0db98984c527e98463e909811f29697e650a697a31d189785f5299784c936974fcc0c9734fc59972c134696f6be1096c8fe719694dd0496946ff6967dc8119672aae696422d4c96342d0395ffbaf8958a821b95646c7b95341457951e308794a0169894973316948da8d394592c5a94590a3094120c3693fb5e9793f81db193cd18fb93b5a6cd
  | 5, 12 => 0xac377645abc01507ab9f7b0dab9c3e56ab7def33aad264a3aa8044cdaa8027a8aa6b434caa1d3045a97ae5a0a974bae1a95cb58da9427b64a92d57aaa926f6e4a916754ea85c9deba84ad7cba83063e8a7efcbb2a751f944a71efd5ba700c84fa6e58fe0a6c716e7a6acc1dda6abe5d2a69288f0a66ca15ea6597c81a6122c5aa5d444e8a5b82e9ea5759159a50a3769a4e73126a4dc2004a4aeaeb6a48a7b39a45184dda4353d8fa42504eda3e65a3da3d9c1b4a39c0815a35a46dea310fca0a2631619a1e87efda166eb59a0ff41b0a0d60c44a0b4f882a03e2e7e9ff61dab9fab6ec99fa58ffb9f98cbdb9f80b55f9f658d0e9f06f37b9ef4765c9e6486e5
  | 5, 13 => 0xb81fd19db8143826b8049893b7e54a1ab7dfd2efb7dadeddb7dad59eb749b1afb7419bf3b73aec3db7376393b6f2a2c2b66bfe0eb5f80091b5f4b7c5b58b9169b553744fb535206db4fca918b4fad3f5b498192db490913ab448d2d3b43c5036b40dc12bb3efb6cbb3d9a1edb3618c14b32527d4b2c8e5eab20e70c7b1d23106b166fb5db1504337b13b28ecb122ae37b10e8c60b0afdba8b05f40aaafbdd399af9b8b84af7648c1aeea3562aecc94ddae8b94edae72f405ae507ae9ae3085f1ae2b2713ae2ab2b0ae09c8bdadf895f4adc00e47adb4fc5cad99e53cad6c8295ad615d8fad52f39dad48f903ad151857ad0dd1ddacff2e02accc3f3eac619327
  | 5, 14 => 0xc4221afcc3ea8f48c3a6e57fc350ab6ec33a2cedc2ce8dcec2cce36ec2799750c26ef1c1c26e32b6c240d00fc2404627c1e21f57c18f0d0bc181bfebc1812462c124a9eec1151b41c0dbadc6c087182cc073c887c0708bd0c05f1a79c040e2f8bfbb63dfbf76a360bf5e41c9bf5cb327bf45a2eabf4191dbbf1b986abefe3080be48c4acbe315888be0597a8bd73caf2bd5e2ef8bd38c873bc841e61bc60b320bc287d42bbd3da09bbb996e7bb7edd1bbb2d19a2bb061627bae4a03dbaa1ca16ba97a12eba969407ba2280fcb9ce8f10b9ac98abb99e8d13b90ec94bb8d3a72ab8b01893b8aa779bb8a85dcbb863494bb860d216b839c0e4b832bab1b82a2ef3
  | 5, 15 => 0xd0902d42d08f6320d08de461d089c573d0837f28d030b268d008a20acf53a206ceb7bf34ce48af8cce0d2594cdc05ba8cdb92136cda82154cd9f7dc6cd791ba9cd37041acd358211ccf527c0ccbb0b7bccac587fcc967708cc3bec24cc2ef81ccbd3886fcba90b9dcb6ad2d3cb51e373cb4a3229cb31aad9cb31704bcad2bf93ca97f0e9ca414cacc9ba3358c97c5d0cc96c66a7c9615bc6c92ec79dc9289dfbc8b4d02ec880ef21c87be0e5c81d302dc7ca8bd5c7c2d681c6721a64c66ba8d8c6661595c644ab68c5e2a8d9c5d25231c5ce67d7c5affe6bc5a76812c59e49b1c4e74539c4dfb8b4c4de9a8bc4a64b39c49c0200c4922113c480cbb4c43b9187
  | 5, 16 => 0xdc2382e9dbb2979adb386ec0dafd7647daf2a3fddaa69fabda9c012ada97aeaeda36234ada300279da2d3028d9fcb5cfd9f23b2bd9bba014d99f7cc1d98488d1d97bcf1dd96b4557d932bf97d8afe7ecd868176cd85ac881d853a757d84b7be6d7dfd7b4d7d2d833d778b5a9d73dfb8bd725bed2d71493a1d6fa36c3d6aab0d8d61ed399d5c10448d59b4503d4fc8c96d492e21ad47c264dd47b449bd458227cd44ebc8fd43484d1d4063ec3d3d72bd0d3b5b526d3b4bef5d376930fd3749a04d318c2a0d3147e0cd311ec89d2e4e01cd2b01556d29c3d97d277b693d264e987d25262bdd21fe183d20638cfd1815b3bd12f3f03d11e1acdd0e9a497d0b82984
  | 5, 17 => 0xe906f45ee8e36aa2e8cd86e3e89fc0ace883d0cde84508dbe8396692e7d1694fe7d15f16e780b900e75c6efae6fe28b8e6edbc70e6cd6a72e6523bd5e6397be0e635cfc4e629b052e61dbf77e6016812e5d86c21e5d1f4c7e5b62600e5068094e4d4a4c7e4c2b443e4accf94e481e238e429ecf8e4166ccce3daf5bbe3c1d732e36b14fde347c605e335c3d3e3325f66e2a958b2e2a94470e294a922e28d6eb0e255572ee1e10439e15c9edfe154f0dae111815be0b2d0a3e0627ffbe043e04bdf50ec84dece635cde7dd966de6d59c5de67d8a8de47d385de2c8018dda0865ddd78e61bdd70af31dd311c78dd26fa97dd17f42fdc7f38a8dc5de906dc4e5927
  | 5, 18 => 0xf4c8da37f4bf56f8f4bc1a41f4b668a6f4a0fc90f47cfb2bf44db86af436878af3dc9a85f3bdbb75f31b23dcf20a1163f1c3fbc1f1be7355f1abf7cdf1688fa7f160c154f15fc29df1462a12f137e862f1275f0ef1258005f10648dcf0cfe933f0cf80c8f0a3c96bf007b6d7eff2fd55efc861b7efc4f4d0ef78a8eeef736cecef704ea4ef6bfc28ef51d8a7ef1608c2eec99130eec688a5eec1b847eea43d5aee8fed8eee82e9fbee7e4df7ee671b4bee5c20f6ee58fa21ee32a685ee04255cedcf04afecf7b346ecec8afdec895a44ebb964f9eb82f204eb7f07cfeb2972e0eae5d948eacac228eac66b09ea99165aea7bc6d4e9553d0ae93e5d17e92fe214
  | 5, 19 => 0xfff8d79effd2316affaad520ffa6fe28ff7b6ce3ff50bfabff337b25ff28c280ff1cbc2bff03bc0ffec4bab6fe875e6efe61aec7fe50a131fe2fef4bfe1d05b6fe042f8efdf2fe6cfdc65442fdb7f518fcf6a6d3fca5ac90fc34ea16fb6dc523fb26894ffb0a37b3fa615c6afa4486cbf9972809f97cf2c5f9745a24f915a96cf8fa4fdef8f0df66f8ddaf84f8dbcce7f86866cff84ef570f78388a8f75a1b3df72c2654f712377df6f77549f6ae5075f68c5e80f6798949f633bec0f5f814d5f5f006c3f5340d96f515ef5ff4eff3a7
  | 6, 0 => 0x62ddef5062699dc06112c4a05fff64a05e3f4b205cb228a05b06b4c05a6a92d05a67f1105933f290582fa72056dd09e055b65f405591ac5054d2df105304ddc052795b20515ad5c0514baf704fcb53c04de523004d972d204c36f2004a6ebd80471626c04571991042cf214041e2539041496a103c5121003b5e5e903b228ee03596700034ce49b0340133703261e51031436280310647d02d7b68402aad8e502723e8302714a8b0264049d025fb0250243fedc023e0b8701fd7f1b01fa9aa10195e53b018ad87d018aaa500171deaa0165ceae015058910137348301132df20112603d00988d36006bdb7e0064ebe20048f72f0040204f0030e67c00006513
  | 6, 1 => 0xd6dba970d34d23d0d2907280d204a350d14f4620d0d0cec0cfe2d5a0cf1c5af0ce438740cbb9a510cb0a87a0c7219fb0c443b9b0c0926f30bef518b0bd083430b8b0e640b4d55750b4834000b0a0d470b01c4e30afefb050af36cf10ae199e90a972e000a95a9480a7df9e80a78eba30a5f5a800a05b3b109ecadcb09ec47b309dd977109d3e11d09c1998109b090d709a30c00099fbfb7099bf9d20986ee200984c6ef098045f8097e89710957035d09445b480933bba409310e230928ea7208fadac108f8b39007fd1a8807dfadf107df5a0907b2323b0785ef0d0785929e075c861607297cf506f9dbae06f6912806e00d0c06d31afb06cec1df06310fda
  | 6, 2 => 0x1314808b130dbffb130d95df130c2e4b12f84f0812f33d6d12b473af1292c6491288bdf1126f517a12615a76125c1d83124c7d47122dc8a21221eecf121598db1210a0c211ec1f3611defc6011d72224118307081171f8b311600bd7114b0e9c114779611123e3911117368110f4fcdb10d00f5110c1e940109d7f54108a6321107f9fde1064af33106286b0105bb5b4104cab730ffa7feb0fe7e4e10fdacc880fba35d60f9f33390f85a7b30f75f1a80f70c5ed0f0dfd580ef334200ed4e4720ea9e4e30e9a356e0e9820ba0e85342e0e6a26380e5217930e4b342b0e3b84b60e2d19890e2683760e1309630defae890dce68d10dc39dcc0d9898af0d74921e
  | 6, 3 => 0x1ac43b341aad09c21a849a341a6a48a81a404ce91a3237dc1a1532651982d9d5195f74301921bd371908f28618f451c718d360d118c30c7f18c0480018b63c9918924c9e18885d7b1886e889187e305f187504c7186aa0be18472636181f7fa717b57ff617aa65951797c5f917640445175e1e7c1756a91c17170405170c809616e0379316d8fd211675c5e8163e719b163c630c1605177515ef8e4915cdbd00158e3079155419c81551321414f5691014c9eb14145db8a3145aaf3b145369741452e45c1433d91c1402bb0c13ff228213f9ea541395f3d3138ee5cc138809321387812913856e1d135cd5d71357ca821356ffc013343923132db72a1328d071
  | 6, 4 => 0x21d4889f21b813a821b2e97f2197575a216aae512148754020d675882087d664206b8f0f20555e162021a2ef2020f11d20196223200cde572004038b2001ca001ffa66ee1fc942531fb8c0521fa4cc831f9664851f8b2de01f691af11f41b34a1f271df01ee1a9111e82f8591e5595b21e48fa021e422d241e2d49cb1e2261a21e11cff61df6e4fa1dedfe8a1ddcec521dcf86501dcbb9561dbce6a31d718eed1d4653081d459bec1d01a1981cd5241e1ca87acc1c9857711c782fed1c6806ef1c30d3901c168bed1bf2c4b61bec4afc1be6ac791be5fe381bbbdcf21ba8d07b1b9bbe8b1b82312d1b361f481b1d00451b028c6d1af11b481af01f9f1acbddc7
  | 6, 5 => 0x29950c482994640b296ca59d2962e93a294bc9bd2908269628a875c3289ef64028938e0128861a6e285a2086284e4a9f283512b0282c17fc28063c5727f8b3f827e07bc527a78b9f2783101c2757b920274c75c827426948272a8fc7270674c22702161c26d4668826c3185c2666c1da260f6e3d25fa824025f6d37f25c6158325ac5da425a9ce3525a317f4258280572581b44125659f19255aeae3254e209f2544673c2537139f24f932fb24cdb3a624a7f7c5244e871c243b9df4241d2fd823fc42c823b8c99f23b7f5d723b78a99234e3d722348a5682329fa63231235b12312171622e93fcb22dc426022db7bff22d0d71322b46f1f228213ca2227ee16
  | 6, 6 => 0x3100ae8d30f13b0130ead967309e63f730969801305fd6543043592e3042124b300a6cc22fd654342fb5feec2fb5a0612fa516972f9ed8a72f8f29322f6d269a2f349eed2f298d022f12ea032f0e75e22eed41ef2ed5ee352ec86fcd2ec7df8a2ebf9d272eb3c6e72eaebc8d2eaad29f2e99af172e6acffc2e6913092e612e902e4eb7182e3fde392e2278742e21d4e02dd851c72dc3c7bc2db5b2dd2dab4eb12d9b5d922d8447b82d79a10f2d299f7e2cfc124b2cd5142d2c7dccfd2c4877f12c3a9b8b2c2385d22c0724b12c00dc7b2be61d052bacaf8a2b7e2d3c2b3f102b2b2bf1632b25408f2b10927c2af890b62af292e22ad412d02aad0c4229ebc423
  | 6, 7 => 0x38d2cfbb38a4bb4c386dd23e386a86f3383c8d4a381cf2e237bd8d4537a095783794aa803752dc47374d8fff3732628f372c2556371519cd36fb77fa36809510364d22af36487f013645bdf33608b4393606bde235e84fcb35ac5914358d480d358c57e33568125c35615de4355abccc3508173634edaf9d34e41ba734dfe52334db400534d6177a34b9400934b52b07347a28ff347764e43459aff034578658342ef17233f8d5a033f836dd33abf8c3337ede0f33783d9c3350e73c332976b233054d3b3301974532ffb61d32fc763232d34a5632bfb59e329dc57a328d09d4328cb400327ded8b327939dc3273786b32624a78326104e631a0703c314c469b
  | 6, 8 => 0x423fd15e420f34af42016d4c41fba8d241e9ac5041dba2db41d97baa41d5b9e141d05fc541b7c93d41b065994149bbcb412fc6e54109470240f1f83f408d101340803a2b405811df404ce245402189734015833940003edd3fc9f6f73f9d85133f717bbf3f6ffc893ee689ae3eafa0543ea234533e65e1053e356db83e32a47c3deba0da3d9345063d759f8a3d6d67863ca83e843c894c0e3c56de523bff10703bfb07063befd8773befbd413be44a423bd5c85b3bb03fab3b801f053b1305bf3ae470143a63ed503a5fd3403a48aea83a1d25ab3a13076f3a053c9839d24c9839ce456639bf395939bf3683399ca66b396196b239432896393df5b338d45f0e
  | 6, 9 => 0x47dcd74c47a5fe20479f329a479403184779459b473ecbde473552604712da5746eedbc4469bb264468d87774680115f467afffc466bdf45465be7e84652dd134637ada746311eac461b94c345fd373045fb4db545eb334d45e6e6e545e531ed45cff43f45cfd48945b8e52545ab9a4845a50b4d459ba3ac458ff3f2457123d1455f1fee45560a95453d2cff452cbeca452036164504ddae44b6cbf944aea2fc44a7c9c0445669f3444e756c44460e5c4441741444265af9440ee24e4405c44743e7abde43e2c35c43bc545e43b26b00438d4c6f433ec29143301b7343039db143008fa742f70c7242f5735442e5c3df42c236e442a4eb8042871327427e0add
  | 6, 10 => 0x4fa87a7b4f8a1fd64f6591ec4f51a1b34f3626164f0d1d9e4ef7141b4ed97e8d4ecd458b4ebe8c6e4e936fb84e7808fa4e7651874e47719d4e2f9c214e0c57614dba2bd94d74c1dd4d7305674d4b5b834cf8073d4ce383264cdf981a4c9490604c7d78f44c6bd7704c3ec78c4c0c82974b6c17214b4a3c294b1a0b6d4b1104804aeb452d4abed3514abdd9484a9ddf6a4a9118094a751f1f4a6a4d964a5ba75d4a4c61294a028d8049ff8d3249e8e55b49b4329d499f19ae499c2e1c4988a75049682b9c4954f662494d8c10494068f648f39a7248f0e1b748e3e2ba48cc845748cb8ba948b8fe4f4869cbeb484c9ea9483ab654482b45f94809494f47ecd013
  | 6, 11 => 0x57b936bc5791265b574216ff571e44ee5703494d56d20bac56b603a056aff05556ade22f56adc92456955d3e5690511c567eb54d56769b78566c7f1a56572a545636ac865635166256044b0855e429c755e06bbb55c338d155b3fe545561144c5553781c54a275ab549ca50c5489a33d545cd50b53c3340953a1428c539aa298537ed69b533a2e7f52e7efc052e37d1c52d884c652d39e0252cb84c55295ebf75289d0275282c4d352482654523d81b05230e16d5204fa0351b428eb51b16e5151a9b72f51822b2551721eca516c6063515b11a05152a34a50f6580250c6089450c4023350105b7e4ff8e12a4ff1ba344fc298004fc13fbe4faf51874fab5dd7
  | 6, 12 => 0x5f3815095ef0823e5eba83c45e8116495e73c1485e707b965e540abd5e50f6815e2e70655df502ea5df3c0175df184675dcf7d955dcbb9cc5dbc9f1c5d9551805d628ea25d5391525d4de7b65cef10f05cd1aec05ccab63e5cb0fdbf5ca835075c7358c35c6734a35c5dc26e5c4d967a5c4ce0575c441cbb5c2c0a365c2226565bcfe9955bc3759e5ba6f3fb5b9ff6d75b721f565b4da48d5b39dcc65aac00e45a95668b5a7195f35a681b715a36b5d35a2d5e965a04938f5a03f5eb59f7ec1559f07f7e59cb6e3e59861f92595dcf5f595441f5594ac70859414839592662d75925387058b534da58add89e588d557b586b88935842d63c581f1d515805f672
  | 6, 13 => 0x65c6391965941c5d656bb902654f8661653e34866538a06d653667d865356ba5651a2942650808fe64c593d564c087a764a95846648c8d73647fab51646ea9426455fb33642a871864004f9b63fe7eae63f1fbf263ee41f763e75a4d63cb6195635594df6352d6ca63404b2963320a6b62fe02b962e0403b62a98c3162a5c058629810b262315908620abc3061f20e0061cc3be861c52f8061b7d0a0619e0c4a6186961a617efe5e614d5e5f613f5b9261305b966127e562612681c3610858a460de90f260cb5c8a60aa6416608c3743606cabd2603bf5df603b52576036a752602e360b5fea92455fd838bb5fc1d4295f9562395f8585315f423ef65f3e9b10
  | 6, 14 => 0x6c7bd31d6c6881536c3399cb6c2fc1036c1a9ff86be58edd6be3f0286bcffa2c6bc6c3d66bb412706b8e3c296b8d084c6b5b36826b4ae8f26b27ff116b146f5d6ae7c1086ab4ca2a6a98400669fdb38469f2f2c169dcfde069c4e00469c426786997c0e869979b57698fb30969799ccb6970f286695f393b69393e0e6921ecbf6921a5eb691012f568ecdfaa68afc54b688e26926888f6dc6877815a67d3f71567c3cc0d67a88a37679a5fa0674d25b66741f6aa6738966b673424326711cf2a670b12c766c80b7566c7d28466bfa6f666ad7399668a8a7b668876656685bbcb6680f7ff66478a846626f0c46621603a661c732a660bb42565ef15fa65ebc3ea
  | 6, 15 => 0x73a7966d73388c677332181f73186ed672f5765372e27c3a72cf2ede72aac89a7298d9a37276daf272523554724c17e27243ec6c72223530721509ae71e73c0e71cf1c0a71be076571a9643b719b5bbe70d538f2709cc63270643e85704f6a7b704f405f703d27fd702b59b67028496d70172929701691ec7007986c6ffe3d096fc13b4e6fb7f6eb6fb1d3d96f766de26f723fe96f496b4e6f46ac7b6f4395556ef691846ee785fc6ed880526ed843656ebd57ef6ea43f3a6e9e6d776e66862c6e458e826e12fa816df7c8646df797666dd46a746d72ef376d69e5cf6d5f81be6d281fbe6d264d456ce67d4d6ccab9e86cbfad2a6cb6da576cb46a0c6ca6b357
  | 6, 16 => 0x79ba08db79b673ec79ad378079847ba0797da5c0796c6bcd7961ee367952a631794d8385794bf3f37942f6bc792df57c790087b778f463f378f2e4c978e0a81978d60e8278d5dad778a40efb787ac8447843c5ea78305a7d781c2e8277e3282077c4b1447784776877550468774a7911773754fc772633777722710d7705a68276ea747c76e9365176ca45c776bd8a8c76a9d54376a3c8f5761bee3675f4f01875ee372d75ed04cf75a61c9275669c00755a6dc77534df8b753368ee74f66e2e74ed443e74e8e1f874d7e0ad74d44edc74c1d5d974ae2f4074a3baee748740dc746a5acf746738527466764a7460e1ba744bcd4e7445d9ac741e2fd773c0d7ab
  | 6, 17 => 0x7fa5ca937f9dcf977f7cea687f6599de7f5fb6637f346c797f0105ab7ebebec37ebc55d67ebbd0217ea79d8e7e8c62627e8bd46d7e70497e7e6c0e627e6b37797e662d4b7e4118b87e3042777e2825457e1953137e189dd87e0d86e47e019bfe7dffc10e7dbd3e257db40f0d7dabf5bd7da426277d42e22e7d33988d7d1812c87cf6abe67cf539e27cee1c6f7c9ac3177c835dca7c6a98877c5e53997c5c379d7c41d1a27c25cbec7c1644247be157c17bdf91897bce1c077bc7a4607ba8d0147b938ce87b8a22687b80e0d17b6e33597af1836b7ae674f47a8c63f97a6869d77a1ea6227a09b91f79deb99079dc567879d6ee7079cf0a1b79bff56a79bc1d3b
  | 6, 18 => 0x85401ac685347d9f8514a21285110882850d27538502c6c08502866184d28a8384bb57e984b5f15a848fb5f9847646b784757cba847377638472e288845691e4844b04f9842e874f840845dd8400f28f83cb916083ca7e8583c0895783bbd37683b3050c83a5db0c837ea7848373db29836f2b47836dc3d683461fd78331b2ce8326f1ad831c10398303923982fd8b2a82e47abd82b41b9d827b89de8255b9078250ae2b824f944582415543823c4830823631ec8230877c81d6f8c081bd20d981b541e481a9b2eb817645f3814048c9812b052180fede9880fce22f80e31f06809b11508088ee7580885fea8087099f806a6a9b8005adbc8002b2617ffc4c8b
  | 6, 19 => 0x8ba1c52c8ba063bc8b86f96b8b7f2d768b7035648b3498258b14505d8b1219788b0964768afb7ec68af957958adb12158acff6fb8a7687868a6e833a8a5c60948a3a33788a1f0fe08a047f3289d3a35a89a5ce7a898a6a5f897288e38924b56c8918210c8913d82b88f189aa88f1239888ec131288b9c3c388aca281887af40c887adca888343d62882cc9808801feaa87e861bd87cc12aa87c17e8787ba46a787a267fb879c7459876e1d31876d61f287687ec98755e82f87551a4f8743b743873dc3a186d81e7786ca85fc869c0bea868d437186894b9d868889e2861b729a86017db485e5159985e2051f85cd759f85c8103985c2bef0857113ac8554a79f
  | 6, 20 => 0x9280433792120ffa91f7440b91f50abc91ef972891e2fd0f91ca25c89195fcf491844c57916f10919158140991565bbb913f1edb9132a11391200f3a90f7ab0390f3dba290d7eca190b5a53b908fbf90906ead75906afa54904bd94290316cb0900ffcbd900e76629003ac318f6e5e9c8f4b17338f4330258f40fac68f328bc08f2437a78f09deba8effd2e18e9c39338e756e3a8e640b2e8e58c91a8e4cf1e38e4c076e8e355f3f8e23c0778dcd4bc98db66c738d8503ae8d684e228d3844f58d2297208d11e9cc8cff9f0a8cf50b338cde57f88ca41e328c98febe8c965a7b8c67fd978c456d7a8c1f32658c1d061f8bf7d2038bdf43418bd00b3a8bb36b57
  | 6, 21 => 0x9a15e7e899fe7a3899f77fea99e3de1e99885fb999574d21993a8e90993299f0991c1a719912741d990d267498f5940998e0db9898cbbc439892e2fd988113159871db1c986797969852f4fe983d0711982adbb59816f00697ff532d97cc1767975ed02b9734d2d796fc4b2a96aa5a249686448496639a3e96035f1195d577d395753c579544e0b494e424a694cce0a0948c19af948294449480bef1946e2fe89462b80e944a693c94483744943dd9ee942d68f7942578b39407a22d93fd4e9793dca16e939d5c0693967f75938a29819356273093555a6e934496f8933b110492e1d45e92bc0a0792b58a0492b18d5a92aefda5929db488929b8114928b0726
  | 6, 22 => 0x9ff21df49fd5389a9fd4ecfb9f9677639f8c5b059f838d6b9f777c8e9f7687e29f384a329f1e554c9f054aaa9edbc1f79ed5c8239e6aeb0a9e5219739e314adf9e1424029e1401399e0c3a529df48a4b9df368bb9de82d6b9dc571129dbc80f79db7f1b39db77a2e9da537809d927dfa9d8f59869d6876ec9d6060569d4ea0a89cdae0bf9cd905209cce32699ccc19ab9ca9741a9ca3a18f9c8e94219c7c2dad9c6428d69c5e3aac9c511a609c41891f9c3073a59c1d68a19c1292999bf269a89bcbc4fc9bcb15519bb1f3359ba78b859b8e83d39b3859ac9adc579d9ad404d69aa1fb479a970c6a9a95cfa19a7da6e59a727f359a69739a9a28f5199a272de5
  | 6, 23 => 0xa6d9b9f9a6b74a89a68a2407a6821376a66dc3a1a66a4a6ea65ea237a65899d1a655fdfea60c24b1a5e01288a5b82e9ea5b3f3fca5b0cee8a57fba1ba5681eaca51f6ea3a51461e5a50cae9ea4e7811da4e5e5c5a4dc2004a4d17b18a48e133ea424aee7a3f4dadfa3d71799a3ce9304a3c0589fa3b38d84a3b1d4eba3630f8ba3491945a3387437a3338ac1a323d1d6a2c4f949a2bdc5faa2664891a25f9f20a2436531a235de8ba22b998da21c8bd3a1ec5012a1d414c2a1c958ada1c674a6a1c64a8aa1b2a572a19872e6a1937c67a18df2c9a17b316da17a5b24a1707eeaa16aa7f5a144dbd8a129565ea0fdc105a0c8151fa0c4538aa05639b79ff788ff
  | 6, 24 => 0xae95f3fcae5892aeae5807fcae2a9f83ae1a988cae0c5ac6adf067ebadee3baeadc919e2ada5976fad8e852dad87438dad6a692aad53df27ad4b22e9ad4ae950ad2c9568accb4d93acc7cbc8ac64c932ac58ed2bac401ebaac21d46fac092051abc323b7abb780baabb50ed8ab9d8bd4ab86ccdaab5941deab58fe01ab5134f3aaf972f6aae4eca8aa54cce7aa1d3045a9f08a16a9cf9bb0a9a36cb1a9a24419a963c469a957650aa9550c6ba9303295a923f1c2a9188130a9160d7ba8f9c62da8e4ef5ca8ce644aa8c75e17a8c1066ea85c7758a84b50eba7ee5894a7e202c5a79b6136a76277f7a753e944a749d23ba7305970a726e17ea6f5388ca6e0c42e
  | 6, 25 => 0xb5156f1ab4e69fc1b4d3ee5bb4d12d4db4bc7021b479dde1b473bf25b4565933b42b7e98b4233395b41e14e5b41c591bb3f7a87bb3ddb367b3a11441b399713cb38ca408b36f8b01b36cf23db34e23acb348b8a1b3409a61b3150e2bb3059859b2f2f20fb2e88c22b2e6745bb2c8d7c5b2bbd4a4b2bb96b9b2ba60ccb2b79cd3b2b5749db29f6418b28e6158b26e772cb23cc466b1b6a2f1b173e541b13ce325b12a3107b128d2adb1131ba4b104a936b0cb42afb0c74c78b0b46aecb0a57296b07bd8ffb0775350b071a241b061a673b02c1017b016595fafff3aceaf79efd1af7648c1af692d46af30fe06aeea3562aebeb8ddaeb2b0ebaea7a42dae98a7fa
  | 6, 26 => 0xba284365ba2280fcba1ecb73ba1a989db9fb368eb9fa6301b9f3bc1db9e8af5fb9c45e4eb9b39b28b9ab478db99e8d13b944649fb9341b68b8f8fc61b8bf4dffb89b007db8940c8ab86ace65b8553a6cb84c41f8b845f2c3b839c0e4b82815c5b812636ab80761e7b7f28452b7d4bed7b7c9650db7c1b355b7a6f664b79c0266b7921374b785fd33b750cc4db74e6b6cb73d51aeb7375793b72fd6a0b718087ab6ec4614b6eae5c7b6e08928b6c09d8cb6bcd302b6ac893fb6a8623cb69fb3f2b6624043b626c2e9b61460a7b601516db6007ed7b5f8dae2b5f57b2db5bdd1e9b5a2e9cab5810d73b573c72eb561f170b55cad32b54b60a1b52dd880b5254638
  | 6, 27 => 0xc3d096a4c3baea2dc3b86d42c375f955c36b6523c359bc8ac2e0a862c2be4c71c2b1ca53c2a4578bc29a51a8c29795dfc2923671c280de30c237972ec2222d78c21f7063c216273ec200e2e2c1ea0bffc1dddfccc1c3eae6c1876ed0c17b7f64c17980f9c13e1e8cc122ec71c0e48d2fc0e3e1f8c0df41dbc0aa12cac07a2c44c05b1a54c0590ca7bffce247bfcb883ebf762516bf6964e8bf45a2eabf3808afbf16ad12bf0e4edabe28ddb2be2129a2be04800fbde33854bdd32c82bdb93cd6bdb1d094bd751000bd38c873bd19efbcbcbae7e9bca9122bbc703361bc6faeb0bc1071f1bbfa99f8bbd776b0bb5fe577bb0a33ccbad50313ba65dbd6ba5a61ec
  | 6, 28 => 0xc9a47334c97a82c9c9629271c92ca15cc9113a5fc8f16790c8f0a695c8bf69fac88225ccc8747b1ac85c2637c83ef911c80486b3c7f8b3dec7d0788ec7b5f8c0c7ac3e4dc79e75a9c799c625c7902569c771c7d6c7678797c7592c25c756fb03c73fc4f1c735b8b5c7349d41c72d62cfc6cbd1a8c6cae7a4c6ca9b3bc6afb8c4c6a7f0c5c699cf25c698fe36c640f709c62a5ef8c612bf9cc5e00587c5ca3b38c5ba9f02c5b30f05c58596cbc57e2f84c54ba0cac5136691c5117cbfc50d3d9ec5048c20c50133acc5005d91c4cf76b7c4bdc8fdc4b65fd8c4ae8ce6c49ae229c48e0f44c487a40bc480cbb4c46f8666c465c370c4221afcc4092b3dc3f58a24
  | 6, 29 => 0xd085de35d06bedf0d03cddabd0352689d024fb53cffab295cff7cfbdcfec73a6cf60d8edcf2ebc7fcf0e756bcf012dddcef77fe4cee29adbcedc76ebce5428c0ce4f0824ce2d033ecd9d87ffcd9b80fdcd97be1ecd8165d0cd7bc5d5cd694369cd51d13bcd3f1bdfcd1a403dcd0c7999ccd464dcccd2e0f7ccc98838ccc6d1ccccbb6ac7cca55736cc9e836fcc6e7310cc5aac27cc46cd98cc2f5768cc15e8accc003137cbdb53e5cbb4d6a2cb93e03ecb741dd8cb4d2461cb4b0206cb442bedcb3ddcb8cb08075acb03e5f5cae8ae21cadbae75cacd285ccac21cb6cab9a254ca7b867bca48b642ca42e0c1ca1fae1bca136dafc9f928a4c9e4cdb3c9a57ac7
  | 6, 30 => 0xd96b7b26d9647bd0d908122bd90634bad87c9914d877d9f3d857ce59d803ef8ad7e10fc0d7d2d833d7ae49cdd75d2b5ad758cdc7d740a434d7288efad7011532d6d57840d6bfe655d6b2d422d6691115d665e818d6423237d614e71ed5fe33e3d5b63666d59c4180d5908256d587285bd4efef5ad4dd4ea7d4d411d2d49b026ad494b939d40bf047d4063ec3d3fbbc43d3dd71b4d3d32c02d3b21256d3979c4fd378238ed376930fd3667cc4d32fe1add310a41ad2fa22ffd2f84e60d2d1a5b1d2b383e2d294a9b4d2715deed26527e7d24aaebdd21a5b9ed210ff83d1fbad68d1df93b0d1a34fb3d17df2a7d12070fed1191397d0e4bf6bd0da2292d0b9d72e
  | 6, 31 => 0xe134fb8be1335efde0a604e7e0632a72e0612d5ee054aec2e0430d4fe02f146ae0122a32dff97c45dff5a6efdfaffbefdf8aed44df89049bdf88e8a0df7df2b0df56cbe4df35d370df312fc2df2f86c6df2c8767df2a53e3df21353bdef81b2cdea7f1c0de743637de6fc3b9de67d8a8de4e3a7fde00eed6ddef9675dddf9d47dddd30d4ddbbdbdcdda09adcdd78e61bdd5389e8dd3b6860dd3073b1dcf6714cdcc57bf1dcc02e37dca2c892dc369584dbedfdfcdb79a63ddb6227cbdb256737db1bc209db02d8fadafd53eddafc49ffdae53a4ddac86283dab65ea0dab5d8dfdab059badaa42842da9d9947da9819ecda83fd7cda06df54d9cf4590d9aef127
  | 6, 32 => 0xe7eb144ae7dc6175e7a5f32be74c36a7e747053ee7409d00e72101e6e7146636e708ad03e6f27c41e6d02556e6a9fc4be68852d7e676dd55e671749ee650bdace61dbf77e5f4be78e5dce5efe5d89510e5d2ac75e5a893e2e584970de58204dae5679a30e55af2ade5537acfe550bda7e54af411e5112b25e4f948cde4e0e440e4d77da5e4d1e034e4a5b7dde49b39a8e45c47f4e45a81cde430bd3fe38af691e38698aee37f4cd6e37907e1e335c3d3e319853de317fccde316675fe311aa77e2e95e6fe2c4efd0e2b23c11e2a423ade28be96ee27ce94ae26b219ae25b306be25316bbe23bf65ce2179a92e2065f60e1fda5ace1f157ede1c2782ee145a0af
  | 6, 33 => 0xefd1a167efbd6360efb699f9ef8adb71ef6c6766ef1e5e4eef1aafdeef179b05eed41264ee96fe63ee3f4a8eee343dd0ee1b43fdee0c738cedb92b30edadc2d4ed7903f1ed5a1f83ed50e68eed448ad2ed35e97ced1c2ad2ed1a5339ed14e0faed14113aed04c123ecfe3b71eca0fdf6ec65e227ec3bf07cec30d88bec24d236ec152100ec0d4252ebffa574ebf14dd6ebdda1e5ebc43fbcebae919aeb80b6eceb7753cfeb37aa6deb0c9446eb0c2bfdeaf3f0adeaec6da5ead8f9b5eab3c607eaadceb4ea948b10ea939c50ea84bc13ea1c90f8ea1877a6ea00999be9da0b40e9b3a7dce97252eae9426e8de9167a85e901e5fee8f61dd8e849c656e82451a1
  | 6, 34 => 0xf602f2b3f5e2841bf5d06147f5cbfda5f5b3859cf5ab74e9f5a4956af5929109f53953dff51912dbf5175ac9f4fba4a7f4f9e1faf4e157daf4bf56f8f4ad4080f4a75d90f4865734f41f960df41b4a31f4166038f3cdea7ef3b91edef3a5dbb5f3a30cc9f385af17f3782732f34c419cf34b7220f3400ad3f326fe5ff30b6077f300e757f2ed90e4f2ec4f5bf2d73ca8f2d14906f2bf7865f2b2e1e0f274d3f8f2500e80f24fe464f24535a7f22bfdbbf21735f1f2142f58f204cb47f1ff73b9f1b1b8a3f1a4d52cf1a0c301f18ea2a4f1522293f1462474f1258005f0f73589f0bdfbf4f0bb3d21f07636edf0714e3cf04d10f8f00caaefeff00f83efef21a6
  | 6, 35 => 0xfc2f1863fc17b468fc022b61fbfdead3fbf13dc3fbdcfa7dfba38222fb7e49c5fb785df9fb4eabbefb263271fb19ee34fb067f0efafa0a33fae5e85cfae14c1efadc3843fad67edcfa9f241afa9c7873fa8be7f2fa7ce15cfa6e20f2fa2e52fffa1f418bfa1ee6a6fa0096f8f9ea6636f9ea6467f9e72863f9e65ef9f9c5e7f4f97a9bb6f96c37aff967373cf93a7825f9294722f8d89f87f8b18d5af8aba76cf89fa536f84a3846f829dfe0f81e021df80feafaf7d8f2dff7bf5165f7bb7936f7b7534cf7b5cfe7f7ab2a36f79dcc81f797df51f7911ec1f790f4a5f76d0dfcf74cdf80f6c2b189f686fcc4f66e977af66afed4f668c031f64c7153f60a7b5b
  | 6, 36 => 0xfffcab18ffd654bbffc0ee5cffadfce3ffaad520ffa1059aff75a1eeff598dd9ff50bfabff34dafdff343c92ff18b6cdfeb5954ffe6b3c8cfe641614fe5969b0fe3de575fe1eeff3fe16bc07fdf10938fdec5896fde02635fdc126c9fdb7f518fd7ae96cfd3c3506fd33c874fd22d31ffd17d1bcfcf9e8fdfc8bbe5dfc8b3068fc32b63f
  | 7, 0 => 0x2ce410e52bb164252a3149d129989ac2289b38b228938e01285a208628384c9b27d7af5b270d52a32673c9ce26460bbe253422e624fe151c24a032fc22ec1f372100ebab20a3a60d1fa5db851f691af11eb71bda1e68f14e1c5d81641c168bed1be1f9781bde04401b8e04da1acbddc71aaf9f311a81b71a1850e30716efb45616da217914c1a58d14afa1aa1450d9ba1444a9b5120450361201c27a11e7cd94119f7c540ea8706b0d269c4a0d14f4620d0d1e2f0bf45c850b8b0e640afefb05091b8bef09001826081de5f405cb228a0569d20e05304ddc052795b2044e667703b5e5e903a809000205d3ff01fd7f1b00a1405b0091c1890030e67c00006513
  | 7, 1 => 0x5755de3e5695347555835f945499cd6752e90fe9523d81b051b16e515105c3a04fee7b674ed059404e47719d4e2ffb6d4e2f9c214dff09a44d74c1dd4d4c88cf4c1c455a4b98d5004afc364549445596491f9f7048d06f7b48ce277c48cb8ba948512ba4473ecbde472e055f472a00a4460e446945f44f8344d0662e429514f9418d4402410e0e704090f4b53d6b66b03d0c9a153b68b60b3b1a2ded3b0e8a8f3ab958783a33bd14399ca66b393df5b337da229e36487f013627e8cb358d480d34e41ba7343d686b33f9da02337cde2a33054d3b32e1b836327939dc3139f6ef3120020930ead9672f9824cb2f8f29322f563d172e5426bc2d6c78762d299f7e
  | 7, 2 => 0x8852739a87c081bc8785bcf0868dd36a8610d792858bf50a83cdf05783b3fb71831faa8c8233f95e81a5147181357f027ed29f3b7e8c62627dffc10e7d1812c87b13a5737acc46037a96a99b799e7086794d83857853c2607839cd7a77e3282076ade485761bee3675a6680a747577fd744bcd4e7445d9ac7435e8ff71be07657192843a6fba6cfa6e66862c6da1da9f6d7c93306c091bb66b07f9c36ab349886a0f53d06888f6dc68884d476877cb866711cf2a66c80b756685bbcb653667d8649c40aa648c8d73643375bc63a4a6ba61ad965a60f092d460d834c35f542ded5e11b6335d490d725d14cb615b4da48d5b4d5b5459d479d958446e8f57586064
  | 7, 3 => 0xaeb2b205abc7f008aa55eb51a7f95c36a78aa80fa66dc3a1a4d17b18a4c4297fa44567b9a3d4c07da3868a3da3491945a3098e65a2201e7da1944aaca16452a8a0ffbe86a0acb244a05639b79ff788ff9fbd8aa89eb03ec29e1bd5bf9e0ad3b09dbc80f79db09a989d51c5ee9c94cf369b942d679ad404d69a727f3598cb39c29775679496134ad595ea24b1951bcd1e93fd4e9793d0639a93b66eb4938a29819360afdc933610cb9282389a9204ffa790eadd1d90522e0e8fea2f118f6e5e9c8f6a6b898e9142a78e72be008dae27558d170dcb8cff9f0a8cfd18e58c7e9ded8c5054668b622bdb8b14505d8afb7ec68ab6b04b8947884588fa7fb388bbe233
  | 7, 4 => 0xdd7e052cdbdb81addbb40ce1dab5d8dfda547b24da226944d8b6a7a5d7e10fc0d79d5069d704a15ad5fe33e3d543b5f3d410a580d3b21256d389dde9d3798aa9d210ff83cf7d53b5ce30270ccc47a547cc3269eecc003137cafecd51caed0908c99fd69fc8ec71bfc7d0788ec7ac3e4dc7a5af52c771c7d6c75fc3f3c72d62cfc6b1a4a1c692d749c68eba89c610db75c44ff00ec2be4c71c0c3c02ebfa8fee2beff6a1fbd5303dcbc5ef589bc569538bba8f595bb5360b3b9d991f0b9990584b99876f9b94d193eb8651bf4b7cc6ce5b60b817eb479dde1b447dafcb3ce3ca8b2df212ab1f37632b1ba6d0fb1b6a2f1b166c5ebb12a3107b061d295af2a4383
  | 7, 5 => 0xff18b6cdfbdcfa7dfb7e49c5fb534a36fb439ac1fb2e9981faf24518fad67edcfa1ea177f8d43880f75822e7f64c7153f467baa1f3bda158f354f555f26747dff2500e80f21302d4f204cb47f1120e1af0bdfbf4f09ecd18f054d800efd0ee2befc8dff8ef75757fee3f4a8eee1b43fded4766b6ecca6adeec719de3ebddf4f0ebd8eed4ea8783a3ea6d8ebdea18036de8865fd0e822043fe708ad03e6a9fc4be66f4d47e4c76770e2cd9f8ae1f4d5eae1e6525fe18bd8efe185d94fe14111c7e02f146adff5a6efdf323e79dea8d90c
  | 8, 0 => 0xe8865fd0d3b21256b479dde18cff9f0a26460bbe
  | _, _ => 0
def CHint : Nat → Nat
  | 0 => 0xc206c102881182071020000810500180208c110481202421020000a10380988408810088118a62102204062040101c408c00188100c0710200081104801924090420481192601020000e10300004206000000198260102104062040800c408000000100000001340022040000000a00000004000000000000003
  | 1 => 0x881c4080000841102209020280e20428814408001044100a031022040e20482192408d1210810a260102244c020440980408c903881192011023404120460804408810288110007102000c910340900408c402881188071022400220464004408c90188119264102000401036001440851008811800710200806204
  | 2 => 0x209024081102881192051022100220428004408113108100005082320c02040001c2080021041188011023440a2044801c408003104118203102414c020420804408060088120062902048c0204208804081210481004051020180a2040010020a4102881082071020008d10342014408840388110a42102314c0204
  | 3 => 0x64014408c80388110a051022140e20448804408c00088100002882314022046280c408d10088110005102340062042001440840038810a2071020400e204680144080031441000428820008010400080208003204100003082000c910462814408c5038810a0051024000e20400182208413048102242102104c0204
  | 4 => 0x19003102214022044280c408900188110001102200062044881c4084000881020051021400e204
  | _ => 0
def cutHintAt (i : Nat) : Nat := fld (CHint (i / 32)) 31 (i % 32)
def CV : Nat → Nat → Nat
  | 4, 0 => 0x105010504030201010101020102010200000100
  | 5, 0 => 0xb1109100a01010e00010a0f0e010d0b00060c02050b0a050509080607060001
  | 5, 1 => 0x31f00050a011e1e0a1d070a1c0a0201011b1a0119121817160115140a091312
  | 5, 2 => 0x11f28270626011819020a2505250624020e06131a090111232221010a032001
  | 5, 3 => 0xa0b0624012b01200a0001020200020607242a010129000100240a0602050302
  | 5, 4 => 0x223000d0a000302061f02090001061a302f0c2e2d0a15010120240619252c24
  | 5, 5 => 0x206370601050336353424330024000a0032252b1f310a232605230400150009
  | 5, 6 => 0xb3b2105070120010a0101043a0a060a020a0a0630013918180c0c3802010b17
  | 5, 7 => 0x230030201010509000a360a3f2413110a1f000c3e00013c00203d3c0a012301
  | 5, 8 => 0x9443f0343010a420c12180241000d180b0c0a02021602180a1409400506011f
  | 5, 9 => 0xa3c11000a000a0105004700470b02020105120505154601014538201f0109
  | 5, 10 => 0x52401010a0124022e15380119050506370c3d023c3c3f2304492100130c483c
  | 5, 11 => 0x491748010c210001410a0a02062b3c090101011705140d024a00470949130503
  | 5, 12 => 0x3f2c3709003c0a2800000d02023c3308074b001801180c0c032b022400240009
  | 5, 13 => 0x524000b06030c240b3f4d050a000a0a470a3f050203011800050449244c0548
  | 5, 14 => 0x474d034d0a360e01060b0f0a012117012b00020147370900232409210a1e0000
  | 5, 15 => 0x3f4c251c0a024a4f021e0c1d24350d030b05014e03020a05010a010a06011f0a
  | 5, 16 => 0x12010101473d0b060202033f410a0a4124010003183e500a0c01012436094506
  | 5, 17 => 0x113021118371706233c3c2f2f012351355103020121021e010a18241f000902
  | 5, 18 => 0xa534d520001522c011f4645022b350101000603014d050b4d2401050602120f
  | 5, 19 => 0x4a14062c0a4106350306061f241e00001d031f36060155000e0100070c541809
  | 5, 20 => 0x70c00050e010a014b120556014c0b014a461845013c020a2b010a01470b0206
  | 5, 21 => 0x2c4d572258240a18240d0c572b03001f022101010d190f000a24122f010a1202
  | 5, 22 => 0x240218090d0901060c0309040b3346170501070b03350e065a010a0306590a02
  | 5, 23 => 0x5040101231d240500192e0a0223011d333c0b07001302030911053712300002
  | 5, 24 => 0x25000d0519003c035c0b0e494b05482401030b030a0d2401005b003f0a4a0301
  | 5, 25 => 0x50724010505020e0100240c440a0a0b05000a0a045e010601045d0302051401
  | 5, 26 => 0x2140709481101250c13114709052b0b010412494920134813050301110a3f0c
  | 5, 27 => 0x505111f0101064c0a010105060a091b1a1a06200a01010a09020b020202001f
  | 5, 28 => 0x1240618013e0103000f0a0600020301052521035d000206033f5f480500052b
  | 5, 29 => 0x13203704010e49031713480111490e01050a0a0b1f0106034601024500170505
  | 5, 30 => 0xb0603160a0103050b01180c02020a3c010d37010601010b0e01002b4b254906
  | 5, 31 => 0xf490a0415130a2b36250024242501232b121801360c60510b010533000c2e38
  | 5, 32 => 0x2c530501010105010701590c542406060024030a010241230a0121020124014c
  | 5, 33 => 0x13f01220b0104240a05000a0a244b47470205371801253302453c0151016147
  | 5, 34 => 0x120011031d041f1f122f01512e3805050500620600020018002b00240c050a19
  | 5, 35 => 0x24000a051703012c0a410e3c4c0101410a00002b0a630f0919012001003d0b13
  | 5, 36 => 0x41f2f470e0a050a1f004b010a0101010b060905010305460845060101020701
  | 5, 37 => 0x900050147011f01304a0147010217470003060a09060136020a05240f370151
  | 5, 38 => 0xb0a6402011901030601180c220a2524160a4f05240208120202010501240505
  | 5, 39 => 0x10a000a49061c0c1301010a0901246501240500
  | 6, 0 => 0x5700000305000102691800060563000b18026867570e0c66001f005700010600
  | 6, 1 => 0x240b03060668020510000518013e00066a010c00001000010505063c0a5705
  | 6, 2 => 0x50a0503180b000b0103020a0c004f6c000006156b003e031910690510000552
  | 6, 3 => 0x863060069003e0b01001969000156063e59013e59690105060969062c2c3a3a
  | 6, 4 => 0x600006a693e0101101b0503106a6a3c59591b59050257572357050b21020015
  | 6, 5 => 0x10000010c1f57000b1800010524010b0c3e060106576905011b066d6c060102
  | 6, 6 => 0x6900020659060618010c0157062c00170000025605035905573618016a57
  | 6, 7 => 0x2000047010606050b1e0302001d00006e06185900000357001b0663050b033c
  | 6, 8 => 0x11103005900690105060002031b030619060c6b0068000301221b036d062500
  | 6, 9 => 0x16800630600000118055970010c02590059020a035506016f4913483e690102
  | 6, 10 => 0x57000563011b590603010b1b0a0a635205001b00000102590024050020006a06
  | 6, 11 => 0x56c06012b170556067106015636590001573a563e016d1b1f47050c3e000506
  | 6, 12 => 0x1011806590c2052056857692406003a006e030306060303240009590206060a
  | 6, 13 => 0x6030601023e1b02693e00060659596901570b576b6e000c1b0518630600
  | 6, 14 => 0x1f5941000601017306722405035906053e0102590b5957060101690656570037
  | 6, 15 => 0x33b01026b011f02050a03016e033e0201000102003e0c520101063a00010024
  | 6, 16 => 0x30025066863000500000003030003010259053a0b07570603026b5963525700
  | 6, 17 => 0x30005000224011b1f18003e0130050648690111741f6c5702013e0337240a00
  | 6, 18 => 0x6901010056033a030052063e590301100157100000050559000059590a01573a
  | 6, 19 => 0x60069596a00570059000605000549033e3e0113063e02000048056969021b11
  | 6, 20 => 0x5003e0001056906000620001f181b000503010c5703021f062c5703183e036d
  | 6, 21 => 0x6e01021b066d02066d0103000606693e0641680052013c0256050102050100
  | 6, 22 => 0x61f030301063a003e02023e2c3e0a69010602010224032b5900683e1b0a5624
  | 6, 23 => 0x3e030102691f0a010500006a3e02030103006901016969030a0b06030002
  | 6, 24 => 0x32010205006c0a0500050c00063e57193e000500030b0600005c0606006300
  | 6, 25 => 0x1b014f161b1b000008140006060501003e53241b051002690a0006020303015d
  | 6, 26 => 0x3630103035752755900022d015701040549016c1306020006050002056e0569
  | 6, 27 => 0x4491b00006306130048050311061f691b033a002c03026d060b3a0a01000100
  | 6, 28 => 0x505053a00060500591b03012447033e020017523e680a6901011f6937052c36
  | 6, 29 => 0x2010203777659013a013a01036a24000203061000020e186e01014b0a6e0163
  | 6, 30 => 0x14701061b1301000256013e11180a560c006c25053a6c0163053a0b01060578
  | 6, 31 => 0x63e020603055905050557011f1b056d1b000a00686800000100050502022b
  | 6, 32 => 0x500791b000006001b00000a030001413e0b3e0a0a5b000205000000060001
  | 6, 33 => 0x3e06051b116e7a69061b6969000d056905121b003a000559013c050605000363
  | 6, 34 => 0x152053e0a00572c2b571f6d5905016d680057630603034918133e48563e0c00
  | 6, 35 => 0x301050118050c033e0200060b1b6e000100693f050b0a330003031b0b010200
  | 6, 36 => 0x693a0203056c06010200136b0b05000211250363050101013a0b0101050a011f
  | 6, 37 => 0x505230006106b2b002100680200062f0105016e055103563e026e0500056e00
  | 6, 38 => 0x602035700595201187d06570306570c7c6d000306017b06010c060501686837
  | 6, 39 => 0x590b0105240169060600003c06016c011b05590157201800010c060a10010202
  | 6, 40 => 0x6a80026e001b0369030500010224003a000659247f0157017e1b0118050110
  | 6, 41 => 0x1b01000103590924573e57180e573f0c4b016d3e185702180c28693a0202016a
  | 6, 42 => 0x226c0259066c0300636c0557410600013a010006011b3e0a1b050669030605
  | 6, 43 => 0x69065681010b1b686a473e06000106696b006e05476d03020b3a3a061806520a
  | 6, 44 => 0x5050500000105050f5969630105576c003d24021018003e68410c003e3701
  | 6, 45 => 0x2594d6a82005257000124010518183e05050c3e0c000a006952690301690503
  | 6, 46 => 0x6b011b014659450201023a0a6c015900051f0a10010005355703020100015957
  | 6, 47 => 0x159030c001f055706050a000306006a240169036a003e03016a09003e003a02
  | 6, 48 => 0x6010000020c0257000c6c0a25000641240005060505011b0103180003060c18
  | 6, 49 => 0x696806023e006a05186369630c016c0224010a3a1503183a0c0620013e4a0363
  | 6, 50 => 0x57000306690600050602022024060c061f0e030a4b0100003e05006900000205
  | 6, 51 => 0x593a0b016a063e2a0159016c2901001b000b063c020b573e0606063e561b226e
  | 6, 52 => 0x5903030311050002063a246c00030102010559001b240c0103060a24006b0000
  | 6, 53 => 0x31b830106001f0118520200096b01050a036806035700490756010013016a48
  | 6, 54 => 0x3e150603020600030a1b03030a05011f1b1b3e000e4b03010a10021b0a000203
  | 6, 55 => 0x1031800050c0106010301692b4801116c061f651b1b1a56060200013a001901
  | 6, 56 => 0x100103036a63010b3e0000030e06005906004b0205035759630b590105570601
  | 6, 57 => 0x306000102566c1b01022506050259030618521b570200310c0100001b26031b
  | 6, 58 => 0x3e360000018469053e011f172057590357470359561f012c02035e6b02060501
  | 6, 59 => 0x1b3a2001632c0163033e031b036802010c06060605171b065468578601850501
  | 6, 60 => 0x20059020a15060a050600000205051b020103050506000300030001030a0503
  | 6, 61 => 0x124060609010269063a0302590b01576d0b0305030059005703000306050101
  | 6, 62 => 0x56050069052559000152003e003a3a63595259003c59000257571b02690001
  | 6, 63 => 0x10506063f00010657000656055904694901010a03576a135705100005010a3e
  | 6, 64 => 0x32c0103010005050501000000496b030502050b48060152026a0003032c0200
  | 6, 65 => 0x681b030000023e590359576902570500011001006b050002050b0563206300
  | 6, 66 => 0x595902005924577a2c590a6c01065702010b2b0a0001050056055601010c5719
  | 6, 67 => 0x5212106d1b03003e013e00010618060c430609010005420506030600001b003e
  | 6, 68 => 0x3e38060b881806690000870005360059010557065603060506010201056a6310
  | 6, 69 => 0x6c480606690001053e0201176a0200690b0036003a5701066c46052e004c4515
  | 6, 70 => 0x10157000202050003013e1801270c000007596903000000890505496c000005
  | 6, 71 => 0x502051b06590b5769013e570105100668065910036b370a636a3c0305066a59
  | 6, 72 => 0x3e000009026d06695900016b2c6a01245601015700004b6c02033e02690b10
  | 6, 73 => 0x3
  | 7, 0 => 0x695706026d06061b3e00000000023e6902683a066c00066a5701690001010600
  | 7, 1 => 0x6c0059060106066856063e060601000306000606020300066e06010000060006
  | 7, 2 => 0x263000268006e0102025957000006000006576d3e0669061b063a0603000069
  | 7, 3 => 0x6a526e69003e69576e3a0606060206036c000605000057066d000005061b0552
  | 7, 4 => 0x203000101006a05520663593e00690600063e3a036c10066b0501003a001b06
  | 7, 5 => 0x106300576d6b061b05000a06060600000368000606000359060001060006011b
  | 7, 6 => 0x20000000000010006026a0659060a3a0556066e060601060a3e000005520606
  | 7, 7 => 0x100010110003e6b69000300020a033a06035957066c52060000686302000000
  | 7, 8 => 0x6c006a060006010501011005056963006b0059065606001006006a0600060006
  | 7, 9 => 0x6952560063060606590600566d06030600000005063e063e0602590606570600
  | 7, 10 => 0x606050005060006576d590006061b5606065957060069000005680206060506
  | 7, 11 => 0x5957060606000610036b006e00003e006b0000
  | 8, 0 => 0x606060606
  | _, _ => 0
def chAt (s i : Nat) : Nat := fld (CH s (i / 64)) 32 (i % 64)
def cidxH (s h : Nat) : Nat := bsr (chAt s) h 13 0 (CN s)
def cidx (s : Nat) (zs : List Nat) : Nat := cidxH s (hk 0 zs)
def checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_52 roots_52 4 s ws hint
  | 1 => checkCutEntry dom_41 roots_41 4 s ws hint
  | 2 => checkCutEntry dom_45 roots_45 5 s ws hint
  | 3 => checkCutEntry dom_57 roots_57 6 s ws hint
  | 4 => checkCutEntry dom_53 roots_53 7 s ws hint
  | 5 => checkCutEntry dom_29 roots_29 5 s ws hint
  | 6 => checkCutEntry dom_49 roots_49 4 s ws hint
  | _ => false
def cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := cidxH s h
  decide (i < CN s) && (chAt s i == h) && checkCutByIdx s ws (cutHintAt (fld (CV s (i / 32)) 8 (i % 32)))

def cutHit (s : Nat) (ws : List Nat) : Bool := cutHitH s (hk 0 ws) ws

theorem cutHitH_sound {u ys} (h : cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_61 goalM u ys := by
  unfold cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_52 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_41 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_45 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_57 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_53 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_29 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_49 _ hc
  · contradiction
theorem cutHit_sound {u ys} (h : cutHit u ys = true) : ¬ RunD dom_61 goalM u ys := cutHitH_sound h

def ori (zs : List Nat) : List Nat := zs
theorem ori_ok {u ys} (h : RunD dom_61 goalM u ys) : RunD dom_61 goalM u (ori ys) := h
def Z (s : Nat) := bar dom_61 goalM pairsG r1sG r2sG mpG SD SS NN htAt idxH ori 0 pool6G cutHitH s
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
private theorem z4_32 : ∀ i, 32 ≤ i → i < 48 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 16 32 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z4_48 : ∀ i, 48 ≤ i → i < 60 → Z 4 i = true := span_ok (by decide +kernel : span (Z 4) 12 48 = true)
private theorem z4 : ∀ i, 0 ≤ i → i < 60 → Z 4 i = true := (range_split (range_split z4_0 z4_16) (range_split z4_32 z4_48))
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
private theorem z5_960 : ∀ i, 960 ≤ i → i < 967 → Z 5 i = true := span_ok (by decide +kernel : span (Z 5) 7 960 = true)
private theorem z5 : ∀ i, 0 ≤ i → i < 967 → Z 5 i = true := (range_split (range_split (range_split (range_split (range_split z5_0 (range_split z5_16 z5_32)) (range_split (range_split z5_48 z5_64) (range_split z5_80 z5_96))) (range_split (range_split (range_split z5_112 z5_128) (range_split z5_144 z5_160)) (range_split (range_split z5_176 z5_192) (range_split z5_208 z5_224)))) (range_split (range_split (range_split z5_240 (range_split z5_256 z5_272)) (range_split (range_split z5_288 z5_304) (range_split z5_320 z5_336))) (range_split (range_split (range_split z5_352 z5_368) (range_split z5_384 z5_400)) (range_split (range_split z5_416 z5_432) (range_split z5_448 z5_464))))) (range_split (range_split (range_split (range_split z5_480 (range_split z5_496 z5_512)) (range_split (range_split z5_528 z5_544) (range_split z5_560 z5_576))) (range_split (range_split (range_split z5_592 z5_608) (range_split z5_624 z5_640)) (range_split (range_split z5_656 z5_672) (range_split z5_688 z5_704)))) (range_split (range_split (range_split (range_split z5_720 z5_736) (range_split z5_752 z5_768)) (range_split (range_split z5_784 z5_800) (range_split z5_816 z5_832))) (range_split (range_split (range_split z5_848 z5_864) (range_split z5_880 z5_896)) (range_split (range_split z5_912 z5_928) (range_split z5_944 z5_960))))))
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
private theorem z6_1040 : ∀ i, 1040 ≤ i → i < 1056 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1040 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1056 : ∀ i, 1056 ≤ i → i < 1072 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1056 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1072 : ∀ i, 1072 ≤ i → i < 1088 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1072 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1088 : ∀ i, 1088 ≤ i → i < 1104 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1104 : ∀ i, 1104 ≤ i → i < 1120 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1104 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1120 : ∀ i, 1120 ≤ i → i < 1136 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1120 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1136 : ∀ i, 1136 ≤ i → i < 1152 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1136 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1152 : ∀ i, 1152 ≤ i → i < 1168 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1168 : ∀ i, 1168 ≤ i → i < 1184 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1168 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1184 : ∀ i, 1184 ≤ i → i < 1200 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1184 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1200 : ∀ i, 1200 ≤ i → i < 1216 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1200 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1216 : ∀ i, 1216 ≤ i → i < 1232 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1232 : ∀ i, 1232 ≤ i → i < 1248 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1232 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1248 : ∀ i, 1248 ≤ i → i < 1264 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1248 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1264 : ∀ i, 1264 ≤ i → i < 1280 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1264 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1280 : ∀ i, 1280 ≤ i → i < 1296 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1296 : ∀ i, 1296 ≤ i → i < 1312 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1296 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1312 : ∀ i, 1312 ≤ i → i < 1328 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1312 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1328 : ∀ i, 1328 ≤ i → i < 1344 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1328 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1344 : ∀ i, 1344 ≤ i → i < 1360 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1360 : ∀ i, 1360 ≤ i → i < 1376 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1360 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1376 : ∀ i, 1376 ≤ i → i < 1392 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1376 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1392 : ∀ i, 1392 ≤ i → i < 1408 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1392 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1408 : ∀ i, 1408 ≤ i → i < 1424 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1408 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1424 : ∀ i, 1424 ≤ i → i < 1440 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1424 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1440 : ∀ i, 1440 ≤ i → i < 1456 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1440 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1456 : ∀ i, 1456 ≤ i → i < 1472 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1456 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1472 : ∀ i, 1472 ≤ i → i < 1488 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1472 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1488 : ∀ i, 1488 ≤ i → i < 1504 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1488 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1504 : ∀ i, 1504 ≤ i → i < 1520 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1504 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1520 : ∀ i, 1520 ≤ i → i < 1536 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1520 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1536 : ∀ i, 1536 ≤ i → i < 1552 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1536 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1552 : ∀ i, 1552 ≤ i → i < 1568 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1552 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1568 : ∀ i, 1568 ≤ i → i < 1584 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1568 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1584 : ∀ i, 1584 ≤ i → i < 1600 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1584 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1600 : ∀ i, 1600 ≤ i → i < 1616 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1600 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1616 : ∀ i, 1616 ≤ i → i < 1632 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1616 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1632 : ∀ i, 1632 ≤ i → i < 1648 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1632 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1648 : ∀ i, 1648 ≤ i → i < 1664 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1648 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1664 : ∀ i, 1664 ≤ i → i < 1680 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1664 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1680 : ∀ i, 1680 ≤ i → i < 1696 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1680 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1696 : ∀ i, 1696 ≤ i → i < 1712 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1696 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1712 : ∀ i, 1712 ≤ i → i < 1728 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1712 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1728 : ∀ i, 1728 ≤ i → i < 1744 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1728 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1744 : ∀ i, 1744 ≤ i → i < 1760 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1744 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1760 : ∀ i, 1760 ≤ i → i < 1776 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1760 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1776 : ∀ i, 1776 ≤ i → i < 1792 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1776 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1792 : ∀ i, 1792 ≤ i → i < 1808 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1792 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1808 : ∀ i, 1808 ≤ i → i < 1824 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1808 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1824 : ∀ i, 1824 ≤ i → i < 1840 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 16 1824 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z6_1840 : ∀ i, 1840 ≤ i → i < 1841 → Z 6 i = true := span_ok (by decide +kernel : span (Z 6) 1 1840 = true)
private theorem z6 : ∀ i, 0 ≤ i → i < 1841 → Z 6 i = true := (range_split (range_split (range_split (range_split (range_split (range_split z6_0 (range_split z6_16 z6_32)) (range_split (range_split z6_48 z6_64) (range_split z6_80 z6_96))) (range_split (range_split z6_112 (range_split z6_128 z6_144)) (range_split (range_split z6_160 z6_176) (range_split z6_192 z6_208)))) (range_split (range_split (range_split z6_224 (range_split z6_240 z6_256)) (range_split (range_split z6_272 z6_288) (range_split z6_304 z6_320))) (range_split (range_split (range_split z6_336 z6_352) (range_split z6_368 z6_384)) (range_split (range_split z6_400 z6_416) (range_split z6_432 z6_448))))) (range_split (range_split (range_split (range_split z6_464 (range_split z6_480 z6_496)) (range_split (range_split z6_512 z6_528) (range_split z6_544 z6_560))) (range_split (range_split z6_576 (range_split z6_592 z6_608)) (range_split (range_split z6_624 z6_640) (range_split z6_656 z6_672)))) (range_split (range_split (range_split z6_688 (range_split z6_704 z6_720)) (range_split (range_split z6_736 z6_752) (range_split z6_768 z6_784))) (range_split (range_split (range_split z6_800 z6_816) (range_split z6_832 z6_848)) (range_split (range_split z6_864 z6_880) (range_split z6_896 z6_912)))))) (range_split (range_split (range_split (range_split (range_split z6_928 (range_split z6_944 z6_960)) (range_split (range_split z6_976 z6_992) (range_split z6_1008 z6_1024))) (range_split (range_split z6_1040 (range_split z6_1056 z6_1072)) (range_split (range_split z6_1088 z6_1104) (range_split z6_1120 z6_1136)))) (range_split (range_split (range_split z6_1152 (range_split z6_1168 z6_1184)) (range_split (range_split z6_1200 z6_1216) (range_split z6_1232 z6_1248))) (range_split (range_split (range_split z6_1264 z6_1280) (range_split z6_1296 z6_1312)) (range_split (range_split z6_1328 z6_1344) (range_split z6_1360 z6_1376))))) (range_split (range_split (range_split (range_split z6_1392 (range_split z6_1408 z6_1424)) (range_split (range_split z6_1440 z6_1456) (range_split z6_1472 z6_1488))) (range_split (range_split z6_1504 (range_split z6_1520 z6_1536)) (range_split (range_split z6_1552 z6_1568) (range_split z6_1584 z6_1600)))) (range_split (range_split (range_split z6_1616 (range_split z6_1632 z6_1648)) (range_split (range_split z6_1664 z6_1680) (range_split z6_1696 z6_1712))) (range_split (range_split (range_split z6_1728 z6_1744) (range_split z6_1760 z6_1776)) (range_split (range_split z6_1792 z6_1808) (range_split z6_1824 z6_1840)))))))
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
private theorem z7_480 : ∀ i, 480 ≤ i → i < 484 → Z 7 i = true := span_ok (by decide +kernel : span (Z 7) 4 480 = true)
private theorem z7 : ∀ i, 0 ≤ i → i < 484 → Z 7 i = true := (range_split (range_split (range_split (range_split z7_0 (range_split z7_16 z7_32)) (range_split (range_split z7_48 z7_64) (range_split z7_80 z7_96))) (range_split (range_split (range_split z7_112 z7_128) (range_split z7_144 z7_160)) (range_split (range_split z7_176 z7_192) (range_split z7_208 z7_224)))) (range_split (range_split (range_split (range_split z7_240 z7_256) (range_split z7_272 z7_288)) (range_split (range_split z7_304 z7_320) (range_split z7_336 z7_352))) (range_split (range_split (range_split z7_368 z7_384) (range_split z7_400 z7_416)) (range_split (range_split z7_432 z7_448) (range_split z7_464 z7_480)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_0 : ∀ i, 0 ≤ i → i < 16 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 16 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem z8_16 : ∀ i, 16 ≤ i → i < 27 → Z 8 i = true := span_ok (by decide +kernel : span (Z 8) 11 16 = true)
private theorem z8 : ∀ i, 0 ≤ i → i < 27 → Z 8 i = true := (range_split z8_0 z8_16)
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
  scr dom_61 goalM s pool6G xsM || cutHit s (ori xsM) || found SS NN idx s (ori xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem rootChecked : span RootG 6 4 = true := by decide +kernel

theorem proper_failG : ∀ zs ∈ xsM.sublists, zs ≠ xsM → unorientedCov pairsG zs = false := by decide +kernel

theorem noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_61 goalM s xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok rootChecked s hmin (by omega)
  unfold RootG at hr
  rw [scr_no pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact cutHit_sound hcut (ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) SD_eq (by decide +kernel) ori_ok cutHitH_sound checked s hs _ hf.1 (Run.perm hf.2 (ori_ok h))

theorem noCircuit : Lower dom_61 roots_61 goal_61 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_61 goal_61 := by
    have h0 : isConstB dom_61 goal_61 = false := by decide +kernel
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

end S_61

theorem low_61 : Lower dom_61 roots_61 goal_61 10 := S_61.noCircuit

theorem low_63 : Lower dom_63 roots_63 goal_63 11 :=
  lower_slice (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    [(0xcccccccccccccccc, 16, 18)] (by decide +kernel) (by decide +kernel) low_61

def target (x : Fin 6 → Bool) : Bool := (216735684873136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [12]⟩, ⟨.or, [11, 13]⟩, ⟨.and, [14, 15]⟩], 16⟩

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

end PEqualNP.Outside.V_meta_132803__k11_aux

theorem PEqualNP.Outside.V_meta_132803__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216735684873136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (216735684873136640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132803__k11_aux.upper, PEqualNP.Outside.V_meta_132803__k11_aux.lower⟩
